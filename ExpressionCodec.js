(function () {
  'use strict';

  class ResourceLimit extends Error {
    constructor(resource) {
      super(`Resource limit exceeded: ${resource}`);
      this.code = 'RESOURCE_LIMIT';
    }
  }
  class FormulaSyntaxError extends Error {}
  class TypeConflict extends Error {}

  function choose(n, k) {
    let result = 1n;
    for (let i = 1; i <= k; i++) result = result * BigInt(n - k + i) / BigInt(i);
    return result;
  }
  const powerOfTwo = n => 1n << BigInt(n);
  function tuplePrefix(length, arity) {
    // Sum choose(s + arity - 1, arity - 1) * 2^s for 0 <= s < length.
    if (!length) return 0n;
    let polynomial = 0n, coefficient = 1n;
    for (let i = 0; i < arity; i++, coefficient *= -2n)
      polynomial += coefficient * choose(length + arity - 1, arity - 1 - i);
    return powerOfTwo(length) * polynomial - (arity % 2 ? 1n : -1n);
  }
  const lengthPrefix = (length, arity, first) => choose(length + arity - 1, arity - 1) -
    choose(length - first + arity - 1, arity - 1);
  function floorSearch(high, accepts) {
    let low = 0;
    while (high - low > 1) {
      const middle = low + Math.floor((high - low) / 2);
      if (accepts(middle)) low = middle;
      else high = middle;
    }
    return low;
  }
  function packTuple(values, spend) {
    if (values.length === 1) return values[0];
    const digits = values.map(value => (value + 1n).toString(2).slice(1));
    let length = digits.reduce((sum, value) => sum + value.length, 0), group = 0n;
    const total = length;
    for (const [i, value] of digits.entries()) {
      spend();
      group += lengthPrefix(length, digits.length - i, value.length);
      length -= value.length;
    }
    const payload = digits.join('');
    return tuplePrefix(total, digits.length) + (group << BigInt(total)) + (payload ? BigInt('0b' + payload) : 0n);
  }
  function unpackTuple(code, arity, spend) {
    if (arity === 1) return [code];
    const total = floorSearch((code + 1n).toString(2).length, length => {
      spend();
      return tuplePrefix(length, arity) <= code;
    });
    const local = code - tuplePrefix(total, arity);
    let group = local >> BigInt(total), length = total, at = 0;
    const payload = total ? (local & (powerOfTwo(total) - 1n)).toString(2).padStart(total, '0') : '';
    return Array.from({ length: arity }, (_, i) => {
      const parts = arity - i;
      const width = parts === 1 ? length : floorSearch(length + 1, first => {
        spend();
        return lengthPrefix(length, parts, first) <= group;
      });
      group -= lengthPrefix(length, parts, width);
      length -= width;
      const value = BigInt('0b1' + payload.slice(at, at + width)) - 1n;
      at += width;
      return value;
    });
  }
  function createRowIndex({ candidate, at, rank, key }, spend) {
    // Bit 1 distinguishes slot zero without separating positive and negative inputs.
    const join = (c, k) => {
      const p = k ? packTuple([c, k - 1n], spend) : c;
      return ((p & ~1n) << 1n) | (k ? 2n : 0n) | (p & 1n);
    };
    return {
      select(index) {
        const p = ((index >> 2n) << 1n) | (index & 1n);
        const [c, t] = index & 2n ? unpackTuple(p, 2, spend) : [p, -1n];
        const tree = candidate(c), k = t + 1n;
        if (tree !== null && !k) return tree;
        return at(packTuple([c, tree === null ? k : k - 1n], spend));
      },
      indexOf(tree) {
        const ordinal = rank(tree);
        if (ordinal === null) return join(key(tree), 0n);
        const [c, j] = unpackTuple(ordinal, 2, spend);
        return join(c, candidate(c) === null ? j : j + 1n);
      },
    };
  }

  const defaultLimits = Object.freeze({ inputChars: 131072, tokens: 32768, parseSteps: 1000000,
    depth: 384, workSteps: 80000000, memoEntries: 1500000 });

  function createCodec(source, options = {}) {
    const fail = message => { throw new Error(message); };
    const check = (condition, message) => { if (!condition) fail(message); };
    const syntaxError = message => { throw new FormulaSyntaxError(message); };
    const requireType = (condition, message) => {
      if (!condition) throw new TypeConflict(`Type inference conflict${message}`);
    };
    const limits = { ...defaultLimits, ...options };
    for (const [key, value] of Object.entries(limits))
      check(Object.hasOwn(defaultLimits, key) && (value === Infinity || Number.isSafeInteger(value) && value > 0),
        `Invalid resource limit ${key}`);
    const guard = (ok, resource) => { if (!ok) throw new ResourceLimit(resource); };
    let stepsLeft = Infinity;
    const spend = () => { if (--stepsLeft < 0) throw new ResourceLimit('codec work'); };
    const tokenRx = /\\(?:[A-Za-z]+|[\s\S])|[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|[A-Za-z][A-Za-z0-9]*|[^\s]/gu;
    const ignored = new Set(String.raw`\left \right \big \Big \bigl \bigr \Bigl \Bigr \bigg \Bigg \biggl \biggr \Biggl \Biggr \displaystyle \textstyle \, \; \: \! \quad \qquad`.split(' '));
    const textToken = '\0text:';
    const textRanges = [[0x20, 0x7e], [0xa0, 0x2027], [0x202a, 0xd7ff], [0xe000, 0xfdcf], [0xfdf0, 0xfffd]];
    for (let plane = 1; plane <= 16; plane++) textRanges.push([plane * 0x10000, plane * 0x10000 + 0xfffd]);
    const textRadix = BigInt(textRanges.reduce((n, [lo, hi]) => n + hi - lo + 1, 0));
    const textMacro = new Map([['\\', '\\textbackslash{}'], ['^', '\\textasciicircum{}'], ['~', '\\textasciitilde{}']]);
    const textEscapes = '{}$%#&_';
    function textDigit(cp) {
      let offset = 0;
      for (const [lo, hi] of textRanges) {
        if (cp < lo) break;
        if (cp <= hi) return offset + cp - lo;
        offset += hi - lo + 1;
      }
      syntaxError('Unsupported character in \\text');
    }
    function textChar(digit) {
      for (const [lo, hi] of textRanges) {
        const width = hi - lo + 1;
        if (digit < width) return String.fromCodePoint(lo + digit);
        digit -= width;
      }
      fail('Invalid text index');
    }
    function readText(s, start) {
      let value = '';
      for (let i = start; i < s.length;) {
        if (s[i] === '}') return [value, i + 1];
        let c;
        if (s[i] === '\\') {
          for (const [literal, escape] of textMacro) if (s.startsWith(escape, i)) {
            c = literal;
            i += escape.length;
            break;
          }
          if (c === undefined && i + 1 < s.length && (textEscapes + '\\^~ ').includes(s[i + 1])) {
            c = s[i + 1];
            i += 2;
          }
        }
        if (c === undefined) {
          if (s[i] === '{') syntaxError('Escape literal braces in \\text');
          c = String.fromCodePoint(s.codePointAt(i));
          i += c.length;
        }
        textDigit(c.codePointAt(0));
        value += c;
      }
      syntaxError('Unclosed \\text group');
    }
    // Keep payloads opaque to math tokenization, including spacing and Unicode minus.
    function tokens(s, normalize, preserveScalable = false) {
      const out = [], scan = /\\(?:[A-Za-z]+|[\s\S])/gu;
      const math = chunk => {
        for (const t of (normalize ? normalize(chunk) : chunk).match(tokenRx) ?? []) {
          if ((!ignored.has(t) && t !== '\\ ') || preserveScalable && (t === '\\left' || t === '\\right')) out.push(t);
        }
      };
      if (!textLiterals) {
        math(s);
        return out;
      }
      let start = 0;
      for (let m; (m = scan.exec(s));) {
        if (m[0] !== '\\text') continue;
        let open = scan.lastIndex;
        while (/[ \t\r\n]/.test(s[open] ?? '')) open++;
        if (s[open] !== '{' || (!normalize && open + 1 === s.length)) continue;
        const [value, end] = readText(s, open + 1);
        math(s.slice(start, m.index));
        out.push('\\text', '{', textToken + value, '}');
        start = scan.lastIndex = end;
      }
      math(s.slice(start));
      return out;
    }
    const parts = s => s.split(/(@[a-z][a-z0-9]*)/g).flatMap((s, i) => i % 2 ? [s] : tokens(s));
    const rules = new Map(), sorts = new Map(), aliases = [], bareForms = [], sugars = [], fences = [], typeBindings = [], implicit = new Set();
    const sortTypes = new Map(), typeDomains = new Map(), typeParents = new Map(), callableConstructors = new Set();
    const typingSpecs = [], typeReferences = [], axisTypes = new Map(), shapeSpecs = [], inferenceSpecs = [], axisSpecs = [];
    const callOverloadSpecs = [], predicateViews = new Map();
    const nameAliases = new Map(), nameTex = new Map(), nameStyles = new Map(), scriptHeads = new Set(), views = new Map();
    let roots, textIndexSpec;
    const add = (id, sort, weight, mode, children, pattern, emit) => {
      const [kind, binding = '0', associativity = 'left'] = mode.split(':');
      const prec = Number(binding);
      check(/^[a-z][a-z0-9_.]*$/.test(id) && !rules.has(id) && /^[A-Z][A-Za-z0-9]*$/.test(sort) &&
        /^[1-9][0-9]*$/.test(weight) && Number(weight) <= 64 &&
        ['atom', 'led', 'lift', 'name', 'number', 'text', 'grid', 'list'].includes(kind) && mode.split(':').length <= 3 &&
        Number.isInteger(prec) && prec >= 0 && prec <= 100 && ['left', 'right'].includes(associativity), `Invalid rule ${id}`);
      const fields = children === '-' ? [] : children.split(',').map(c => c.split(':'));
      check(fields.every(f => f.length === 2 && /^[a-z][a-z0-9]*$/.test(f[0])) &&
        new Set(fields.map(f => f[0])).size === fields.length, `Invalid fields for ${id}`);
      const rule = { id, sort, weight: Number(weight), kind, prec, right: associativity === 'right', fields, pattern,
        emit: emit ?? pattern, spellings: [] };
      rules.set(id, rule);
      if (!sorts.has(sort)) sorts.set(sort, []);
      sorts.get(sort).push(rule);
      return rule;
    };
    const splitTypeList = source => {
      if (!source.trim()) return [];
      const parts = [];
      let angle = 0, paren = 0, start = 0;
      for (let i = 0; i < source.length; i++) {
        if (source[i] === '<') angle++;
        else if (source[i] === '>') angle--;
        else if (source[i] === '(') paren++;
        else if (source[i] === ')') paren--;
        else if (source[i] === ',' && angle === 0 && paren === 0) {
          parts.push(source.slice(start, i).trim());
          start = i + 1;
        }
        check(angle >= 0 && paren >= 0, 'Unbalanced type expression');
      }
      check(angle === 0 && paren === 0, 'Unbalanced type expression');
      parts.push(source.slice(start).trim());
      return parts;
    };
    const typeVariables = source => [...new Set(source.match(/\$[a-z][a-z0-9]*/g) ?? [])].sort();
    const typeArgs = (term, open, close) => {
      const at = term.indexOf(open);
      check(at > 0 && term.endsWith(close), `Invalid type term ${term}`);
      return splitTypeList(term.slice(at + 1, -1));
    };
    const isSubtype = (child, parent) => {
      if (child === parent) return true;
      const childOpen = child.indexOf('<'), parentOpen = parent.indexOf('<');
      if (childOpen > 0 && parentOpen > 0) {
        const childName = child.slice(0, childOpen), parentName = parent.slice(0, parentOpen);
        if (childName !== parentName || callableConstructors.has(childName)) return false;
        const ca = typeArgs(child, '<', '>'), pa = typeArgs(parent, '<', '>');
        return ca.length === pa.length && ca.every((type, i) => isSubtype(type, pa[i]));
      }
      const pending = [child], visited = new Set();
      while (pending.length) {
        const current = pending.shift();
        if (visited.has(current)) continue;
        visited.add(current);
        for (const parentType of typeParents.get(current) ?? []) {
          if (parentType === parent) return true;
          pending.push(parentType);
        }
      }
      return false;
    };
    const ancestors = type => {
      const pending = [type], found = new Set();
      while (pending.length) {
        const current = pending.shift();
        if (found.has(current)) continue;
        found.add(current);
        pending.push(...(typeParents.get(current) ?? []));
      }
      return found;
    };
    const joinTypes = (a, b) => {
      if (isSubtype(a, b)) return b;
      if (isSubtype(b, a)) return a;
      const ao = a.indexOf('<'), bo = b.indexOf('<');
      if (ao > 0 && bo > 0 && a.slice(0, ao) === b.slice(0, bo)) {
        check(!callableConstructors.has(a.slice(0, ao)), `No common type for ${a} and ${b}`);
        const aa = typeArgs(a, '<', '>'), ba = typeArgs(b, '<', '>');
        check(aa.length === ba.length, `No common type for ${a} and ${b}`);
        return `${a.slice(0, ao)}<${aa.map((type, i) => joinTypes(type, ba[i])).join(',')}>`;
      }
      const aa = ancestors(a), ba = ancestors(b);
      const common = [...aa].filter(type => ba.has(type));
      const minimal = common.filter(type => !common.some(other => other !== type && isSubtype(other, type)));
      if (minimal.length === 1) return minimal[0];
      fail(`No common type for ${a} and ${b}`);
    };
    const resolveType = (term, bindings) => {
      term = term.trim();
      if (term.startsWith('$')) {
        check(bindings.has(term), `Unbound type variable ${term}`);
        return bindings.get(term);
      }
      const paren = term.indexOf('('), angle = term.indexOf('<');
      if (paren > 0 && term.endsWith(')')) {
        const op = term.slice(0, paren);
        const args = typeArgs(term, '(', ')').map(arg => resolveType(arg, bindings));
        switch (op) {
          case 'join': return joinTypes(args[0], args[1]);
          case 'subtract': {
            const joined = joinTypes(args[0], args[1]);
            return joined === 'Nat' ? 'Int' : joined;
          }
          case 'divide': {
            const joined = joinTypes(args[0], args[1]);
            return isSubtype(joined, 'Int') ? 'Rat' : joined;
          }
          case 'power':
            return isSubtype(joinTypes(args[0], args[1]), 'Complex') ? 'Complex' : 'Scalar';
          case 'negate': return args[0] === 'Nat' ? 'Int' : args[0];
          case 'analytic':
            return isSubtype(args[0], 'Complex') && !isSubtype(args[0], 'Real') ? 'Complex' : 'Real';
          case 'element': {
            const container = args[0], open = container.indexOf('<');
            check(open > 0 && container.endsWith('>'), `Type is not indexable: ${container}`);
            const constructor = container.slice(0, open), parameters = typeArgs(container, '<', '>');
            check(parameters.length === 1, `Invalid indexable type ${container}`);
            if (constructor === 'Vector') return parameters[0];
            if (constructor === 'Matrix') return `Vector<${parameters[0]}>`;
            fail(`Type is not indexable: ${container}`);
          }
          default: fail(`Unknown type operator ${op}`);
        }
      }
      if (angle > 0 && term.endsWith('>'))
        return `${term.slice(0, angle)}<${typeArgs(term, '<', '>').map(arg => resolveType(arg, bindings)).join(',')}>`;
      check(/^[A-Z][A-Za-z0-9]*$/.test(term), `Invalid type term ${term}`);
      return term;
    };
    const testConstraint = (expression, bindings) => {
      const open = expression.indexOf('(');
      check(open > 0 && expression.endsWith(')'), `Invalid type constraint ${expression}`);
      const name = expression.slice(0, open), args = typeArgs(expression, '(', ')');
      if (name === 'subtype')
        return isSubtype(resolveType(args[0], bindings), resolveType(args[1], bindings));
      if (name === 'comparable') {
        const a = resolveType(args[0], bindings), b = resolveType(args[1], bindings);
        try { joinTypes(a, b); return true; } catch { return false; }
      }
      const domain = typeDomains.get(name);
      check(domain && args.length === 1, `Unknown type constraint ${expression}`);
      return domain.includes(resolveType(args[0], bindings));
    };
    const addTyping = (rule, output, inputs, constraints, condition) => {
      const variables = new Set([
        ...typeVariables(output),
        ...inputs.flatMap(typeVariables),
        ...constraints.flatMap(typeVariables),
      ]);
      const orderedVariables = [...variables].sort();
      const domains = new Map();
      for (const variable of orderedVariables) {
        const classes = constraints.filter(c => c.endsWith(`(${variable})`) &&
          /^[A-Za-z][A-Za-z0-9]*$/.test(c.slice(0, c.indexOf('('))))
          .map(c => c.slice(0, c.indexOf('(')));
        let candidates = classes.length ? typeDomains.get(classes[0]) : typeDomains.get('Any');
        check(candidates, `No type domain for ${variable}`);
        candidates = candidates.filter(candidate => classes.every(domain =>
          typeDomains.get(domain)?.includes(candidate)));
        check(candidates.length, `Empty type domain for ${variable}`);
        domains.set(variable, candidates);
      }
      const bindings = new Map();
      const expand = at => {
        if (at < orderedVariables.length) {
          const variable = orderedVariables[at];
          for (const candidate of domains.get(variable)) {
            bindings.set(variable, candidate);
            expand(at + 1);
          }
          bindings.delete(variable);
          return;
        }
        if (!constraints.every(c => testConstraint(c, bindings))) return;
        const typing = {
          output: resolveType(output, bindings),
          inputs: inputs.map(input => resolveType(input, bindings)),
          condition,
        };
        check(typing.inputs.length === rule.fields.length, `Invalid typing for ${rule.id}`);
        (rule.typings ??= []).push(typing);
      };
      expand(0);
    };
    const validateTypeGraph = () => {
      const done = new Set(), active = new Set();
      const visit = type => {
        if (done.has(type)) return;
        check(!active.has(type), `Cyclic subtype graph at ${type}`);
        active.add(type);
        for (const parent of typeParents.get(type) ?? []) visit(parent);
        active.delete(type);
        done.add(type);
      };
      for (const [child, parents] of typeParents) {
        visit(child);
        for (const parent of parents) visit(parent);
      }
    };
    for (const [i, line] of source.replace(/^\uFEFF/, '').split(/\r?\n/).entries()) {
      if (!line.trim() || line.trimStart().startsWith('#')) continue;
      const f = line.split('\t');
      try {
        if (f[0] === 'roots') {
          check(f.length === 3 && !roots && f[1] !== f[2], 'Invalid roots');
          roots = f.slice(1);
        } else if (f[0] === 'index-text') {
          check(f.length === 3 && !textIndexSpec && /^[1-9][0-9]{0,5}$/.test(f[2]) &&
            Number(f[2]) >= 3 && Number(f[2]) % 2 === 1, 'Invalid text index declaration');
          textIndexSpec = f.slice(1);
        } else if (f[0] === 'rule') {
          check(f.length === 7 || f.length === 8, 'Invalid rule columns');
          add(...f.slice(1));
        } else if (f[0] === 'alias') {
          check(f.length === 3, 'Invalid alias');
          aliases.push(f.slice(1));
        } else if (f[0] === 'bare') {
          check(f.length === 3, 'Invalid bare spelling');
          bareForms.push(f.slice(1));
        } else if (f[0] === 'sugar') {
          check(f.length === 4, 'Invalid sugar columns');
          sugars.push(f.slice(1));
        } else if (f[0] === 'fence') {
          check(f.length === 4, 'Invalid fence columns');
          fences.push(f.slice(1));
        } else if (f[0] === 'type-sort') {
          check(f.length === 3 && /^[A-Z][A-Za-z0-9]*$/.test(f[1]) && /^[A-Z][A-Za-z0-9]*$/.test(f[2]) &&
            !sortTypes.has(f[1]), 'Invalid type sort');
          sortTypes.set(f[1], f[2]);
        } else if (f[0] === 'type-sub') {
          check(f.length === 3 && /^[A-Z][A-Za-z0-9]*$/.test(f[1]) && /^[A-Z][A-Za-z0-9]*$/.test(f[2]) &&
            !(typeParents.get(f[1]) ?? []).includes(f[2]), 'Invalid subtype edge');
          if (!typeParents.has(f[1])) typeParents.set(f[1], []);
          typeParents.get(f[1]).push(f[2]);
        } else if (f[0] === 'type-domain') {
          check(f.length === 3 && /^[A-Z][A-Za-z0-9]*$/.test(f[1]) && !typeDomains.has(f[1]),
            'Invalid type domain');
          const domain = splitTypeList(f[2]);
          check(domain.length > 0 && new Set(domain).size === domain.length, 'Invalid type domain members');
          typeDomains.set(f[1], domain);
        } else if (f[0] === 'type-callable') {
          check(f.length === 2 && /^[A-Z][A-Za-z0-9]*$/.test(f[1]) && !callableConstructors.has(f[1]),
            'Invalid callable type constructor');
          callableConstructors.add(f[1]);
        } else if (f[0] === 'typing') {
          check(f.length >= 4 && f.length <= 6, 'Invalid typing columns');
          typingSpecs.push(f.slice(1));
        } else if (f[0] === 'type-axes') {
          check(f.length === 3 && /^[A-Z][A-Za-z0-9]*$/.test(f[1]) && !axisTypes.has(f[1]) &&
            ['1', '2', 'element'].includes(f[2]), 'Invalid type axes');
          axisTypes.set(f[1], f[2]);
        } else if (f[0] === 'type-shape') {
          check(f.length === 4 || f.length === 5, 'Invalid type shape columns');
          shapeSpecs.push(f.slice(1));
        } else if (f[0] === 'infer-axis') {
          check(f.length === 4 && /^[1-9][0-9]*$/.test(f[3]), 'Invalid inferred axis');
          axisSpecs.push(f.slice(1));
        } else if (f[0] === 'type-binding') {
          check(f.length === 6, 'Invalid type binding columns');
          typeBindings.push(f.slice(1));
        } else if (f[0] === 'type-reference') {
          check(f.length === 3, 'Invalid type reference columns');
          typeReferences.push(f.slice(1));
        } else if (['infer-name', 'infer-call', 'infer-declaration', 'infer-predicate'].includes(f[0])) {
          check(f.length === (f[0] === 'infer-name' ? 3 : 5) ||
            f[0] === 'infer-call' && f.length === 6,
            'Invalid inference columns');
          inferenceSpecs.push(f);
        } else if (f[0] === 'infer-call-overload') {
          check(f.length === 3 && /^[A-Za-z][A-Za-z0-9]*$/.test(f[2]), 'Invalid inferred call overload');
          callOverloadSpecs.push(f.slice(1));
        } else if (f[0] === 'type-predicate-view') {
          check(f.length === 3 && !predicateViews.has(f[1]), 'Invalid predicate view');
          predicateViews.set(f[1], f[2]);
        } else if (f[0] === 'implicit') {
          check(f.length === 2 && !implicit.has(f[1]), 'Invalid implicit operator');
          implicit.add(f[1]);
        } else if (f[0] === 'name') {
          check(f.length === 3 && /^[A-Za-z][A-Za-z0-9]*$/.test(f[1]) && /^\\[A-Za-z]+$/.test(f[2]) &&
            !nameAliases.has(f[2]) && !nameTex.has(f[1]), 'Invalid name alias');
          nameAliases.set(f[2], f[1]);
          nameTex.set(f[1], f[2]);
        } else if (f[0] === 'name-style') {
          check(f.length === 3 && /^[a-z][a-z0-9]*$/.test(f[1]) && /^\\[A-Za-z]+$/.test(f[2]) &&
            !nameStyles.has(f[1]) && ![...nameStyles.values()].includes(f[2]), 'Invalid name style');
          nameStyles.set(f[1], f[2]);
        } else if (f[0] === 'script-head') {
          check(f.length === 2 && /^[A-Za-z]$/.test(f[1]) && !scriptHeads.has(f[1]), 'Invalid script head');
          scriptHeads.add(f[1]);
        } else if (f[0] === 'call') {
          check(f.length === 6, 'Invalid call columns');
          const [, id, sort, weight, head, fields] = f;
          const args = fields.split(',').map(c => '@' + c.split(':')[0]).join(',');
          add(id, sort, weight, 'atom', fields, `${head}(${args})`);
        } else fail(`Unknown directive ${f[0]}`);
      } catch (e) { fail(`Line ${i + 1}: ${e.message}`); }
    }
    check(roots?.every(s => sorts.has(s)), 'Missing or unknown roots');
    const textLiterals = [...rules.values()].some(r => r.kind === 'text');
    const register = (r, spelling) => {
      const p = parts(spelling);
      const refs = p.filter(t => t.startsWith('@')).map(t => t.slice(1));
      check(p.length && new Set(refs).size === r.fields.length &&
        refs.every(n => r.fields.some(f => f[0] === n)), `Invalid pattern for ${r.id}: ${spelling}`);
      if (r.kind === 'led' && p[0].startsWith('@')) check(p[0] === '@' + r.fields[0]?.[0] && p.length >= 2, `Invalid operator ${r.id}`);
      const key = `${r.sort}:${r.kind}:${p.join('\x01')}`;
      check(!spellings.has(key) || spellings.get(key) === r, `Conflicting spelling for ${r.id}`);
      if (!spellings.has(key)) r.spellings.push(p);
      spellings.set(key, r);
    };
    const spellings = new Map(), lists = new Map(), grids = new Map();
    for (const r of [...rules.values()]) {
      check(r.fields.every(f => sorts.has(f[1])), `Unknown child sort for ${r.id}`);
      if (r.kind === 'list') {
        check(r.fields.length === 1 && !lists.has(r.sort) && sorts.get(r.sort).length === 1, `Invalid list ${r.id}`);
        const more = add(r.id + '.more', r.sort, String(r.weight), 'atom', `${r.fields[0].join(':')},tail:${r.sort}`, r.pattern);
        more.kind = 'listMore';
        r.kind = 'listOne';
        lists.set(r.sort, { one: r, more, sep: r.pattern === '-' ? [] : tokens(r.pattern) });
      } else if (r.kind === 'grid') {
        check(r.fields.length === 1 && sorts.get(r.sort).length === 1, `Invalid grid ${r.id}`);
        grids.set(r.sort, r);
      } else if (r.kind === 'atom' || r.kind === 'led') {
        register(r, r.pattern);
        const refs = [...r.emit.matchAll(/@([a-z][a-z0-9]*)/g)].map(m => m[1]);
        check(new Set(refs).size === r.fields.length &&
          refs.every(n => r.fields.some(f => f[0] === n)), `Invalid output for ${r.id}`);
        r.output = parts(r.emit);
      } else check((r.kind === 'lift' && r.fields.length === 1) ||
        (['name', 'number', 'text'].includes(r.kind) && !r.fields.length), `Invalid signature for ${r.id}`);
    }
    check(sortTypes.size === sorts.size && [...sorts.keys()].every(s => sortTypes.has(s)),
      'Every sort must declare one type');
    for (const spec of typingSpecs) {
      const [id, output, children] = spec;
      const r = rules.get(id);
      check(r && output, `Unknown typed rule ${id}`);
      const inputs = children === '-' ? [] : splitTypeList(children);
      let constraints = [], condition = '';
      if (spec.length === 4) {
        if (['integer', 'decimal'].includes(spec[3])) condition = spec[3];
        else constraints = spec[3] === '-' ? [] : splitTypeList(spec[3]);
      } else if (spec.length === 5) {
        constraints = spec[3] === '-' ? [] : splitTypeList(spec[3]);
        condition = spec[4];
      }
      check(condition === '' || ['integer', 'decimal'].includes(condition), `Invalid literal condition for ${id}`);
      check(!condition || r.kind === 'number', `Literal condition only applies to number rules: ${id}`);
      const countBefore = r.typings?.length ?? 0;
      addTyping(r, output, inputs, constraints, condition);
      check(r.typings.length > countBefore, `Typing scheme has no instances for ${id}`);
    }
    validateTypeGraph();
    const typeSet = new Set(sortTypes.values());
    for (const domain of typeDomains.values()) for (const type of domain) typeSet.add(type);
    for (const [child, parents] of typeParents) {
      typeSet.add(child);
      for (const parent of parents) typeSet.add(parent);
    }
    for (const r of rules.values())
      check(r.typings?.length, `Missing typing for ${r.id}`);
    for (const r of rules.values()) for (const typing of r.typings) {
      typeSet.add(typing.output);
      for (const type of typing.inputs) typeSet.add(type);
      check(typing.inputs.length === r.fields.length, `Incomplete typing for ${r.id}`);
    }
    const elements = new Map();
    for (const type of typeSet) if (type.startsWith('Set<')) {
      const parts = typeArgs(type, '<', '>');
      if (parts.length === 1) elements.set(type, parts[0]);
    }
    for (const r of rules.values()) {
      const seen = new Map();
      for (const { inputs, condition } of r.typings) {
        const key = inputs.join('\0');
        if (!seen.has(key)) seen.set(key, new Set());
        const conditions = seen.get(key);
        check(!conditions.has('') && !conditions.has(condition) && (condition || !conditions.size),
          `Overlapping typings for ${r.id}`);
        conditions.add(condition);
      }
    }
    const nameRuleFor = sort => {
      const rs = sorts.get(sort);
      return rs?.length === 1 && rs[0].kind === 'name' && rs[0].typings.length === 1 ? rs[0] : null;
    };
    for (const [id, slot] of typeReferences) {
      const r = rules.get(id), nameRule = nameRuleFor(r?.fields[0]?.[1]);
      check(r && ['lift', 'atom'].includes(r.kind) && r.fields.length === 1 && r.fields[0][0] === slot &&
        nameRule && r.typings.length === 1 &&
        r.typings[0].inputs[0] === nameRule.typings[0].output && !r.typeReference, `Invalid type reference for ${id}`);
      r.typeReference = nameRule;
    }
    for (const [id, variable, domain, body, sourceType] of typeBindings) {
      const r = rules.get(id);
      const variableIndex = r?.fields.findIndex(([name]) => name === variable) ?? -1;
      const domainIndex = domain === '-' ? -1 : r?.fields.findIndex(([name]) => name === domain) ?? -1;
      const bodyIndex = r?.fields.findIndex(([name]) => name === body) ?? -1;
      const fixed = /^fixed:([A-Z][A-Za-z0-9]*)$/.exec(sourceType);
      const inferred = /^inferred:([A-Z][A-Za-z0-9]*)$/.exec(sourceType);
      const elementOrFixed = /^element-or-fixed:([A-Z][A-Za-z0-9]*)$/.exec(sourceType);
      const sameAs = sourceType === 'same-as';
      const fromDomain = sourceType === 'domain' || sourceType === 'element' || elementOrFixed;
      const types = fixed && typeSet.has(fixed[1]) ? [fixed[1]] : typeDomains.get(inferred?.[1]);
      const variableSort = r?.fields[variableIndex]?.[1], list = lists.get(variableSort);
      const nameRule = nameRuleFor(list ? list.one.fields[0][1] : variableSort);
      const nameTypes = list && new Set(list.one.typings.map(t => t.output));
      const binding = r?.typeBinding;
      check(r && r.kind === 'atom' && nameRule &&
        (!binding || binding.bodyIndex === bodyIndex && !binding.variables.some(v => v.index === variableIndex)) &&
        r.typings.every(({ inputs }) => list ? nameTypes.has(inputs[variableIndex]) : inputs[variableIndex] === nameRule.typings[0].output) &&
        bodyIndex >= 0 && bodyIndex !== variableIndex &&
        (fromDomain ?
          domainIndex >= 0 && domainIndex !== variableIndex && domainIndex !== bodyIndex :
          sameAs ?
            domainIndex >= 0 && domainIndex !== variableIndex && domainIndex !== bodyIndex :
            types?.length && domain === '-'), `Invalid type binding for ${id}`);
      const domains = fromDomain && [...new Set(r.typings.map(t => t.inputs[domainIndex]))];
      if (domains && sourceType !== 'domain')
        check(domains.every(type => elements.has(type) || type === elementOrFixed?.[1]),
        `Binding domain must be a typed set for ${id}`);
      (r.typeBinding ??= { bodyIndex, variables: [] }).variables.push({
        index: variableIndex, domainIndex, types, sameAs, list: Boolean(list),
        elements: domains && domains.map(type => [type, sourceType === 'domain' ? type : elements.get(type) ?? elementOrFixed?.[1]]),
      });
    }
    for (const r of rules.values()) if (r.typeBinding) {
      const { variables } = r.typeBinding;
      const slots = new Set(variables.map(v => v.index));
      check(variables.every(v => !slots.has(v.domainIndex)), `Invalid type binding domain for ${r.id}`);
    }
    const axisCache = new Map();
    function axesOf(type) {
      if (axisCache.has(type)) return axisCache.get(type);
      const open = type.indexOf('<');
      const axis = axisTypes.get(open < 0 ? type : type.slice(0, open));
      const count = axis === 'element' && open < 0 ? 0 :
        axis === 'element' ? axesOf(typeArgs(type, '<', '>')[0]) : Number(axis ?? 0);
      axisCache.set(type, count);
      return count;
    }
    const callableTypes = new Map();
    for (const type of new Set([...typeSet, ...elements.values()])) {
      const open = type.indexOf('<');
      if (!callableConstructors.has(open < 0 ? type : type.slice(0, open))) continue;
      const signature = typeArgs(type, '<', '>');
      check(signature.length === 2 && signature.every(t => !axesOf(t)), `Invalid callable type ${type}`);
      callableTypes.set(type, signature);
    }
    const axisVariable = /^[a-z][a-z0-9]*$/;
    const axisLiteral = /^(?:\?|[1-9][0-9]{0,5})$/;
    const axisLiteralValue = value => value === '?' ? 0 : Number(value);
    const axisList = source => source === '-' ? [] : splitTypeList(source);
    for (const [id, out, children, predicate] of shapeSpecs) {
      const r = rules.get(id), inputs = children === '' ? [] : children.split(';').map(axisList);
      check(r && !r.typeBinding && !r.typeReference && inputs.length === r.fields.length &&
        inputs.flat().every(axis => axisVariable.test(axis) || axisLiteral.test(axis)), `Invalid type shape for ${id}`);
      const inputVars = new Set(inputs.flat().filter(axis => axisVariable.test(axis)));
      const known = axis => inputVars.has(axis) || axisLiteral.test(axis);
      const pair = (term, name) => {
        check(term.startsWith(`${name}(`) && term.endsWith(')'), `Invalid shape term ${term} for ${id}`);
        const args = typeArgs(term, '(', ')');
        check(args.length === 2 && args.every(known), `Unbound shape term ${term} for ${id}`);
        return args;
      };
      const grid = out === 'grid' || out === 'grid:join';
      check(grid === (r.kind === 'grid') && (!grid || !inputs[0].length && !predicate), `Invalid grid shape for ${id}`);
      const output = grid ? [] : axisList(out);
      const projection = output.map(axis => {
        if (known(axis)) return axis;
        const op = axis.startsWith('sum(') ? 'sum' : 'merge';
        return { op, args: pair(axis, op) };
      });
      const comparisons = predicate ? splitTypeList(predicate).map(term => pair(term, 'compatible')) : [];
      const resultAxes = grid ? 2 : projection.length;
      const candidates = r.typings.filter(t => axesOf(t.output) === resultAxes &&
        t.inputs.every((type, i) => axesOf(type) === inputs[i].length));
      check(candidates.length && candidates.every(t => !t.shapeRule), `Missing or overlapping shape signature for ${id}`);
      const shapeRule = { grid, inputs, projection, comparisons };
      if (out === 'grid:join') {
        const elements = [...new Set(candidates.map(t => t.inputs[0]))];
        check(candidates.every(t => t.output.endsWith(`<${t.inputs[0]}>`)), `Invalid joined grid type for ${id}`);
        const joins = new Map();
        for (const a of elements) for (const b of elements) {
          let joined;
          try { joined = joinTypes(a, b); } catch { continue; }
          check(elements.includes(joined), `Missing joined grid element ${joined} for ${id}`);
          joins.set(`${a}:${b}`, joined);
        }
        shapeRule.elements = elements;
        shapeRule.joins = joins;
      }
      for (const typing of candidates) typing.shapeRule = shapeRule;
    }
    for (const [id, name, axis] of axisSpecs) {
      const rule = rules.get(id), source = rule?.fields.findIndex(([field]) => field === name), output = Number(axis) - 1;
      check(rule && source >= 0 && !rule.inferredAxis && sorts.get(rule.fields[source][1]).some(r => r.typeReference) &&
        rule.typings.some(t => t.shapeRule?.projection[output] === '?'),
        `Invalid inferred axis for ${id}`);
      rule.inferredAxis = { source, output };
    }
    for (const r of rules.values()) {
      for (const typing of r.typings)
        check(!axesOf(typing.output) || typing.shapeRule, `Missing shape signature for ${r.id}: ${typing.output}`);
      for (const v of r.typeBinding?.variables ?? [])
        check(!(v.types ?? v.elements?.map(([, type]) => type) ?? []).some(axesOf),
          `Bound shapes are not declared for ${r.id}`);
    }
    for (const [type, argument] of predicateViews)
      check(typeSet.has(type) && typeSet.has(argument) && !axesOf(type) && !axesOf(argument), `Invalid predicate view ${type}`);
    for (const [kind, id, a, b, c, output] of inferenceSpecs) {
      const r = rules.get(id);
      check(r && !r.inference && !r.typeBinding, `Invalid inference rule ${id}`);
      const field = name => r.fields.findIndex(([slot]) => slot === name);
      if (kind === 'infer-name') {
        const domain = typeDomains.get(a);
        check(r.typeReference && domain?.length && domain.every(type => !axesOf(type)), `Invalid inferred name ${id}`);
        r.inference = { kind, domain };
      } else if (kind === 'infer-predicate') {
        const name = field(a), argument = field(b), domain = typeDomains.get(c), list = lists.get(r.fields[argument]?.[1]);
        check(r.kind === 'atom' && r.fields.length === 2 && name >= 0 && argument >= 0 && name !== argument &&
          nameRuleFor(r.fields[name][1]) && list && domain?.length && domain.every(type => !axesOf(type)) &&
          r.typings.every(t => t.output === 'Bool'),
          `Invalid inferred predicate ${id}`);
        r.inference = { kind, name, argument, domain };
      } else {
        const name = field(a), argument = field(b);
        check(name >= 0 && nameRuleFor(r.fields[name][1]) && argument >= 0 && name !== argument,
          `Invalid inferred function ${id}`);
        if (kind === 'infer-call') {
          const domain = typeDomains.get(c), list = lists.get(r.fields[argument][1]);
          check(r.fields.length === 2 && list && domain?.length &&
            domain.every(type => !axesOf(type)) && (output === undefined || output === 'analytic'), `Invalid inferred call ${id}`);
          const transforms = output && domain.filter(type => isSubtype(type, 'Complex')).map(type =>
            [type, resolveType(`${output}(${type})`, new Map())]);
          check(!output || transforms.length, `No inferred call result for ${id}`);
          // The symbolic domain covers unshaped calls; declared container/shape overloads still apply.
          const staticSignatures = output ? [] : r.typings.filter(t => t.shapeRule || !domain.includes(t.output));
          let declared;
          if (staticSignatures.length) {
            const listSignatures = [...list.one.typings, ...list.more.typings];
            const pending = staticSignatures.map(t => t.inputs[argument]), seen = new Set(), inputs = new Set();
            for (const type of pending) {
              if (seen.has(type)) continue;
              seen.add(type);
              for (const t of listSignatures) if (t.output === type) {
                inputs.add(t.inputs[0]);
                if (t.inputs.length === 2) pending.push(t.inputs[1]);
              }
            }
            const outputs = [...new Set(staticSignatures.map(t => t.output))];
            declared = {
              signatures: staticSignatures,
              inputs: [...inputs], outputs,
              parameterDomain: [...new Set([...domain, ...inputs])],
              resultDomain: [...new Set([...domain, ...outputs])],
            };
          }
          r.inference = { kind, name, argument, domain, transforms, declared };
        } else {
          const result = field(c);
          check(r.fields.length === 3 && result >= 0 && result !== name && result !== argument &&
            r.typings.every(t => t.output === 'Bool'), `Invalid inferred declaration ${id}`);
          r.inference = { kind, name, argument, result };
        }
      }
    }
    for (const [id, name] of callOverloadSpecs) {
      const r = rules.get(id);
      check(r?.inference?.kind === 'infer-call' && !r.inference.overloadedNames?.has(name),
        `Invalid inferred call overload ${id}`);
      (r.inference.overloadedNames ??= new Set()).add(name);
    }
    let textIndex;
    if (textIndexSpec) {
      const [id, period] = textIndexSpec, rule = rules.get(id);
      const leaves = sorts.get(rule?.fields[0]?.[1]), leaf = leaves?.[0];
      check(rule?.sort === roots[0] && rule.kind === 'atom' && rule.fields.length === 1 &&
        rule.typings.length === 1 && !rule.typeBinding && !rule.typings[0].shapeRule &&
        leaves?.length === 1 && leaf.kind === 'text' && leaf.typings.length === 1 &&
        rule.typings[0].inputs[0] === leaf.typings[0].output, `Invalid text index rule ${id}`);
      textIndex = { rule, leaf, period: BigInt(period) };
    }
    for (const [id, slot, mode] of fences) {
      const r = rules.get(id);
      const scope = /^scope:([1-9][0-9]?|100)(?::(0|[1-9][0-9]?|100))?$/.exec(mode);
      const delimiter = tokens(mode);
      check(r?.output && r.fields.some(([name]) => name === slot) && !r.fences?.has(slot) &&
        (scope || !mode.startsWith('scope:') && delimiter.length === 1 && delimiter[0] === mode),
        `Invalid fence for ${id}.${slot}`);
      const min = scope && Number(scope[1]);
      (r.fences ??= new Map()).set(slot, scope ? { min } : { separator: delimiter[0] });
      if (scope && r.output.slice(-3).join(' ') === `{ @${slot} }`)
        r.binding = scope[2] === undefined ? min - 1 : Number(scope[2]);
    }
    for (const [id, s] of aliases) {
      const r = rules.get(id);
      check(r && ['atom', 'led'].includes(r.kind), `Invalid alias for ${id}`);
      register(r, s);
    }
    for (const [id, slot] of bareForms) {
      const r = rules.get(id);
      check(r?.kind === 'atom' && r.fields.length === 1 && r.fields[0][0] === slot && !r.bare,
        `Invalid bare spelling for ${id}`);
      r.bare = true;
    }
    for (const [outerId, innerId, spelling] of sugars) {
      const outer = rules.get(outerId), inner = rules.get(innerId);
      check(['atom', 'led'].includes(outer?.kind) && inner?.kind === 'atom' &&
        outer.fields[0]?.[1] === inner.sort && !parts(spelling)[0]?.startsWith('@'), `Invalid sugar for ${outerId}`);
      const fields = [...inner.fields, ...outer.fields.slice(1)];
      check(new Set(fields.map(f => f[0])).size === fields.length, `Conflicting slots for sugar ${outerId}`);
      const view = { ...inner, fields, kind: 'atom', spellings: [], sort: outer.sort, outer, inner };
      register(view, spelling);
      if (!views.has(view.sort)) views.set(view.sort, []);
      views.get(view.sort).push(view);
    }
    for (const id of implicit) {
      const r = rules.get(id);
      check(r?.kind === 'led' && r.fields.length === 2 && r.fields.every(f => f[1] === r.sort), `Invalid implicit operator ${id}`);
    }
    const productive = new Set();
    do {
      var changed = false;
      for (const r of rules.values()) if (!productive.has(r.sort) && r.fields.every(f => productive.has(f[1]))) {
        productive.add(r.sort);
        changed = true;
      }
    } while (changed);
    check([...rules.values()].every(r => r.fields.every(f => productive.has(f[1]))), 'Unproductive grammar');
    const reachable = new Map();
    const visit = (s, path = new Set()) => {
      check(!path.has(s), `Recursive leading pattern in ${s}`);
      if (reachable.has(s)) return;
      path.add(s);
      for (const r of sorts.get(s)) {
        const lead = r.fields[0]?.[1];
        if (r.kind === 'lift' || r.bare || r.kind === 'listOne' || r.kind === 'grid' || (r.kind === 'led' && lead !== s)) visit(lead, path);
        if (r.kind === 'atom') for (const p of r.spellings) if (p[0].startsWith('@'))
          visit(r.fields.find(f => f[0] === p[0].slice(1))[1], path);
      }
      path.delete(s);
      reachable.set(s, true);
    };
    for (const s of sorts.keys()) visit(s);

    const node = (r, children = [], value = '', rows = 0, cols = 0) => ({ r, children, value, rows, cols });
    function* boundNames(t, list) {
      for (let item = t; item; item = list ? item.children[1] : null)
        yield (list ? item.children[0] : item).value;
    }
    const letter = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz';
    const digit = '0123456789';
    const literal = r => r.kind === 'name' || r.kind === 'number' || r.kind === 'text';
    const rootSyntax = r => r.kind !== 'number';
    const literalConditionMatches = (kind, value, condition) => {
      if (!condition) return true;
      if (kind !== 'number') return false;
      const integer = !value.includes('.') && !/[eE]/.test(value);
      return (condition === 'integer') === integer;
    };
    const axisValue = (axis, bindings) => bindings.get(axis) ?? axisLiteralValue(axis);
    const axisTerms = shape => shape ? shape.split(',').map(term => /^\d+$/.test(term) ? Number(term) : term) : [];
    function axisState() {
      const links = new Map();
      function resolve(value) {
        const path = [];
        while (links.has(value)) { path.push(value); value = links.get(value); }
        for (const term of path) links.set(term, value);
        return value;
      }
      function equal(a, b) {
        a = resolve(a); b = resolve(b);
        if (a === b || a === 0 || b === 0) return true;
        if (typeof a === 'number' && typeof b === 'number') return false;
        if (typeof b === 'string' && (typeof a === 'number' || a < b)) [a, b] = [b, a];
        links.set(a, b);
        return true;
      }
      return { equal, resolve };
    }
    function shapeBindings(pattern, key, bindings, axes) {
      if (!pattern.length) return bindings;
      const values = axisTerms(key), next = new Map(bindings);
      if (values.length !== pattern.length) return null;
      for (const [i, axis] of pattern.entries()) {
        const value = values[i], bound = axisValue(axis, next);
        if (axisVariable.test(axis) && (!next.has(axis) || bound === 0)) next.set(axis, value);
        else if (!axes.equal(bound, value)) return null;
      }
      return next;
    }
    function projectShape(rule, bindings, axes) {
      const compatible = (a, b) => !a || !b || axes.equal(a, b);
      const value = axis => axes.resolve(axisValue(axis, bindings));
      if (rule.comparisons.some(([a, b]) => !compatible(value(a), value(b)))) return null;
      const dimensions = [];
      for (const axis of rule.projection) {
        if (typeof axis === 'string') dimensions.push(value(axis));
        else {
          const [a, b] = axis.args.map(value);
          if (axis.op === 'sum') {
            check(typeof a === 'number' && typeof b === 'number', 'Shape sum requires known dimensions');
            dimensions.push(a && b ? a + b : 0);
          } else {
            if (!compatible(a, b)) return null;
            dimensions.push(a || b);
          }
        }
      }
      return dimensions.join(',');
    }
    function inferredShape(t, rule, childShapes, axes, shared) {
      if (!rule) return '';
      if (rule.grid) return `${t.rows},${t.cols}`;
      if (rule.inputs.some((pattern, i) => pattern.length && childShapes[i] === undefined)) return undefined;
      let bindings = new Map();
      for (const [i, pattern] of rule.inputs.entries()) {
        bindings = shapeBindings(pattern, childShapes[i], bindings, axes);
        if (!bindings) return null;
      }
      const shape = projectShape(rule, bindings, axes);
      if (shape === null || !shared || rule.projection[shared.output] !== '?') return shape;
      const terms = axisTerms(shape);
      terms[shared.output] = shared.term;
      return terms.join(',');
    }
    function inferTree(tree) {
      const initial = [], relations = [], names = new Map(), calls = new Map(), callableNames = new Set(), shapeChecks = [];
      const omittedList = Symbol(), pendingShape = Symbol(), symbolicCall = 0, declaredCall = 1;
      let complaint, modelEntries = 0;
      const hold = entries => guard((modelEntries += entries) <= limits.memoEntries, 'inference state');
      const variable = domain => {
        const candidates = new Set(domain);
        hold(1 + candidates.size);
        return initial.push(candidates) - 1;
      };
      const relation = (label, slots, rows) => {
        const ids = [...new Set(slots)], at = ids.map(id => slots.indexOf(id));
        const patterns = slots.map(id => slots.indexOf(id));
        const tuples = [];
        for (const row of rows) {
          spend();
          if (patterns.every((p, i) => row[p] === row[i] && initial[slots[i]].has(row[i]))) {
            hold(1 + ids.length);
            tuples.push(at.map(i => row[i]));
          }
        }
        relations.push({ label, ids, tuples });
      };
      function freeName(name, domain) {
        requireType(!callableNames.has(name), `: ${name} is both a value and a function`);
        if (!names.has(name)) names.set(name, variable(domain));
        const id = names.get(name);
        for (const type of initial[id]) if (!domain.includes(type)) initial[id].delete(type);
        return id;
      }
      function call(name, arity, parameters, returns = parameters, options = {}) {
        requireType(!names.has(name), `: ${name} is both a value and a function`);
        callableNames.add(name);
        const key = options.predicate ? `predicate:${name}/${arity}` : options.overload ? `${name}/${arity}` : name;
        if (!calls.has(key)) calls.set(key, { predicate: Boolean(options.predicate),
          params: Array.from({ length: arity }, () => variable(parameters)), result: variable(returns) });
        const signature = calls.get(key);
        requireType(signature.params.length === arity, `: incompatible arities for ${name}`);
        for (const slot of signature.params)
          for (const type of initial[slot]) if (!parameters.includes(type)) initial[slot].delete(type);
        for (const type of initial[signature.result]) if (!returns.includes(type)) initial[signature.result].delete(type);
        return signature;
      }
      function selectShape(signatures, accepts) {
        let shape = pendingShape;
        for (const typing of signatures) {
          if (shape === typing.shapeRule) continue;
          spend();
          if (!accepts(typing)) continue;
          if (shape !== pendingShape) return pendingShape;
          shape = typing.shapeRule;
        }
        return shape;
      }
      function commonArity(domain) {
        let arity;
        for (const type of domain) {
          const count = axesOf(type);
          if (arity !== undefined && count !== arity) return undefined;
          arity = count;
        }
        return arity;
      }
      function valueAxes(id, arity) {
        return Array.from({ length: arity }, (_, i) => `f${id}_${i}`);
      }
      function matchAxes(expected, shape, axes) {
        if (!expected.length) return !shape;
        const actual = axisTerms(shape);
        return expected.length === actual.length && expected.every((axis, i) => axes.equal(axis, actual[i]));
      }
      function application(t, scope) {
        const meta = t.r.inference, name = t.children[meta.name].value;
        const bound = scope.get(name);
        if (meta.kind === 'infer-declaration') {
          requireType(bound === undefined, `: ${name} is already bound`);
          const children = t.children.map(child => visit(child, scope));
          const arg = children[meta.argument], out = children[meta.result];
          const fn = call(name, 1, [...new Set(elements.values())]);
          relation(`input declaration of ${name}`, [arg.id, fn.params[0]], elements);
          relation(`output declaration of ${name}`, [out.id, fn.result], elements);
          return applySignatures(t, children);
        }
        const args = [], lists = [];
        for (let list = t.children[meta.argument]; list; list = list.children[1]) {
          spend();
          args.push(visit(list.children[0], scope));
          lists.push(list);
        }
        if (bound !== undefined) {
          if (meta.kind === 'infer-predicate') {
            requireType(args.length === 1, `: incompatible arity for bound predicate ${name}`);
            const candidates = [...initial[bound]].filter(type => predicateViews.has(type) || callableTypes.get(type)?.[1] === 'Bool');
            requireType(candidates.length, `: bound value ${name} is not a predicate`);
            const id = variable(['Bool']);
            const rows = [];
            for (const type of candidates) for (const actual of initial[args[0].id]) {
              spend();
              const parameter = predicateViews.get(type) ?? callableTypes.get(type)[0];
              if (isSubtype(actual, parameter)) rows.push([type, actual, 'Bool']);
            }
            relation(`application of bound predicate ${name}`, [bound, args[0].id, id], rows);
            return { id, shape: '' };
          }
          const candidates = [...initial[bound]].filter(type => callableTypes.has(type));
          requireType(candidates.length, `: bound value ${name} is not callable`);
          requireType(args.length === 1, `: incompatible arity for bound ${name}`);
          const arg = args[0].id, rows = [];
          for (const type of candidates) {
            const [parameter, result] = callableTypes.get(type);
            const output = meta.transforms ? meta.transforms.find(([from]) => from === result)?.[1] : result;
            if (!output) continue;
            for (const actual of initial[arg]) {
              spend();
              if (isSubtype(actual, parameter)) rows.push([type, actual, output]);
            }
          }
          requireType(rows.length, ` in application of bound ${name}`);
          const id = variable(rows.map(row => row[2]));
          relation(`application of bound ${name}`, [bound, arg, id], rows);
          return { id, shape: '' };
        }
        const declared = meta.declared;
        const fn = call(name, args.length, declared?.parameterDomain ?? meta.domain,
          meta.kind === 'infer-predicate' ? ['Bool'] : declared?.resultDomain ?? meta.domain,
          { overload: meta.kind === 'infer-predicate' || meta.overloadedNames?.has(name),
            predicate: meta.kind === 'infer-predicate' });
        const mode = declared && variable([symbolicCall, declaredCall]);
        for (const [i, arg] of args.entries()) {
          const pairs = [];
          for (const type of initial[arg.id]) for (const param of initial[fn.params[i]]) {
            spend();
            if (!isSubtype(type, param)) continue;
            if (!declared) pairs.push([type, param]);
            else {
              if (meta.domain.includes(param)) pairs.push([type, param, symbolicCall]);
              if (declared.inputs.includes(param)) pairs.push([type, param, declaredCall]);
            }
          }
          relation(`argument ${i + 1} of ${name}`, [arg.id, fn.params[i], ...(declared ? [mode] : [])], pairs);
        }
        if (declared) {
          // Only the declared overload uses the ordinary argument list as an aggregate value.
          let aggregate;
          for (let i = lists.length - 1; i >= 0; i--)
            aggregate = applySignatures(lists[i], aggregate ? [args[i], aggregate] : [args[i]], true);
          const rows = meta.domain.map(type => [symbolicCall, omittedList, type]);
          for (const typing of declared.signatures) for (const result of declared.outputs)
            if (isSubtype(typing.output, result)) rows.push([declaredCall, typing.inputs[meta.argument], result]);
          relation(t.r.id, [mode, aggregate.id, fn.result], rows);
          const result = { id: fn.result, shape: '' };
          shapeChecks.push((domains, axes) => {
            result.shape = undefined;
            if (domains[mode].size !== 1) return null;
            if (domains[mode].has(symbolicCall)) { result.shape = ''; return null; }
            for (const [i, arg] of args.entries()) {
              const param = fn.params[i], arity = commonArity(domains[param]);
              if (arity !== undefined && arg.shape !== undefined && !matchAxes(valueAxes(param, arity), arg.shape, axes))
                return `shape of argument ${i + 1} of ${name}`;
            }
            const returns = domains[result.id], arity = commonArity(returns);
            if (arity === undefined) return null;
            const expected = valueAxes(fn.result, arity);
            result.shape = expected.join(',');
            const shapeRule = selectShape(declared.signatures, typing => domains[aggregate.id].has(typing.inputs[meta.argument]) &&
              [...returns].some(type => isSubtype(typing.output, type)));
            if (shapeRule === pendingShape) return null;
            const shapes = t.children.map((_, i) => i === meta.argument ? aggregate.shape : '');
            const actual = inferredShape(t, shapeRule, shapes, axes);
            if (actual === null || actual !== undefined && !matchAxes(expected, actual, axes)) return `shape of ${t.r.id}`;
            return null;
          });
          return result;
        }
        if (!meta.transforms) return { id: fn.result, shape: '' };
        const id = variable(meta.transforms.map(([, type]) => type));
        relation(`result of ${t.r.id} for ${name}`, [fn.result, id], meta.transforms);
        return { id, shape: '' };
      }
      function visit(t, scope) {
        spend();
        const r = t.r;
        if (r.typeReference) {
          const name = t.children[0].value, domain = r.inference?.domain ?? [r.typings[0].output];
          const id = scope.get(name) ?? freeName(name, domain);
          return { id, shape: '', reference: `s${id}` };
        }
        if (r.inference) return application(t, scope);
        const children = Array(t.children.length);
        if (r.typeBinding) {
          const { bodyIndex, variables } = r.typeBinding;
          const local = new Map(scope), introduced = new Set();
          for (const v of variables) {
            const source = !v.types && (children[v.domainIndex] ??= visit(t.children[v.domainIndex], scope));
            const domain = !v.sameAs && source;
            const rows = domain ? v.elements.filter(([set]) => initial[domain.id].has(set)) : null;
            if (domain) requireType(rows.length, ` in ${r.id}`);
            const types = v.types ?? rows?.map(([, type]) => type);
            for (const name of boundNames(t.children[v.index], v.list)) {
              spend();
              requireType(!introduced.has(name), `: repeated bound name ${name}`);
              introduced.add(name);
              const id = v.sameAs ? source.id : variable(types);
              if (domain) relation(`domain of ${name}`, [domain.id, id], rows);
              local.set(name, id);
            }
          }
          children[bodyIndex] = visit(t.children[bodyIndex], local);
        }
        for (const [i, child] of t.children.entries()) children[i] ??= visit(child, scope);
        return applySignatures(t, children);
      }
      function applySignatures(t, children, optionalList = false) {
        const r = t.r, label = r.id;
        const signatures = r.typings.filter(signature => literalConditionMatches(r.kind, t.value, signature.condition));
        const outputs = signatures.map(t => t.output);
        if (optionalList) outputs.push(omittedList);
        const result = { id: variable(outputs), shape: '' };
        const slots = children.map(child => child.id);
        const joined = signatures[0]?.shapeRule?.joins;
        if (joined) {
          const domain = signatures[0].shapeRule.elements;
          const triples = domain.flatMap(a => domain.map(b => [a, b, joined.get(`${a}:${b}`)]));
          let common = slots[0];
          for (const id of slots.slice(1)) {
            const next = variable(domain);
            relation(label, [common, id, next], triples);
            common = next;
          }
          relation(label, [common, result.id], signatures.map(s => [s.inputs[0], s.output]));
        } else {
          const rows = signatures.map(s => [...(r.kind === 'grid' ? slots.map(() => s.inputs[0]) : s.inputs), s.output]);
          if (optionalList) for (const item of initial[slots[0]]) rows.push([item, ...slots.map(() => omittedList)]);
          relation(label, [...slots, result.id], rows);
        }
        if (signatures.some(s => s.shapeRule)) {
          const firstShape = signatures[0].shapeRule, uniform = signatures.every(s => s.shapeRule === firstShape);
          const source = r.inferredAxis, term = source && children[source.source].reference;
          shapeChecks.push((domains, axes) => {
            result.shape = undefined;
            const outputs = domains[result.id];
            if (outputs.has(omittedList)) {
              if (outputs.size === 1) result.shape = '';
              return null;
            }
            const shapeRule = uniform ? firstShape : selectShape(signatures, s => outputs.has(s.output) && (r.kind === 'grid' ||
              s.inputs.every((type, i) => domains[slots[i]].has(type))));
            if (shapeRule === pendingShape) return null;
            const shape = inferredShape(t, shapeRule, children.map(child => child.shape), axes,
              term && { output: source.output, term });
            if (shape === null) return `shape of ${r.id}`;
            result.shape = shape;
            return null;
          });
        }
        return result;
      }
      const root = visit(tree, new Map());
      function checkShapes(domains) {
        const axes = axisState();
        for (const projection of shapeChecks) {
          spend();
          const conflict = projection(domains, axes);
          if (conflict) { complaint = conflict; return null; }
        }
        return axes;
      }
      // Preserve domain preference for observable names independently of internal variable ordering.
      const preferred = [...[...names].sort().map(([, id]) => id),
        ...[...calls].sort().flatMap(([, fn]) => [...fn.params, fn.result])];
      function solve(domains) {
        spend();
        if (domains.some(domain => !domain.size)) return null;
        for (let changed = true; changed;) {
          changed = false;
          for (const { label, ids, tuples } of relations) {
            const support = ids.map(() => new Set());
            let found = false;
            for (const row of tuples) {
              spend();
              if (!row.every((type, i) => domains[ids[i]].has(type))) continue;
              found = true;
              row.forEach((type, i) => support[i].add(type));
            }
            if (!found) { complaint = label; return null; }
            for (const [i, id] of ids.entries()) if (support[i].size !== domains[id].size) {
              domains[id] = new Set([...domains[id]].filter(type => support[i].has(type)));
              changed = true;
            }
          }
        }
        // Check dimensions as soon as the remaining overloads agree on their layout.
        const axes = checkShapes(domains);
        if (!axes) return null;
        let next = preferred.find(id => domains[id].size > 1) ?? -1;
        if (next < 0) for (const [i, domain] of domains.entries())
          if (domain.size > 1 && (next < 0 || domain.size < domains[next].size)) next = i;
        if (next < 0) {
          root.shape = axisTerms(root.shape).map(term => axes.resolve(term)).join(',');
          return domains;
        }
        for (const type of domains[next]) {
          const branch = domains.slice();
          branch[next] = new Set([type]);
          const solution = solve(branch);
          if (solution) return solution;
        }
        return null;
      }
      const solution = solve(initial);
      requireType(solution, complaint ? ` in ${complaint}` : '');
      const get = id => solution[id].values().next().value;
      return { type: get(root.id), dimensions: root.shape ? root.shape.split(',').map(axis => Number(axis) || null) : [],
        names: Object.fromEntries([...names].map(([name, id]) => [name, get(id)])),
        functions: Object.fromEntries([...calls].filter(([, fn]) => !fn.predicate)
          .map(([name, fn]) => [name, { params: fn.params.map(get), result: get(fn.result) }])) };
    }
    const unsigned = n => n < 0n ? -2n * n - 1n : 2n * n;
    const signed = index => index % 2n ? -(index + 1n) / 2n : index / 2n;
    function rootTextAt(index) {
      const chars = [];
      while (index > 0n) {
        spend();
        guard(chars.length < limits.inputChars, 'literal characters');
        index--;
        chars.push(textChar(Number(index % textRadix)));
        index /= textRadix;
      }
      return node(textIndex.rule, [node(textIndex.leaf, [], chars.reverse().join(''))]);
    }
    function rootTextRank(text) {
      let index = 0n;
      // Bijective base-R uses digits 1 through R, with 0 reserved for the empty string.
      for (const c of text) {
        spend();
        index = index * textRadix + BigInt(textDigit(c.codePointAt(0)) + 1);
      }
      return index;
    }
    function encode(n) {
      // n = 2 * local + root, including for negative integers.
      const root = n & 1n, s = roots[Number(root)];
      let index = unsigned((n - root) / 2n);
      if (textIndex?.rule.sort === s) {
        const group = index / textIndex.period;
        if (index % textIndex.period === textIndex.period - 1n) return rootTextAt(group);
        index -= group;
      }
      return indexes.get(s).select(index);
    }
    function decode(t) {
      const root = roots.indexOf(t.r.sort);
      check(root >= 0 && rootSyntax(t.r), 'Expected an expression or statement');
      let index;
      if (t.r === textIndex?.rule) {
        check(t.children.length === 1 && t.children[0].r === textIndex.leaf, 'Invalid text root');
        index = rootTextRank(t.children[0].value) * textIndex.period + textIndex.period - 1n;
      } else {
        requireCanonical(t);
        inferTree(t);
        index = indexes.get(t.r.sort).indexOf(t);
        if (textIndex?.rule.sort === t.r.sort) index += index / (textIndex.period - 1n);
      }
      return 2n * signed(index) + BigInt(root);
    }

    const mismatch = Symbol();
    const varRx = /^[A-Za-z][A-Za-z0-9]*$/;
    const nameSuffixRx = /^-?[A-Za-z0-9]+$/;
    const plainNameRx = /^[A-Za-z][A-Za-z0-9_]*$/;
    const scriptedNameRx = /^([A-Za-z][A-Za-z0-9]*(?:~[A-Za-z])?)(?:_(-?[A-Za-z0-9]+))?(?:\^([A-Za-z]+))?$/;
    const numRx = /^[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?$/;
    const shadowable = new Map(sorts.get(roots[0]).flatMap(r => r.fields.length ? [] :
      r.spellings.flatMap(p => p.length === 1 && (varRx.test(p[0]) || nameAliases.has(p[0])) ?
        [[p[0], nameAliases.get(p[0]) ?? p[0]]] : [])));
    const shadowNames = new Set(shadowable.values());
    const stylesByToken = new Map([...nameStyles].map(([id, token]) => [token, id]));
    const compactSubscript = scriptHeads.size &&
      new RegExp(`\\b([${[...scriptHeads].join('')}])_([A-Za-z])(?=[A-Z\\\\^(]|\\s+[A-Za-z\\\\(])`, 'g');
    function parseTree(input) {
      guard(input.length <= limits.inputChars, 'input characters');
      const ts = tokens(input, chunk => {
        const math = chunk.replace(/\\(?:,|;|!)\s*d(?=[A-Za-z])/g, () => '\\diff ')
          .replace(/\\mathrm\s*\{\s*d\s*\}/g, () => '\\diff ')
          .replace(/\\(dfrac|tfrac|frac)\s*\{\s*d([A-Za-z])\s*\}\s*\{\s*d([A-Za-z])\s*\}/g,
            (_, head, a, b) => `\\${head}{\\diff ${a}}{\\diff ${b}}`)
          .replace(/−/g, '-');
        return compactSubscript ? math.replace(compactSubscript, '$1_{$2}') : math;
      });
      guard(ts.length <= limits.tokens, 'input tokens');
      const trailingBreak = ts.at(-1) === '\\\\';
      if (trailingBreak) ts.pop();
      let pos = 0, furthest = 0, steps = 0, depth = 0;
      const cache = new Map(), empty = new Set(), shadows = [], callableScopes = [new Set()];
      const bareDifferential = () => /^d[A-Za-z]$/.test(ts[pos] ?? '');
      const stopped = stop => stop.has(ts[pos]) || stop.has('\\diff') && bareDifferential();
      const miss = () => { furthest = Math.max(furthest, pos); throw mismatch; };
      const take = t => ts[pos] === t ? (pos++, true) : false;
      const need = t => { if (!take(t)) miss(); };
      const attempt = fn => {
        const start = pos;
        try { return fn(); } catch (e) { pos = start; if (e !== mismatch) throw e; return null; }
      };
      const stopAt = (p, i, outer) => i + 1 < p.length && !p[i + 1].startsWith('@') ? new Set([p[i + 1]]) : outer;
      function nameSuffix(at, marker) {
        if (ts[at] !== marker) return null;
        const group = ts[at + 1] === '{';
        let index = at + (group ? 2 : 1), sign = '';
        if (ts[index] === '-') sign = ts[index++];
        const label = ts[index];
        return nameSuffixRx.test(sign + (label ?? '')) && (!group || ts[index + 1] === '}') ?
          { label: sign + label, end: index + (group ? 2 : 1) } : null;
      }
      function isFunctionSet(tree) {
        if (!tree) return false;
        try {
          const type = inferTree(tree).type;
          if (!type.startsWith('Set<') || !type.endsWith('>')) return false;
          const [element] = typeArgs(type, '<', '>');
          const open = element.indexOf('<');
          return callableConstructors.has(open < 0 ? element : element.slice(0, open));
        } catch (error) {
          if (error instanceof TypeConflict) return false;
          throw error;
        }
      }
      const letterNode = (r, stop) => {
        const style = stylesByToken.get(ts[pos]);
        let value;
        if (style) {
          pos++;
          const grouped = take('{'), letter = ts[pos];
          if (!/^[A-Za-z]$/.test(letter ?? '')) miss();
          pos++;
          if (grouped) need('}');
          value = `${style}~${letter}`;
        } else {
          const explicit = take('\\mathit');
          if (explicit) need('{');
          value = (explicit ? undefined : nameAliases.get(ts[pos])) ?? ts[pos];
          if (!value || !varRx.test(value)) miss();
          pos++;
          if (explicit) {
            for (;;) {
              if (take('\\_')) value += '_';
              else if (/^[A-Za-z0-9]+$/.test(ts[pos] ?? '')) value += ts[pos++];
              else break;
            }
            need('}');
          }
        }
        const simple = style || varRx.test(value);
        const lower = simple && !stop.has('_') && nameSuffix(pos, '_');
        if (lower) { value += '_' + lower.label; pos = lower.end; }
        // A letter superscript before a call is a label, not exponentiation.
        const upper = simple && stop.has('(') && nameSuffix(pos, '^');
        if (upper && /^[A-Za-z]+$/.test(upper.label) && ts[upper.end] === '(') {
          value += '^' + upper.label;
          pos = upper.end;
        }
        return node(r, [], value);
      };
      const numberNode = r => {
        const explicit = take('\\mathrm');
        if (explicit) need('{');
        const value = ts[pos];
        if (!value || !numRx.test(value)) miss();
        pos++;
        if (explicit) need('}');
        const [mantissa, exponent] = value.toLowerCase().split('e');
        const normal = mantissa.replace(/^0+(?=[0-9])/, '') + (exponent == null ? '' : 'e' + BigInt(exponent));
        return node(r, [], normal);
      };
      function pattern(r, p, stop, juxtapose, left) {
        const values = new Map();
        if (left) values.set(r.fields[0][0], left);
        const scoped = p.at(-2)?.startsWith('@') && p.at(-1)?.startsWith('@') && r.fences?.get(p.at(-1).slice(1))?.min;
        for (let i = left ? 1 : 0; i < p.length; i++) {
          const t = p[i];
          if (t === '\\diff' && bareDifferential() && p[i + 1]?.startsWith('@')) {
            const field = r.fields.find(f => f[0] === p[i + 1].slice(1));
            const id = sorts.get(field[1]).find(q => q.kind === 'name' || q.typeReference);
            if (id && !values.has(field[0])) {
              const value = ts[pos++].slice(1);
              values.set(field[0], id.typeReference ? node(id, [node(id.typeReference, [], value)]) : node(id, [], value));
              i++;
              continue;
            }
          }
          if (!t.startsWith('@')) { need(t); continue; }
          const name = t.slice(1), index = r.fields.findIndex(f => f[0] === name), s = r.fields[index][1];
          const last = i === p.length - 1, beforeScope = scoped && i === p.length - 2;
          const parenthesizedBody = r.typeBinding?.variables.some(v => v.domainIndex === index) &&
            p[i + 1] === '(' && p[i + 2] === '@' + r.fields[r.typeBinding.bodyIndex][0];
          const min = last ? (scoped || r.prec + (r.kind === 'led' && !r.right ? 1 : 0)) :
            (!beforeScope && p[i + 1].startsWith('@') ? 101 : 0);
          const mark = shadows.length, callableMark = callableScopes.length;
          let value;
          try {
            // A bare constant spelling can be shadowed in the body, but not in its own binder's domain.
            if (r.typeBinding?.bodyIndex === index) {
              const names = new Set(callableScopes.at(-1));
              for (const v of r.typeBinding.variables) {
                const bound = values.get(r.fields[v.index][0]);
                const source = v.domainIndex < 0 ? null : values.get(r.fields[v.domainIndex][0]);
                const functionValue = v.sameAs ? false : isFunctionSet(source);
                for (const name of boundNames(bound, v.list)) {
                  names.delete(name);
                  if (functionValue) names.add(name);
                }
              }
              callableScopes.push(names);
              for (const v of r.typeBinding.variables)
                for (const name of boundNames(values.get(r.fields[v.index][0]), v.list))
                if (shadowNames.has(name) && !shadows.includes(name)) shadows.push(name);
            }
            value = read(s, min, stopAt(p, i, stop), last ? juxtapose : !beforeScope && !parenthesizedBody);
          } finally {
            shadows.length = mark;
            callableScopes.length = callableMark;
          }
          if (values.has(name) && JSON.stringify(shape(value)) !== JSON.stringify(shape(values.get(name)))) miss();
          values.set(name, value);
        }
        const children = r.fields.map(f => values.get(f[0]));
        if (!r.outer) return node(r, children);
        const n = r.inner.fields.length;
        return node(r.outer, [node(r.inner, children.slice(0, n)), ...children.slice(n)]);
      }
      function lead(s, stop, min, juxtapose) {
        const rs = sorts.get(s);
        if (s === roots[0] && callableScopes.at(-1).size && !stop.has('_')) {
          const value = attempt(() => {
            const subscript = rules.get('function_subscript');
            if (!subscript) return miss();
            const start = pos;
            const base = attempt(() => read(subscript.fields[0][1], 0, new Set([...stop, '_']), false));
            const name = base?.r.id === 'symbol' ? base.children[0].value : null;
            if (!base || !callableScopes.at(-1).has(name) || !take('_')) {
              pos = start;
              return miss();
            }
            const grouped = take('{');
            const index = read(subscript.fields[1][1], grouped ? 0 : 101,
              grouped ? new Set([...stop, '}']) : stop, grouped);
            if (grouped) need('}');
            return node(subscript, [base, index]);
          });
          if (value) return value;
        }
        if (lists.has(s)) {
          const { one, more, sep } = lists.get(s), items = [];
          const target = one.fields[0][1], end = new Set(stop);
          if (sep.length) end.add(sep[0]);
          items.push(read(target, 0, end, juxtapose));
          while (!stopped(stop)) {
            const item = attempt(() => {
              sep.forEach(need);
              return read(target, 0, end, juxtapose);
            });
            if (!item) break;
            items.push(item);
          }
          let t = node(one, [items.pop()]);
          while (items.length) t = node(more, [items.pop(), t]);
          return t;
        }
        if (grids.has(s)) {
          const r = grids.get(s), cells = [], end = new Set([...stop, '&', '\\\\']);
          let rows = 0, cols = 0;
          do {
            let w = 0;
            do {
              cells.push(read(r.fields[0][1], 0, end));
              w++;
            } while (take('&'));
            if (cols && cols !== w) syntaxError('Grid rows must have equal length');
            cols = w;
            rows++;
          } while (take('\\\\'));
          return node(r, cells, '', rows, cols);
        }
        // A simple name with a label is a variable, even when its bare base is a constant.
        const base = ts[pos], labeled = varRx.test(nameAliases.get(base) ?? base ?? '') && nameSuffix(pos + 1, '_');
        // Try distinctive heads before patterns starting with another type.
        for (const cold of [false, true]) for (const r of [...rs, ...(views.get(s) ?? [])]) if (r.kind === 'atom' || !cold && r.kind === 'led') for (const p of r.spellings) {
          if (p[0].startsWith('@') !== cold || (!cold && ts[pos] !== p[0])) continue;
          if (cold && !juxtapose && p[1] === '(' && stop.has('(')) continue;
          if (p.length === 1 && (labeled || s === roots[0] && shadows.includes(shadowable.get(p[0])))) continue;
          const t = attempt(() => pattern(r, p, stop, juxtapose));
          if (t) return t;
        }
        for (const [open, close] of [['(', ')'], ['{', '}'], ['[', ']']]) if (ts[pos] === open) {
          const t = attempt(() => { need(open); const t = read(s, 0, new Set([close])); need(close); return t; });
          if (t) return t;
        }
        for (const r of rs) {
          const t = attempt(() => {
            if (r.kind === 'name') return letterNode(r, stop);
            if (r.kind === 'number') return numberNode(r);
            if (r.kind === 'text' && ts[pos]?.startsWith(textToken)) return node(r, [], ts[pos++].slice(textToken.length));
            if (r.kind === 'lift') return node(r, [read(r.fields[0][1], 0, stop, juxtapose)]);
            if (r.kind === 'led' && r.fields[0][1] !== s && r.prec >= min) {
              const left = read(r.fields[0][1], 0, stop, juxtapose);
              return operator([r], left, min, stop, juxtapose) || miss();
            }
            miss();
          });
          if (t) return t;
        }
        for (const r of rs) if (r.bare) {
          const t = attempt(() => ({ ...node(r, [read(r.fields[0][1], 0, stop, juxtapose)]), bare: true }));
          if (t) return t;
        }
        miss();
      }
      function operator(rs, left, min, stop, juxtapose) {
        if (pos >= ts.length || stopped(stop)) return null;
        for (const r of rs) if (r.kind === 'led' && r.prec >= min && r.fields[0][1] === left.r.sort)
          for (const p of r.spellings) if (p[0].startsWith('@') && (p[1].startsWith('@') || p[1] === ts[pos])) {
            const t = attempt(() => pattern(r, p, stop, juxtapose, left));
            if (t) return t;
          }
        for (const r of rs) if (juxtapose && implicit.has(r.id) && r.prec >= min && r.fields[0][1] === left.r.sort &&
          !['+', '-', '!', '^', '_'].includes(ts[pos])) {
          const right = attempt(() => read(r.fields[1][1], r.prec + 1, stop));
          if (right) return node(r, [left, right]);
        }
        return null;
      }
      function read(s, min, stop, juxtapose = true) {
        guard(++steps <= limits.parseSteps, 'parser work');
        guard(++depth <= limits.depth, 'parser nesting');
        const key = JSON.stringify([s, pos, min, juxtapose, shadows, [...callableScopes.at(-1)], ...stop]);
        try {
          if (cache.has(key)) {
            const entry = cache.get(key);
            if (!entry) miss();
            pos = entry[1];
            return entry[0];
          }
          cache.set(key, null);
          if (pos >= ts.length || stopped(stop)) miss();
          let t = lead(s, stop, min, juxtapose);
          for (let next; (next = operator(sorts.get(s), t, min, stop, juxtapose));) t = next;
          cache.set(key, [t, pos]);
          return t;
        } finally { depth--; }
      }
      let bareRoot;
      for (const s of trailingBreak ? [roots[1]] : [...roots].reverse()) {
        const t = attempt(() => { const t = read(s, 0, empty); if (pos !== ts.length || !rootSyntax(t.r)) miss(); return t; });
        if (t?.bare && s === roots[1] && !trailingBreak) { bareRoot = t; pos = 0; }
        else if (t) return t;
      }
      if (bareRoot) return bareRoot;
      const unexpected = ts[furthest];
      syntaxError(`Unexpected token ${furthest + 1}: ${unexpected?.startsWith(textToken) ? 'text' : unexpected ?? 'end of input'}`);
    }
    function parse(input) {
      const tree = parseTree(input);
      if (tree.r !== textIndex?.rule) inferTree(tree);
      return tree;
    }
    const group = tex => `\\left(${tex}\\right)`;
    const prefix = r => r.kind === 'atom' && r.prec > 0 && r.output.at(-1)?.startsWith('@');
    const leftMark = r => r.kind === 'led' ? r.output[1] : undefined;
    const script = mark => mark === '^' || mark === '_';
    const binding = r => r.binding ?? (r.kind === 'led' || prefix(r) ? r.prec : 101);
    const opens = new Set(['(', '{', '[', '\\{', '\\lvert', '\\lVert', '\\lfloor', '\\lceil', '\\langle', '\\begin']);
    const closes = new Set([')', '}', ']', '\\}', '\\rvert', '\\rVert', '\\rfloor', '\\rceil', '\\rangle', '\\end']);
    function separatorAtSurface(tex, separator) {
      let depth = 0;
      const ts = tokens(tex, undefined, true);
      for (let i = 0; i < ts.length; i++) {
        const token = ts[i];
        if (depth === 0 && token === separator) return true;
        if (token === '\\left' || token === '\\right') {
          depth += token === '\\left' ? 1 : -1;
          i++;
        } else if (opens.has(token)) depth++;
        else if (closes.has(token)) depth--;
      }
      return false;
    }
    // A script cannot be appended to the same TeX nucleus a second time.
    function endsInScript(r) {
      const output = r.output;
      if (r.kind === 'led' && script(leftMark(r))) return true;
      if (output?.at(-1) !== '}') return false;
      let depth = 0;
      for (let i = output.length - 1; i >= 0; i--) {
        if (output[i] === '}') depth++;
        else if (output[i] === '{' && --depth === 0) return script(output[i - 1]);
      }
      return false;
    }
    function needsFence(parent, name, child, tex, display) {
      while (child.r.kind === 'lift') child = child.children[0];
      const r = child.r;
      const mode = parent.fences?.get(name);
      if (mode?.min !== undefined) return binding(r) < mode.min;
      if (mode?.separator && separatorAtSurface(display ? renderNode(child, false) : tex, mode.separator)) return true;
      const slot = '@' + name;
      const left = parent.kind === 'led' && parent.output[0] === slot;
      const right = (parent.kind === 'led' || prefix(parent)) && parent.output.at(-1) === slot;
      if (!left && !right) return false;
      if (left && leftMark(parent) === '_' && r.kind === 'name' && parent.id !== 'function_subscript') return true;
      if (left && ((script(leftMark(parent)) && endsInScript(r)) ||
        (leftMark(parent) === '!' && leftMark(r) === '!'))) return true;
      if (prefix(parent) && prefix(r)) return true;
      if (r.binding !== undefined) return binding(r) < parent.prec || left && binding(r) === parent.prec;
      if (prefix(r)) return left && r.prec <= parent.prec;
      if (r.kind !== 'led') return false;
      if (r.prec !== parent.prec) return r.prec < parent.prec;
      if (left) return r.right && r.output.at(-1)?.startsWith('@');
      return parent.kind === 'led' && !parent.right;
    }
    const reservedNumerals = new Map([...sorts].map(([sort, choices]) => [sort, new Set(choices.flatMap(r =>
      r.spellings.flatMap(p => numRx.test(p[0]) ? [p[0]] : p[0] === '\\mathrm' && p[1] === '{' &&
        numRx.test(p[2]) && p[3] === '}' ? [`\\mathrm{${p[2]}}`] : [])))]));
    function renderNumber(t, display) {
      const { r, value } = t;
      const spelling = value.includes('e') ? `\\mathrm{${value}}` : value;
      const reserved = reservedNumerals.get(r.sort);
      if (display || !reserved.has(spelling)) return spelling;
      // Pad only ambiguous values; the parser strips the zero without choosing the constant rule.
      let padded = `0${value}`;
      while (reserved.has(`\\mathrm{${padded}}`)) padded = `0${padded}`;
      return `\\mathrm{${padded}}`;
    }
    function renderNode(t, display) {
      const { r, children, value } = t;
      if (r.kind === 'name') {
        const labeled = scriptedNameRx.exec(value);
        if (labeled) {
          const [, label, lower, upper] = labeled, [style, glyph] = label.split('~');
          const base = glyph ? `${nameStyles.get(style)}{${glyph}}` :
            nameTex.has(label) ? nameTex.get(label) + ' ' : `\\mathit{${label}}`;
          return `${base}${lower ? `_{${lower}}` : ''}${upper ? `^{${upper}}` : ''}`;
        }
        return `\\mathit{${value.replaceAll('_', '\\_')}}`;
      }
      if (r.kind === 'number') return renderNumber(t, display);
      if (r.kind === 'text') return [...value].map(c => {
        if (display) {
          if (c === ' ') return '\u00a0';
          // Use a trusted MathJax glyph command, never the user's TeX metacharacter.
          if (textMacro.has(c) || textEscapes.includes(c)) return `$\\unicode{x${c.codePointAt(0).toString(16)}}$`;
          return c;
        }
        return textMacro.get(c) ?? (textEscapes.includes(c) ? '\\' + c : c);
      }).join('');
      const childTex = c => renderNode(c, display);
      if (r.kind === 'listOne' || r.kind === 'lift') return childTex(children[0]);
      if (r.kind === 'listMore') return childTex(children[0]) + (r.pattern === '-' ? '' : r.pattern) + childTex(children[1]);
      if (r.kind === 'grid') {
        const rows = [];
        for (let i = 0; i < children.length; i += t.cols) rows.push(children.slice(i, i + t.cols).map(childTex).join('&'));
        return rows.join('\\\\');
      }
      const tex = r.emit.replace(/@([a-z][a-z0-9]*)/g, (_, name) => {
        const child = children[r.fields.findIndex(f => f[0] === name)];
        const rendered = childTex(child);
        return needsFence(r, name, child, rendered, display) ? group(rendered) : rendered;
      });
      return /\\[A-Za-z]+$/.test(tex) ? tex + ' ' : tex;
    }
    function render(t, display = false) {
      const tex = renderNode(t, display);
      guard(tex.length <= limits.inputChars, 'formula output characters');
      // A signed numeric expression must not trigger integer encoding on re-entry.
      return /^[+-][0-9]+$/.test(tex) ? `{${tex}}` : tex;
    }
    function isCanonical(tree) {
      let parsed;
      try { parsed = parseTree(render(tree)); }
      catch (error) {
        if (error instanceof FormulaSyntaxError) return false;
        throw error;
      }
      const stack = [[tree, parsed]];
      while (stack.length) {
        spend();
        const [a, b] = stack.pop();
        if (a.r !== b.r || a.value !== b.value || a.rows !== b.rows || a.cols !== b.cols ||
            a.children.length !== b.children.length) return false;
        for (let i = a.children.length - 1; i >= 0; i--) stack.push([a.children[i], b.children[i]]);
      }
      return true;
    }
    const requireCanonical = tree => check(isCanonical(tree), `Formula does not render to the same tree: ${tree.r.id}`);
    function createIndexes() {
      const families = new Map(), layouts = new Map(), tags = new Map();
      const badStructure = Symbol();
      const nameTail = letter + digit + '_';
      const alphabet = new Map([['name', nameTail + '-^~'], ['number', digit + '.e-']]);
      const textBits = (textRadix - 1n).toString(2).length;
      const widthOf = length => Math.max(1, Math.ceil(Math.log2(length)));
      const bounded = depth => guard(depth <= limits.depth, 'numbering nesting');
      const ordinary = r => rootSyntax(r) && r !== textIndex?.rule;
      const firstRadix = BigInt(letter.length), tailRadix = BigInt(nameTail.length);
      const nameWitness = sortTypes.get(roots[0]);
      const naturalSpelling = /^(?:0|[1-9][0-9]*)$/;
      const naturals = new Map();
      for (const [sort, choices] of sorts) {
        const width = widthOf(choices.length);
        layouts.set(sort, { choices, width });
        choices.forEach((rule, index) => tags.set(rule, index.toString(2).padStart(width, '0')));
        const number = choices.find(r => r.kind === 'number');
        if (number?.typings.some(t => t.output === 'Nat' && t.condition === 'integer')) naturals.set(sort, number);
      }
      for (const sort of roots) {
        const witness = sortTypes.get(sort), seeds = [], branches = [], byRule = new Map();
        let weight = 0n;
        function addBranch(rule, cost, literalSlot = -1, number, name) {
          const share = BigInt(Math.max(1, Math.floor(16 / cost))), start = weight;
          weight += share;
          const branch = { rule, share, start, end: weight, literalSlot, number, name };
          branches.push(branch);
          if (!byRule.has(rule)) byRule.set(rule, []);
          byRule.get(rule).push(branch);
        }
        for (const r of sorts.get(sort)) {
          if (!ordinary(r)) continue;
          if (r.typeReference) {
            const choices = r.inference?.domain ?? [r.typings[0].output];
            // All constructed free references use the same witness, without binders or calls.
            if (witness === nameWitness && choices.includes(witness))
              addBranch(r, r.weight + r.typeReference.weight, -1, null, r.typeReference);
            continue;
          }
          if (!['atom', 'led'].includes(r.kind) || r.typeBinding || r.inference || r.inferredAxis ||
              r.fields.some(([, field]) => !roots.includes(field))) continue;
          const signatures = r.typings.filter(t => !t.shapeRule && t.output === witness);
          const accepts = literalSlot => signatures.some(t => t.inputs.every((type, i) =>
            type === (i === literalSlot ? 'Nat' : sortTypes.get(r.fields[i][1]))));
          if (!r.fields.length) {
            if (signatures.length) seeds.push(r);
            continue;
          }
          if (accepts(-1)) addBranch(r, r.weight);
          for (const [i, [, field]] of r.fields.entries()) {
            const number = naturals.get(field);
            if (number && accepts(i)) addBranch(r, r.weight + number.weight + 2, i, number);
          }
        }
        check(seeds.length && byRule.size >= 2, `Insufficient constructive rules for ${sort}`);
        const leaves = new Map(), seedAt = new Map();
        seeds.sort((a, b) => a.weight - b.weight);
        const rareSeedGap = weight / 8n + 1n;
        let ordinal = 0n;
        for (const r of seeds) {
          // Higher-weight constants occupy the occasional ordinal, not a common recursive leaf.
          if (r.weight > seeds[0].weight) ordinal += rareSeedGap * BigInt(r.weight - seeds[0].weight);
          leaves.set(r, ordinal);
          seedAt.set(ordinal++, r);
        }
        families.set(sort, { seedAt, leaves, byRule, branches, weight });
      }
      function canExpand(sort, path = new Set()) {
        if (path.has(sort)) return true;
        const next = new Set([...path, sort]);
        return families.get(sort).branches.some(({ rule, literalSlot, name }) => !name &&
          rule.fields.some(([, field], i) => i !== literalSlot && canExpand(field, next)));
      }
      for (const sort of roots) check(canExpand(sort), `No recursive constructive formula for ${sort}`);

      function nameAt(index) {
        const first = letter[Number(index % firstRadix)], tail = [];
        for (let rest = index / firstRadix; rest > 0n; rest /= tailRadix) {
          spend();
          guard(tail.length + 1 < limits.inputChars, 'literal characters');
          rest--;
          tail.push(nameTail[Number(rest % tailRadix)]);
        }
        return first + tail.reverse().join('');
      }
      function nameIndex(name) {
        if (!plainNameRx.test(name)) return null;
        let tail = 0n;
        for (let i = 1; i < name.length; i++) {
          spend();
          tail = tail * tailRadix + BigInt(nameTail.indexOf(name[i]) + 1);
        }
        return tail * firstRadix + BigInt(letter.indexOf(name[0]));
      }
      function build(sort, index, depth = 1) {
        bounded(depth);
        spend();
        const { seedAt, branches, weight } = families.get(sort);
        if (seedAt.has(index)) return node(seedAt.get(index));
        let rest = index;
        for (const seed of seedAt.keys()) { if (seed >= index) break; rest--; }
        const residue = rest % weight, slot = branches.find(region => residue < region.end);
        const { rule, name, number, literalSlot } = slot, local = rest / weight * slot.share + residue - slot.start;
        if (name) return node(rule, [node(name, [], nameAt(local))]);
        const inputs = unpackTuple(local, rule.fields.length, spend);
        return node(rule, inputs.map((value, i) => i === literalSlot ? node(number, [], value.toString()) :
          build(rule.fields[i][1], value, depth + 1)));
      }
      function branchOf(tree, family) {
        const options = family.byRule.get(tree.r);
        return options?.find(({ literalSlot, number }) => number && tree.children[literalSlot]?.r === number &&
          naturalSpelling.test(tree.children[literalSlot].value)) ?? options?.find(({ literalSlot }) => literalSlot < 0);
      }
      function rankConstructed(t, depth = 1) {
        bounded(depth);
        spend();
        const family = families.get(t.r.sort);
        if (!family) return null;
        if (family.leaves.has(t.r)) return family.leaves.get(t.r);
        const slot = branchOf(t, family);
        if (!slot) return null;
        const inputs = [];
        for (const [i, child] of t.children.entries()) {
          const value = slot.name ? nameIndex(child.value) : i === slot.literalSlot ? BigInt(child.value) : rankConstructed(child, depth + 1);
          if (value === null) return null;
          inputs.push(value);
        }
        const index = packTuple(inputs, spend);
        let ordinal = index / slot.share * family.weight + slot.start + index % slot.share;
        for (const seed of family.seedAt.keys()) { if (seed > ordinal) break; ordinal++; }
        return ordinal;
      }
      function inFamily(t) {
        spend();
        const family = families.get(t.r.sort);
        if (!family) return false;
        if (family.leaves.has(t.r)) return true;
        const slot = branchOf(t, family);
        return !!slot && (slot.name ? plainNameRx.test(t.children[0].value) :
          t.children.every((child, i) => i === slot.literalSlot || inFamily(child)));
      }
      function writeTree(tree) {
        const bits = ['1'];
        const natural = n => {
          const binary = (BigInt(n) + 1n).toString(2);
          bits.push('0'.repeat(binary.length - 1), binary);
        };
        function write(t, depth) {
          bounded(depth);
          spend();
          bits.push(tags.get(t.r));
          if (literal(t.r)) {
            const chars = [...t.value], table = alphabet.get(t.r.kind), width = table ? widthOf(table.length) : textBits;
            natural(chars.length);
            for (const c of chars) {
              spend();
              const i = table ? table.indexOf(c) : textDigit(c.codePointAt(0));
              check(i >= 0, `Invalid ${t.r.kind} literal`);
              bits.push(i.toString(2).padStart(width, '0'));
            }
          }
          if (t.r.kind === 'grid') { natural(t.rows); natural(t.cols); }
          for (const child of t.children) write(child, depth + 1);
        }
        write(tree, 1);
        return BigInt('0b' + bits.join('')) - 1n;
      }
      function readTree(sort, code) {
        const bits = (code + 1n).toString(2);
        let at = 1;
        const expect = ok => { if (!ok) throw badStructure; };
        const take = width => {
          expect(at + width <= bits.length);
          const start = at;
          at += width;
          return parseInt(bits.slice(start, at), 2);
        };
        const natural = () => {
          const start = at;
          while (bits[at] === '0') {
            expect(at - start < Math.ceil(Math.log2(bits.length)));
            spend();
            at++;
          }
          // All fields bound the number of literal symbols or child nodes still to read.
          const n = take(at - start + 1) - 1;
          expect(n <= bits.length - at);
          return n;
        };
        function read(target, depth) {
          bounded(depth);
          spend();
          const { choices, width } = layouts.get(target), r = choices[take(width)];
          expect(r && (depth > 1 || ordinary(r)));
          if (literal(r)) {
            const length = natural(), table = alphabet.get(r.kind), bitWidth = table ? widthOf(table.length) : textBits;
            expect(length <= Math.floor((bits.length - at) / bitWidth));
            guard(length <= limits.inputChars, 'literal characters');
            const chars = [];
            for (let i = 0; i < length; i++) {
              spend();
              const value = take(bitWidth);
              expect(value < (table ? table.length : Number(textRadix)));
              chars.push(table ? table[value] : textChar(value));
            }
            const value = chars.join('');
            if (r.kind === 'name') {
              const styled = scriptedNameRx.exec(value);
              expect(plainNameRx.test(value) || styled &&
                (!styled[1].includes('~') || nameStyles.has(styled[1].split('~')[0])));
            } else if (r.kind === 'number') {
              expect(/^(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:e(?:0|-?[1-9][0-9]*))?$/.test(value));
            }
            return node(r, [], value);
          }
          if (r.kind === 'grid') {
            const rows = natural(), cols = natural();
            expect(rows > 0 && cols > 0 && rows <= Math.floor((bits.length - at) / cols));
            const cells = [];
            for (let i = 0; i < rows * cols; i++) cells.push(read(r.fields[0][1], depth + 1));
            return node(r, cells, '', rows, cols);
          }
          return node(r, r.fields.map(([, field]) => read(field, depth + 1)));
        }
        try {
          const tree = read(sort, 1);
          return at === bits.length ? tree : null;
        } catch (error) {
          if (error === badStructure) return null;
          throw error;
        }
      }
      function candidate(sort, code) {
        const tree = readTree(sort, code);
        if (!tree || inFamily(tree) || !isCanonical(tree)) return null;
        try { inferTree(tree); }
        catch (error) {
          if (error instanceof TypeConflict) return null;
          throw error;
        }
        return tree;
      }
      return new Map(roots.map(sort => [sort, createRowIndex({
        candidate: code => candidate(sort, code),
        at: index => {
          const tree = build(sort, index);
          requireCanonical(tree);
          return tree;
        },
        rank: rankConstructed, key: writeTree,
      }, spend)]));
    }
    const shape = t => [t.r.id, ...(t.value || t.r.kind === 'text' ? [t.value] : []),
      ...(t.rows ? [t.rows, t.cols] : []), ...t.children.map(shape)];
    const type = t => {
      const { type, dimensions } = inferTree(t);
      return { type, dimensions };
    };
    const limited = operation => (...args) => {
      stepsLeft = limits.workSteps;
      try { return operation(...args); }
      catch (error) {
        if (error instanceof RangeError && /call stack|bigint|invalid string length/i.test(error.message))
          throw new ResourceLimit('runtime capacity');
        throw error;
      } finally { stepsLeft = Infinity; }
    };
    const indexes = createIndexes();
    return { encode: limited(encode), decode: limited(decode), parse: limited(parse),
      inferTypes: limited(input => inferTree(parseTree(input))), render: limited(render), shape: limited(shape), type: limited(type),
      statement: t => t.r.sort === roots[1] };
  }

  function startWorker() {
    let codec;
    self.onmessage = ({ data: { text, grammar } }) => {
      let integer;
      try {
        if (text.length > defaultLimits.inputChars) throw new ResourceLimit('input characters');
        const decimal = text.trim().replace(/^−/, '-');
        integer = /^[+-]?[0-9]+$/.test(decimal);
        if (!codec) {
          try { codec = createCodec(grammar); }
          catch (e) { self.postMessage({ grammarError: e.message }); return; }
        }
        if (integer) {
          const tree = codec.encode(BigInt(decimal)), latex = codec.render(tree);
          const display = codec.render(tree, true);
          self.postMessage({ latex, display });
        } else {
          const tree = codec.parse(text);
          self.postMessage({ integer: codec.decode(tree).toString() });
        }
      } catch (e) {
        const failure = e instanceof RangeError && /bigint/i.test(e.message) ? new ResourceLimit('integer capacity') : e;
        self.postMessage({ error: failure.message, decoding: !integer,
          ...(failure instanceof ResourceLimit ? { code: failure.code } : {}) });
      }
    };
  }
  if (typeof module === 'object' && module.exports) module.exports = { createCodec, packTuple, unpackTuple, createRowIndex };
  else startWorker();
})();
