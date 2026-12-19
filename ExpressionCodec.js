(function () {
  'use strict';

  function createCodec(source) {
    const fail = message => { throw new Error(message); };
    const check = (condition, message) => { if (!condition) fail(message); };
    const tokenRx = /\\(?:[A-Za-z]+|[\s\S])|[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|[A-Za-z][A-Za-z0-9]*|[^\s]/gu;
    const ignored = new Set(String.raw`\left \right \big \Big \bigl \bigr \Bigl \Bigr \bigg \Bigg \biggl \biggr \Biggl \Biggr \displaystyle \textstyle \, \; \: \! \quad \qquad`.split(' '));
    const textToken = '\0text:', maxText = 120, textWeight = 4;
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
      fail('Unsupported character in \\text');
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
      let value = '', length = 0;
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
          check(s[i] !== '{', 'Escape literal braces in \\text');
          c = String.fromCodePoint(s.codePointAt(i));
          i += c.length;
        }
        textDigit(c.codePointAt(0));
        check(++length <= maxText, 'Text length limit exceeded');
        value += c;
      }
      fail('Unclosed \\text group');
    }
    // Keep payloads opaque to math tokenization, including spacing and Unicode minus.
    function tokens(s, normalize, preserveScalable = false) {
      const out = [], scan = /\\(?:[A-Za-z]+|[\s\S])/gu;
      const math = chunk => out.push(...((normalize ? normalize(chunk) : chunk).match(tokenRx) ?? [])
        .filter(t => (!ignored.has(t) && t !== '\\ ') || preserveScalable && (t === '\\left' || t === '\\right')));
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
    const rules = new Map(), sorts = new Map(), aliases = [], sugars = [], fences = [], implicit = new Set();
    const nameAliases = new Map(), nameTex = new Map(), views = new Map();
    let roots;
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
    for (const [i, line] of source.replace(/^\uFEFF/, '').split(/\r?\n/).entries()) {
      if (!line.trim() || line.trimStart().startsWith('#')) continue;
      const f = line.split('\t');
      try {
        if (f[0] === 'roots') {
          check(f.length === 3 && !roots && f[1] !== f[2], 'Invalid roots');
          roots = f.slice(1);
        } else if (f[0] === 'rule') {
          check(f.length === 7 || f.length === 8, 'Invalid rule columns');
          add(...f.slice(1));
        } else if (f[0] === 'alias') {
          check(f.length === 3, 'Invalid alias');
          aliases.push(f.slice(1));
        } else if (f[0] === 'sugar') {
          check(f.length === 4, 'Invalid sugar columns');
          sugars.push(f.slice(1));
        } else if (f[0] === 'fence') {
          check(f.length === 4, 'Invalid fence columns');
          fences.push(f.slice(1));
        } else if (f[0] === 'implicit') {
          check(f.length === 2 && !implicit.has(f[1]), 'Invalid implicit operator');
          implicit.add(f[1]);
        } else if (f[0] === 'name') {
          check(f.length === 3 && /^[A-Za-z][A-Za-z0-9]*$/.test(f[1]) && /^\\[A-Za-z]+$/.test(f[2]) &&
            !nameAliases.has(f[2]) && !nameTex.has(f[1]), 'Invalid name alias');
          nameAliases.set(f[2], f[1]);
          nameTex.set(f[1], f[2]);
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
        if (r.kind === 'lift' || r.kind === 'listOne' || r.kind === 'grid' || (r.kind === 'led' && lead !== s)) visit(lead, path);
        if (r.kind === 'atom') for (const p of r.spellings) if (p[0].startsWith('@'))
          visit(r.fields.find(f => f[0] === p[0].slice(1))[1], path);
      }
      path.delete(s);
      reachable.set(s, true);
    };
    for (const s of sorts.keys()) visit(s);

    const node = (r, children = [], value = '', rows = 0, cols = 0) => ({ r, children, value, rows, cols });
    const letter = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz';
    const digit = '0123456789';
    const dfa = (kind, state) => kind === 'name' ? (state ? [[letter + digit + '_', 1]] : [[letter, 1]]) : [
      [['0', 1], [digit.slice(1), 2]], [['.', 3], ['e', 5]], [[digit, 2], ['.', 3], ['e', 5]],
      [[digit, 4]], [[digit, 4], ['e', 5]], [['-', 6], ['0', 7], [digit.slice(1), 8]],
      [[digit.slice(1), 8]], [], [[digit, 8]],
    ][state];
    const accepts = (kind, state) => kind === 'name' ? state === 1 : [1, 2, 4, 7, 8].includes(state);
    const literalMemo = new Map();
    function literalCount(kind, state, n) {
      if (kind === 'text') return n % textWeight === 0 && n <= maxText * textWeight ? textRadix ** BigInt(n / textWeight) : 0n;
      if (!n) return accepts(kind, state) ? 1n : 0n;
      const key = `${kind},${state},${n}`;
      if (!literalMemo.has(key)) literalMemo.set(key, dfa(kind, state).reduce((a, [cs, t]) =>
        a + BigInt(cs.length) * literalCount(kind, t, n - 1), 0n));
      return literalMemo.get(key);
    }
    function literalRank(kind, text) {
      if (kind === 'text') {
        let rank = 0n;
        for (const c of text) rank = rank * textRadix + BigInt(textDigit(c.codePointAt(0)));
        return rank;
      }
      let index = 0n, state = 0;
      for (let i = 0; i < text.length; i++) {
        let found = false;
        for (const [cs, t] of dfa(kind, state)) {
          const k = cs.indexOf(text[i]), block = literalCount(kind, t, text.length - i - 1);
          index += BigInt(k < 0 ? cs.length : k) * block;
          if (k >= 0) { state = t; found = true; break; }
        }
        check(found, `Invalid ${kind} literal`);
      }
      check(accepts(kind, state), `Invalid ${kind} literal`);
      return index;
    }
    function literalAt(kind, n, index) {
      if (kind === 'text') {
        const chars = [];
        for (let i = n / textWeight; i > 0; i--) {
          chars.push(textChar(Number(index % textRadix)));
          index /= textRadix;
        }
        return chars.reverse().join('');
      }
      let text = '', state = 0;
      for (let i = n - 1; i >= 0; i--) for (const [cs, t] of dfa(kind, state)) {
        const block = literalCount(kind, t, i), total = BigInt(cs.length) * block;
        if (index >= total) index -= total;
        else { text += cs[Number(index / block)]; index %= block; state = t; break; }
      }
      return text;
    }

    const table = new Map([...sorts.keys()].map(s => [s, [0n]])), seqMemo = new Map();
    let built = 0;
    const MAX_SIZE = 512, MAX_CELLS = 256;
    const count = (s, n) => n <= 0 ? 0n : table.get(s)[n];
    const ds = r => r.fields.map(f => f[1]);
    const dims = function* (n) {
      for (let h = 1; h * 2 + 1 <= n; h++) for (let w = 1; h + w + h * w <= n && h * w <= MAX_CELLS; w++)
        yield [h, w];
    };
    function seq(ss, n, at = 0) {
      const k = ss.length - at;
      if (n < k) return 0n;
      if (!k) return n === 0 ? 1n : 0n;
      if (k === 1) return count(ss[at], n);
      const key = `${ss.slice(at).join(',')}:${n}`;
      if (!seqMemo.has(key)) {
        let sum = 0n;
        for (let i = 1; i <= n - k + 1; i++) {
          const a = count(ss[at], i);
          if (a) sum += a * seq(ss, n - i, at + 1);
        }
        seqMemo.set(key, sum);
      }
      return seqMemo.get(key);
    }
    const cellSorts = (r, h, w) => Array(h * w).fill(r.fields[0][1]);
    const literal = r => r.kind === 'name' || r.kind === 'number' || r.kind === 'text';
    function ruleCount(r, n) {
      const left = n - r.weight;
      if (left < 0) return 0n;
      if (literal(r)) return literalCount(r.kind, 0, left);
      if (r.kind === 'grid') {
        let sum = 0n;
        for (const [h, w] of dims(left)) sum += seq(cellSorts(r, h, w), left - h - w);
        return sum;
      }
      return seq(ds(r), left);
    }
    function ensure(n) {
      check(n <= MAX_SIZE, 'Formula size limit exceeded');
      for (; built < n; built++) for (const [s, rs] of sorts)
        table.get(s).push(rs.reduce((sum, r) => sum + ruleCount(r, built + 1), 0n));
    }
    function size(t) {
      const length = t.r.kind === 'text' ? [...t.value].length * textWeight : t.value.length;
      return t.r.weight + length + t.rows + t.cols + t.children.reduce((sum, c) => sum + size(c), 0);
    }
    const allowed = (r, top) => !top || r.kind !== 'number';
    function pick(s, n, index, top = false) {
      for (const r of sorts.get(s)) {
        if (!allowed(r, top)) continue;
        const block = ruleCount(r, n);
        if (index >= block) { index -= block; continue; }
        const m = n - r.weight;
        if (literal(r)) return node(r, [], literalAt(r.kind, m, index));
        if (r.kind === 'grid') for (const [h, w] of dims(m)) {
          const ss = cellSorts(r, h, w), k = m - h - w, a = seq(ss, k);
          if (index >= a) index -= a;
          else return node(r, pickSeq(ss, k, index), '', h, w);
        }
        return node(r, pickSeq(ds(r), m, index));
      }
      fail('Invalid index');
    }
    function pickSeq(ss, n, index) {
      const out = [];
      for (let at = 0; at < ss.length; at++) {
        let i = 1;
        for (; i <= n; i++) {
          const suffix = seq(ss, n - i, at + 1), block = count(ss[at], i) * suffix;
          if (index >= block) index -= block;
          else { out.push(pick(ss[at], i, index / suffix)); n -= i; index %= suffix; break; }
        }
        check(out.length === at + 1, 'Invalid child index');
      }
      return out;
    }
    function rank(t, n, top = false) {
      const { r } = t;
      let index = 0n;
      for (const q of sorts.get(r.sort)) {
        if (q === r) break;
        if (allowed(q, top)) index += ruleCount(q, n);
      }
      let m = n - r.weight, ss = ds(r);
      if (literal(r)) return index + literalRank(r.kind, t.value);
      if (r.kind === 'grid') for (const [h, w] of dims(m)) {
        const cells = cellSorts(r, h, w);
        if (h === t.rows && w === t.cols) { ss = cells; m -= h + w; break; }
        index += seq(cells, m - h - w);
      }
      for (let at = 0; at < ss.length; at++) {
        const child = t.children[at], k = size(child);
        for (let i = 1; i < k; i++) index += count(ss[at], i) * seq(ss, m - i, at + 1);
        index += rank(child, k) * seq(ss, m - k, at + 1);
        m -= k;
      }
      return index;
    }
    const rootCount = (s, n) => sorts.get(s).reduce((sum, r) => sum + (allowed(r, true) ? ruleCount(r, n) : 0n), 0n);
    function encode(n, statement = false) {
      const s = roots[statement ? 1 : 0];
      let index = n < 0n ? -2n * n - 1n : 2n * n;
      for (let k = 1; k <= MAX_SIZE; k++) {
        ensure(k);
        const block = rootCount(s, k);
        if (index < block) return pick(s, k, index, true);
        index -= block;
      }
      fail('Integer exceeds encoding limit');
    }
    function decode(t) {
      check(roots.includes(t.r.sort) && allowed(t.r, true), 'Expected an expression or statement');
      const n = size(t);
      ensure(n);
      let index = rank(t, n, true);
      for (let k = 1; k < n; k++) index += rootCount(t.r.sort, k);
      return index % 2n ? -(index + 1n) / 2n : index / 2n;
    }

    const mismatch = Symbol();
    const varRx = /^[A-Za-z][A-Za-z0-9]*$/;
    const numRx = /^[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?$/;
    function parse(input) {
      check(input.length <= 32768, 'Input limit exceeded');
      const ts = tokens(input, chunk => chunk.replace(/\\(?:,|;|!)\s*d(?=[A-Za-z])/g, () => '\\diff ')
        .replace(/\\mathrm\s*\{\s*d\s*\}/g, () => '\\diff ')
        .replace(/\\(dfrac|tfrac|frac)\s*\{\s*d([A-Za-z])\s*\}\s*\{\s*d([A-Za-z])\s*\}/g,
          (_, head, a, b) => `\\${head}{\\diff ${a}}{\\diff ${b}}`)
        .replace(/−/g, '-'));
      check(ts.length <= 2048, 'Token limit exceeded');
      let pos = 0, furthest = 0, steps = 0, depth = 0;
      const cache = new Map(), empty = new Set();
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
      const letterNode = r => {
        const explicit = take('\\mathit');
        if (explicit) need('{');
        let value = ts[pos];
        if (!explicit) value = nameAliases.get(value) ?? value;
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
      function pattern(r, p, stop, left) {
        const values = new Map();
        if (left) values.set(r.fields[0][0], left);
        for (let i = left ? 1 : 0; i < p.length; i++) {
          const t = p[i];
          if (t === '\\diff' && bareDifferential() && p[i + 1]?.startsWith('@')) {
            const field = r.fields.find(f => f[0] === p[i + 1].slice(1));
            const name = sorts.get(field[1]).find(q => q.kind === 'name');
            if (name && !values.has(field[0])) {
              values.set(field[0], node(name, [], ts[pos++].slice(1)));
              i++;
              continue;
            }
          }
          if (!t.startsWith('@')) { need(t); continue; }
          const name = t.slice(1), s = r.fields.find(f => f[0] === name)[1];
          const value = read(s, i === p.length - 1 ? r.prec + (r.kind === 'led' && !r.right ? 1 : 0) :
            (p[i + 1].startsWith('@') ? 101 : 0),
            stopAt(p, i, stop));
          if (values.has(name) && JSON.stringify(shape(value)) !== JSON.stringify(shape(values.get(name)))) miss();
          values.set(name, value);
        }
        const children = r.fields.map(f => values.get(f[0]));
        if (!r.outer) return node(r, children);
        const n = r.inner.fields.length;
        return node(r.outer, [node(r.inner, children.slice(0, n)), ...children.slice(n)]);
      }
      function lead(s, stop, min) {
        const rs = sorts.get(s);
        if (lists.has(s)) {
          const { one, more, sep } = lists.get(s), items = [];
          const target = one.fields[0][1], end = new Set(stop);
          if (sep.length) end.add(sep[0]);
          items.push(read(target, 0, end));
          while (!stopped(stop)) {
            const item = attempt(() => {
              sep.forEach(need);
              return read(target, 0, end);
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
              check(cells.length <= MAX_CELLS, 'Grid cell limit exceeded');
              w++;
            } while (take('&'));
            if (cols && cols !== w) fail('Grid rows must have equal length');
            cols = w;
            rows++;
          } while (take('\\\\'));
          return node(r, cells, '', rows, cols);
        }
        // Try distinctive heads before patterns starting with another type.
        for (const cold of [false, true]) for (const r of [...rs, ...(views.get(s) ?? [])]) if (r.kind === 'atom' || !cold && r.kind === 'led') for (const p of r.spellings) {
          if (p[0].startsWith('@') !== cold || (!cold && ts[pos] !== p[0])) continue;
          const t = attempt(() => pattern(r, p, stop));
          if (t) return t;
        }
        for (const [open, close] of [['(', ')'], ['{', '}']]) if (ts[pos] === open) {
          const t = attempt(() => { need(open); const t = read(s, 0, new Set([close])); need(close); return t; });
          if (t) return t;
        }
        for (const r of rs) {
          const t = attempt(() => {
            if (r.kind === 'name') return letterNode(r);
            if (r.kind === 'number') return numberNode(r);
            if (r.kind === 'text' && ts[pos]?.startsWith(textToken)) return node(r, [], ts[pos++].slice(textToken.length));
            if (r.kind === 'lift') return node(r, [read(r.fields[0][1], 0, stop)]);
            if (r.kind === 'led' && r.fields[0][1] !== s && r.prec >= min) {
              const left = read(r.fields[0][1], 0, stop);
              return operator([r], left, min, stop) || miss();
            }
            miss();
          });
          if (t) return t;
        }
        miss();
      }
      function operator(rs, left, min, stop) {
        if (pos >= ts.length || stopped(stop)) return null;
        for (const r of rs) if (r.kind === 'led' && r.prec >= min && r.fields[0][1] === left.r.sort)
          for (const p of r.spellings) if (p[0].startsWith('@') && (p[1].startsWith('@') || p[1] === ts[pos])) {
            const t = attempt(() => pattern(r, p, stop, left));
            if (t) return t;
          }
        for (const r of rs) if (implicit.has(r.id) && r.prec >= min && r.fields[0][1] === left.r.sort &&
          !['+', '-', '!', '^', '_'].includes(ts[pos])) {
          const right = attempt(() => read(r.fields[1][1], r.prec + 1, stop));
          if (right) return node(r, [left, right]);
        }
        return null;
      }
      function read(s, min, stop) {
        if (++steps > 100000 || ++depth > 192) fail('Parser complexity limit exceeded');
        const key = JSON.stringify([s, pos, min, ...stop]);
        try {
          if (cache.has(key)) {
            const entry = cache.get(key);
            if (!entry) miss();
            pos = entry[1];
            return entry[0];
          }
          cache.set(key, null);
          if (pos >= ts.length || stopped(stop)) miss();
          let t = lead(s, stop, min);
          for (let next; (next = operator(sorts.get(s), t, min, stop));) t = next;
          cache.set(key, [t, pos]);
          return t;
        } finally { depth--; }
      }
      for (const s of [...roots].reverse()) {
        const t = attempt(() => { const t = read(s, 0, empty); if (pos !== ts.length || !allowed(t.r, true)) miss(); return t; });
        if (t) { check(size(t) <= MAX_SIZE, 'Formula size limit exceeded'); return t; }
      }
      const unexpected = ts[furthest];
      fail(`Unexpected token ${furthest + 1}: ${unexpected?.startsWith(textToken) ? 'text' : unexpected ?? 'end of input'}`);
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
    function renderNode(t, display) {
      const { r, children, value } = t;
      if (r.kind === 'name') return nameTex.has(value) ? nameTex.get(value) + ' ' : `\\mathit{${value.replaceAll('_', '\\_')}}`;
      if (r.kind === 'number') return value.includes('e') ? `\\mathrm{${value}}` : value;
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
      // A signed numeric expression must not trigger integer encoding on re-entry.
      return /^[+-][0-9]+$/.test(tex) ? `{${tex}}` : tex;
    }
    const shape = t => [t.r.id, ...(t.value || t.r.kind === 'text' ? [t.value] : []),
      ...(t.rows ? [t.rows, t.cols] : []), ...t.children.map(shape)];
    return { encode, decode, parse, render, shape, statement: t => t.r.sort === roots[1] };
  }

  function startWorker() {
    let codec;
    self.onmessage = ({ data: { text, statement, grammar } }) => {
      const integer = /^([+-]?)([0-9]+|0x[0-9a-f]+)$/i.exec(text.trim().replace(/^−/, '-'));
      try {
        if (!codec) {
          try { codec = createCodec(grammar); }
          catch (e) { self.postMessage({ grammarError: e.message }); return; }
        }
        if (integer) {
          if (integer[2].length > 1024) throw new Error('Integer input limit exceeded');
          const n = BigInt(integer[2]) * (integer[1] === '-' ? -1n : 1n);
          const tree = codec.encode(n, statement), latex = codec.render(tree);
          const display = latex.includes('\\text{') ? codec.render(tree, true) : latex;
          self.postMessage({ latex, display });
        } else {
          const tree = codec.parse(text);
          self.postMessage({ integer: codec.decode(tree).toString() });
        }
      } catch (e) { self.postMessage({ error: e.message, decoding: !integer }); }
    };
  }
  if (typeof module === 'object' && module.exports) module.exports = { createCodec };
  else startWorker();
})();
