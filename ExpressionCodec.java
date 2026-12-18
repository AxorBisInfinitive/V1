import java.io.*;
import java.math.BigInteger;
import java.util.*;
import java.util.regex.*;

/**
 * Closed-form expression codec. Java 21+, no dependencies.
 * Signed codec version 2: integers map bijectively to natural ranks by ZigZag.
 * Expression AST ordering is unchanged. Equations use max-side-size shells,
 * balanced size pairs first, and interleaved mirror orientations.
 * Both rank spaces remain exhaustive and independent.
 * Signed integers, natural ranks and combinatorial counts use BigInteger
 * throughout.
 * Ranking is syntactic, not numerical. No expression is evaluated or
 * simplified.
 */
public final class ExpressionCodec {
    private ExpressionCodec() {
    }

    private static final BigInteger ZERO = BigInteger.ZERO, ONE = BigInteger.ONE;

    private enum Sort {
        EXPR, CONDITION, ARGS, BRANCHES, EQUATION
    }

    private enum Kind {
        FIXED, NUMBER, VARIABLE
    }

    private record Rule(String name, Sort sort, Kind kind, int weight,
            List<Sort> children, List<String> parts) {
    }

    private record Node(Rule rule, String literal, List<Node> children) {
        Node {
            children = List.copyOf(children);
        }
    }

    private record Ranked(int size, BigInteger index) {
    }

    private static final Sort E = Sort.EXPR, C = Sort.CONDITION,
            A = Sort.ARGS, B = Sort.BRANCHES, Q = Sort.EQUATION;
    private static final EnumMap<Sort, List<Rule>> RULES = new EnumMap<>(Sort.class);
    private static final Map<String, Rule> BY_NAME = new LinkedHashMap<>();
    private static final Set<String> RESERVED = new HashSet<>();
    private static final String LP = "\\left(", RP = "\\right)";
    private static final String SEP = ",", ROW = "\\\\";
    private static final Pattern NUM = Pattern.compile("(?:0|[1-9][0-9]*)(?:\\.[0-9]+)?(?:e[+-]?(?:0|[1-9][0-9]*))?");
    private static final Pattern VAR = Pattern.compile("[A-Za-z][A-Za-z0-9_]*");
    private static final Rule NUMBER, VARIABLE;
    static {
        for (Sort sort : Sort.values())
            RULES.put(sort, new ArrayList<>());
        NUMBER = register(new Rule("number", E, Kind.NUMBER, 0, List.of(), List.of()));
        VARIABLE = register(new Rule("variable", E, Kind.VARIABLE, 0, List.of(), List.of()));
        constant("e", "e");
        constant("pi", "\\pi");
        constant("phi", "\\varphi");
        constant("euler_gamma", "\\gamma");
        constant("catalan", "G");
        // Binary nodes always preserve association; serializer may use implicit
        // multiplication.
        binary("add", "+");
        binary("sub", "-");
        binary("mul", "\\cdot ");
        rule("div", E, new Sort[] { E, E }, "\\frac{", "}{", "}");
        rule("pow", E, new Sort[] { E, E }, "{", "}^{", "}");
        rule("pos", E, new Sort[] { E }, "+" + LP, RP);
        rule("neg", E, new Sort[] { E }, "-" + LP, RP);
        rule("postfix_factorial", E, new Sort[] { E }, LP, RP + "!");
        fn("exp", "\\exp", 1);
        fn("ln", "\\ln", 1);
        rule("log", E, new Sort[] { E, E }, "\\log_{", "}" + LP, RP);
        rule("sqrt", E, new Sort[] { E }, "\\sqrt{", "}");
        rule("cbrt", E, new Sort[] { E }, "\\sqrt[3]{", "}");
        // Use explicit named root, distinct from cbrt and sqrt.
        fn("root", "\\operatorname{root}", 2);
        for (String name : new String[] { "sin", "cos", "tan", "cot", "sec", "csc",
                "sinh", "cosh", "tanh", "coth" })
            fn(name, "\\" + name, 1);
        named("sech", 1);
        named("csch", 1);
        for (String name : new String[] { "asin", "acos", "atan", "acot", "asec", "acsc",
                "asinh", "acosh", "atanh", "acoth", "asech", "acsch" })
            named(name, 1);
        named("atan2", 2);
        rule("abs", E, new Sort[] { E }, "\\left|", "\\right|");
        rule("floor", E, new Sort[] { E }, "\\left\\lfloor ", "\\right\\rfloor");
        rule("ceil", E, new Sort[] { E }, "\\left\\lceil ", "\\right\\rceil");
        for (String name : new String[] { "sign", "round", "trunc", "frac", "factorial",
                "double_factorial", "gamma", "zeta", "erf", "erfc", "digamma",
                "airy_ai", "airy_bi", "elliptic_k", "elliptic_e" })
            named(name, 1);
        for (String name : new String[] { "mod", "beta", "lambertw", "polygamma",
                "besselj", "bessely", "besseli", "besselk", "polylog" })
            named(name, 2);
        named("clamp", 3);
        rule("binomial", E, new Sort[] { E, E }, "\\binom{", "}{", "}");
        for (String name : new String[] { "min", "max" })
            rule(name, E, new Sort[] { A }, "\\" + name + LP, RP);
        // Nonempty argument lists; auxiliary productions are also size-weighted.
        rule("args_more", A, new Sort[] { E, A }, "", SEP, "");
        rule("args_one", A, new Sort[] { E }, "", "");
        for (String[] rel : new String[][] { { "lt", "<" }, { "le", "\\le " }, { "gt", ">" },
                { "ge", "\\ge " }, { "eq", "=" }, { "ne", "\\ne " } })
            rule(rel[0], C, new Sort[] { E, E }, LP, rel[1], RP);
        rule("and", C, new Sort[] { C, C }, LP, "\\land ", RP);
        rule("or", C, new Sort[] { C, C }, LP, "\\lor ", RP);
        rule("not", C, new Sort[] { C }, "\\neg " + LP, RP);
        rule("piecewise", E, new Sort[] { B, E }, "\\begin{cases}", ROW,
                " & \\text{otherwise}\\end{cases}");
        rule("branches_more", B, new Sort[] { E, C, B }, "", " & \\text{if }", ROW, "");
        rule("branches_one", B, new Sort[] { E, C }, "", " & \\text{if }", "");
        // A distinct top-level sort. Equations are not children of expressions.
        // Both sides use the complete expression grammar, including numeric leaves.
        rule("equation", Q, new Sort[] { E, E }, "", "=", "");
        RESERVED.addAll(List.of("piecewise", "else", "and", "or", "not",
                "log", "sqrt", "cbrt", "abs", "floor", "ceil", "binomial", "min", "max"));
    }

    private static Rule register(Rule r) {
        if (BY_NAME.putIfAbsent(r.name(), r) != null)
            throw new IllegalStateException(r.name());
        RULES.get(r.sort()).add(r);
        return r;
    }

    private static void rule(String name, Sort s, Sort[] children, String... parts) {
        if (parts.length != children.length + 1)
            throw new IllegalArgumentException(name);
        // Unary expressions cost two units to reduce deep one-argument chains.
        int weight = s == E && children.length == 1 ? 2 : 1;
        register(new Rule(name, s, Kind.FIXED, weight, List.of(children), List.of(parts)));
    }

    private static void constant(String name, String tex) {
        rule(name, E, new Sort[] {}, tex);
        RESERVED.add(name);
    }

    private static void binary(String name, String op) {
        rule(name, E, new Sort[] { E, E }, LP, op, RP);
    }

    private static void fn(String name, String tex, int arity) {
        Sort[] sorts = new Sort[arity];
        Arrays.fill(sorts, E);
        String[] parts = new String[arity + 1];
        Arrays.fill(parts, SEP);
        parts[0] = tex + LP;
        parts[arity] = RP;
        rule(name, E, sorts, parts);
        RESERVED.add(name);
    }

    private static void named(String name, int arity) {
        // Underscore is escaped inside operatorname.
        fn(name, "\\operatorname{" + name.replace("_", "\\_") + "}", arity);
    }

    /**
     * Lexical language: exact-size counting/ranking using a finite automaton.
     * Natural number, decimals, exponent notation, and variable identifiers.
     * Numbers cost one unit per character; variables cost two per character.
     */
    private static final class Lex {
        private static final String DIGITS = "0123456789";
        private static final String LETTERS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
        private static final String NUM_ALPHA = "+-.0123456789e";
        private static final String VAR_ALPHA = DIGITS + "ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz";
        private final boolean variable;
        private final List<BigInteger[]> counts = new ArrayList<>();
        private final char[] symbols;
        private final int[][] transitions;

        Lex(boolean variable) {
            this.variable = variable;
            symbols = alphabet().toCharArray();
            int states = variable ? 2 : 9;
            transitions = new int[states][symbols.length];
            BigInteger[] base = new BigInteger[states];
            for (int state = 0; state < states; state++) {
                base[state] = accept(state) ? ONE : ZERO;
                for (int i = 0; i < symbols.length; i++)
                    transitions[state][i] = next(state, symbols[i]);
            }
            counts.add(base);
        }

        String alphabet() {
            return variable ? VAR_ALPHA : NUM_ALPHA;
        }

        int next(int s, char c) {
            boolean d = c >= '0' && c <= '9', nz = c >= '1' && c <= '9';
            if (variable)
                return s == 0 ? (LETTERS.indexOf(c) >= 0 ? 1 : -1)
                        : (LETTERS.indexOf(c) >= 0 || d || c == '_' ? 1 : -1);
            return switch (s) {
                case 0 -> c == '0' ? 1 : nz ? 2 : -1;
                case 1 -> c == '.' ? 3 : c == 'e' ? 5 : -1;
                case 2 -> d ? 2 : c == '.' ? 3 : c == 'e' ? 5 : -1;
                case 3 -> d ? 4 : -1;
                case 4 -> d ? 4 : c == 'e' ? 5 : -1;
                case 5 -> c == '+' || c == '-' ? 6 : c == '0' ? 7 : nz ? 8 : -1;
                case 6 -> c == '0' ? 7 : nz ? 8 : -1;
                case 7 -> -1;
                case 8 -> d ? 8 : -1;
                default -> -1;
            };
        }

        boolean accept(int s) {
            return variable ? s == 1 : s == 1 || s == 2 || s == 4 || s == 7 || s == 8;
        }

        BigInteger raw(int state, int remaining) {
            // Bottom-up DFA counts avoid recursion and packed integer cache keys.
            while (counts.size() <= remaining) {
                BigInteger[] prev = counts.getLast();
                BigInteger[] row = new BigInteger[transitions.length];
                for (int s = 0; s < row.length; s++) {
                    BigInteger sum = ZERO;
                    for (int t : transitions[s])
                        if (t >= 0)
                            sum = sum.add(prev[t]);
                    row[s] = sum;
                }
                counts.add(row);
            }
            return counts.get(remaining)[state];
        }

        BigInteger countPrefix(String prefix, int state, int remaining) {
            BigInteger sum = raw(state, remaining);
            if (variable)
                for (String reserved : RESERVED)
                    if (reserved.length() == prefix.length() + remaining && reserved.startsWith(prefix))
                        sum = sum.subtract(ONE);
            return sum;
        }

        BigInteger count(int length) {
            return length < 1 ? ZERO : countPrefix("", 0, length);
        }

        String unrank(int length, BigInteger rank) {
            String prefix = "";
            int state = 0;
            for (int i = 0; i < length; i++) {
                boolean found = false;
                for (char c : alphabet().toCharArray()) {
                    int t = next(state, c);
                    if (t < 0)
                        continue;
                    BigInteger n = countPrefix(prefix + c, t, length - i - 1);
                    if (rank.compareTo(n) < 0) {
                        prefix += c;
                        state = t;
                        found = true;
                        break;
                    }
                    rank = rank.subtract(n);
                }
                if (!found)
                    throw new IllegalArgumentException("Invalid lexical rank");
            }
            return prefix;
        }

        BigInteger rank(String str) {
            if (!(variable ? VAR : NUM).matcher(str).matches() ||
                    (variable && RESERVED.contains(str)))
                throw new IllegalArgumentException("Invalid literal: " + str);
            BigInteger rank = ZERO;
            String prefix = "";
            int state = 0;
            for (int i = 0; i < str.length(); i++) {
                char actual = str.charAt(i);
                for (char c : alphabet().toCharArray()) {
                    if (c == actual)
                        break;
                    int t = next(state, c);
                    if (t >= 0)
                        rank = rank.add(countPrefix(prefix + c, t, str.length() - i - 1));
                }
                state = next(state, actual);
                prefix += actual;
            }
            return rank;
        }
    }

    /** Exact combinatorial DP, not enumeration. */
    private static final class Codec {
        final Lex numbers = new Lex(false), variables = new Lex(true);
        final EnumMap<Sort, ArrayList<BigInteger>> counts = new EnumMap<>(Sort.class);
        // P[m] = number of expressions (including numeric leaves) with size <= m.
        final ArrayList<BigInteger> exprPrefix = new ArrayList<>(List.of(ZERO));
        final Map<SeqKey, BigInteger> sequenceMemo = new HashMap<>();

        private record SeqKey(List<Sort> sorts, int size) {
        }

        int built = 0;

        Codec() {
            for (Sort s : Sort.values())
                counts.put(s, new ArrayList<>(List.of(ZERO)));
        }

        void ensure(int size) {
            while (built < size) {
                int n = built + 1;
                for (Sort s : Sort.values()) {
                    if (s == Q)
                        continue; // Equation ranks use separate max-size shells.
                    BigInteger total = ZERO;
                    for (Rule r : RULES.get(s))
                        total = total.add(countRule(r, n));
                    counts.get(s).add(total);
                }
                exprPrefix.add(exprPrefix.getLast().add(count(E, n)));
                built = n;
            }
        }

        BigInteger count(Sort s, int n) {
            return n <= 0 ? ZERO : counts.get(s).get(n);
        }

        BigInteger countRule(Rule r, int n) {
            if (r.kind() == Kind.NUMBER)
                return numbers.count(n);
            if (r.kind() == Kind.VARIABLE)
                return n % 2 == 0 ? variables.count(n / 2) : ZERO;
            return sequence(r.children(), n - r.weight());
        }

        BigInteger sequence(List<Sort> sorts, int size) {
            if (sorts.isEmpty())
                return size == 0 ? ONE : ZERO;
            if (size < sorts.size())
                return ZERO;
            if (sorts.size() == 1)
                return count(sorts.getFirst(), size);
            SeqKey key = new SeqKey(sorts, size);
            BigInteger cached = sequenceMemo.get(key);
            if (cached != null)
                return cached;
            BigInteger total = ZERO;
            List<Sort> tail = sorts.subList(1, sorts.size());
            for (int k = 1; k <= size - tail.size(); k++)
                total = total.add(count(sorts.getFirst(), k).multiply(sequence(tail, size - k)));
            sequenceMemo.put(key, total);
            return total;
        }

        // All non-numeric expressions are admissible at the root.
        boolean allowed(Rule r, boolean root) {
            return !root || r != NUMBER;
        }

        BigInteger rootCount(Sort sort, int size) {
            return switch (sort) {
                case EXPR -> count(E, size).subtract(numbers.count(size));
                // Here size is max(leftSize,rightSize), not total AST weight.
                case EQUATION -> count(E, size).multiply(exprPrefix.get(size).add(exprPrefix.get(size - 1)));
                default -> throw new IllegalArgumentException("Expected expression or equation");
            };
        }

        Node encode(BigInteger n) {
            return encode(n, E);
        }

        Node encode(BigInteger n, Sort sort) {
            Objects.requireNonNull(n, "n");
            if (n.signum() < 0)
                throw new IllegalArgumentException("Expected a nonnegative internal rank");
            if (sort == Q)
                return unrankEquation(n);
            if (sort != E)
                throw new IllegalArgumentException("Expected expression or equation");
            BigInteger r = n;
            for (int size = 1;; size++) {
                ensure(size);
                BigInteger c = rootCount(sort, size);
                if (r.compareTo(c) < 0)
                    return unrank(sort, size, r, true);
                r = r.subtract(c);
            }
        }

        /**
         * The equation shell m contains exactly the ordered pairs of expressions
         * with max(leftSize,rightSize) == m. Its size is P[m]^2 - P[m-1]^2.
         * Visit (m,m), then (m,m-1)/(m-1,m), etc. Mirror orientations are
         * interleaved pair by pair so neither side is systematically preferred.
         */
        Node unrankEquation(BigInteger r) {
            for (int m = 1;; m++) {
                ensure(m);
                BigInteger shell = rootCount(Q, m);
                if (r.compareTo(shell) >= 0) {
                    r = r.subtract(shell);
                    continue;
                }
                BigInteger big = count(E, m);
                BigInteger same = big.multiply(big);
                if (r.compareTo(same) < 0) {
                    BigInteger[] qr = r.divideAndRemainder(big);
                    return node("equation", unrank(E, m, qr[0], false), unrank(E, m, qr[1], false));
                }
                r = r.subtract(same);
                for (int k = m - 1; k >= 1; k--) {
                    BigInteger small = count(E, k);
                    BigInteger block = big.multiply(small).shiftLeft(1);
                    if (r.compareTo(block) >= 0) {
                        r = r.subtract(block);
                        continue;
                    }
                    boolean swapped = r.testBit(0);
                    BigInteger[] qr = r.shiftRight(1).divideAndRemainder(small);
                    Node larger = unrank(E, m, qr[0], false);
                    Node smaller = unrank(E, k, qr[1], false);
                    return swapped ? node("equation", smaller, larger) : node("equation", larger, smaller);
                }
                throw new IllegalStateException("Equation shell count mismatch");
            }
        }

        BigInteger rankEquation(Node equation) {
            Ranked left = rank(equation.children().get(0), false);
            Ranked right = rank(equation.children().get(1), false);
            int m = Math.max(left.size(), right.size());
            BigInteger prior = exprPrefix.get(m - 1);
            BigInteger base = prior.multiply(prior);
            BigInteger big = count(E, m);
            if (left.size() == right.size())
                return base.add(left.index().multiply(big)).add(right.index());
            boolean swapped = left.size() < right.size();
            Ranked larger = swapped ? right : left, smaller = swapped ? left : right;
            int k = smaller.size();
            // Number of smaller-side expressions with size strictly between k and m.
            BigInteger skipped = exprPrefix.get(m - 1).subtract(exprPrefix.get(k));
            BigInteger offset = big.multiply(big).add(big.multiply(skipped).shiftLeft(1));
            BigInteger pair = larger.index().multiply(count(E, k)).add(smaller.index());
            return base.add(offset).add(pair.shiftLeft(1)).add(swapped ? ONE : ZERO);
        }

        Node unrank(Sort sort, int size, BigInteger r, boolean root) {
            for (Rule rule : RULES.get(sort)) {
                if (!allowed(rule, root))
                    continue;
                BigInteger count = countRule(rule, size);
                if (r.compareTo(count) >= 0) {
                    r = r.subtract(count);
                    continue;
                }
                if (rule.kind() == Kind.NUMBER)
                    return new Node(rule, numbers.unrank(size, r), List.of());
                if (rule.kind() == Kind.VARIABLE)
                    return new Node(rule, variables.unrank(size / 2, r), List.of());
                return new Node(rule, null, unrankSeq(rule.children(), size - rule.weight(), r));
            }
            throw new IllegalArgumentException("Invalid rank");
        }

        List<Node> unrankSeq(List<Sort> sorts, int size, BigInteger r) {
            if (sorts.isEmpty())
                return List.of();
            Sort first = sorts.getFirst();
            List<Sort> tail = sorts.subList(1, sorts.size());
            for (int k = 1; k <= size - tail.size(); k++) {
                BigInteger t = sequence(tail, size - k), block = count(first, k).multiply(t);
                if (r.compareTo(block) >= 0) {
                    r = r.subtract(block);
                    continue;
                }
                BigInteger[] qr = r.divideAndRemainder(t);
                List<Node> out = new ArrayList<>();
                out.add(unrank(first, k, qr[0], false));
                out.addAll(unrankSeq(tail, size - k, qr[1]));
                return out;
            }
            throw new IllegalArgumentException("Invalid child rank");
        }

        Ranked rank(Node n, boolean root) {
            Rule r = n.rule();
            if (!allowed(r, root))
                throw new IllegalArgumentException("Bare number is not an encoding");
            int size;
            BigInteger index;
            if (r.kind() != Kind.FIXED) {
                boolean variable = r.kind() == Kind.VARIABLE;
                size = n.literal().length() * (variable ? 2 : 1);
                index = (variable ? variables : numbers).rank(n.literal());
            } else {
                List<Ranked> children = n.children().stream().map(x -> rank(x, false)).toList();
                size = r.weight();
                for (Ranked child : children)
                    size = Math.addExact(size, child.size());
                ensure(size);
                index = rankSeq(r.children(), children, size - r.weight());
            }
            ensure(size);
            for (Rule p : RULES.get(r.sort())) {
                if (p == r)
                    break;
                if (allowed(p, root))
                    index = index.add(countRule(p, size));
            }
            return new Ranked(size, index);
        }

        BigInteger rankSeq(List<Sort> sorts, List<Ranked> children, int size) {
            if (sorts.isEmpty())
                return ZERO;
            Ranked h = children.getFirst();
            Sort first = sorts.getFirst();
            List<Sort> tail = sorts.subList(1, sorts.size());
            BigInteger r = ZERO;
            for (int k = 1; k < h.size(); k++)
                r = r.add(count(first, k).multiply(sequence(tail, size - k)));
            int rest = size - h.size();
            return r.add(h.index().multiply(sequence(tail, rest)))
                    .add(rankSeq(tail, children.subList(1, children.size()), rest));
        }

        BigInteger decode(Node node) {
            Sort sort = node.rule().sort();
            if (sort == Q)
                return rankEquation(node);
            if (sort != E)
                throw new IllegalArgumentException("Expected expression or equation");
            Ranked r = rank(node, true);
            BigInteger n = r.index();
            for (int size = 1; size < r.size(); size++)
                n = n.add(rootCount(sort, size));
            return n;
        }
    }

    // Greek glyphs are aliases for existing identifier leaves, not new
    // ranked productions. Keep beta distinct from the reserved function name.
    private static final Map<String, String> GREEK_VARIABLES = greekVariables();
    private static final Map<String, String> GREEK_LATEX = greekLatex();

    private static Map<String, String> greekVariables() {
        Map<String, String> map = new HashMap<>();
        for (String name : List.of("alpha", "delta", "epsilon", "varepsilon", "eta", "theta", "vartheta",
                "iota", "kappa", "varkappa", "lambda", "mu", "nu", "xi", "rho", "varrho", "sigma", "varsigma",
                "tau", "upsilon", "chi", "omega", "Delta", "Theta", "Lambda", "Xi", "Pi", "Sigma", "Upsilon", "Phi",
                "Psi", "Omega"))
            map.put(name, name);
        map.put("beta", "greek_beta");
        return Map.copyOf(map);
    }

    private static Map<String, String> greekLatex() {
        Map<String, String> map = new HashMap<>();
        GREEK_VARIABLES.forEach((command, identifier) -> map.put(identifier, "\\" + command));
        return Map.copyOf(map);
    }

    private static final int ADD = 10, MUL = 20, UNARY = 30, POW = 40, POSTFIX = 50, ATOM = 60;

    /** Minimal grouping, but never discard information about association. */
    private static int precedence(Node n) {
        return switch (n.rule().name()) {
            case "add", "sub" -> ADD;
            case "mul" -> MUL;
            case "pos", "neg" -> UNARY;
            case "pow" -> POW;
            case "postfix_factorial", "double_factorial" -> POSTFIX;
            default -> ATOM; // fractions, radicals, calls and leaves
        };
    }

    private static String parens(String s) {
        return LP + s + RP;
    }

    private static String at(Node n, int minimum) {
        String s = render(n);
        return precedence(n) < minimum ? parens(s) : s;
    }

    private static String product(Node a, Node b) {
        String x = at(a, MUL), y = at(b, MUL + 1);
        // Numeric factors must not concatenate into a different literal.
        // Prefix signs and absolute bars are also made explicit.
        char first = y.charAt(0);
        if (Character.isDigit(first) || first == '.' || first == '+' || first == '-' ||
                y.startsWith("\\left|") || y.startsWith("\\lvert") ||
                y.startsWith("\\frac"))
            return x + "\\cdot " + y;
        // Avoid merging a TeX control word, e.g. \\pi x rather than \\pix.
        if (Character.isLetter(x.charAt(x.length() - 1)) && Character.isLetter(first)
                || (first == 'e' || first == 'E') && Character.isDigit(x.charAt(x.length() - 1)))
            return x + " " + y;
        return x + y;
    }

    private static String factorialBase(Node n) {
        if (n.rule().name().equals("postfix_factorial") || n.rule().name().equals("double_factorial") ||
                n.rule() == NUMBER && n.literal().contains("e"))
            return parens(render(n));
        return at(n, POSTFIX);
    }

    private static String additiveRight(Node n) {
        return n.rule().name().equals("pos") || n.rule().name().equals("neg") ? parens(render(n)) : at(n, ADD + 1);
    }

    private static String indexedFunction(String name, List<Node> args) {
        return name + "_{" + render(args.getFirst()) + "}" + parens(render(args.get(1)));
    }

    /** Conventional LaTeX serializer. No algebraic evaluation or simplification. */
    private static String render(Node n) {
        Rule r = n.rule();
        if (r.kind() == Kind.NUMBER) {
            String x = n.literal();
            int e = x.indexOf('e');
            return e < 0 ? x : x.substring(0, e) + "\\times 10^{" + x.substring(e + 1) + "}";
        }
        if (r.kind() == Kind.VARIABLE) {
            String v = n.literal();
            if (v.length() == 1 && !v.equals("G"))
                return v;
            if (GREEK_LATEX.containsKey(v))
                return GREEK_LATEX.get(v);
            int lastUnderscore = v.lastIndexOf('_');
            if (lastUnderscore > 0) {
                String base = v.substring(0, lastUnderscore), suffix = v.substring(lastUnderscore + 1);
                if (GREEK_LATEX.containsKey(base) && suffix.matches("0|[1-9][0-9]*|[A-Za-z]+"))
                    return GREEK_LATEX.get(base) + "_{" + suffix + "}";
            }
            // A single-letter base with a conventional alphanumeric subscript.
            if (v.matches("[A-Za-z]_(?:0|[1-9][0-9]*|[A-Za-z]+)"))
                return v.substring(0, 1) + "_{" + v.substring(2) + "}";
            // Explicit identifier preserves the distinction between xy and x*y.
            return "\\mathit{" + v.replace("_", "\\_") + "}";
        }
        List<Node> c = n.children();
        return switch (r.name()) {
            case "add" -> at(c.get(0), ADD) + "+" + additiveRight(c.get(1));
            case "sub" -> at(c.get(0), ADD) + "-" + additiveRight(c.get(1));
            case "mul" -> product(c.get(0), c.get(1));
            case "pow" -> {
                Node base = c.getFirst();
                String b = at(base, POW + 1);
                if (base.rule() == NUMBER && base.literal().contains("e"))
                    b = parens(b);
                yield b + "^{" + render(c.get(1)) + "}";
            }
            case "pos" -> "+" + at(c.getFirst(), UNARY);
            case "neg" -> "-" + at(c.getFirst(), UNARY);
            case "postfix_factorial" -> factorialBase(c.getFirst()) + "!";
            case "double_factorial" -> factorialBase(c.getFirst()) + "!!";
            case "equation", "eq" -> {
                String left = render(c.getFirst());
                String both = left + (left.endsWith("!") ? " =" : "=") + render(c.get(1));
                yield r.name().equals("eq") ? parens(both) : both;
            }
            case "abs" -> "\\left\\lvert " + render(c.getFirst()) + "\\right\\rvert";
            case "root" -> {
                // cbrt and root(3,x) are distinct AST rules.
                if (c.getFirst().rule() == NUMBER && c.getFirst().literal().equals("3"))
                    yield "\\operatorname{root}" + parens(render(c.getFirst()) + "," + render(c.get(1)));
                yield "\\sqrt[" + render(c.getFirst()) + "]{" + render(c.get(1)) + "}";
            }
            case "asin" -> "\\arcsin" + parens(render(c.getFirst()));
            case "acos" -> "\\arccos" + parens(render(c.getFirst()));
            case "atan" -> "\\arctan" + parens(render(c.getFirst()));
            case "gamma" -> "\\Gamma" + parens(render(c.getFirst()));
            case "zeta" -> "\\zeta" + parens(render(c.getFirst()));
            case "digamma" -> "\\psi" + parens(render(c.getFirst()));
            case "polygamma" -> "\\psi^{(" + render(c.getFirst()) + ")}" + parens(render(c.get(1)));
            case "beta" -> "\\operatorname{B}" + parens(render(c.getFirst()) + "," + render(c.get(1)));
            case "besselj" -> indexedFunction("\\mathrm{J}", c);
            case "bessely" -> indexedFunction("\\mathrm{Y}", c);
            case "besseli" -> indexedFunction("\\mathrm{I}", c);
            case "besselk" -> indexedFunction("\\mathrm{K}", c);
            case "lambertw" -> indexedFunction("\\mathrm{W}", c);
            case "polylog" -> indexedFunction("\\operatorname{Li}", c);
            case "airy_ai" -> "\\operatorname{Ai}" + parens(render(c.getFirst()));
            case "airy_bi" -> "\\operatorname{Bi}" + parens(render(c.getFirst()));
            default -> {
                StringBuilder out = new StringBuilder(r.parts().getFirst());
                for (int i = 0; i < c.size(); i++)
                    out.append(render(c.get(i))).append(r.parts().get(i + 1));
                yield out.toString();
            }
        };
    }

    /** Former fully parenthesized rendering, used only for compatibility tests. */
    private static String legacyRender(Node n) {
        Rule r = n.rule();
        if (r.kind() == Kind.NUMBER)
            return render(n);
        if (r.kind() == Kind.VARIABLE)
            return "\\mathit{" + n.literal().replace("_", "\\_") + "}";
        StringBuilder out = new StringBuilder(r.parts().getFirst());
        for (int i = 0; i < n.children().size(); i++)
            out.append(legacyRender(n.children().get(i))).append(r.parts().get(i + 1));
        return out.toString();
    }

    private record Token(String text, int offset) {
    }

    private static final class TexLexer {
        // Numeric scientific notation is distinguished from explicit multiplication
        // by \\times (the serializer uses \\cdot for actual multiplication).
        private static final Pattern SCI = Pattern.compile(
                "((?:0|[1-9][0-9]*)(?:\\.[0-9]+)?)\\s*\\\\times\\s*10\\s*\\^\\s*\\{\\s*([+-]?(?:0|[1-9][0-9]*))\\s*}");
        private static final Pattern DEC = Pattern.compile("(?:[0-9]+(?:\\.[0-9]*)?|\\.[0-9]+)(?:[eE][+-]?[0-9]+)?");
        final String input;
        int p;
        final List<Token> tokens = new ArrayList<>();

        TexLexer(String raw) {
            input = unwrap(raw);
        }

        private static String unwrap(String raw) {
            String s = raw.strip();
            for (String[] d : new String[][] { { "$$", "$$" }, { "$", "$" }, { "\\[", "\\]" }, { "\\(", "\\)" } }) {
                if (s.startsWith(d[0]) && s.endsWith(d[1]) && s.length() >= d[0].length() + d[1].length())
                    return s.substring(d[0].length(), s.length() - d[1].length());
            }
            return s;
        }

        void emit(String t, int start) {
            tokens.add(new Token(t, start));
        }

        boolean asciiLetter(char c) {
            return c >= 'A' && c <= 'Z' || c >= 'a' && c <= 'z';
        }

        void ws() {
            while (p < input.length() && Character.isWhitespace(input.charAt(p)))
                p++;
        }

        IllegalArgumentException error(String msg) {
            return new IllegalArgumentException(msg + " at offset " + p);
        }

        String groupText() {
            ws();
            if (p >= input.length() || input.charAt(p++) != '{')
                throw error("Expected braced text");
            int start = p, depth = 1;
            while (p < input.length()) {
                char c = input.charAt(p++);
                if (c == '\\' && p < input.length()) {
                    p++;
                    continue;
                }
                if (c == '{')
                    depth++;
                else if (c == '}' && --depth == 0)
                    return input.substring(start, p - 1);
            }
            throw error("Unclosed braced text");
        }

        static String normalizeNumber(String raw) {
            String x = raw.replace('E', 'e');
            int e = x.indexOf('e');
            String mant = e < 0 ? x : x.substring(0, e), exp = e < 0 ? "" : x.substring(e + 1);
            int dot = mant.indexOf('.');
            String integer = dot < 0 ? mant : mant.substring(0, dot), frac = dot < 0 ? "" : mant.substring(dot + 1);
            integer = integer.replaceFirst("^0+(?!$)", "");
            if (integer.isEmpty())
                integer = "0";
            if (dot >= 0 && frac.isEmpty())
                frac = "0";
            String result = integer + (dot >= 0 ? "." + frac : "");
            if (e >= 0) {
                String sign = exp.startsWith("+") ? "+" : exp.startsWith("-") ? "-" : "";
                String digits = exp.substring(sign.length()).replaceFirst("^0+(?!$)", "");
                result += "e" + sign + digits;
            }
            if (!NUM.matcher(result).matches())
                throw new IllegalArgumentException("Invalid number: " + raw);
            return result;
        }

        List<Token> lex() {
            while (p < input.length()) {
                ws();
                if (p == input.length())
                    break;
                int start = p;
                char c = input.charAt(p);
                if (c >= '0' && c <= '9' || c == '.') {
                    Matcher sm = SCI.matcher(input).region(p, input.length());
                    if (sm.lookingAt()) {
                        emit("N:" + sm.group(1) + "e" + sm.group(2), start);
                        p = sm.end();
                        continue;
                    }
                    Matcher dm = DEC.matcher(input).region(p, input.length());
                    if (!dm.lookingAt())
                        throw error("Invalid number");
                    emit("N:" + normalizeNumber(dm.group()), start);
                    p = dm.end();
                    continue;
                }
                if (c == '\\') {
                    p++;
                    if (p >= input.length())
                        throw error("Incomplete command");
                    int a = p;
                    if (asciiLetter(input.charAt(p)))
                        while (p < input.length() && asciiLetter(input.charAt(p)))
                            p++;
                    else
                        p++;
                    String cmd = input.substring(a, p);
                    switch (cmd) {
                        case "left", "right", "middle", "big", "Big", "bigg", "Bigg", "bigl", "bigr", "Bigl", "Bigr",
                                "biggl", "biggr", "Biggl", "Biggr" -> {
                            ws();
                            if (p < input.length() && input.charAt(p) == '|') {
                                p++;
                                emit(cmd.equals("right") || cmd.endsWith("r") ? "RBAR" : "LBAR", start);
                            }
                        }
                        case ",", ";", ":", "!", " ", "quad", "qquad", "enspace", "thinspace", "medspace", "thickspace",
                                "displaystyle", "textstyle", "scriptstyle", "scriptscriptstyle", "limits", "nolimits" ->
                            {
                            }
                        case "cdot", "times", "ast" -> emit("*", start);
                        case "div" -> emit("/", start);
                        case "le", "leq", "leqslant" -> emit("<=", start);
                        case "ge", "geq", "geqslant" -> emit(">=", start);
                        case "ne", "neq" -> emit("!=", start);
                        case "land", "wedge" -> emit("AND", start);
                        case "lor", "vee" -> emit("OR", start);
                        case "neg", "lnot" -> emit("NOT", start);
                        case "lvert", "vert" -> emit(cmd.equals("vert") ? "|" : "LBAR", start);
                        case "rvert" -> emit("RBAR", start);
                        case "lfloor", "rfloor", "lceil", "rceil" -> emit(cmd, start);
                        case "lparen" -> emit("(", start);
                        case "rparen" -> emit(")", start);
                        case "lbrack" -> emit("[", start);
                        case "rbrack" -> emit("]", start);
                        case "pi" -> emit("K:pi", start);
                        case "phi", "varphi" -> emit("K:phi", start);
                        case "gamma" -> emit("K:euler_gamma", start);
                        case "Gamma" -> emit("F:gamma", start);
                        case "psi" -> emit("PSI", start);
                        case "frac", "dfrac", "tfrac" -> emit("FRAC", start);
                        case "binom", "dbinom", "tbinom" -> emit("BINOM", start);
                        case "sqrt" -> emit("SQRT", start);
                        case "log" -> emit("LOG", start);
                        case "arcsin" -> emit("F:asin", start);
                        case "arccos" -> emit("F:acos", start);
                        case "arctan" -> emit("F:atan", start);
                        case "operatorname" -> {
                            if (p < input.length() && input.charAt(p) == '*')
                                p++;
                            String name = groupText().replace("\\_", "_").strip();
                            if (name.equals("Li"))
                                emit("INDEX:polylog", start);
                            else
                                emit("F:" + functionAlias(name), start);
                        }
                        case "mathit", "mathrm", "mathnormal" -> {
                            String name = groupText().replace("\\_", "_");
                            ws();
                            String indexed = switch (name) {
                                case "J" -> "besselj";
                                case "Y" -> "bessely";
                                case "I" -> "besseli";
                                case "K" -> "besselk";
                                case "W" -> "lambertw";
                                default -> null;
                            };
                            if (cmd.equals("mathrm") && indexed != null && p < input.length() && input.charAt(p) == '_')
                                emit("INDEX:" + indexed, start);
                            else if (!cmd.equals("mathit") && (name.equals("e") || name.equals("G")))
                                emit("K:" + (name.equals("e") ? "e" : "catalan"), start);
                            else
                                emit("V:" + name, start);
                        }
                        case "begin", "end" -> {
                            if (!groupText().strip().equals("cases"))
                                throw error("Only the cases environment is supported");
                            emit(cmd.equals("begin") ? "CASES" : "ENDCASES", start);
                        }
                        case "text" -> {
                            String t = groupText().strip();
                            if (t.equals("if"))
                                emit("IF", start);
                            else if (t.equals("otherwise") || t.equals("else"))
                                emit("ELSE", start);
                            else
                                throw error("Unsupported text: " + t);
                        }
                        case "\\" -> emit("ROW", start);
                        default -> {
                            String name = functionAlias(cmd);
                            if (GREEK_VARIABLES.containsKey(cmd))
                                emit("V:" + GREEK_VARIABLES.get(cmd), start);
                            else if (isCallable(name))
                                emit("F:" + name, start);
                            else
                                throw error("Unsupported LaTeX command \\" + cmd);
                        }
                    }
                    continue;
                }
                if (asciiLetter(c)) {
                    p++;
                    if (c == 'e')
                        emit("K:e", start);
                    else if (c == 'G')
                        emit("K:catalan", start);
                    else
                        emit("V:" + c, start);
                    continue;
                }
                p++;
                String t = switch (c) {
                    case '−' -> "-";
                    case '×', '·', '⋅' -> "*";
                    case '÷' -> "/";
                    case '≤' -> "<=";
                    case '≥' -> ">=";
                    case '≠' -> "!=";
                    case 'π' -> "K:pi";
                    case 'φ', 'ϕ' -> "K:phi";
                    case 'γ' -> "K:euler_gamma";
                    case '∧' -> "AND";
                    case '∨' -> "OR";
                    case '¬' -> "NOT";
                    default -> String.valueOf(c);
                };
                if ((c == '<' || c == '>' || c == '!' || c == '=') && p < input.length() && input.charAt(p) == '=') {
                    p++;
                    t = c == '=' ? "=" : c + "=";
                } else if ((c == '&' || c == '|') && p < input.length() && input.charAt(p) == c) {
                    p++;
                    t = c == '&' ? "AND" : "OR";
                }
                emit(t, start);
            }
            emit("EOF", p);
            return tokens;
        }
    }

    private static String functionAlias(String name) {
        return switch (name) {
            case "arcsin" -> "asin";
            case "arccos" -> "acos";
            case "arctan" -> "atan";
            case "arccot" -> "acot";
            case "arcsec" -> "asec";
            case "arccsc" -> "acsc";
            case "arsinh", "arcsinh" -> "asinh";
            case "arcosh", "arccosh" -> "acosh";
            case "artanh", "arctanh" -> "atanh";
            case "Gamma" -> "gamma";
            case "Beta", "B" -> "beta";
            case "Ai" -> "airy_ai";
            case "Bi" -> "airy_bi";
            default -> name;
        };
    }

    private static boolean isCallable(String name) {
        Rule r = BY_NAME.get(name);
        return r != null && r.sort() == E && r.kind() == Kind.FIXED && !r.children().isEmpty()
                && !Set.of("add", "sub", "mul", "div", "pow", "pos", "neg", "postfix_factorial", "piecewise")
                        .contains(name);
    }

    /**
     * Conventional mathematical LaTeX parser: tokens, precedence and
     * explicit grouping. No rewriting which identifies distinct ASTs.
     */
    private static final class TexParser {
        final List<Token> tokens;
        int p, barDepth;

        TexParser(String input) {
            tokens = new TexLexer(input).lex();
        }

        String peek() {
            return tokens.get(p).text();
        }

        boolean take(String s) {
            if (!peek().equals(s))
                return false;
            p++;
            return true;
        }

        String pop() {
            String s = peek();
            if (!s.equals("EOF"))
                p++;
            return s;
        }

        void need(String s) {
            if (!take(s))
                throw error("Expected " + s);
        }

        IllegalArgumentException error(String s) {
            return new IllegalArgumentException(s + " at offset " + tokens.get(p).offset() + " (found " + peek() + ")");
        }

        Node parse() {
            Node n = expression(0);
            if (take("="))
                n = node("equation", n, expression(0));
            need("EOF");
            return n;
        }

        boolean startAtom(String t) {
            return t.startsWith("N:") || t.startsWith("V:") || t.startsWith("K:") || t.startsWith("F:")
                    || t.startsWith("INDEX:")
                    || Set.of("(", "{", "[", "FRAC", "SQRT", "BINOM", "LOG", "PSI", "LBAR", "lfloor", "lceil", "CASES")
                            .contains(t)
                    || t.equals("|") && barDepth == 0;
        }

        Node expression(int min) {
            Node left = prefix();
            while (true) {
                String t = peek();
                if (t.equals("!") && POSTFIX >= min) {
                    p++;
                    left = node(take("!") ? "double_factorial" : "postfix_factorial", left);
                    continue;
                }
                if (t.equals("^") && POW >= min) {
                    p++;
                    left = node("pow", left, script());
                    continue;
                }
                int prec;
                String op;
                if (t.equals("+") || t.equals("-")) {
                    prec = ADD;
                    op = t.equals("+") ? "add" : "sub";
                } else if (t.equals("*") || t.equals("/")) {
                    prec = MUL;
                    op = t.equals("*") ? "mul" : "div";
                } else if (startAtom(t)) {
                    prec = MUL;
                    op = "mul";
                    if (prec < min)
                        break;
                    left = node(op, left, expression(prec + 1));
                    continue;
                } else
                    break;
                if (prec < min)
                    break;
                p++;
                left = node(op, left, expression(prec + 1));
            }
            return left;
        }

        Node script() {
            if (peek().equals("{"))
                return group();
            return expression(POW);
        }

        Node group() {
            String open = pop();
            String close = switch (open) {
                case "(" -> ")";
                case "{" -> "}";
                case "[" -> "]";
                default -> throw error("Expected group");
            };
            Node n = expression(0);
            need(close);
            return n;
        }

        Node argument() {
            if (Set.of("(", "{", "[").contains(peek()))
                return group();
            return expression(POW);
        }

        Node variable(String name) {
            if (!VAR.matcher(name).matches() || RESERVED.contains(name))
                throw error("Unsupported variable " + name);
            return var(name);
        }

        String subscript() {
            StringBuilder b = new StringBuilder();
            if (take("{")) {
                while (!peek().equals("}") && !peek().equals("EOF"))
                    appendSubscript(b, pop());
                need("}");
            } else
                appendSubscript(b, pop());
            if (b.isEmpty())
                throw error("Empty subscript");
            return b.toString();
        }

        void appendSubscript(StringBuilder b, String t) {
            if (t.startsWith("N:") || t.startsWith("V:"))
                b.append(t.substring(2));
            else if (t.equals("K:e"))
                b.append('e');
            else if (t.equals("K:catalan"))
                b.append('G');
            else if (t.equals("_"))
                b.append('_');
            else
                throw error("Only identifier subscripts are representable");
        }

        Node prefix() {
            if (take("+"))
                return node("pos", expression(UNARY));
            if (take("-"))
                return node("neg", expression(UNARY));
            String t = peek();
            if (t.startsWith("N:")) {
                p++;
                return number(t.substring(2));
            }
            if (t.startsWith("V:")) {
                p++;
                String name = t.substring(2);
                while (take("_"))
                    name += "_" + subscript();
                return variable(name);
            }
            if (t.startsWith("K:")) {
                p++;
                if (take("_")) {
                    if (t.equals("K:e") || t.equals("K:catalan"))
                        return variable((t.equals("K:e") ? "e" : "G") + "_" + subscript());
                    throw error("This constant cannot carry an identifier subscript");
                }
                return node(t.substring(2));
            }
            if (Set.of("(", "{", "[").contains(t))
                return group();
            if (take("FRAC"))
                return node("div", group(), group());
            if (take("BINOM"))
                return node("binomial", group(), group());
            if (take("SQRT")) {
                if (peek().equals("[")) {
                    Node degree = group(), radicand = argument();
                    return degree.rule() == NUMBER && degree.literal().equals("3") ? node("cbrt", radicand)
                            : node("root", degree, radicand);
                }
                return node("sqrt", argument());
            }
            if (take("LOG")) {
                Node base = take("_") ? script() : number("10");
                return node("log", base, argument());
            }
            if (take("PSI")) {
                if (take("^"))
                    return node("polygamma", script(), argument());
                return node("digamma", argument());
            }
            if (take("LBAR")) {
                Node n = expression(0);
                need("RBAR");
                return node("abs", n);
            }
            if (take("|")) {
                barDepth++;
                try {
                    Node n = expression(0);
                    need("|");
                    return node("abs", n);
                } finally {
                    barDepth--;
                }
            }
            if (take("lfloor")) {
                Node n = expression(0);
                need("rfloor");
                return node("floor", n);
            }
            if (take("lceil")) {
                Node n = expression(0);
                need("rceil");
                return node("ceil", n);
            }
            if (take("CASES"))
                return cases();
            if (t.startsWith("INDEX:")) {
                p++;
                need("_");
                Node index = script();
                return node(t.substring(6), index, argument());
            }
            if (t.startsWith("F:")) {
                p++;
                return call(t.substring(2));
            }
            throw error("Expected expression");
        }

        Node call(String name) {
            if (!isCallable(name))
                throw error("Unsupported function " + name);
            Rule r = BY_NAME.get(name);
            Node power = take("^") ? script() : null;
            List<Node> args = new ArrayList<>();
            if (take("(")) {
                args.add(expression(0));
                while (take(","))
                    args.add(expression(0));
                need(")");
            } else if (take("{")) {
                args.add(expression(0));
                while (take(","))
                    args.add(expression(0));
                need("}");
            } else {
                if (r.children().size() != 1 || r.children().getFirst() != E)
                    throw error("This function requires a parenthesized argument list");
                args.add(argument());
            }
            Node result;
            if (name.equals("min") || name.equals("max")) {
                Node list = node("args_one", args.getLast());
                for (int i = args.size() - 2; i >= 0; i--)
                    list = node("args_more", args.get(i), list);
                result = node(name, list);
            } else {
                if (args.size() != r.children().size() || r.children().stream().anyMatch(s -> s != E))
                    throw error("Wrong argument count for " + name);
                result = new Node(r, null, args);
            }
            return power == null ? result : node("pow", result, power);
        }

        Node condition() {
            Node n = and();
            while (take("OR"))
                n = node("or", n, and());
            return n;
        }

        Node and() {
            Node n = conditionAtom();
            while (take("AND"))
                n = node("and", n, conditionAtom());
            return n;
        }

        Node conditionAtom() {
            if (take("NOT"))
                return node("not", conditionAtom());
            if (peek().equals("(") || peek().equals("{") || peek().equals("[")) {
                int before = p;
                String open = pop(), close = open.equals("(") ? ")" : open.equals("{") ? "}" : "]";
                try {
                    Node n = condition();
                    need(close);
                    return n;
                } catch (IllegalArgumentException ignore) {
                    p = before;
                }
            }
            Node l = expression(0);
            String relation = switch (pop()) {
                case "<" -> "lt";
                case "<=" -> "le";
                case ">" -> "gt";
                case ">=" -> "ge";
                case "=" -> "eq";
                case "!=" -> "ne";
                default -> throw error("Expected comparison");
            };
            return node(relation, l, expression(0));
        }

        Node cases() {
            List<Node> values = new ArrayList<>(), conditions = new ArrayList<>();
            while (true) {
                Node value = expression(0);
                need("&");
                if (take("ELSE")) {
                    if (values.isEmpty())
                        throw error("Expected at least one conditional branch");
                    take("ROW");
                    need("ENDCASES");
                    Node branches = node("branches_one", values.getLast(), conditions.getLast());
                    for (int i = values.size() - 2; i >= 0; i--)
                        branches = node("branches_more", values.get(i), conditions.get(i), branches);
                    return node("piecewise", branches, value);
                }
                take("IF");
                values.add(value);
                conditions.add(condition());
                need("ROW");
            }
        }
    }

    // Exact compatibility reader for historical fully-parenthesized output.
    private record ParseKey(Sort sort, int offset) {
    }

    private record Parsed(Node node, int end) {
    }

    private static final Pattern TEX_NUM = Pattern
            .compile("(?:0|[1-9][0-9]*)(?:\\.[0-9]+)?(?:\\\\times 10\\^\\{[+-]?(?:0|[1-9][0-9]*)\\})?");

    /**
     * Parser for the exact LaTeX dialect emitted by render, not arbitrary LaTeX.
     * Memoized, grammar-driven parsing. Expression recursion consumes a
     * leading delimiter; top-level equation parsing delegates to expressions.
     * A complete expression is checked first, so an equality inside a
     * piecewise condition is never confused with a top-level equation.
     */
    private static final class LegacyTexParser {
        final String input;
        final Map<ParseKey, Optional<Parsed>> memo = new HashMap<>();

        LegacyTexParser(String input) {
            this.input = input;
        }

        Node parse() {
            Parsed p = parse(E, 0);
            if (p == null || p.end() != input.length())
                p = parse(Q, 0);
            if (p == null || p.end() != input.length())
                throw new IllegalArgumentException("Not canonical codec LaTeX");
            if (!legacyRender(p.node()).equals(input))
                throw new IllegalArgumentException("Noncanonical LaTeX");
            return p.node();
        }

        Parsed parse(Sort s, int offset) {
            ParseKey key = new ParseKey(s, offset);
            Optional<Parsed> cached = memo.get(key);
            if (cached != null)
                return cached.orElse(null);
            for (Rule r : RULES.get(s)) {
                Parsed p = parseRule(r, offset);
                if (p != null) {
                    memo.put(key, Optional.of(p));
                    return p;
                }
            }
            memo.put(key, Optional.empty());
            return null;
        }

        Parsed parseRule(Rule r, int offset) {
            if (r.kind() == Kind.NUMBER) {
                Matcher matcher = TEX_NUM.matcher(input).region(offset, input.length());
                if (!matcher.lookingAt())
                    return null;
                String x = matcher.group().replace("\\times 10^{", "e").replace("}", "");
                return new Parsed(new Node(r, x, List.of()), matcher.end());
            }
            if (r.kind() == Kind.VARIABLE) {
                String start = "\\mathit{";
                if (!input.startsWith(start, offset))
                    return null;
                int end = input.indexOf('}', offset + start.length());
                if (end < 0)
                    return null;
                String value = input.substring(offset + start.length(), end).replace("\\_", "_");
                if (!VAR.matcher(value).matches() || RESERVED.contains(value))
                    return null;
                return new Parsed(new Node(r, value, List.of()), end + 1);
            }
            int pos = offset;
            List<Node> children = new ArrayList<>();
            for (int i = 0; i < r.parts().size(); i++) {
                String part = r.parts().get(i);
                if (!input.startsWith(part, pos))
                    return null;
                pos += part.length();
                if (i < r.children().size()) {
                    Parsed child = parse(r.children().get(i), pos);
                    if (child == null)
                        return null;
                    children.add(child.node());
                    pos = child.end();
                }
            }
            return new Parsed(new Node(r, null, children), pos);
        }
    }

    private static Node parseInput(String tex) {
        // Old canonical encodings take precedence only when the entire string
        // exactly matches the old serializer. This preserves historical
        // factorial-before-equals cases; new output disambiguates with spaces.
        try {
            return new LegacyTexParser(tex).parse();
        } catch (IllegalArgumentException ignored) {
            return new TexParser(tex).parse();
        }
    }

    /** Signed BigInteger -> nonnegative internal rank (ZigZag). */
    private static BigInteger toRank(BigInteger n) {
        Objects.requireNonNull(n, "n");
        return n.signum() < 0 ? n.negate().shiftLeft(1).subtract(ONE) : n.shiftLeft(1);
    }

    /** Nonnegative internal rank -> signed BigInteger. */
    private static BigInteger fromRank(BigInteger rank) {
        if (rank.signum() < 0)
            throw new IllegalArgumentException("Negative internal rank");
        BigInteger n = rank.shiftRight(1);
        return rank.testBit(0) ? n.add(ONE).negate() : n;
    }

    /**
     * Signed integer -> canonical raw LaTeX, with no math delimiters or rendering.
     */
    public static String encode(BigInteger n) {
        return render(new Codec().encode(toRank(n)));
    }

    /** Signed integer -> canonical equation in its independent rank space. */
    public static String encodeEquation(BigInteger n) {
        return render(new Codec().encode(toRank(n), Q));
    }

    /**
     * Canonical expression or equation -> signed integer in its respective space.
     */
    public static BigInteger decode(String tex) {
        return fromRank(new Codec().decode(parseInput(Objects.requireNonNull(tex, "tex"))));
    }

    /** Alias retained for the existing --rank command; returns the signed input. */
    public static BigInteger rankExact(String tex) {
        return decode(tex);
    }

    private static void check(boolean b, String message) {
        if (!b)
            throw new AssertionError(message);
    }

    private static Node node(String name, Node... children) {
        return new Node(Objects.requireNonNull(BY_NAME.get(name), name), null, List.of(children));
    }

    private static Node number(String s) {
        return new Node(NUMBER, s, List.of());
    }

    private static Node var(String s) {
        return new Node(VARIABLE, s, List.of());
    }

    private static void checkNode(Codec codec, Node n) {
        String tex = render(n);
        Node p = parseInput(tex);
        check(n.equals(p), "LaTeX round trip: " + tex);
        check(n.equals(parseInput(legacyRender(n))), "Legacy LaTeX round trip: " + legacyRender(n));
        BigInteger rank = codec.decode(n);
        check(codec.encode(rank, n.rule().sort()).equals(n), "Rank round trip: " + tex);
    }

    private static void selfTest() {
        Codec codec = new Codec();
        int tested = 0;
        // Independent lexical oracle: enumerate only tiny alphabets in the test.
        checkLex(codec.numbers, 4);
        checkLex(codec.variables, 2);
        for (BigInteger n = ZERO; n.compareTo(BigInteger.valueOf(20_000)) < 0; n = n.add(ONE)) {
            checkRoundTrip(codec, fromRank(n));
            tested++;
        }
        Random random = new Random(0x4c415445);
        for (int i = 0; i < 20_000; i++) {
            checkRoundTrip(codec, fromRank(new BigInteger(64, random)));
            tested++;
        }
        // Arbitrary precision values, including both sides of former IO limits.
        for (int bits : new int[] { 1, 2, 7, 31, 32, 62, 63, 64, 65, 127, 128, 129, 255, 256,
                511, 512, 1023, 1024, 2048, 4096 }) {
            BigInteger n = ONE.shiftLeft(bits);
            for (BigInteger v : List.of(n.subtract(ONE), n, n.add(ONE))) {
                checkRoundTrip(codec, v);
                tested++;
                checkRoundTrip(codec, v.negate());
                tested++;
            }
        }
        for (int bits : new int[] { 64, 128, 256, 512, 1024, 2048, 4096 }) {
            int samples = bits <= 1024 ? 32 : 4;
            for (int i = 0; i < samples; i++) {
                BigInteger n = new BigInteger(bits, random).setBit(bits - 1);
                checkRoundTrip(codec, n);
                tested++;
                checkRoundTrip(codec, n.negate());
                tested++;
            }
        }
        // Check size boundaries. Snapshot built: testing the next size can extend the
        // table.
        BigInteger boundary = ZERO;
        int maxSize = codec.built;
        for (int size = 1; size <= maxSize; size++) {
            boundary = boundary.add(codec.rootCount(E, size));
            if (boundary.signum() > 0 && (size <= 24 || (size & (size - 1)) == 0 || size == maxSize)) {
                checkRoundTrip(codec, fromRank(boundary.subtract(ONE)));
                checkRoundTrip(codec, fromRank(boundary));
                tested += 2;
            }
        }
        // Exercise each non-leaf expression production, including special functions.
        Node basic = number("7"), condition = node("lt", basic, number("8"));
        Node args = node("args_more", basic, node("args_one", var("x_2")));
        Node branches = node("branches_more", basic, condition,
                node("branches_one", number("2"), node("not", condition)));
        for (Rule r : RULES.get(E)) {
            if (r.kind() != Kind.FIXED)
                continue;
            List<Node> children = new ArrayList<>();
            for (Sort s : r.children())
                children.add(switch (s) {
                    case EXPR -> basic;
                    case CONDITION -> condition;
                    case ARGS -> args;
                    case BRANCHES -> branches;
                    case EQUATION -> throw new AssertionError("Unexpected nested equation");
                });
            checkNode(codec, new Node(r, null, children));
        }
        for (Rule r : RULES.get(C)) {
            List<Node> children = new ArrayList<>();
            for (Sort s : r.children())
                children.add(s == E ? basic : condition);
            Node c = new Node(r, null, children);
            checkNode(codec, node("piecewise", node("branches_one", basic, c), number("0")));
        }
        Node example = node("mul", number("2"), node("pow", var("x"),
                node("add", number("91"), node("mul", node("sqrt", number("78")), node("sin", number("13"))))));
        checkNode(codec, example);
        BigInteger exampleRank = decode(render(example));
        check(encode(exampleRank).equals(render(example)), "Public arbitrary-precision API");
        checkNode(codec, node("add", node("mul", number("114514"), node("pow", node("e"), number("2"))),
                node("mul", node("sin", number("987")), number("666"))));
        for (String s : new String[] { "0", "1", "10", "0.0", "12.340", "1e0", "1e+0", "1e-2", "0.12e+123" })
            checkNode(codec, node("sin", number(s)));
        for (String s : new String[] { "x", "A", "x_2", "variable", "aBc99", "G" })
            checkNode(codec, node("sin", var(s)));
        check(encode(ONE.negate()).equals("\\pi"), "Signed API: -1");
        check(encode(ONE).equals("\\varphi"), "Signed API: +1");
        check(decode(encode(ONE.negate())).equals(ONE.negate()), "Negative public expression round trip");
        for (String s : new String[] { "", "1", "\\sin()", "\\mathit{sin}", "\\frac{1}{2", "e+" })
            try {
                decode(s);
                throw new AssertionError("Invalid LaTeX accepted: " + s);
            } catch (IllegalArgumentException expected) {
            }
        testConventionalLatex(codec);
        testStructuredLatex();
        int equationTested = testEquations(codec);
        System.out.println("PASS: " + tested + " expression and " + equationTested +
                " equation BigInteger round trips; every fixed expression/condition rule; lexical, syntax and boundary checks.");
        System.out.println("Example signed code: " + fromRank(codec.decode(example)));
        System.out.println("Example LaTeX: " + render(example));
    }

    private static void testConventionalLatex(Codec codec) {
        Node euler = node("equation", node("add", node("pow", node("e"),
                node("mul", var("i"), node("pi"))), number("1")), number("0"));
        checkParsed(euler, "e^{i\\pi}+1=0", "e^{i \\pi} + 1 = 0",
                "\\left({e}^{\\left(\\mathit{i}\\cdot \\pi\\right)}+1\\right)=0");
        check(decode("e^{i\\pi}+1=0").equals(new BigInteger("6005843706929156322963")), "Euler numbering");
        checkParsed(node("mul", number("2"), node("pow", var("x"),
                node("add", number("91"), node("mul", node("sqrt", number("78")), node("sin", number("13")))))),
                "2x^{91+\\sqrt{78}\\sin(13)}");
        checkParsed(node("neg", node("pow", var("x"), number("2"))), "-x^2");
        checkParsed(node("pow", node("neg", var("x")), number("2")), "(-x)^2");
        checkParsed(node("add", var("a"), node("add", var("b"), var("c"))), "a+(b+c)");
        checkParsed(node("add", node("add", var("a"), var("b")), var("c")), "a+b+c");
        checkParsed(node("mul", var("a"), node("mul", var("b"), var("c"))), "a(bc)");
        checkParsed(node("pow", node("sin", var("x")), number("2")), "\\sin^2 x");
        checkParsed(node("sin", node("pow", var("x"), number("2"))), "\\sin x^2");
        checkParsed(node("div", number("1"), node("add", var("x"), number("1"))), "\\dfrac{1}{x+1}");
        checkParsed(node("root", number("5"), var("x")), "\\sqrt[5]{x}");
        checkParsed(node("cbrt", var("x")), "\\sqrt[3]{x}");
        checkParsed(node("log", number("2"), var("x")), "\\log_2 x");
        checkParsed(node("abs", node("sub", var("x"), number("1"))), "|x-1|", "\\left|x-1\\right|");
        checkParsed(node("mul", number("2"), node("abs", var("x"))), "2|x|");
        checkParsed(var("x_1"), "x_1", "x_{1}", "\\mathit{x\\_1}");
        checkParsed(node("mul", var("x"), var("y")), "xy", "x y", "x\\cdot y");
        checkParsed(var("xy"), "\\mathit{xy}");
        checkParsed(node("mul", var("alpha"), var("greek_beta")), "\\alpha\\beta");
        checkParsed(var("theta_1"), "\\theta_1", "\\theta_{1}");
        checkParsed(var("Greek"), "\\mathit{Greek}");
        checkParsed(node("sin", number("1e+2")), "\\sin(1\\times 10^{+2})", "\\sin(1e+2)");
        checkParsed(node("mul", number("2"), node("pow", number("10"), number("3"))), "2\\cdot 10^3");
        checkParsed(node("piecewise", node("branches_one", var("x"), node("gt", var("x"), number("0"))),
                node("neg", var("x"))), "\\begin{cases}x&x>0\\\\-x&\\text{otherwise}\\end{cases}");
        for (Node n : List.of(euler, node("mul", node("ln", var("a")), node("ln", var("b"))),
                node("pow", number("1e+2"), number("3")), node("root", number("3"), var("x")),
                node("postfix_factorial", node("pow", var("x"), number("2"))),
                node("polygamma", number("6"), number("5")), node("mul", var("x"), node("neg", var("x"))),
                node("add", node("mul", var("x"), node("neg", var("y"))), var("z"))))
            checkNode(codec, n);
    }

    private static void checkParsed(Node expected, String... variants) {
        for (String t : variants)
            check(expected.equals(new TexParser(t).parse()), "Conventional LaTeX AST: " + t);
        check(expected.equals(new TexParser(render(expected)).parse()), "Conventional output: " + render(expected));
    }

    private static void testStructuredLatex() {
        // Construct structures independently of rank distribution. Dense stress of
        // precedence and token boundaries, with every expression/condition rule.
        Random random = new Random(0x54524545);
        for (int i = 0; i < 5000; i++) {
            Node n = randomTree(random, i % 3 == 0 ? Q : E, 4);
            String modern = render(n), legacy = legacyRender(n);
            try {
                check(n.equals(new TexParser(modern).parse()), "Structured modern AST: " + modern);
                check(n.equals(parseInput(modern)), "Structured modern public AST: " + modern);
                check(n.equals(parseInput(legacy)), "Structured legacy AST: " + legacy);
            } catch (IllegalArgumentException ex) {
                throw new AssertionError("AST parse failed: modern=" + modern + "; legacy=" + legacy, ex);
            }
        }
        Node a = node("postfix_factorial", var("x"));
        checkParsed(node("equation", a, number("1")), "x! =1");
        checkParsed(node("double_factorial", var("x")), "x!!");
        checkParsed(node("postfix_factorial", a), "(x!)!");
        checkParsed(node("besseli", number("6"), number("5")), "\\mathrm{I}_{6}(5)");
        checkParsed(node("polylog", number("2"), var("x")), "\\operatorname{Li}_{2}(x)");
        checkParsed(node("lambertw", number("0"), var("x")), "\\mathrm{W}_{0}(x)");
        System.out.println("PASS: 5000 independently generated ASTs, modern and legacy LaTeX.");
    }

    private static Node randomTree(Random random, Sort sort, int depth) {
        if (sort == E && depth <= 0) {
            return switch (random.nextInt(3)) {
                case 0 -> number(List.of("0", "1", "2", "10", "12.340", "1e+02".replace("+02", "+2"),
                        "0.0", "9e-1", "1e0", "1e+0").get(random.nextInt(10)));
                case 1 -> var(List.of("x", "i", "G", "E", "x_01", "x_1e02", "x_e", "e_2", "xy", "x__2", "Q_abc",
                        "alpha", "theta_1", "greek_beta", "greek_beta_2").get(random.nextInt(15)));
                default -> node(List.of("e", "pi", "phi", "euler_gamma", "catalan").get(random.nextInt(5)));
            };
        }
        if (sort == C && depth <= 0)
            return node("eq", randomTree(random, E, 0), randomTree(random, E, 0));
        if (sort == A && depth <= 0)
            return node("args_one", randomTree(random, E, 0));
        if (sort == B && depth <= 0)
            return node("branches_one", randomTree(random, E, 0), randomTree(random, C, 0));
        List<Rule> rules = RULES.get(sort);
        Rule r = rules.get(random.nextInt(rules.size()));
        if (r.kind() != Kind.FIXED)
            return randomTree(random, E, 0);
        List<Node> children = new ArrayList<>();
        for (Sort child : r.children())
            children.add(randomTree(random, child, depth - 1));
        return new Node(r, null, children);
    }

    private static int testEquations(Codec codec) {
        int tested = 0;
        // Freeze observed version-1 expression mappings.
        String[][] legacy = {
                { "0", "e" }, { "12", "\\mathit{H}" }, { "314", "\\left(2-3\\right)" },
                { "512", "\\left(0\\cdot 6\\right)" }, { "999", "{2}^{\\gamma}" },
                { "114514", "\\left(3+\\ln\\left(6\\right)\\right)" },
                { "917813", "{6}^{{G}^{1}}" },
                { "31415926", "\\log_{\\operatorname{polygamma}\\left(6,5\\right)}\\left(86\\right)" }
        };
        for (String[] pair : legacy) {
            BigInteger n = new BigInteger(pair[0]);
            check(legacyRender(codec.encode(n)).equals(pair[1]), "Changed expression mapping: " + n);
            check(decode(pair[1]).equals(fromRank(n)), "Changed internal expression ranking: " + n);
        }
        // Numeric leaves are legal on both sides, but a numeric root is not.
        check(encodeEquation(ZERO).equals("0=0"), "First equation");
        for (int i = 0; i < 20_000; i++) {
            checkEquationRoundTrip(codec, fromRank(BigInteger.valueOf(i)));
            tested++;
        }
        Random random = new Random(0x45515541);
        int equalSize = 0, nearSize = 0;
        for (int i = 0; i < 20_000; i++) {
            BigInteger n = fromRank(new BigInteger(64, random));
            Node equation = checkEquationRoundTrip(codec, n);
            tested++;
            int diff = Math.abs(treeSize(equation.children().get(0)) - treeSize(equation.children().get(1)));
            if (diff == 0)
                equalSize++;
            if (diff <= 1)
                nearSize++;
        }
        System.out.println(
                "Equation balance (20000 random 64-bit ranks): equal=" + equalSize + ", difference <= 1=" + nearSize);
        for (int bits : new int[] { 1, 2, 7, 31, 32, 63, 64, 127, 128, 256, 512, 1024, 2048, 4096 }) {
            BigInteger n = ONE.shiftLeft(bits);
            for (BigInteger v : List.of(n.subtract(ONE), n, n.add(ONE),
                    new BigInteger(bits, random).setBit(bits - 1))) {
                checkEquationRoundTrip(codec, v);
                tested++;
                checkEquationRoundTrip(codec, v.negate());
                tested++;
            }
        }
        BigInteger boundary = ZERO;
        int maxSize = codec.built;
        for (int size = 1; size <= maxSize; size++) {
            boundary = boundary.add(codec.rootCount(Q, size));
            if (boundary.signum() > 0 && (size <= 24 || (size & (size - 1)) == 0 || size == maxSize)) {
                checkEquationRoundTrip(codec, fromRank(boundary.subtract(ONE)));
                checkEquationRoundTrip(codec, fromRank(boundary));
                tested += 2;
            }
        }
        // Nested equality conditions must not affect root type detection.
        Node nested = node("piecewise", node("branches_one", number("2"),
                node("eq", var("x"), number("5"))), number("3"));
        checkNode(codec, nested);
        checkNode(codec, node("equation", nested, node("pow", var("x"), number("2"))));
        checkNode(codec, node("equation", number("0"), number("0")));
        checkNode(codec, node("equation", number("2"), node("neg", number("3"))));
        checkNode(codec, node("equation", node("add", number("1"), number("2")), number("3")));
        checkNode(codec, node("equation", node("ln", node("neg", number("1"))), node("div", number("1"), number("0"))));
        for (String invalid : List.of("=0", "0=", "0=0=0", "0<1", "0=1+", "0=1}")) {
            try {
                decode(invalid);
                throw new AssertionError("Invalid equation accepted: " + invalid);
            } catch (IllegalArgumentException expected) {
            }
        }
        check(decode(encodeEquation(ONE.negate())).equals(ONE.negate()), "Negative public equation round trip");
        // Independent shell/ordering oracle for tiny sides. Includes every
        // possible size split and verifies mirror order, not only round trips.
        for (int m = 1; m <= 3; m++) {
            codec.ensure(m);
            BigInteger prev = codec.exprPrefix.get(m - 1), prefix = codec.exprPrefix.get(m);
            check(codec.rootCount(Q, m).equals(prefix.pow(2).subtract(prev.pow(2))), "Equation shell size");
            BigInteger base = prev.pow(2), tm = codec.count(E, m), same = tm.pow(2);
            Node lastBalanced = codec.encode(base.add(same).subtract(ONE), Q);
            check(treeSize(lastBalanced.children().get(0)) == m && treeSize(lastBalanced.children().get(1)) == m,
                    "Balanced block");
            BigInteger offset = base.add(same);
            for (int k = m - 1; k >= 1; k--) {
                Node a = codec.encode(offset, Q), b = codec.encode(offset.add(ONE), Q);
                check(treeSize(a.children().get(0)) == m && treeSize(a.children().get(1)) == k, "Unbalanced block");
                check(a.children().get(0).equals(b.children().get(1)) &&
                        a.children().get(1).equals(b.children().get(0)), "Mirror ordering");
                offset = offset.add(tm.multiply(codec.count(E, k)).shiftLeft(1));
            }
            check(offset.equals(prefix.pow(2)), "Shell partition");
        }
        // Arbitrarily unbalanced equations remain in the space.
        checkNode(codec, node("equation", number("0"), node("sin", node("cos", node("ln", number("123456789"))))));
        return tested;
    }

    private static int treeSize(Node n) {
        if (n.rule().kind() == Kind.NUMBER)
            return n.literal().length();
        if (n.rule().kind() == Kind.VARIABLE)
            return Math.multiplyExact(n.literal().length(), 2);
        int size = n.rule().weight();
        for (Node child : n.children())
            size = Math.addExact(size, treeSize(child));
        return size;
    }

    private static Node checkEquationRoundTrip(Codec codec, BigInteger n) {
        Node equation = codec.encode(toRank(n), Q);
        String tex = render(equation);
        Node restored = parseInput(tex);
        check(restored.rule().sort() == Q, "Incorrect equation root: " + tex);
        check(equation.equals(restored), "Equation LaTeX round trip failed: " + n + " -> " + tex);
        check(fromRank(codec.decode(restored)).equals(n), "Equation rank round trip failed: " + n);
        return equation;
    }

    private static void checkLex(Lex lex, int maxLength) {
        for (int len = 1; len <= maxLength; len++) {
            List<String> oracle = new ArrayList<>();
            enumerateLex(lex, "", len, oracle);
            check(lex.count(len).equals(BigInteger.valueOf(oracle.size())), "Lexical count");
            for (int i = 0; i < oracle.size(); i++) {
                BigInteger rank = BigInteger.valueOf(i);
                String expected = oracle.get(i);
                check(lex.rank(expected).equals(rank), "Lexical rank: " + expected);
                check(lex.unrank(len, rank).equals(expected), "Lexical unrank: " + expected);
            }
        }
    }

    private static void enumerateLex(Lex lex, String prefix, int remaining, List<String> oracle) {
        if (remaining == 0) {
            if ((lex.variable ? VAR : NUM).matcher(prefix).matches() &&
                    (!lex.variable || !RESERVED.contains(prefix)))
                oracle.add(prefix);
            return;
        }
        for (char c : lex.alphabet().toCharArray())
            enumerateLex(lex, prefix + c, remaining - 1, oracle);
    }

    private static boolean containsLiteral(Node n, String literal) {
        if (n.rule() == NUMBER && literal.equals(n.literal()))
            return true;
        for (Node c : n.children())
            if (containsLiteral(c, literal))
                return true;
        return false;
    }

    private static void checkRoundTrip(Codec codec, BigInteger n) {
        Node expr = codec.encode(toRank(n));
        String tex = render(expr);
        Node restored = parseInput(tex);
        check(expr.equals(restored), "LaTeX round trip failed: " + n + " -> " + tex);
        check(!containsLiteral(expr, n.toString()), "Input appears as a decimal literal: " + n);
        check(fromRank(codec.decode(restored)).equals(n), "Rank round trip failed: " + n);
    }

    public static void main(String[] args) throws IOException {
        try {
            if (args.length == 1 && args[0].equals("--self-test")) {
                selfTest();
                return;
            }
            if (args.length == 1 && args[0].equals("--help")) {
                System.out.println("java Main.java --express <integer>");
                System.out.println("java Main.java --equals <integer>");
                System.out.println("java Main.java --decode '<LaTeX>'");
                System.out.println("java Main.java --self-test");
                System.out.println("--decode (alias --rank) detects expressions and equations; also accepts stdin.");
                return;
            }
            if (args.length >= 1 && (args[0].equals("--decode") || args[0].equals("--rank"))) {
                if (args.length > 2)
                    throw new IllegalArgumentException("Expected one LaTeX expression");
                String tex = args.length == 2 ? args[1]
                        : new BufferedReader(new InputStreamReader(System.in)).readLine();
                if (tex == null)
                    throw new IllegalArgumentException("Missing LaTeX input");
                if (args[0].equals("--decode"))
                    System.out.println(decode(tex));
                else
                    System.out.println(rankExact(tex));
                return;
            }
            if (args.length != 2)
                throw new IllegalArgumentException("Expected --express <n> or --equals <n>; see --help");
            BigInteger n = new BigInteger(args[1].strip());
            switch (args[0]) {
                case "--express" -> System.out.println(encode(n));
                case "--equals" -> System.out.println(encodeEquation(n));
                default -> throw new IllegalArgumentException("Unknown option: " + args[0] + "; see --help");
            }
        } catch (IllegalArgumentException | ArithmeticException e) {
            System.err.println("Error: " + e.getMessage());
            System.exit(2);
        }
    }
}
