import java.io.*;
import java.math.BigInteger;
import java.nio.file.*;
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
public final class ExpressionCodecV1 {
    private ExpressionCodecV1() {
    }

    private static final BigInteger ZERO = BigInteger.ZERO, ONE = BigInteger.ONE;

    private enum Sort {
        EXPR, CONDITION, ARGS, BRANCHES, EQUATION
    }

    private enum Kind {
        FIXED, NUMBER, VARIABLE
    }

    private record Rule(String name, Sort sort, Kind kind, int weight,
            List<Sort> children, List<String> parts, List<String> modern, String profile, String syntax, int binding) {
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
    private static final Map<String, String> CALL_ALIASES = new HashMap<>();
    private static final Map<String, String> CONSTANTS = new HashMap<>();
    private static final Map<String, String> INFIX_COMMANDS = new HashMap<>();
    private static final Map<String, String> GREEK_VARIABLES = new HashMap<>();
    private static final Map<String, String> GREEK_LATEX = new HashMap<>();
    private static final String LP = "\\left(", RP = "\\right)";
    private static final Pattern NUM = Pattern.compile("(?:0|[1-9][0-9]*)(?:\\.[0-9]+)?(?:e[+-]?(?:0|[1-9][0-9]*))?");
    private static final Pattern VAR = Pattern.compile("[A-Za-z][A-Za-z0-9_]*");
    private static final Rule NUMBER, VARIABLE;
    static {
        for (Sort sort : Sort.values())
            RULES.put(sort, new ArrayList<>());
        Path path = Path.of(System.getProperty("expressioncodec.grammar", "ExpressionCodec.v1.grammar.txt"));
        try {
            loadGrammar(Files.readAllLines(path));
        } catch (IOException | IllegalArgumentException e) {
            throw new IllegalStateException("Cannot load " + path + ": " + e.getMessage(), e);
        }
        NUMBER = BY_NAME.get("number");
        VARIABLE = BY_NAME.get("variable");
    }

    private static Sort grammarSort(char letter) {
        int index = "ECABQ".indexOf(letter);
        require(index >= 0, "Unknown sort: " + letter);
        return Sort.values()[index];
    }

    private static void require(boolean valid, String message) {
        if (!valid)
            throw new IllegalArgumentException(message);
    }

    private static void bind(Map<String, String> map, String key, String name) {
        require(!key.isEmpty() && map.putIfAbsent(key, name) == null, "Duplicate or empty spelling: " + key);
    }

    private static List<String> template(String text, int arity) {
        List<String> parts = List.of(text.split("@", -1));
        require(parts.size() == arity + 1, "Wrong number of template slots");
        return parts;
    }

    private static void loadGrammar(List<String> lines) {
        boolean header = false;
        for (int i = 0; i < lines.size(); i++) {
            String line = lines.get(i);
            if (i == 0 && line.startsWith("\uFEFF"))
                line = line.substring(1);
            if (line.isBlank() || line.stripLeading().startsWith("#"))
                continue;
            try {
                String[] f = line.split("\t", -1);
                if (!header) {
                    require(line.equals("grammar\t1"), "Expected grammar version 1");
                    header = true;
                } else if (f[0].equals("greek")) {
                    require(f.length == 3 && f[1].matches("[A-Za-z]+") && VAR.matcher(f[2]).matches(),
                            "Invalid variable spelling");
                    bind(GREEK_VARIABLES, f[1], f[2]);
                    bind(GREEK_LATEX, f[2], "\\" + f[1]);
                } else if (f[0].equals("reserve")) {
                    require(f.length == 2 && VAR.matcher(f[1]).matches() && RESERVED.add(f[1]),
                            "Invalid or duplicate reserved identifier");
                } else {
                    loadRule(f);
                }
            } catch (IllegalArgumentException e) {
                throw new IllegalArgumentException("Line " + (i + 1) + ": " + e.getMessage(), e);
            }
        }
        require(header && BY_NAME.containsKey("number") && BY_NAME.containsKey("variable") && RULES.get(Q).size() == 1,
                "Missing number, variable, or equation");
        for (String name : GREEK_LATEX.keySet())
            require(!RESERVED.contains(name), "Reserved variable spelling: " + name);
        CONSTANTS.forEach((spelling, name) -> checkSpelling(spelling, "K:" + name));
        GREEK_VARIABLES.forEach((spelling, name) -> checkSpelling("\\" + spelling, "V:" + name));
        INFIX_COMMANDS.forEach((spelling, name) -> {
            require(!CALL_ALIASES.containsKey(spelling), "Conflicting infix command: " + spelling);
            checkSpelling("\\" + spelling, "INFIX:" + name);
        });
        CALL_ALIASES.forEach((spelling, name) ->
                checkSpelling("\\operatorname{" + spelling.replace("_", "\\_") + "}", "F:" + name));
        if (BY_NAME.values().stream().anyMatch(r -> r.syntax().equals("variadic"))) {
            requireProduction("args_one", A, E);
            requireProduction("args_more", A, E, A);
        }
        if (BY_NAME.containsKey("piecewise")) {
            requireProduction("branches_one", B, E, C);
            requireProduction("branches_more", B, E, C, B);
        }
        EnumSet<Sort> productive = EnumSet.noneOf(Sort.class);
        for (boolean changed = true; changed;) {
            changed = false;
            for (Rule r : BY_NAME.values())
                if (productive.containsAll(r.children()))
                    changed |= productive.add(r.sort());
        }
        for (Rule r : BY_NAME.values())
            require(productive.containsAll(r.children()), "Unproductive rule: " + r.name());
    }

    private static void checkSpelling(String spelling, String expected) {
        List<Token> tokens = new TexLexer(spelling).lex();
        require(tokens.size() == 2 && tokens.getFirst().text().equals(expected), "Conflicting spelling: " + spelling);
    }

    private static void requireProduction(String name, Sort sort, Sort... children) {
        Rule rule = BY_NAME.get(name);
        require(rule != null && rule.sort() == sort && rule.children().equals(List.of(children)),
                "Missing or invalid production: " + name);
    }

    private static final String CONSTANT_SPELLING = "\\\\[A-Za-z]+|[\u0080-\uD7FF\uE000-\uFFFF]|[A-Za-z]";

    private static void loadRule(String[] f) {
        require((f.length == 8 || f.length == 9) && f[0].length() == 1 && f[1].matches("[a-z][a-z0-9_]*")
                && f[2].matches("0|[1-9][0-9]*"), "Invalid rule columns");
        Sort sort = grammarSort(f[0].charAt(0));
        String name = f[1], syntax = f[3];
        int binding = 0;
        if (syntax.matches("infix:[1-9][0-9]?")) {
            binding = Integer.parseInt(syntax.substring(6));
            syntax = "infix";
        }
        int weight = Integer.parseInt(f[2]);
        List<Sort> children = f[5].equals("-") ? List.of() : f[5].chars().mapToObj(c -> grammarSort((char) c)).toList();
        Kind kind = switch (syntax) {
            case "number" -> Kind.NUMBER;
            case "variable" -> Kind.VARIABLE;
            case "structural", "constant", "call", "variadic", "infix" -> Kind.FIXED;
            default -> throw new IllegalArgumentException("Unknown syntax: " + syntax);
        };
        require(f[4].equals("-") || f[4].equals("reserved"), "Unknown rule flag");
        require(!children.contains(Q) && (sort == Q) == name.equals("equation")
                && (sort != Q || children.equals(List.of(E, E))), "Equation must be a top-level pair");
        require(kind == Kind.FIXED ? weight > 0 && !Set.of("number", "variable").contains(name)
                : weight == 0 && sort == E && name.equals(syntax) && children.isEmpty() && f[6].equals("-")
                && f[7].equals("-") && f[4].equals("-"), "Invalid literal or production weight");
        require(switch (syntax) {
            case "constant" -> sort == E && children.isEmpty();
            case "call" -> sort == E && !children.isEmpty() && children.stream().allMatch(s -> s == E);
            case "variadic" -> sort == E && children.equals(List.of(A));
            case "infix" -> sort == E && children.equals(List.of(E, E)) && binding >= 1 && binding <= 29;
            default -> true;
        }, "Invalid children for " + syntax);
        List<String> parts = kind == Kind.FIXED ? template(f[6], children.size()) : List.of();
        String profile = f[7].startsWith("!") ? f[7].substring(1) : "";
        if (f[7].startsWith("!")) {
            int arity = switch (profile) {
                case "positive", "negative", "factorial", "double-factorial" -> 1;
                case "add", "sub", "product", "power", "equality", "radical" -> 2;
                default -> -1;
            };
            require(arity == children.size() && children.stream().allMatch(s -> s == E),
                    "Invalid render profile: " + profile);
        }
        List<String> modern = profile.isEmpty() && !f[7].equals("-") ? template(f[7], children.size()) : parts;
        if (syntax.equals("infix")) {
            String operator = modern.get(1).strip();
            require(f.length == 8 && profile.isEmpty() && modern.getFirst().isEmpty() && modern.getLast().isEmpty()
                    && operator.matches("\\\\[A-Za-z]+"), "Expected infix template @\\command @");
            bind(INFIX_COMMANDS, operator.substring(1), name);
        }
        Rule rule = new Rule(name, sort, kind, weight, children, parts, modern, profile, syntax, binding);
        require(BY_NAME.putIfAbsent(name, rule) == null, "Duplicate rule: " + name);
        RULES.get(sort).add(rule);
        if (f[4].equals("reserved"))
            require(RESERVED.add(name), "Duplicate reserved identifier: " + name);
        if (syntax.equals("constant")) {
            require(f[6].matches(CONSTANT_SPELLING) && f[7].equals("-"), "Invalid constant spelling");
            bind(CONSTANTS, f[6], name);
        }
        Map<String, String> aliases = switch (syntax) {
            case "call", "variadic" -> CALL_ALIASES;
            case "constant" -> CONSTANTS;
            default -> null;
        };
        if (aliases == CALL_ALIASES)
            bind(aliases, name, name);
        if (f.length == 9) {
            require(aliases != null, "Aliases require a constant or call");
            for (String alias : f[8].split(",", -1)) {
                require(alias.matches(aliases == CONSTANTS ? CONSTANT_SPELLING : "[A-Za-z][A-Za-z0-9_]*"),
                        "Invalid alias: " + alias);
                bind(aliases, alias, name);
            }
        }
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

    private static final int ADD = 10, MUL = 20, UNARY = 30, POW = 40, POSTFIX = 50, ATOM = 60;

    /** Minimal grouping, but never discard information about association. */
    private static int precedence(Node n) {
        if (n.rule().binding() != 0)
            return n.rule().binding();
        return switch (n.rule().profile()) {
            case "add", "sub" -> ADD;
            case "product" -> MUL;
            case "positive", "negative" -> UNARY;
            case "power" -> POW;
            case "factorial", "double-factorial" -> POSTFIX;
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
        if (n.rule().profile().endsWith("factorial") ||
                n.rule() == NUMBER && n.literal().contains("e"))
            return parens(render(n));
        return at(n, POSTFIX);
    }

    private static String additiveRight(Node n) {
        String profile = n.rule().profile();
        return profile.equals("positive") || profile.equals("negative") ? parens(render(n)) : at(n, ADD + 1);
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
            if (v.length() == 1 && !CONSTANTS.containsKey(v))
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
        if (r.binding() != 0)
            return at(c.getFirst(), r.binding()) + " " + r.modern().get(1).strip() + " "
                    + at(c.get(1), r.binding() + 1);
        return switch (r.profile()) {
            case "add" -> at(c.get(0), ADD) + "+" + additiveRight(c.get(1));
            case "sub" -> at(c.get(0), ADD) + "-" + additiveRight(c.get(1));
            case "product" -> product(c.get(0), c.get(1));
            case "power" -> {
                Node base = c.getFirst();
                String b = at(base, POW + 1);
                if (base.rule() == NUMBER && base.literal().contains("e"))
                    b = parens(b);
                yield b + "^{" + render(c.get(1)) + "}";
            }
            case "positive" -> "+" + at(c.getFirst(), UNARY);
            case "negative" -> "-" + at(c.getFirst(), UNARY);
            case "factorial" -> factorialBase(c.getFirst()) + "!";
            case "double-factorial" -> factorialBase(c.getFirst()) + "!!";
            case "equality" -> {
                String left = render(c.getFirst());
                String both = left + (left.endsWith("!") ? " =" : "=") + render(c.get(1));
                yield r.sort() == Q ? both : parens(both);
            }
            case "radical" -> {
                // cbrt and root(3,x) are distinct AST rules.
                if (c.getFirst().rule() == NUMBER && c.getFirst().literal().equals("3"))
                    yield "\\operatorname{root}" + parens(render(c.getFirst()) + "," + render(c.get(1)));
                yield "\\sqrt[" + render(c.getFirst()) + "]{" + render(c.get(1)) + "}";
            }
            default -> {
                StringBuilder out = new StringBuilder(r.modern().getFirst());
                for (int i = 0; i < c.size(); i++)
                    out.append(render(c.get(i))).append(r.modern().get(i + 1));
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
                        case "psi" -> emit("PSI", start);
                        case "frac", "dfrac", "tfrac" -> emit("FRAC", start);
                        case "binom", "dbinom", "tbinom" -> emit("BINOM", start);
                        case "sqrt" -> emit("SQRT", start);
                        case "log" -> emit("LOG", start);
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
                            else if (!cmd.equals("mathit") && CONSTANTS.containsKey(name))
                                emit("K:" + CONSTANTS.get(name), start);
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
                            if (CONSTANTS.containsKey("\\" + cmd))
                                emit("K:" + CONSTANTS.get("\\" + cmd), start);
                            else if (GREEK_VARIABLES.containsKey(cmd))
                                emit("V:" + GREEK_VARIABLES.get(cmd), start);
                            else if (INFIX_COMMANDS.containsKey(cmd))
                                emit("INFIX:" + INFIX_COMMANDS.get(cmd), start);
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
                    String constant = CONSTANTS.get(String.valueOf(c));
                    emit(constant == null ? "V:" + c : "K:" + constant, start);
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
                    case '∧' -> "AND";
                    case '∨' -> "OR";
                    case '¬' -> "NOT";
                    default -> CONSTANTS.containsKey(String.valueOf(c)) ? "K:" + CONSTANTS.get(String.valueOf(c))
                            : String.valueOf(c);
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
        return CALL_ALIASES.getOrDefault(name, name);
    }

    private static boolean isCallable(String name) {
        Rule r = BY_NAME.get(name);
        return r != null && (r.syntax().equals("call") || r.syntax().equals("variadic"));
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
                if (t.startsWith("INFIX:")) {
                    op = t.substring(6);
                    prec = BY_NAME.get(op).binding();
                } else if (t.equals("+") || t.equals("-")) {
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
            String letter = constantLetter(t);
            if (t.startsWith("N:") || t.startsWith("V:"))
                b.append(t.substring(2));
            else if (letter != null)
                b.append(letter);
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
                    String letter = constantLetter(t);
                    if (letter != null)
                        return variable(letter + "_" + subscript());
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
            if (r.syntax().equals("variadic")) {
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
            memo.put(key, Optional.empty());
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
        Rule rule = BY_NAME.get(name);
        require(rule != null && rule.children().size() == children.length, "Unavailable production: " + name);
        for (int i = 0; i < children.length; i++)
            require(rule.children().get(i) == children[i].rule().sort(), "Unexpected child sort: " + name);
        return new Node(rule, null, List.of(children));
    }

    private static String constantLetter(String token) {
        if (!token.startsWith("K:"))
            return null;
        String spelling = BY_NAME.get(token.substring(2)).parts().getFirst();
        return spelling.matches("[A-Za-z]") ? spelling : null;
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
