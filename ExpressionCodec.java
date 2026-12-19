import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;
import java.util.function.UnaryOperator;
import java.util.regex.Pattern;

public final class ExpressionCodec {
    private static final BigInteger ZERO = BigInteger.ZERO, ONE = BigInteger.ONE;
    private static final int MAX_SIZE = 512, MAX_CELLS = 256;
    private static final int MAX_TEXT = 120, TEXT_WEIGHT = 4;
    private static final String TEXT_TOKEN = "\0text:", TEXT_ESCAPES = "{}$%#&_";
    private static final Map<Character, String> TEXT_MACROS = Map.of(
            '\\', "\\textbackslash{}", '^', "\\textasciicircum{}", '~', "\\textasciitilde{}");
    private static final List<Range> TEXT_RANGES = textRanges();
    private static final BigInteger TEXT_RADIX = BigInteger.valueOf(TEXT_RANGES.stream().mapToInt(Range::width).sum());
    private static final String LETTERS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz", DIGITS = "0123456789";
    private static final Pattern NUMBER = Pattern.compile("[0-9]+(?:\\.[0-9]+)?(?:[eE][+-]?[0-9]+)?");
    private static final Pattern NAME = Pattern.compile("[A-Za-z][A-Za-z0-9]*");
    private static final Pattern TOKEN = Pattern.compile("\\\\(?:[A-Za-z]+|[\\s\\S])|" + NUMBER + "|" + NAME + "|[^\\s]",
            Pattern.UNICODE_CHARACTER_CLASS);
    private static final Pattern SLOT = Pattern.compile("@([a-z][a-z0-9]*)");
    private static final Pattern COMMAND = Pattern.compile("\\\\(?:[A-Za-z]+|[\\s\\S])");
    private static final Set<String> IGNORED = Set.of("\\left", "\\right", "\\big", "\\Big", "\\bigl", "\\bigr", "\\Bigl",
            "\\Bigr", "\\bigg", "\\Bigg", "\\biggl", "\\biggr", "\\Biggl", "\\Biggr", "\\displaystyle", "\\textstyle",
            "\\,", "\\;", "\\:", "\\!", "\\quad", "\\qquad", "\\ ");

    private static void require(boolean ok, String message) {
        if (!ok) throw new IllegalArgumentException(message);
    }

    private record Range(int lo, int hi) {
        int width() { return hi - lo + 1; }
    }

    private static List<Range> textRanges() {
        var ranges = new ArrayList<>(List.of(new Range(0x20, 0x7e), new Range(0xa0, 0x2027),
                new Range(0x202a, 0xd7ff), new Range(0xe000, 0xfdcf), new Range(0xfdf0, 0xfffd)));
        for (int plane = 1; plane <= 16; plane++) ranges.add(new Range(plane << 16, (plane << 16) + 0xfffd));
        return List.copyOf(ranges);
    }

    private static int textDigit(int cp) {
        int offset = 0;
        for (Range r : TEXT_RANGES) {
            if (cp < r.lo()) break;
            if (cp <= r.hi()) return offset + cp - r.lo();
            offset += r.width();
        }
        throw new IllegalArgumentException("Unsupported character in \\text");
    }

    private static int textChar(int digit) {
        for (Range r : TEXT_RANGES) {
            if (digit < r.width()) return r.lo() + digit;
            digit -= r.width();
        }
        throw new IllegalArgumentException("Invalid text index");
    }

    private record TextGroup(String value, int end) {}
    private static TextGroup readText(String source, int start) {
        var value = new StringBuilder();
        int length = 0;
        for (int i = start; i < source.length();) {
            if (source.charAt(i) == '}') return new TextGroup(value.toString(), i + 1);
            int c = -1;
            if (source.charAt(i) == '\\') {
                for (var macro : TEXT_MACROS.entrySet()) if (source.startsWith(macro.getValue(), i)) {
                    c = macro.getKey();
                    i += macro.getValue().length();
                    break;
                }
                if (c < 0 && i + 1 < source.length() && (TEXT_ESCAPES + "\\^~ ").indexOf(source.charAt(i + 1)) >= 0) {
                    c = source.charAt(i + 1);
                    i += 2;
                }
            }
            if (c < 0) {
                require(source.charAt(i) != '{', "Escape literal braces in \\text");
                c = source.codePointAt(i);
                i += Character.charCount(c);
            }
            textDigit(c);
            require(++length <= MAX_TEXT, "Text length limit exceeded");
            value.appendCodePoint(c);
        }
        throw new IllegalArgumentException("Unclosed \\text group");
    }

    private static void appendMath(List<String> out, String chunk, UnaryOperator<String> normalize, boolean preserveScalable) {
        TOKEN.matcher(normalize == null ? chunk : normalize.apply(chunk)).results().map(m -> m.group())
                .filter(t -> !IGNORED.contains(t) || preserveScalable && (t.equals("\\left") || t.equals("\\right")))
                .forEach(out::add);
    }

    // Keep text payloads outside math normalization and whitespace handling.
    private static List<String> tokens(String s, boolean textLiterals, UnaryOperator<String> normalize) {
        return tokens(s, textLiterals, normalize, false);
    }

    private static List<String> tokens(String s, boolean textLiterals, UnaryOperator<String> normalize, boolean preserveScalable) {
        var out = new ArrayList<String>();
        if (!textLiterals) {
            appendMath(out, s, normalize, preserveScalable);
            return out;
        }
        var scan = COMMAND.matcher(s);
        int start = 0;
        while (scan.find()) {
            if (!scan.group().equals("\\text")) continue;
            int open = scan.end();
            while (open < s.length() && " \t\r\n".indexOf(s.charAt(open)) >= 0) open++;
            if (open == s.length() || s.charAt(open) != '{' || normalize == null && open + 1 == s.length()) continue;
            TextGroup group = readText(s, open + 1);
            appendMath(out, s.substring(start, scan.start()), normalize, preserveScalable);
            Collections.addAll(out, "\\text", "{", TEXT_TOKEN + group.value(), "}");
            start = group.end();
            scan.region(start, s.length());
        }
        appendMath(out, s.substring(start), normalize, preserveScalable);
        return out;
    }

    private static String escapeText(String value) {
        var tex = new StringBuilder();
        value.codePoints().forEach(cp -> {
            String macro = cp <= Character.MAX_VALUE ? TEXT_MACROS.get((char) cp) : null;
            if (macro != null) tex.append(macro);
            else {
                if (TEXT_ESCAPES.indexOf(cp) >= 0) tex.append('\\');
                tex.appendCodePoint(cp);
            }
        });
        return tex.toString();
    }

    private static List<String> parts(String source, boolean textLiterals) {
        var out = new ArrayList<String>();
        var m = SLOT.matcher(source);
        int end = 0;
        while (m.find()) {
            out.addAll(tokens(source.substring(end, m.start()), textLiterals, null));
            out.add(m.group());
            end = m.end();
        }
        out.addAll(tokens(source.substring(end), textLiterals, null));
        return out;
    }

    private record Field(String name, String sort) {}
    private record Fence(int min, String separator) {}
    private static final class Rule {
        final String id, sort, pattern, emit;
        final int weight, prec;
        final boolean right;
        final List<Field> fields;
        final List<List<String>> spellings = new ArrayList<>();
        final Map<String, Fence> fences = new HashMap<>();
        List<String> output = List.of();
        int binding = -1;
        String kind;
        Rule outer, inner;

        Rule(String id, String sort, String weight, String mode, String children, String pattern, String emit) {
            String[] m = mode.split(":", -1);
            this.id = id; this.sort = sort; this.kind = m[0];
            require(id.matches("[a-z][a-z0-9_.]*") && sort.matches("[A-Z][A-Za-z0-9]*") && weight.matches("[1-9][0-9]*")
                    && Set.of("atom", "led", "lift", "name", "number", "text", "grid", "list").contains(kind)
                    && m.length <= 3, "Invalid rule " + id);
            this.weight = Integer.parseInt(weight);
            this.prec = m.length > 1 ? Integer.parseInt(m[1]) : 0;
            this.right = m.length > 2 && m[2].equals("right");
            require(this.weight <= 64 && prec >= 0 && prec <= 100 && (m.length < 3 || right || m[2].equals("left")), "Invalid rule " + id);
            var fields = new ArrayList<Field>();
            var names = new HashSet<String>();
            if (!children.equals("-")) for (String f : children.split(",", -1)) {
                String[] p = f.split(":", -1);
                require(p.length == 2 && p[0].matches("[a-z][a-z0-9]*") && names.add(p[0]), "Invalid fields for " + id);
                fields.add(new Field(p[0], p[1]));
            }
            this.fields = List.copyOf(fields);
            this.pattern = pattern; this.emit = emit == null ? pattern : emit;
        }

        List<String> sorts() { return fields.stream().map(Field::sort).toList(); }
        String source() { return fields.getFirst().sort(); }
        boolean literal() { return kind.equals("name") || kind.equals("number") || kind.equals("text"); }
        int field(String name) {
            for (int i = 0; i < fields.size(); i++) if (fields.get(i).name().equals(name)) return i;
            return -1;
        }
    }

    private record Node(Rule rule, List<Node> children, String value, int rows, int cols) {
        Node(Rule rule, List<Node> children) { this(rule, List.copyOf(children), "", 0, 0); }
        Node(Rule rule, String value) { this(rule, List.of(), value, 0, 0); }
        int size() {
            int length = rule.kind.equals("text") ? value.codePointCount(0, value.length()) * TEXT_WEIGHT : value.length();
            return rule.weight + length + rows + cols + children.stream().mapToInt(Node::size).sum();
        }
        String shape() {
            var elements = new ArrayList<String>();
            elements.add("\"" + rule.id + "\"");
            if (!value.isEmpty() || rule.kind.equals("text"))
                elements.add("\"" + value.replace("\\", "\\\\").replace("\"", "\\\"") + "\"");
            if (rows > 0) { elements.add(Integer.toString(rows)); elements.add(Integer.toString(cols)); }
            children.forEach(c -> elements.add(c.shape()));
            return "[" + String.join(",", elements) + "]";
        }
    }

    private record ListRule(Rule one, Rule more, List<String> separator) {}
    private record Transition(String chars, int next) {}
    private static Transition tr(String chars, int next) { return new Transition(chars, next); }
    private static final List<List<Transition>> DECIMAL = List.of(
            List.of(tr("0", 1), tr(DIGITS.substring(1), 2)), List.of(tr(".", 3), tr("e", 5)),
            List.of(tr(DIGITS, 2), tr(".", 3), tr("e", 5)), List.of(tr(DIGITS, 4)), List.of(tr(DIGITS, 4), tr("e", 5)),
            List.of(tr("-", 6), tr("0", 7), tr(DIGITS.substring(1), 8)), List.of(tr(DIGITS.substring(1), 8)),
            List.of(), List.of(tr(DIGITS, 8)));
    private static final List<List<Transition>> IDENTIFIER = List.of(List.of(tr(LETTERS, 1)), List.of(tr(LETTERS + DIGITS + "_", 1)));
    private static List<Transition> transitions(String kind, int state) {
        return (kind.equals("name") ? IDENTIFIER : DECIMAL).get(state);
    }
    private static boolean accepts(String kind, int state) {
        return kind.equals("name") ? state == 1 : state == 1 || state == 2 || state == 4 || state == 7 || state == 8;
    }

    private static final class Codec {
        final Map<String, Rule> rules = new LinkedHashMap<>();
        final Map<String, List<Rule>> sorts = new LinkedHashMap<>();
        final Map<String, String> nameAliases = new HashMap<>(), nameTex = new HashMap<>();
        final Map<String, ListRule> lists = new HashMap<>();
        final Map<String, Rule> grids = new HashMap<>();
        final Map<String, List<Rule>> views = new HashMap<>();
        final Set<String> implicit = new HashSet<>();
        final Map<String, Rule> spellingOwners = new HashMap<>();
        final Map<String, List<BigInteger>> table = new HashMap<>();
        final Map<String, BigInteger> literalMemo = new HashMap<>();
        final Map<SeqKey, BigInteger> seqMemo = new HashMap<>();
        List<String> roots;
        boolean textLiterals;
        int built;

        Rule add(Rule r) {
            require(rules.putIfAbsent(r.id, r) == null, "Duplicate rule " + r.id);
            sorts.computeIfAbsent(r.sort, s -> new ArrayList<>()).add(r);
            return r;
        }

        void register(Rule r, String spelling) {
            var p = parts(spelling, textLiterals);
            var refs = p.stream().filter(t -> t.startsWith("@")).map(t -> t.substring(1)).toList();
            require(!p.isEmpty() && new HashSet<>(refs).size() == r.fields.size()
                    && refs.stream().allMatch(n -> r.field(n) >= 0), "Invalid pattern for " + r.id + ": " + spelling);
            if (r.kind.equals("led") && p.getFirst().startsWith("@"))
                require(p.size() > 1 && p.getFirst().equals("@" + r.fields.getFirst().name()), "Invalid operator " + r.id);
            String key = r.sort + ":" + r.kind + ":" + String.join("\u0001", p);
            Rule existing = spellingOwners.putIfAbsent(key, r);
            require(existing == null || existing == r, "Conflicting spelling for " + r.id);
            if (existing == null) r.spellings.add(p);
        }

        Codec(String source) {
            var aliases = new ArrayList<String[]>();
            var sugars = new ArrayList<String[]>();
            var fences = new ArrayList<String[]>();
            int line = 0;
            for (String text : source.replaceFirst("^\uFEFF", "").split("\\r?\\n", -1)) {
                line++;
                if (text.isBlank() || text.stripLeading().startsWith("#")) continue;
                String[] f = text.split("\\t", -1);
                try {
                    switch (f[0]) {
                        case "roots" -> {
                            require(f.length == 3 && roots == null && !f[1].equals(f[2]), "Invalid roots");
                            roots = List.of(f[1], f[2]);
                        }
                        case "rule" -> {
                            require(f.length == 7 || f.length == 8, "Invalid rule columns");
                            add(new Rule(f[1], f[2], f[3], f[4], f[5], f[6], f.length == 8 ? f[7] : null));
                        }
                        case "alias" -> {
                            require(f.length == 3, "Invalid alias");
                            aliases.add(f);
                        }
                        case "sugar" -> {
                            require(f.length == 4, "Invalid sugar columns");
                            sugars.add(f);
                        }
                        case "fence" -> {
                            require(f.length == 4, "Invalid fence columns");
                            fences.add(f);
                        }
                        case "implicit" -> require(f.length == 2 && implicit.add(f[1]), "Invalid implicit operator");
                        case "name" -> {
                            require(f.length == 3 && NAME.matcher(f[1]).matches() && f[2].matches("\\\\[A-Za-z]+")
                                    && !nameAliases.containsKey(f[2]) && !nameTex.containsKey(f[1]), "Invalid name alias");
                            nameAliases.put(f[2], f[1]); nameTex.put(f[1], f[2]);
                        }
                        case "call" -> {
                            require(f.length == 6, "Invalid call columns");
                            String args = String.join(",", Arrays.stream(f[5].split(",", -1)).map(c -> "@" + c.split(":", -1)[0]).toList());
                            add(new Rule(f[1], f[2], f[3], "atom", f[5], f[4] + "(" + args + ")", null));
                        }
                        default -> throw new IllegalArgumentException("Unknown directive " + f[0]);
                    }
                } catch (IllegalArgumentException e) {
                    throw new IllegalArgumentException("Line " + line + ": " + e.getMessage(), e);
                }
            }
            require(roots != null && roots.stream().allMatch(sorts::containsKey), "Missing or unknown roots");
            textLiterals = rules.values().stream().anyMatch(r -> r.kind.equals("text"));
            for (Rule r : List.copyOf(rules.values())) {
                require(r.fields.stream().allMatch(f -> sorts.containsKey(f.sort())), "Unknown child sort for " + r.id);
                switch (r.kind) {
                    case "list" -> {
                        require(r.fields.size() == 1 && sorts.get(r.sort).size() == 1, "Invalid list " + r.id);
                        Rule more = add(new Rule(r.id + ".more", r.sort, Integer.toString(r.weight), "atom",
                                r.fields.getFirst().name() + ":" + r.source() + ",tail:" + r.sort, r.pattern, null));
                        more.kind = "listMore"; r.kind = "listOne";
                        lists.put(r.sort, new ListRule(r, more,
                                r.pattern.equals("-") ? List.of() : tokens(r.pattern, textLiterals, null)));
                    }
                    case "grid" -> {
                        require(r.fields.size() == 1 && sorts.get(r.sort).size() == 1, "Invalid grid " + r.id);
                        grids.put(r.sort, r);
                    }
                    case "atom", "led" -> {
                        register(r, r.pattern);
                        var refs = SLOT.matcher(r.emit).results().map(m -> m.group(1)).toList();
                        require(new HashSet<>(refs).size() == r.fields.size()
                                && refs.stream().allMatch(n -> r.field(n) >= 0), "Invalid output for " + r.id);
                        r.output = parts(r.emit, textLiterals);
                    }
                    case "lift" -> require(r.fields.size() == 1, "Invalid signature for " + r.id);
                    default -> require(r.fields.isEmpty(), "Invalid signature for " + r.id);
                }
            }
            var scope = Pattern.compile("scope:([1-9][0-9]?|100)(?::(0|[1-9][0-9]?|100))?");
            for (String[] f : fences) {
                Rule r = rules.get(f[1]);
                var match = scope.matcher(f[3]);
                boolean isScope = match.matches();
                var delimiter = tokens(f[3], textLiterals, null);
                require(r != null && !r.output.isEmpty() && r.field(f[2]) >= 0 && !r.fences.containsKey(f[2])
                        && (isScope || !f[3].startsWith("scope:") && delimiter.equals(List.of(f[3]))),
                        "Invalid fence for " + f[1] + "." + f[2]);
                int min = isScope ? Integer.parseInt(match.group(1)) : 0;
                r.fences.put(f[2], new Fence(min, isScope ? null : delimiter.getFirst()));
                if (isScope && r.output.size() >= 3 && r.output.subList(r.output.size() - 3, r.output.size())
                        .equals(List.of("{", "@" + f[2], "}"))) {
                    r.binding = match.group(2) == null ? min - 1 : Integer.parseInt(match.group(2));
                }
            }
            for (String[] a : aliases) {
                Rule r = rules.get(a[1]);
                require(r != null && (r.kind.equals("atom") || r.kind.equals("led")), "Invalid alias for " + a[1]);
                register(r, a[2]);
            }
            for (String[] spec : sugars) {
                Rule outer = rules.get(spec[1]), inner = rules.get(spec[2]);
                var pattern = parts(spec[3], textLiterals);
                require(outer != null && Set.of("atom", "led").contains(outer.kind) && inner != null && inner.kind.equals("atom")
                        && !outer.fields.isEmpty() && outer.source().equals(inner.sort) && !pattern.isEmpty()
                        && !pattern.getFirst().startsWith("@"), "Invalid sugar for " + spec[1]);
                var sugarFields = new ArrayList<>(inner.fields);
                sugarFields.addAll(outer.fields.subList(1, outer.fields.size()));
                String fields = sugarFields.isEmpty() ? "-" : String.join(",", sugarFields.stream()
                        .map(f -> f.name() + ":" + f.sort()).toList());
                Rule view = new Rule(inner.id, outer.sort, Integer.toString(inner.weight), "atom:" + inner.prec, fields, spec[3], null);
                view.outer = outer; view.inner = inner;
                register(view, spec[3]);
                views.computeIfAbsent(outer.sort, s -> new ArrayList<>()).add(view);
            }
            for (String id : implicit) {
                Rule r = rules.get(id);
                require(r != null && r.kind.equals("led") && r.fields.size() == 2
                        && r.fields.stream().allMatch(f -> f.sort().equals(r.sort)), "Invalid implicit operator " + id);
            }
            Set<String> productive = new HashSet<>();
            for (boolean changed = true; changed;) {
                changed = false;
                for (Rule r : rules.values()) if (r.fields.stream().allMatch(f -> productive.contains(f.sort())))
                    changed |= productive.add(r.sort);
            }
            require(rules.values().stream().allMatch(r -> r.fields.stream().allMatch(f -> productive.contains(f.sort()))),
                    "Unproductive grammar");
            var visited = new HashSet<String>();
            for (String s : sorts.keySet()) {
                visit(s, new HashSet<>(), visited);
                table.put(s, new ArrayList<>(List.of(ZERO)));
            }
        }

        void visit(String s, Set<String> path, Set<String> visited) {
            require(!path.contains(s), "Recursive leading pattern in " + s);
            if (visited.contains(s)) return;
            path.add(s);
            for (Rule r : sorts.get(s)) {
                if (Set.of("lift", "listOne", "grid").contains(r.kind) || r.kind.equals("led") && !r.source().equals(s))
                    visit(r.source(), path, visited);
                if (r.kind.equals("atom")) for (var p : r.spellings) if (p.getFirst().startsWith("@"))
                    visit(r.fields.get(r.field(p.getFirst().substring(1))).sort(), path, visited);
            }
            path.remove(s);
            visited.add(s);
        }

        BigInteger literalCount(String kind, int state, int n) {
            if (kind.equals("text")) return n % TEXT_WEIGHT == 0 && n <= MAX_TEXT * TEXT_WEIGHT ? TEXT_RADIX.pow(n / TEXT_WEIGHT) : ZERO;
            if (n == 0) return accepts(kind, state) ? ONE : ZERO;
            String key = kind + "," + state + "," + n;
            BigInteger value = literalMemo.get(key);
            if (value != null) return value;
            value = ZERO;
            for (var t : transitions(kind, state))
                value = value.add(literalCount(kind, t.next(), n - 1).multiply(BigInteger.valueOf(t.chars().length())));
            literalMemo.put(key, value);
            return value;
        }

        BigInteger literalRank(String kind, String text) {
            if (kind.equals("text")) {
                BigInteger rank = ZERO;
                var chars = text.codePoints().iterator();
                while (chars.hasNext()) rank = rank.multiply(TEXT_RADIX).add(BigInteger.valueOf(textDigit(chars.nextInt())));
                return rank;
            }
            BigInteger index = ZERO;
            int state = 0;
            for (int i = 0; i < text.length(); i++) {
                boolean found = false;
                for (var t : transitions(kind, state)) {
                    int k = t.chars().indexOf(text.charAt(i));
                    index = index.add(literalCount(kind, t.next(), text.length() - i - 1)
                            .multiply(BigInteger.valueOf(k < 0 ? t.chars().length() : k)));
                    if (k >= 0) { state = t.next(); found = true; break; }
                }
                require(found, "Invalid " + kind + " literal");
            }
            require(accepts(kind, state), "Invalid " + kind + " literal");
            return index;
        }

        String literalAt(String kind, int n, BigInteger index) {
            if (kind.equals("text")) {
                int[] chars = new int[n / TEXT_WEIGHT];
                for (int i = chars.length - 1; i >= 0; i--) {
                    var qr = index.divideAndRemainder(TEXT_RADIX);
                    chars[i] = textChar(qr[1].intValueExact());
                    index = qr[0];
                }
                return new String(chars, 0, chars.length);
            }
            int state = 0;
            var text = new StringBuilder();
            for (int i = n - 1; i >= 0; i--) for (var t : transitions(kind, state)) {
                BigInteger block = literalCount(kind, t.next(), i), total = block.multiply(BigInteger.valueOf(t.chars().length()));
                if (index.compareTo(total) >= 0) index = index.subtract(total);
                else {
                    var qr = index.divideAndRemainder(block);
                    text.append(t.chars().charAt(qr[0].intValueExact()));
                    index = qr[1];
                    state = t.next();
                    break;
                }
            }
            return text.toString();
        }

        private record SeqKey(List<String> sorts, int n) {}
        private record Dim(int h, int w) {}
        static List<Dim> dims(int n) {
            var dims = new ArrayList<Dim>();
            for (int h = 1; h * 2 + 1 <= n; h++)
                for (int w = 1; h + w + h * w <= n && h * w <= MAX_CELLS; w++) dims.add(new Dim(h, w));
            return dims;
        }

        BigInteger count(String s, int n) { return n <= 0 ? ZERO : table.get(s).get(n); }
        BigInteger seq(List<String> ss, int n) {
            int k = ss.size();
            if (n < k) return ZERO;
            if (k == 0) return n == 0 ? ONE : ZERO;
            if (k == 1) return count(ss.getFirst(), n);
            var key = new SeqKey(ss, n);
            BigInteger result = seqMemo.get(key);
            if (result != null) return result;
            result = ZERO;
            List<String> tail = ss.subList(1, k);
            for (int i = 1; i <= n - k + 1; i++) {
                BigInteger a = count(ss.getFirst(), i);
                if (a.signum() != 0) result = result.add(a.multiply(seq(tail, n - i)));
            }
            seqMemo.put(key, result);
            return result;
        }

        BigInteger ruleCount(Rule r, int n) {
            int left = n - r.weight;
            if (left < 0) return ZERO;
            if (r.literal()) return literalCount(r.kind, 0, left);
            if (r.kind.equals("grid")) {
                BigInteger result = ZERO;
                for (Dim d : dims(left)) result = result.add(seq(Collections.nCopies(d.h() * d.w(), r.source()), left - d.h() - d.w()));
                return result;
            }
            return seq(r.sorts(), left);
        }

        void ensure(int n) {
            require(n <= MAX_SIZE, "Formula size limit exceeded");
            for (; built < n; built++) for (var e : sorts.entrySet()) {
                BigInteger sum = ZERO;
                for (Rule r : e.getValue()) sum = sum.add(ruleCount(r, built + 1));
                table.get(e.getKey()).add(sum);
            }
        }

        static boolean allowed(Rule r, boolean top) { return !top || !r.kind.equals("number"); }
        BigInteger rootCount(String s, int n) {
            BigInteger total = ZERO;
            for (Rule r : sorts.get(s)) if (allowed(r, true)) total = total.add(ruleCount(r, n));
            return total;
        }

        Node pick(String s, int n, BigInteger index, boolean top) {
            for (Rule r : sorts.get(s)) {
                if (!allowed(r, top)) continue;
                BigInteger block = ruleCount(r, n);
                if (index.compareTo(block) >= 0) { index = index.subtract(block); continue; }
                int m = n - r.weight;
                if (r.literal()) return new Node(r, literalAt(r.kind, m, index));
                if (r.kind.equals("grid")) for (Dim d : dims(m)) {
                    var ss = Collections.nCopies(d.h() * d.w(), r.source());
                    int k = m - d.h() - d.w();
                    var a = seq(ss, k);
                    if (index.compareTo(a) >= 0) index = index.subtract(a);
                    else return new Node(r, pickSeq(ss, k, index), "", d.h(), d.w());
                }
                return new Node(r, pickSeq(r.sorts(), m, index));
            }
            throw new IllegalArgumentException("Invalid index");
        }

        List<Node> pickSeq(List<String> ss, int n, BigInteger index) {
            var out = new ArrayList<Node>();
            for (int at = 0; at < ss.size(); at++) {
                var tail = ss.subList(at + 1, ss.size());
                for (int i = 1; i <= n; i++) {
                    BigInteger suffix = seq(tail, n - i), block = count(ss.get(at), i).multiply(suffix);
                    if (index.compareTo(block) >= 0) index = index.subtract(block);
                    else {
                        var qr = index.divideAndRemainder(suffix);
                        out.add(pick(ss.get(at), i, qr[0], false));
                        n -= i; index = qr[1];
                        break;
                    }
                }
                require(out.size() == at + 1, "Invalid child index");
            }
            return out;
        }

        BigInteger rank(Node t, int n, boolean top) {
            Rule r = t.rule();
            BigInteger index = ZERO;
            for (Rule q : sorts.get(r.sort)) {
                if (q == r) break;
                if (allowed(q, top)) index = index.add(ruleCount(q, n));
            }
            int m = n - r.weight;
            List<String> ss = r.sorts();
            if (r.literal()) return index.add(literalRank(r.kind, t.value()));
            if (r.kind.equals("grid")) for (Dim d : dims(m)) {
                var cells = Collections.nCopies(d.h() * d.w(), r.source());
                if (d.h() == t.rows() && d.w() == t.cols()) { ss = cells; m -= d.h() + d.w(); break; }
                index = index.add(seq(cells, m - d.h() - d.w()));
            }
            for (int at = 0; at < ss.size(); at++) {
                Node child = t.children().get(at);
                int k = child.size();
                var tail = ss.subList(at + 1, ss.size());
                for (int i = 1; i < k; i++) index = index.add(count(ss.get(at), i).multiply(seq(tail, m - i)));
                index = index.add(rank(child, k, false).multiply(seq(tail, m - k)));
                m -= k;
            }
            return index;
        }

        Node encode(BigInteger n, boolean statement) {
            String s = roots.get(statement ? 1 : 0);
            BigInteger index = n.signum() < 0 ? n.negate().shiftLeft(1).subtract(ONE) : n.shiftLeft(1);
            for (int k = 1; k <= MAX_SIZE; k++) {
                ensure(k);
                BigInteger block = rootCount(s, k);
                if (index.compareTo(block) < 0) return pick(s, k, index, true);
                index = index.subtract(block);
            }
            throw new IllegalArgumentException("Integer exceeds encoding limit");
        }

        BigInteger decode(Node t) {
            require(roots.contains(t.rule().sort) && allowed(t.rule(), true), "Expected an expression or statement");
            int n = t.size();
            ensure(n);
            BigInteger index = rank(t, n, true);
            for (int k = 1; k < n; k++) index = index.add(rootCount(t.rule().sort, k));
            return index.testBit(0) ? index.add(ONE).shiftRight(1).negate() : index.shiftRight(1);
        }

        String render(Node t) {
            String tex = renderNode(t);
            // Keep a signed numeric expression distinct from an integer to encode.
            return tex.matches("[+-][0-9]+") ? "{" + tex + "}" : tex;
        }

        private static boolean prefix(Rule r) {
            return r.kind.equals("atom") && r.prec > 0 && !r.output.isEmpty() && r.output.getLast().startsWith("@");
        }

        private static int binding(Rule r) {
            return r.binding >= 0 ? r.binding : r.kind.equals("led") || prefix(r) ? r.prec : 101;
        }

        private static String leftMark(Rule r) { return r.kind.equals("led") && r.output.size() > 1 ? r.output.get(1) : ""; }
        private static boolean script(String mark) { return mark.equals("^") || mark.equals("_"); }
        private static final Set<String> OPEN_FENCES = Set.of("(", "{", "[", "\\{", "\\lvert", "\\lVert",
                "\\lfloor", "\\lceil", "\\langle", "\\begin");
        private static final Set<String> CLOSE_FENCES = Set.of(")", "}", "]", "\\}", "\\rvert", "\\rVert",
                "\\rfloor", "\\rceil", "\\rangle", "\\end");

        private boolean separatorAtSurface(String tex, String separator) {
            int depth = 0;
            var ts = tokens(tex, textLiterals, null, true);
            for (int i = 0; i < ts.size(); i++) {
                String token = ts.get(i);
                if (depth == 0 && token.equals(separator)) return true;
                if (token.equals("\\left") || token.equals("\\right")) {
                    depth += token.equals("\\left") ? 1 : -1;
                    i++;
                } else if (OPEN_FENCES.contains(token)) depth++;
                else if (CLOSE_FENCES.contains(token)) depth--;
            }
            return false;
        }

        // A script cannot be appended to the same TeX nucleus a second time.
        private static boolean endsInScript(Rule r) {
            if (script(leftMark(r))) return true;
            if (r.output.isEmpty() || !r.output.getLast().equals("}")) return false;
            int depth = 0;
            for (int i = r.output.size() - 1; i >= 0; i--) {
                String token = r.output.get(i);
                if (token.equals("}")) depth++;
                else if (token.equals("{") && --depth == 0) return i > 0 && script(r.output.get(i - 1));
            }
            return false;
        }

        private boolean needsFence(Rule parent, String name, Node child, String tex) {
            while (child.rule().kind.equals("lift")) child = child.children().getFirst();
            Rule r = child.rule();
            Fence fence = parent.fences.get(name);
            if (fence != null) {
                if (fence.min() > 0) return binding(r) < fence.min();
                if (separatorAtSurface(tex, fence.separator())) return true;
            }
            String slot = "@" + name;
            boolean left = parent.kind.equals("led") && parent.output.getFirst().equals(slot);
            boolean right = (parent.kind.equals("led") || prefix(parent)) && parent.output.getLast().equals(slot);
            if (!left && !right) return false;
            if (left && (script(leftMark(parent)) && endsInScript(r)
                    || leftMark(parent).equals("!") && leftMark(r).equals("!"))) return true;
            if (prefix(parent) && prefix(r)) return true;
            if (r.binding >= 0) return r.binding < parent.prec || left && r.binding == parent.prec;
            if (prefix(r)) return left && r.prec <= parent.prec;
            if (!r.kind.equals("led")) return false;
            if (r.prec != parent.prec) return r.prec < parent.prec;
            if (left) return r.right && r.output.getLast().startsWith("@");
            return parent.kind.equals("led") && !parent.right;
        }

        private String renderNode(Node t) {
            Rule r = t.rule();
            List<Node> cs = t.children();
            return switch (r.kind) {
                case "name" -> nameTex.containsKey(t.value()) ? nameTex.get(t.value()) + " " : "\\mathit{" + t.value().replace("_", "\\_") + "}";
                case "number" -> t.value().contains("e") ? "\\mathrm{" + t.value() + "}" : t.value();
                case "text" -> escapeText(t.value());
                case "listOne", "lift" -> renderNode(cs.getFirst());
                case "listMore" -> renderNode(cs.getFirst()) + (r.pattern.equals("-") ? "" : r.pattern) + renderNode(cs.get(1));
                case "grid" -> {
                    var rows = new ArrayList<String>();
                    for (int i = 0; i < cs.size(); i += t.cols())
                        rows.add(String.join("&", cs.subList(i, i + t.cols()).stream().map(this::renderNode).toList()));
                    yield String.join("\\\\", rows);
                }
                default -> {
                    String tex = SLOT.matcher(r.emit).replaceAll(m -> {
                        String name = m.group(1);
                        Node child = cs.get(r.field(name));
                        String rendered = renderNode(child);
                        if (needsFence(r, name, child, rendered)) rendered = "\\left(" + rendered + "\\right)";
                        return java.util.regex.Matcher.quoteReplacement(rendered);
                    });
                    yield tex.matches("(?s).*\\\\[A-Za-z]+$") ? tex + " " : tex;
                }
            };
        }

        Node parse(String input) { return new Parser(this, input).parse(); }
    }

    private static final class Mismatch extends RuntimeException {
        Mismatch() { super(null, null, false, false); }
    }
    private static final Mismatch MISMATCH = new Mismatch();
    private record Parsed(Node tree, int end) {}
    private record Key(String sort, int pos, int min, Set<String> stop) {}
    @FunctionalInterface private interface Candidate { Node get(); }

    private static final class Parser {
        final Codec c;
        final List<String> ts;
        final Map<Key, Parsed> cache = new HashMap<>();
        int pos, furthest, steps, depth;

        Parser(Codec codec, String input) {
            c = codec;
            require(input.length() <= 32768, "Input limit exceeded");
            ts = tokens(input, c.textLiterals, chunk -> chunk.replaceAll("\\\\(?:,|;|!)\\s*d(?=[A-Za-z])", "\\\\diff ")
                    .replaceAll("\\\\mathrm\\s*\\{\\s*d\\s*\\}", "\\\\diff ")
                    .replaceAll("\\\\(dfrac|tfrac|frac)\\s*\\{\\s*d([A-Za-z])\\s*\\}\\s*\\{\\s*d([A-Za-z])\\s*\\}",
                            "\\\\$1{\\\\diff $2}{\\\\diff $3}").replace('\u2212', '-'));
            require(ts.size() <= 2048, "Token limit exceeded");
        }

        String peek() { return pos < ts.size() ? ts.get(pos) : ""; }
        boolean bareDifferential() { return peek().length() == 2 && peek().charAt(0) == 'd'
                && LETTERS.indexOf(peek().charAt(1)) >= 0; }
        boolean stopped(Set<String> stop) { return stop.contains(peek()) || stop.contains("\\diff") && bareDifferential(); }
        Node miss() { furthest = Math.max(furthest, pos); throw MISMATCH; }
        boolean take(String t) { if (!peek().equals(t)) return false; pos++; return true; }
        void need(String t) { if (!take(t)) miss(); }
        Node attempt(Candidate f) {
            int start = pos;
            try { return f.get(); }
            catch (Mismatch e) { pos = start; return null; }
        }

        Node letter(Rule r) {
            boolean explicit = take("\\mathit");
            if (explicit) need("{");
            String value = explicit ? peek() : c.nameAliases.getOrDefault(peek(), peek());
            if (!NAME.matcher(value).matches()) return miss();
            pos++;
            if (explicit) {
                var name = new StringBuilder(value);
                while (true) {
                    if (take("\\_")) name.append('_');
                    else if (peek().matches("[A-Za-z0-9]+")) { name.append(peek()); pos++; }
                    else break;
                }
                need("}");
                value = name.toString();
            }
            return new Node(r, value);
        }

        Node number(Rule r) {
            boolean explicit = take("\\mathrm");
            if (explicit) need("{");
            String value = peek();
            if (!NUMBER.matcher(value).matches()) return miss();
            pos++;
            if (explicit) need("}");
            String[] p = value.toLowerCase(Locale.ROOT).split("e");
            String normalized = p[0].replaceFirst("^0+(?=[0-9])", "") + (p.length == 1 ? "" : "e" + new BigInteger(p[1]));
            return new Node(r, normalized);
        }

        Node pattern(Rule r, List<String> p, Set<String> stop, Node left) {
            Node[] values = new Node[r.fields.size()];
            if (left != null) values[0] = left;
            for (int i = left == null ? 0 : 1; i < p.size(); i++) {
                String t = p.get(i);
                if (t.equals("\\diff") && bareDifferential() && i + 1 < p.size() && p.get(i + 1).startsWith("@")) {
                    int f = r.field(p.get(i + 1).substring(1));
                    Rule name = c.sorts.get(r.fields.get(f).sort()).stream()
                            .filter(q -> q.kind.equals("name")).findFirst().orElse(null);
                    if (name != null && values[f] == null) {
                        values[f] = new Node(name, peek().substring(1));
                        i++; pos++;
                        continue;
                    }
                }
                if (!t.startsWith("@")) { need(t); continue; }
                int f = r.field(t.substring(1));
                var end = i + 1 < p.size() && !p.get(i + 1).startsWith("@") ? Set.of(p.get(i + 1)) : stop;
                int min = i == p.size() - 1 ? r.prec + (r.kind.equals("led") && !r.right ? 1 : 0)
                        : p.get(i + 1).startsWith("@") ? 101 : 0;
                Node value = read(r.fields.get(f).sort(), min, end);
                if (values[f] != null && !values[f].equals(value)) return miss();
                values[f] = value;
            }
            List<Node> children = List.of(values);
            if (r.outer == null) return new Node(r, children);
            int n = r.inner.fields.size();
            var wrapped = new ArrayList<Node>();
            wrapped.add(new Node(r.inner, children.subList(0, n)));
            wrapped.addAll(children.subList(n, children.size()));
            return new Node(r.outer, wrapped);
        }

        Node list(ListRule l, Set<String> stop) {
            var items = new ArrayList<Node>();
            var end = new HashSet<>(stop);
            if (!l.separator().isEmpty()) end.add(l.separator().getFirst());
            String element = l.one().source();
            items.add(read(element, 0, end));
            while (!stopped(stop)) {
                Node item = attempt(() -> { l.separator().forEach(this::need); return read(element, 0, end); });
                if (item == null) break;
                items.add(item);
            }
            Node t = new Node(l.one(), List.of(items.removeLast()));
            while (!items.isEmpty()) t = new Node(l.more(), List.of(items.removeLast(), t));
            return t;
        }

        Node grid(Rule r, Set<String> stop) {
            var cells = new ArrayList<Node>();
            var end = new HashSet<>(stop);
            end.add("&"); end.add("\\\\");
            int rows = 0, cols = 0;
            do {
                int w = 0;
                do {
                    cells.add(read(r.source(), 0, end));
                    require(cells.size() <= MAX_CELLS, "Grid cell limit exceeded");
                    w++;
                } while (take("&"));
                require(cols == 0 || cols == w, "Grid rows must have equal length");
                cols = w;
                rows++;
            } while (take("\\\\"));
            return new Node(r, List.copyOf(cells), "", rows, cols);
        }

        Node lead(String s, Set<String> stop, int min) {
            List<Rule> rs = c.sorts.get(s);
            if (c.lists.containsKey(s)) return list(c.lists.get(s), stop);
            if (c.grids.containsKey(s)) return grid(c.grids.get(s), stop);
            var atoms = new ArrayList<>(rs);
            atoms.addAll(c.views.getOrDefault(s, List.of()));
            for (boolean cold : new boolean[] {false, true}) for (Rule r : atoms)
                if (r.kind.equals("atom") || !cold && r.kind.equals("led")) for (var p : r.spellings) {
                if (p.getFirst().startsWith("@") != cold || !cold && !peek().equals(p.getFirst())) continue;
                Node t = attempt(() -> pattern(r, p, stop, null));
                if (t != null) return t;
            }
            for (String open : List.of("(", "{")) if (peek().equals(open)) {
                Node t = attempt(() -> {
                    need(open);
                    String close = open.equals("(") ? ")" : "}";
                    Node inner = read(s, 0, Set.of(close));
                    need(close);
                    return inner;
                });
                if (t != null) return t;
            }
            for (Rule r : rs) {
                Node t = attempt(() -> switch (r.kind) {
                    case "name" -> letter(r);
                    case "number" -> number(r);
                    case "text" -> peek().startsWith(TEXT_TOKEN) ? new Node(r, ts.get(pos++).substring(TEXT_TOKEN.length())) : miss();
                    case "lift" -> new Node(r, List.of(read(r.source(), 0, stop)));
                    case "led" -> {
                        if (r.source().equals(s) || r.prec < min) yield miss();
                        Node left = read(r.source(), 0, stop), next = operator(List.of(r), left, min, stop);
                        yield next == null ? miss() : next;
                    }
                    default -> miss();
                });
                if (t != null) return t;
            }
            return miss();
        }

        Node operator(List<Rule> rs, Node left, int min, Set<String> stop) {
            if (pos >= ts.size() || stopped(stop)) return null;
            for (Rule r : rs) if (r.kind.equals("led") && r.prec >= min && r.source().equals(left.rule().sort))
                for (var p : r.spellings) if (p.getFirst().startsWith("@") && (p.get(1).startsWith("@") || p.get(1).equals(peek()))) {
                    Node t = attempt(() -> pattern(r, p, stop, left));
                    if (t != null) return t;
                }
            for (Rule r : rs) if (c.implicit.contains(r.id) && r.prec >= min && r.source().equals(left.rule().sort)
                    && !Set.of("+", "-", "!", "^", "_").contains(peek())) {
                Node right = attempt(() -> read(r.fields.get(1).sort(), r.prec + 1, stop));
                if (right != null) return new Node(r, List.of(left, right));
            }
            return null;
        }

        Node read(String s, int min, Set<String> stop) {
            require(++steps <= 100000 && ++depth <= 192, "Parser complexity limit exceeded");
            var key = new Key(s, pos, min, stop);
            try {
                if (cache.containsKey(key)) {
                    Parsed entry = cache.get(key);
                    if (entry == null) return miss();
                    pos = entry.end();
                    return entry.tree();
                }
                cache.put(key, null);
                if (pos >= ts.size() || stopped(stop)) return miss();
                Node t = lead(s, stop, min), next;
                while ((next = operator(c.sorts.get(s), t, min, stop)) != null) t = next;
                cache.put(key, new Parsed(t, pos));
                return t;
            } finally { depth--; }
        }

        Node parse() {
            for (String s : c.roots.reversed()) {
                Node t = attempt(() -> {
                    Node tree = read(s, 0, Set.of());
                    if (pos != ts.size() || !Codec.allowed(tree.rule(), true)) return miss();
                    return tree;
                });
                if (t != null) {
                    require(t.size() <= MAX_SIZE, "Formula size limit exceeded");
                    return t;
                }
            }
            String unexpected = furthest < ts.size() ? ts.get(furthest) : "end of input";
            throw new IllegalArgumentException("Unexpected token " + (furthest + 1) + ": "
                    + (unexpected.startsWith(TEXT_TOKEN) ? "text" : unexpected));
        }
    }

    private static BigInteger integer(String input) {
        String s = input.strip().replace('\u2212', '-');
        require(s.matches("[+-]?(?:[0-9]+|0[xX][0-9a-fA-F]+)") && s.replaceFirst("^[+-]", "").length() <= 1024,
                "Expected a signed integer within the input limit");
        boolean neg = s.startsWith("-");
        s = s.replaceFirst("^[+-]", "");
        BigInteger n = s.matches("0[xX].*") ? new BigInteger(s.substring(2), 16) : new BigInteger(s);
        return neg ? n.negate() : n;
    }

    private static String process(Codec c, String op, String input) {
        return switch (op) {
            case "--express" -> c.render(c.encode(integer(input), false));
            case "--statement" -> c.render(c.encode(integer(input), true));
            case "--decode" -> c.decode(c.parse(input)).toString();
            case "--inspect" -> {
                Node tree = c.parse(input);
                yield c.decode(tree) + "\t" + tree.rule().sort + "\t" + c.render(tree) + "\t" + tree.shape();
            }
            default -> throw new IllegalArgumentException("Unknown option: " + op);
        };
    }

    public static void main(String[] args) {
        System.setOut(new PrintStream(System.out, true, StandardCharsets.UTF_8));
        if (args.length == 0 || args[0].equals("--help")) {
            System.out.println("java ExpressionCodec.java --express <integer> | --statement <integer> | --decode <LaTeX>");
            return;
        }
        try {
            Path path = Path.of("ExpressionCodec.grammar.txt");
            Codec c = new Codec(Files.readString(path, StandardCharsets.UTF_8));
            var input = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
            if (args[0].equals("--batch")) {
                for (String line; (line = input.readLine()) != null;) {
                    int tab = line.indexOf('\t');
                    try {
                        require(tab >= 0, "Expected a tab-separated operation and input");
                        String result = process(c, line.substring(0, tab), line.substring(tab + 1));
                        System.out.println("OK\t" + result);
                    } catch (IllegalArgumentException e) {
                        System.out.println("ERR\t" + e.getMessage());
                    }
                }
            } else {
                require(args.length <= 2, "Expected one argument");
                String value = args.length == 2 ? args[1] : input.readLine();
                require(value != null, "Missing input");
                System.out.println(process(c, args[0], value));
            }
        } catch (IllegalArgumentException | IOException e) {
            System.err.println("Error: " + e.getMessage());
            System.exit(2);
        }
    }
}
