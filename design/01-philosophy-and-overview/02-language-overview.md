# I.2 — Language Overview & Power Gallery

[Specification Index](../README.md) › [Part I](README.md) › Language Overview & Power Gallery

> **Note (informative):** This chapter illustrates Zed's surface language and semantics through verified examples. Every normative rule is defined in [Part II](../02-lexical-and-syntax/README.md) through [Part V](../05-compilation-and-runtime/README.md); if an illustrative snippet and a normative rule ever differ, the normative chapter governs.

---

## 1. Programs and Capability Ports

Every executable Zed program enters at `main`, which receives one `MainArgs` record containing the command-line arguments (`m.args: [Utf8String]`), environment, and standard streams (`m.stdin`, `m.stdout`, `m.stderr`). Returning nothing from `main` exits with status `0`; writing output pushes raw UTF-8 strings into `m.stdout` (or `m.stderr`) using `<-`.

```zed
// Hello, world (exit status 0)
main(m: MainArgs) {
  m.stdout <- "Hello, world!\n";
}
```

Streams and files are ordinary morphisms. Pushing a rank-keyed collection into an ordered output port writes its entries in rank order:

```zed
// Word frequencies sorted descending by count, then lexicographically by word
main(m: MainArgs) {
  fs = main::files;
  text = fs["input.txt"] else (#ioError | #notFound) -> "";
  counts = text.split(" ").group(w -> w.lower).count;
  lines = counts as (w -> n) into (desc n -> w -> "${w}: ${n}");
  m.stdout <- lines.orderedValues;
}
```

---

## 2. Bindings, Values, and Single Assignment

Bindings are immutable single assignments. Inside blocks (`DotAssign`), bare `x = e;` is private (block-local) by default and leading `.x = e;` explicitly exposes a field on a Form 2 record block (`{ .a = 1; .b = 2; }`); a Form 3 block evaluates its local statements in data-dependency order and yields its single trailing bare expression (without `;`) or `return e;` ([III.5b](../03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md)).

```zed
x = 42;  // inferred singleton domain int[42..=42]

port: int[1..=65535] = 8080;  // explicit domain refinement

name = "Zed";

ok = true;

color = #green;  // atom: a value that is its own singleton type

pair = (1, "one");  // tuple

a, b = pair;  // destructuring (arity must match)

_, second = pair;  // _ discards explicitly

first = pair[0];  // tuple indexing: inferred int
```

Rebinding in the same scope is rejected; inner blocks may shadow cleanly:

```zed
example(x) {
  y = x + 1;
  // y = y * 2;                  // ✗ Rebinding in the same scope
  z = {
    y = 0;
    y
  };  // ✓ Nested block shadows y
  y + z
}
```

---

## 3. Numbers and Exact vs. IEEE Arithmetic

Integers (`int`) are unbounded mathematical integers; fixed-width names such as `u8` (`int[0..=255]`) and `i32` are ordinary domain aliases. Floating-point arithmetic uses strict IEEE 754 `f64`/`f32` by default, and exact rationals use the `r` suffix. There are no implicit conversions between `int`, `f64`, and `rat`.

```zed
q = 7 div 2;  // 3 (Euclidean integer division)

r = -7 mod 2;  // 1 (remainder is always non-negative)

h = f64(7) / 2;  // 3.5 (explicit conversion by type application)

t = 1r / 3r;  // exact rational 1/3

big = 2^100;  // exact unbounded int; ^ is right-associative

m = 1_000_000;

hex = 0xFF;

b: u8 = 255;  // u8 = int[0..=255]; 256 is a compile error

w: i32 = shl(1, 30);  // bit operations are named functions
// bad = 7 / 2;                  // ✗ `/` is defined on float and rat only
```

Division by zero is tracked in the type system via domain intersection types:

```zed
half(n) = n div 2;  // int (2 is proven nonzero)

ratio(a, b) = a div b;  // int | #divByZero

safe = ratio(a, b) else #divByZero -> 0;  // int
```

---

## 4. Strings as Morphisms

Core built-in string types are `Utf8String` (the sole string-literal type, aliased as `String`, modeled as `int[0..<len] -> char32`), `Bytes`, and `char32`; standard-library codec layers extend the same morphism and `::` view model to `U8String`, `Utf16String`, `Utf32String`, `char8`, and `char16` ([III.3](../03-core-calculus-and-semantics/03-collections-and-remapping.md)). Interpolation `"total: ${a + b}"` desugars directly to `"total: " ++ Utf8String(a + b)`, preserving every facet (including taint and units) across interpolation boundaries. Seven bounded `Utf8String` primitives provide direct, zero-ladder character and byte access: `from_codepoint(cp)` (total on `int[0..=0xD7FF, 0xE000..=0x10FFFF]`), `s.char_at(i)`, `s.slice(start, end)`, `s.byte_at(i)`, `s.len`/`s.count`/`s.byte_len`, `s.bytes`, and `str_from_bytes(bs)`.

```zed
s = "Hello" ++ ", " ++ "world";

msg = "total: ${a + b}";

n = s::len;  // code-point count

c = s::codepoints[0] else #outOfBounds -> char32(" ");

ws = s.split(" ");

doc = """
  line one
  line two
  """;  // strips closing-delimiter indent
```

---

## 5. Functions, Uniform Call, and Named Arguments

Every function parameter may be passed positionally, by parameter name in any order, or as a positional prefix followed by a named suffix. Uniform call syntax (`x.f(a)`) passes `x` as `f`'s first argument. Parenthesized calls saturate (filling defaults), `...` curries remaining parameters, and brackets `f[x]` index one level without filling defaults.

```zed
double(x) = x * 2;

clamp(v, lo, hi) -> int = if v < lo then lo else if v > hi then hi else v;

greet(name: Utf8String, punct = "!") = "Hi, ${name}${punct}";

g1 = greet("Al");  // "Hi, Al!"

g2 = greet("Al", punct: "?");  // "Hi, Al?"

g3 = greet("Al", ...);  // curried: (punct: Utf8String) -> Utf8String

y = 5.double.clamp(0, 8);  // clamp(double(5), 0, 8)
```

User binary functions can be written infix with `~name~` without introducing custom operator precedence:

```zed
plus(p: Point, v: Vec) = Point(x: p.x + v.dx, y: p.y + v.dy);

moved = origin ~plus~ step;  // identical to plus(origin, step)
```

---

## 6. Structs, Structural Unions, and Exhaustive `match`

Structs are structural records whose constructors take named fields in any order. Updating fields uses `with { ... }`. Unions combine structs and atoms via `|`, and `match` checks exhaustiveness and narrows types on every arm.

```zed
struct Point { x: f64, y: f64 }

struct Circle { center: Point, r: f64[> 0.0] }

struct Rect { w: f64[> 0.0], h: f64[> 0.0] }

type Shape = Circle | Rect;

p1 = Point(x: 1.0, y: 2.0);

p2 = p1 with { x = 3.0 };

area(s: Shape) -> f64 {
  match s { Circle(r:) -> 3.141592653589793 * r * r, Rect(w:, h:) -> w * h }
}
```

Operator-built patterns (`|`, ranges, `is`) are always explicitly parenthesized so patterns never need a precedence table:

```zed
classify(n: int) = match n { (0..=9) -> #digit, (-1 | 10) -> #edge, _ -> #other };
```

---

## 7. Failure Handling and Optional Chaining

Loose failure atoms propagate through `?.` and arithmetic until handled explicitly in a single `else` clause (`else #atom -> fallback`, `else (#a | #b) -> fallback`, multi-arm `else #a -> x, #b -> y`, explicit wildcard `else #_ -> fallback` / `else _ -> fallback`) or `match`. Bare `else` without a pattern + `->` (`E_SYN_BARE_ELSE`) and chained `else ... else ...` (`E_SYNTAX_CHAINED_ELSE`) are forbidden.

```zed
priceOf(items, id) = items[id]?.price * (1.0 + taxRate);  // inferred: f64 | #notFound

// Caller narrows #notFound explicitly:
total = priceOf(catalog, sku) else #notFound -> 0.0;
```

---

## 8. The Power Gallery (20 Capabilities)

Each numbered snippet below is self-contained (free identifiers represent typed inputs) and illustrates a capability that falls directly out of Zed's core design.

```zed
// 1 — Deterministic parallel float sum: bit-identical at any core count.
total = readings >< (+);

// 2 — Scatter and gather share one kernel normal form; the planner picks the strategy.
histA = words.group(w -> w.len).count;

histB = for n in 0..=maxLen { words.where(w -> w.len == n).count };

// 3 — Edit distance: one recurrence executes as memoized pull or wavefront push by demand.
d[i][j] = min(d[i - 1][j] + 1, d[i][j - 1] + 1, d[i - 1][j - 1] + cost(a[i], b[j]))
  with d[-1][j in -1..<b::len] = j + 1, d[i in 0..][-1] = i + 1;

// 4 — Finite-state text scan automatically parallelized via transition-table prefix scan.
state[i] = csvStep(state[i - 1], text::codepoints[i]) with state[-1] = #outsideQuotes;

// 5 — Speculative parallel search with automatic cancellation on first lower-key hit.
firstPrime = (for i in n.. { i }).where(isPrime).first;

// 6 — Non-empty chunks eliminate the empty-group / flush-last-group bug statically.
sessions = clicks.chunkBy(c -> c.userId).map(s -> Session(start: s.first.time, count: s.count));

// 7 — Time travel and undo are plain field reads over ::frames (retained only if demanded).
run = loop t {
  while t < edits::len && !closed;
  initial .doc = empty;
  doc' = doc.patch(edits[t]);
};

past = run::frames[run::len - 2].doc else #outOfBounds -> empty;

// 8 — Spreadsheet incrementality: editing one input row recomputes only the dirty cone.
@memoized
report = sales
  .join(costs, on: #sku)
  .group(((s, c)) -> s.region)
  .map(rows -> rows.map(((s, c)) -> margin(s, c)).sum);

// 9 — Injection flaws rejected statically by taint facets; sanitizers are auditable.
// Rejected: `rows = exec(db, "SELECT * WHERE name = " ++ userName);` (untrusted taint)
rows = exec(db, "SELECT * WHERE name = " ++ sanitize(userName));  // clean

// 10 — Dimensional analysis checked statically with lossless unit algebra.
energy = m * v * v / 2;  // energy::units == "J" (kg m^2/s^2)
// Rejected: `bad = energy + force;` (incompatible units: J vs N)

// 11 — Embedded grammar: one declaration yields type, parser, and canonical serializer.
// Binary bit-packed protocols (RFC 791/793 TCP/IP): see `02-02 §7.1` & `zed/lib/net/tcp_ip_stack.zed`.
struct Vec3 grammar { "(" x: f64 "," y: f64 "," z: f64 ")" }

v = Vec3.parseText("(1.0, 2.0, 3.0)") else #syntaxError -> Vec3(x: 0.0, y: 0.0, z: 0.0);

s = v.serializeText;  // parseText(serializeText(v)) == v

// 12 — Demand-pruned multi-output computation: unreferenced fields never execute.
stats(data: [f64]) {
  n = f64(data::len);
  .mean = data.sum / n;
  .sd = (data.map(x -> (x - mean)^2).sum / n).sqrt;
}

m = stats(xs).mean;  // sd subgraph is pruned statically

// 13 — Invert any finite map in one keyspace remap; grouping is reflected in the type.
whoTeaches = teacherOf as (teacher -> course) into (course -> teacher -> _);

// 14 — Port-isolated service: splitting client/server is a deployment cut, not RPC glue.
main(m: MainArgs) {
  m.stdout <- m.stdin.map(q -> lookup(db, q) else #notFound -> #unknown);
}

// 15 — Exhaustive compile-time checking over small finite domains.
@exhaustive
romanDigit(n: int[1..=9]) -> Utf8String {
  match n {
    1 -> "I",
    2 -> "II",
    3 -> "III",
    4 -> "IV",
    5 -> "V",
    6 -> "VI",
    7 -> "VII",
    8 -> "VIII",
    9 -> "IX",
  }
} test { 1 -> "I", 4 -> "IV", 9 -> "IX" }

// 16 — Resilient batch pipelines preserve structured per-item failure provenance.
out = files.map(read).map(parse).map(transform);

bad = out.where(r -> r is not Row);

// 17 — Window-2 recurrence compiles to a two-slot ring when ::frames is not demanded.
pos[i in 0..<n] = 2 * pos[i - 1] - pos[i - 2] + accel(pos[i - 1]) * dt^2
  with pos[-1] = p0, pos[-2] = p0 - v0 * dt;

last = pos[n - 1] else #outOfBounds -> p0;

// 18 — Demand-driven indexes: scan-only maps compile to flat arrays with no index built.
report = logs.map(rowCost).sum;

// 19 — Non-associative recurrence (Kadane) parallelized via (max, +) affine composition.
cur[i] = max(xs[i], cur[i - 1] + xs[i]) with cur[-1] = 0;

best = cur >< max else #empty -> 0;

// 20 — Generic JSON decoder specialized at compile time via partial evaluation (mix).
struct User { id: int, name: Utf8String }

u: User | #parseError(..) = Json.decode(text);

ok: User | #parseError(..) = Json.decode("{\"id\": 5, \"name\": \"John\"}");
```

---

## 9. Type Notation Summary

| Notation | Meaning |
|---|---|
| `int`, `f64`, `f32`, `f16`, `bf16`, `rat`, `bool` | Scalar carriers (`u8` = `int[0..=255]`, `i32` = `int[-2^31..<2^31]`) |
| `Utf8String`, `Bytes`, `char32` | Core string, byte-sequence, and Unicode scalar types |
| `int[0..<n]`, `f64[finite]`, `Utf8String[len 1..=80]` | Domain-refined scalar and string types |
| `(x: int where x * x < 100)` | Predicate refinement (decidable fragment checked directly, else proof obligation) |
| `#ok`, `#none`, `#syntaxError(pos: int)` | Atoms (singleton types when payload-free; `#e(..)` matches any payload or none) |
| `T \| U`, `T & U`, `!T`, `T \ U` | Set-theoretic union, intersection, complement, and difference |
| `K -> V`, `K ->? V`, `L .. U -> V` | Total morphism, partial map (`V \| #notFound`), and bounded guarantee/permission map |
| `[T]`, `[T; r, c]` | Rank array (`int[0..<_] -> T`) and shaped tensor sugar (`int[0..<r] -> int[0..<c] -> T`) |
| `(T, U)`, `{ x: f64, y: f64 }`, `Set(T)` | Tuples, structural records, and sets (`T ->? T` self-maps) |
| `Stream(T)`, `Gen -> T` | Wave-ordered streams and generation-indexed histories |
| `T with units("m/s")`, `T with taint(#clean)` | Faceted types (checked like types, erased at runtime unless queried) |
| `Utf8String matching grammar { ... }` | Grammar-validated string subtype |
