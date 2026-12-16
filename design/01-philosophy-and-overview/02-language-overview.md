# I.2 — Language Overview & Power Gallery

[Specification Index](../README.md) › [Part I](README.md) › Language Overview & Power Gallery

> **Note (informative):** This chapter illustrates Zed's surface language and semantics through verified examples. Every normative rule is defined in [Part II](../02-lexical-and-syntax/README.md) through [Part V](../05-compilation-and-runtime/README.md); if an illustrative snippet and a normative rule ever differ, the normative chapter governs.

---

## 1. Programs and Capability Ports

Every executable Zed program enters at `main`, which receives one `MainArgs` record containing the command-line arguments (`m.args: [Utf8String]`), environment, and standard streams (`m.stdin`, `m.stdout`, `m.stderr`). Returning nothing from `main` exits with status `0`; writing output pushes raw UTF-8 strings into `m.stdout` (or `m.stderr`) using `<-`.

<pre><code><i>// Hello, world (exit status 0)</i>
main(m: <b>MainArgs</b>) {
  m.stdout &lt;- "Hello, world!\n";
}</code></pre>

Streams and files are ordinary morphisms. Pushing a rank-keyed collection into an ordered output port writes its entries in rank order:

<pre><code><i>// Word frequencies sorted descending by count, then lexicographically by word</i>
main(m: <b>MainArgs</b>) {
  fs = main::files;
  text = fs["input.txt"] <b>else</b> (<b>#ioError</b> | <b>#notFound</b>) -&gt; "";
  counts = text.split(" ").group(w -&gt; w.lower).count;
  lines = counts <b>as</b> (w -&gt; n) <b>into</b> (desc n -&gt; w -&gt; "${w}: ${n}");
  m.stdout &lt;- lines.orderedValues;
}</code></pre>

---

## 2. Bindings, Values, and Single Assignment

Bindings are immutable single assignments. Inside blocks (`DotAssign`), bare `x = e;` is private (block-local) by default and leading `.x = e;` explicitly exposes a field on a Form 2 record block (`{ .a = 1; .b = 2; }`); a Form 3 block evaluates its local statements in data-dependency order and yields its single trailing bare expression (without `;`) or `return e;` ([III.5b](../03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md)).

<pre><code>x = 42;  <i>// inferred singleton domain int[42..=42]</i>

<b>port</b>: <b>int</b>[1..=65535] = 8080;  <i>// explicit domain refinement</i>

name = "Zed";

ok = <b>true</b>;

color = <b>#green</b>;  <i>// atom: a value that is its own singleton type</i>

pair = (1, "one");  <i>// tuple</i>

a, b = pair;  <i>// destructuring (arity must match)</i>

_, second = pair;  <i>// _ discards explicitly</i>

first = pair[0];  <i>// tuple indexing: inferred int</i></code></pre>

Rebinding in the same scope is rejected; inner blocks may shadow cleanly:

<pre><code>example(x) {
  y = x + 1;
  <i>// y = y * 2;                  // ✗ Rebinding in the same scope</i>
  z = {
    y = 0;
    y
  };  <i>// ✓ Nested block shadows y</i>
  y + z
}</code></pre>

---

## 3. Numbers and Exact vs. IEEE Arithmetic

Integers (`int`) are unbounded mathematical integers; fixed-width names such as `u8` (`int[0..=255]`) and `i32` are ordinary domain aliases. Floating-point arithmetic uses strict IEEE 754 `f64`/`f32` by default, and exact rationals use the `r` suffix. There are no implicit conversions between `int`, `f64`, and `rat`.

<pre><code>q = 7 <b>div</b> 2;  <i>// 3 (Euclidean integer division)</i>

r = -7 <b>mod</b> 2;  <i>// 1 (remainder is always non-negative)</i>

h = <b>f64</b>(7) / 2;  <i>// 3.5 (explicit conversion by type application)</i>

t = 1r / 3r;  <i>// exact rational 1/3</i>

big = 2^100;  <i>// exact unbounded int; ^ is right-associative</i>

m = 1_000_000;

hex = 0xFF;

b: <b>u8</b> = 255;  <i>// u8 = int[0..=255]; 256 is a compile error</i>

w: <b>i32</b> = shl(1, 30);  <i>// bit operations are named functions</i>
<i>// bad = 7 / 2;                  // ✗ `/` is defined on float and rat only</i></code></pre>

Division by zero is tracked in the type system via domain intersection types:

<pre><code>half(n) = n <b>div</b> 2;  <i>// int (2 is proven nonzero)</i>

ratio(a, b) = a <b>div</b> b;  <i>// int | #divByZero</i>

safe = ratio(a, b) <b>else</b> <b>#divByZero</b> -&gt; 0;  <i>// int</i></code></pre>

---

## 4. Strings as Morphisms

Core built-in string types are `Utf8String` (the sole string-literal type, aliased as `String`, modeled as `int[0..<len] -> char32`), `Bytes`, and `char32`; standard-library codec layers extend the same morphism and `::` view model to `U8String`, `Utf16String`, `Utf32String`, `char8`, and `char16` ([III.3](../03-core-calculus-and-semantics/03-collections-and-remapping.md)). Interpolation `"total: ${a + b}"` desugars directly to `"total: " ++ Utf8String(a + b)`, preserving every facet (including taint and units) across interpolation boundaries. Seven bounded `Utf8String` primitives provide direct, zero-ladder character and byte access: `from_codepoint(cp)` (total on `int[0..=0xD7FF, 0xE000..=0x10FFFF]`), `s.char_at(i)`, `s.slice(start, end)`, `s.byte_at(i)`, `s.len`/`s.count`/`s.byte_len`, `s.bytes`, and `str_from_bytes(bs)`.

<pre><code>s = "Hello" ++ ", " ++ "world";

msg = "total: ${a + b}";

n = s::len;  <i>// code-point count</i>

c = s::codepoints[0] <b>else</b> <b>#outOfBounds</b> -&gt; <b>char32</b>(" ");

ws = s.split(" ");

doc = """
  line one
  line two
  """;  <i>// strips closing-delimiter indent</i></code></pre>

---

## 5. Functions, Uniform Call, and Named Arguments

Every function parameter may be passed positionally, by parameter name in any order, or as a positional prefix followed by a named suffix. Uniform call syntax (`x.f(a)`) passes `x` as `f`'s first argument. Parenthesized calls saturate (filling defaults), `...` curries remaining parameters, and brackets `f[x]` index one level without filling defaults.

<pre><code>double(x) = x * 2;

clamp(v, lo, hi) -&gt; <b>int</b> = <b>if</b> v &lt; lo <b>then</b> lo <b>else</b> <b>if</b> v &gt; hi <b>then</b> hi <b>else</b> v;

greet(name: <b>Utf8String</b>, punct = "!") = "Hi, ${name}${punct}";

g1 = greet("Al");  <i>// "Hi, Al!"</i>

g2 = greet("Al", punct: "?");  <i>// "Hi, Al?"</i>

g3 = greet("Al", ...);  <i>// curried: (punct: Utf8String) -&gt; Utf8String</i>

y = 5.double.clamp(0, 8);  <i>// clamp(double(5), 0, 8)</i></code></pre>

User binary functions can be written infix with `~name~` without introducing custom operator precedence:

<pre><code>plus(p: Point, v: <b>Vec</b>) = Point(x: p.x + v.dx, y: p.y + v.dy);

moved = origin ~plus~ step;  <i>// identical to plus(origin, step)</i></code></pre>

---

## 6. Structs, Structural Unions, and Exhaustive `match`

Structs are structural records whose constructors take named fields in any order. Updating fields uses `with { ... }`. Unions combine structs and atoms via `|`, and `match` checks exhaustiveness and narrows types on every arm.

<pre><code><b>struct</b> Point { x: <b>f64</b>, y: <b>f64</b> }

<b>struct</b> Circle { center: Point, r: <b>f64</b>[&gt; 0.0] }

<b>struct</b> Rect { w: <b>f64</b>[&gt; 0.0], h: <b>f64</b>[&gt; 0.0] }

<b>type</b> Shape = Circle | Rect;

p1 = Point(x: 1.0, y: 2.0);

p2 = p1 <b>with</b> { x = 3.0 };

area(s: Shape) -&gt; <b>f64</b> {
  <b>match</b> s { Circle(r:) -&gt; 3.141592653589793 * r * r, Rect(w:, h:) -&gt; w * h }
}</code></pre>

Operator-built patterns (`|`, ranges, `is`) are always explicitly parenthesized so patterns never need a precedence table:

<pre><code>classify(n: <b>int</b>) = <b>match</b> n { (0..=9) -&gt; <b>#digit</b>, (-1 | 10) -&gt; <b>#edge</b>, _ -&gt; <b>#other</b> };</code></pre>

---

## 7. Failure Handling and Optional Chaining

Loose failure atoms propagate through `?.` and arithmetic until handled explicitly in a single `else` clause (`else #atom -> fallback`, `else (#a | #b) -> fallback`, multi-arm `else #a -> x, #b -> y`, explicit wildcard `else #_ -> fallback` / `else _ -> fallback`) or `match`. Bare `else` without a pattern + `->` (`E_SYN_BARE_ELSE`) and chained `else ... else ...` (`E_SYNTAX_CHAINED_ELSE`) are forbidden.

<pre><code>priceOf(items, id) = items[id]?.price * (1.0 + taxRate);  <i>// inferred: f64 | #notFound</i>

<i>// Caller narrows #notFound explicitly:</i>
total = priceOf(catalog, sku) <b>else</b> <b>#notFound</b> -&gt; 0.0;</code></pre>

---

## 8. The Power Gallery (20 Capabilities)

Each numbered snippet below is self-contained (free identifiers represent typed inputs) and illustrates a capability that falls directly out of Zed's core design.

<pre><code><i>// 1 — Deterministic parallel float sum: bit-identical at any core count.</i>
total = readings &gt;&lt; (+);

<i>// 2 — Scatter and gather share one kernel normal form; the planner picks the strategy.</i>
histA = words.group(w -&gt; w.len).count;

histB = <b>for</b> n <b>in</b> 0..=maxLen { words.where(w -&gt; w.len == n).count };

<i>// 3 — Edit distance: one recurrence executes as memoized pull or wavefront push by demand.</i>
d[i][j] = min(d[i - 1][j] + 1, d[i][j - 1] + 1, d[i - 1][j - 1] + cost(a[i], b[j]))
  <b>with</b> d[-1][j <b>in</b> -1..&lt;b::len] = j + 1, d[i <b>in</b> 0..][-1] = i + 1;

<i>// 4 — Finite-state text scan automatically parallelized via transition-table prefix scan.</i>
state[i] = csvStep(state[i - 1], text::codepoints[i]) <b>with</b> state[-1] = <b>#outsideQuotes</b>;

<i>// 5 — Speculative parallel search with automatic cancellation on first lower-key hit.</i>
firstPrime = (<b>for</b> i <b>in</b> n.. { i }).where(isPrime).first;

<i>// 6 — Non-empty chunks eliminate the empty-group / flush-last-group bug statically.</i>
sessions = clicks.chunkBy(c -&gt; c.userId).map(s -&gt; Session(start: s.first.time, count: s.count));

<i>// 7 — Time travel and undo are plain field reads over ::frames (retained only if demanded).</i>
run = <b>loop</b> t {
  <b>while</b> t &lt; edits::len &amp;&amp; !closed;
  <b>initial</b> .doc = empty;
  doc' = doc.patch(edits[t]);
};

past = run::frames[run::len - 2].doc <b>else</b> <b>#outOfBounds</b> -&gt; empty;

<i>// 8 — Spreadsheet incrementality: editing one input row recomputes only the dirty cone.</i>
<b><i>@memoized</i></b>
report = sales
  .join(costs, on: <b>#sku</b>)
  .group(((s, c)) -&gt; s.region)
  .map(rows -&gt; rows.map(((s, c)) -&gt; margin(s, c)).sum);

<i>// 9 — Injection flaws rejected statically by taint facets; sanitizers are auditable.</i>
<i>// Rejected: `rows = exec(db, "SELECT * WHERE name = " ++ userName);` (untrusted taint)</i>
rows = exec(db, "SELECT * WHERE name = " ++ sanitize(userName));  <i>// clean</i>

<i>// 10 — Dimensional analysis checked statically with lossless unit algebra.</i>
energy = m * v * v / 2;  <i>// energy::units == "J" (kg m^2/s^2)</i>
<i>// Rejected: `bad = energy + force;` (incompatible units: J vs N)</i>

<i>// 11 — Embedded grammar: one declaration yields type, parser, and canonical serializer.</i>
<i>// Binary bit-packed protocols (RFC 791/793 TCP/IP): see `02-02 §7.1` &amp; `zed/lib/net/tcp_ip_stack.zed`.</i>
<b>struct</b> Vec3 <b>grammar</b> { "(" x: <b>f64</b> "," y: <b>f64</b> "," z: <b>f64</b> ")" }

v = Vec3.parseText("(1.0, 2.0, 3.0)") <b>else</b> <b>#syntaxError</b> -&gt; Vec3(x: 0.0, y: 0.0, z: 0.0);

s = v.serializeText;  <i>// parseText(serializeText(v)) == v</i>

<i>// 12 — Demand-pruned multi-output computation: unreferenced fields never execute.</i>
stats(data: [<b>f64</b>]) {
  n = <b>f64</b>(data::len);
  .mean = data.sum / n;
  .sd = (data.map(x -&gt; (x - mean)^2).sum / n).sqrt;
}

m = stats(xs).mean;  <i>// sd subgraph is pruned statically</i>

<i>// 13 — Invert any finite map in one keyspace remap; grouping is reflected in the type.</i>
whoTeaches = teacherOf <b>as</b> (teacher -&gt; course) <b>into</b> (course -&gt; teacher -&gt; _);

<i>// 14 — Port-isolated service: splitting client/server is a deployment cut, not RPC glue.</i>
main(m: <b>MainArgs</b>) {
  m.stdout &lt;- m.stdin.map(q -&gt; lookup(db, q) <b>else</b> <b>#notFound</b> -&gt; <b>#unknown</b>);
}

<i>// 15 — Exhaustive compile-time checking over small finite domains.</i>
<b><i>@exhaustive</i></b>
romanDigit(n: <b>int</b>[1..=9]) -&gt; <b>Utf8String</b> {
  <b>match</b> n {
    1 -&gt; "I",
    2 -&gt; "II",
    3 -&gt; "III",
    4 -&gt; "IV",
    5 -&gt; "V",
    6 -&gt; "VI",
    7 -&gt; "VII",
    8 -&gt; "VIII",
    9 -&gt; "IX",
  }
} <b>test</b> { 1 -&gt; "I", 4 -&gt; "IV", 9 -&gt; "IX" }

<i>// 16 — Resilient batch pipelines preserve structured per-item failure provenance.</i>
out = files.map(read).map(parse).map(transform);

bad = out.where(r -&gt; r <b>is</b> not Row);

<i>// 17 — Window-2 recurrence compiles to a two-slot ring when ::frames is not demanded.</i>
pos[i <b>in</b> 0..&lt;n] = 2 * pos[i - 1] - pos[i - 2] + accel(pos[i - 1]) * dt^2
  <b>with</b> pos[-1] = p0, pos[-2] = p0 - v0 * dt;

last = pos[n - 1] <b>else</b> <b>#outOfBounds</b> -&gt; p0;

<i>// 18 — Demand-driven indexes: scan-only maps compile to flat arrays with no index built.</i>
report = logs.map(rowCost).sum;

<i>// 19 — Non-associative recurrence (Kadane) parallelized via (max, +) affine composition.</i>
cur[i] = max(xs[i], cur[i - 1] + xs[i]) <b>with</b> cur[-1] = 0;

best = cur &gt;&lt; max <b>else</b> <b>#empty</b> -&gt; 0;

<i>// 20 — Generic JSON decoder specialized at compile time via partial evaluation (mix).</i>
<b>struct</b> User { id: <b>int</b>, name: <b>Utf8String</b> }

u: User | <b>#parseError</b>(..) = Json.decode(text);

ok: User | <b>#parseError</b>(..) = Json.decode("{\"id\": 5, \"name\": \"John\"}");</code></pre>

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
