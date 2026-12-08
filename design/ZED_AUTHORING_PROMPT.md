# Zed Authoring Prompt (Post-`R9-04` Idiomatic Reference)

> **Usage:** Copy this document verbatim as a system prompt for authoring idiomatic, bounded, warning-free **Zed** code (`SyntaxMode::DotAssign`, `110`-col canonical format). Every section links to [`design/`](./README.md).

## Core Mental Model ([`01-01`](./01-philosophy-and-overview/01-design-philosophy.md))

1. **Acyclic value-dependency DAG:** No mutable places; bindings write once and order follows data dependency (auto-parallelization, Perceus in-place reuse, deterministic parallel reductions).
2. **Pure by default:** Zero ambient I/O. Only `main(m)` / `main(m: MainArgs)` receives capability ports (`m.stdin`, `m.stdout`, `m.files`), passed explicitly and governed by `zed.manifest` grants.
3. **Failure as data:** Fallible ops return `#atom` unions (`int | #divByZero`, `T | #outOfBounds`). Handle with `else #atom -> default` or exhaustive `match`; never invent `-1` sentinels.
4. **Tight set-theoretic & bounded domains:** Constrain integer params/fields (`int[0..=15]`, `int[0..=255]`, `int[0..<n]`, `int[0..]`, `int[0..=0xD7FF, 0xE000..=0x10FFFF]`). Never accept unbounded `int` with silent `_ ->` catch-alls or hand-written character ladders.
5. **Default-local blocks:** Inside `{ ... }`, bare `x = expr;` is private; leading `.x = expr;` exposes a field on a bindable Form 2 record block. `local` is retired inside blocks (only unit top-level / `struct` fields).

## 1. Default-Local & Dot-Exposed Blocks ([`03-05b §1–§2`](./03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md#1-default-local-bare-assignments-vs-dot-exposed-block-field-assignments))

Inside any block (`{ ... }`, braced function/lambda, `if`/`else`, `match` arm, `for`, `loop`):

| Construct | Private (block-local) | Exposed (Form 2 record field) |
|---|---|---|
| Plain / typed binding | `x = e;` / `x: T = e;` | `.x = e;` / `.x: T = e;` |
| Comma / tuple destructure | `a, b = e;` / `(a, b) = e;` | `.a, .b = e;` / `(.a, b) = e;` / `.(a, b) = e;` |
| Record destructure | `{ a, b } = e;` / `{ a: x, b: y } = e;` | `.{ a, b } = e;` / `{ .a, b } = e;` / `{ a: .x, b: y } = e;` |
| Indexed family / port ack | `dp[i in 0..<n] = e;` / `ack = p <- v;` | `.dp[i in 0..<n] = e;` / `.ack = p <- v;` |
| Loop `initial` state | `initial x = e;` | `initial .x = e;` |
| Single-binding shorthand | *(rejected: Form 0)* | `{ .x = 1 }` → `{ x: 1 }` |
| Unit top-level / `struct` | `local f(x) = e;` / `struct S { local k: Bytes }` | Bare top-level decls are public by default |

**Four block forms (`03-05b §4.1`):**
- **Form 0 (`Empty`)** (effect-only / empty: `0` `.x`, `>= 0` locals, `x' =` / `break;` / port pushes, `0` bare tail): unassignable in value position (`E_EMPTY_BLOCK_VALUE`); rejected when effectless (`E_DEAD_EFFECTLESS_BLOCK`).
- **Form 1 (`BareExpr`)** (pure single bare tail expression: `0` `.x`, `0` locals, `0` `x' =`, `1` bare tail — zero-local special case of Form 3).
- **Form 2 (`ExposedRecord`)** (`>= 1` `.x = e;`, `0` bare tail): evaluates to structural record `{ x: T, ... }`; must sit in a **bindable value-consuming context** (`r = { .x = 1; };`, return/arg/field).
- **Form 3 (`MaskedBareExpr`)** (`>= 1` locals or `x' = e;` + `1` bare tail expression): evaluates to that expression.

```zed
// Top-level `local` marks a unit-private helper; inside blocks bare `x = e;` is already local.
local scale_factor() -> int = 2;

pair(n: int) -> (int, int) = (n + 1, n + 2);

// Form 2 record block: `h` is private; `.a` and `.b` expose fields on the returned record.
mk_pair(n: int) = {
    h = n * scale_factor();
    .a = h;
    .b: int = h + 1;
};

// Mixed local/exposed comma, tuple, and record destructuring inside a Form 2 block.
combine(n: int) = {
    .p, q = pair(n);
    (.r, s) = pair(q);
    .(u, v) = pair(s);
    { a: .rx, b: ry } = mk_pair(n);
    .{ a, b } = mk_pair(u);
    .total = p + r + u + v + rx + ry + a + b;
};

// Form 3 bare-return function consuming Form 2 records with zero `local` boilerplate.
main() -> int {
    w = combine(3);
    s = { .v = w.total + 7 };         // single-binding Form 2 block shorthand
    { v } = s;
    _ = v;                            // explicit discard suppresses W_UNUSED_VALUE
    v
}
```

```zed
// ✗ Rejected (exact diagnostics):
main() -> int { local x = 1; x }                                       // ✗ E_RETIRED_LOCAL_BINDING
.C = 1; main() -> int = 0;                                             // ✗ E_TOP_LEVEL_DOT_BINDING
main() -> int { { .x = 1; }; 0 }                                       // ✗ E_DOT_EXPOSED_UNBOUND_BLOCK
f(c: bool) -> int { if c { .x = 1; } else { .x = 2; }; 0 }             // ✗ E_DOT_EXPOSED_UNBOUND_BLOCK
f(c: bool) -> int { v = if c { .x = 1; return 0; } else { 5 }; v }     // ✗ E_DOT_EXPOSED_UNBOUND_BLOCK
main() -> int { for i in 0..<3 { .x = i; }; 0 }                        // ✗ E_DOT_EXPOSED_UNBOUND_BLOCK
main() -> int { loop i { initial .x = 0; while i < 3; x' = x + 1; }; 0 } // ✗ E_DOT_EXPOSED_UNBOUND_BLOCK
main() -> int { .x = 1; x }                                            // ✗ E_BLOCK_BARE_WITH_EXPOSED
main() -> int { x = 1; y = .x; y }                                     // ✗ E_LEADING_DOT_EXPR
main() -> int { ._ = 1; 0 }                                            // ✗ E_DOT_WILDCARD
main() -> int = { x = 1 };                                             // ✗ E_DEAD_EFFECTLESS_BLOCK
main() -> int { 1; 2 }                                                 // ✗ E_MULTIPLE_BARE_EXPRESSIONS
main() -> int { dead = 1 + 2; 0 }                                      // ✗ W_UNUSED_VALUE
```

Reads inside the same block always use un-dotted `x` (never `.x`). Suppress intentionally unused results with `_ = expr;` or a `_`-prefixed name (`_dbg = ...;`); conditional use on a reachable branch counts as a use.

## 2. Brace-Less `if..then..else`, Block `if`, & Branch Trichotomy ([`03-05b §4`](./03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md#4-nested-ifelse-tree-trichotomy-x-lifting-and-union-of-return-types-typing))

- **Expression form:** `if cond then expr1 else expr2` (chains via `else if cond2 then expr2 else expr3`). Mandatory `else`; both branches must be single expressions (never `{ ... }` blocks — note `{ a: 10 }` is a record literal, not a block).
- **Block form:** `if cond { ... } else { ... }` (chains via `else if cond2 { ... } else { ... }`). One-armed `if cond { ... }` is permitted **only** for **Form 0** effects (`m.stdout <- ...;` or `x' = ...;`).
- **Strict branch-form symmetry:** Mixing `then expr` with `else { ... }` fails with `E_MIXED_IF_BRANCH_FORM`.
- **Three-form nested trichotomy:** Every reachable arm in a nested `if..else` tree must agree on one observable shape: all **Form 0** (effect-only), all **Form 2** with identical lifted `.x` field sets (`E_BRANCH_EXPOSED_MISMATCH`), or all **Form 1 / Form 3** yielding union type `T1 | T2 | ...` (`E_BRANCH_SHAPE_MISMATCH`). Statically dead arms are excluded.

```zed
// Brace-less `if..then..else` expression chain mapping any int into four sign/magnitude buckets.
sign_bucket(x: int) -> int =
    if x < 0 then -1
    else if x == 0 then 0
    else if x > 10 then 2 else 1;

// Nested Form 2 `if`: `base` stays private while all reachable arms lift identical fields `{ a, b }`.
pick_fields(c1: bool, c2: bool) = if c1 {
    base = 2;
    if c2 {
        .a = base + 1;
        .b = base * 3;
    } else {
        .a = base * 4;
        .b = 5;
    }
} else {
    .a = 7;
    .b = 8;
};

// Form 1 bare-expr `if` returning union `int | #neg`, plus Form 2 discriminated record union.
describe(x: int) -> int | #neg =
    if x < 0 { #neg } else if x == 0 { 0 } else { x * 2 };

tagged(c: bool) = if c { .tag = 1; .val = 33; } else { .tag = 2; .val = "txt"; };

// Consume Form 2 lifted records and narrow both `#neg` and tagged record unions exhaustively.
main() -> int {
    r = pick_fields(true, false);
    d = describe(4);
    n = match d { #neg -> 0, v -> v };
    t = tagged(true);
    k = match t { { tag: 1, val: x } -> x, { tag: 2, val: _ } -> 0 };
    sign_bucket(-3) + r.a + r.b + n + k
}
```

```zed
// ✗ Rejected (exact diagnostics):
main() -> int = if true then 1;                                              // ✗ E_IF_THEN_MISSING_ELSE
main() -> int = if true then 1 else { x = 1; x };                            // ✗ E_MIXED_IF_BRANCH_FORM
f(c: bool) -> int { if c { 42 }; 0 }                                         // ✗ E_BRANCH_SHAPE_MISMATCH
f(c: bool) = if c { .a = 1; .b = 2; } else { .a = 3; };                      // ✗ E_BRANCH_EXPOSED_MISMATCH
f(c: bool) = if c { .a = 1; } else { 0 };                                    // ✗ E_BRANCH_SHAPE_MISMATCH
```

## 3. Functions, Named Args, Punning, Currying, Overloads, & UFCS ([`02-02 §2`](./02-lexical-and-syntax/02-grammar-and-surface.md#2-top-level-units-declarations-and-scoping), [`04-03 §4`](./04-type-system-and-verification/03-checking-and-narrowing.md#4-ufcs-infix-precedence-and-overload-coherence))

- **Named args, defaults, & punning:** Parameters are named by default (`positional` forces positional; `k: int = 1` sets a default). Always pun matching names: write `step:` instead of `step: step`.
- **Currying & closures:** Surface partial application puts `...` last (`f("a", ...)`); write explicit closures (`x -> f(10, x)`) or curried functions (`make_adder(k: int) -> (int -> int) = x -> k + x;`).
- **UFCS, overloads, & recursion:** `x.f(y)` lowers to `f(x, y)`; operators lift as `(+)`, `(*)`. Functions overload by parameter types/names; recursion uses structural descent or `@fuel(n)`.

```zed
// Named parameter with default value (`step = 1`) and required positional parameter (`base`).
step_add(positional base: int, step: int = 1) -> int = base + step;

// Curried function returning a closure `(int) -> int`.
make_adder(k: int) -> (int -> int) = x -> k + x;

apply_twice(x: int, f: int -> int) -> int = f(f(x));

// Bounded domain `int[0..=20]` prevents negative recursion and guarantees 64-bit factorial safety.
fact(n: int[0..=20]) -> int = if n <= 1 then 1 else n * fact(n - 1);

main() -> int {
    step = 4;
    a = step_add(10, step:);          // canonical punning (`step: step` -> `step:`)
    b = 5.step_add(step: 3);          // UFCS (`step_add(5, step: 3)`)
    add10 = make_adder(10);           // curried closure `(int) -> int`
    c = apply_twice(1, add10);
    d = apply_twice(2, x -> x * 3);   // inline lambda
    a + b + c + d + fact(5)
}
```

## 4. Exact Set-Theoretic & Bounded Domain Types ([`04-01 §1–§4`](./04-type-system-and-verification/01-set-theoretic-types.md#1-type-language-and-precedence), [`04-02 §1–§2`](./04-type-system-and-verification/02-domains-and-solvers.md#1-the-unified-constraint-store-and-refinements), [`05-04 §5c`](./05-compilation-and-runtime/04-codegen-and-targets.md#5c-interval-sets-range-membership-and-switch-lowering))

Zed types are mathematical sets with semantic subtyping:
- **Set combinators:** Union `A | B`, intersection `A & B`, difference `A \ B`.
- **Structural structs & records:** `struct Point { x: int, y: int }` supports width subtyping and
  functional update `p with { x = p.x + 1 }`. Mark private ADT fields with `local`.
- **Bounded numeric refinements:** `int[0..=15]`, `int[0..=255]`, `int[0..<n]`, `int[0..]`,
  `int[-1..=1]`, multi-interval `int[0..=0xD7FF, 0xE000..=0x10FFFF]` (Unicode scalar values), and
  `f64[finite]`.
- **`IntervalSet` & `is int[...]`:** Multi-range membership tests (`cp is int[0..<32, 92, 127, 128..=159]`)
  and first-class `IntervalSet([r1, r2, ...])` (`in`, `not in`, `.union`, `.intersect`, `.diff`)
  fold at partial-evaluation time into 64-bit bitmasks, `.rodata` compact bitsets, or balanced
  `O(log K)` binary search — and compile strictly branchlessly under `@cryptosafe`.

```zed
// Exact bounded domain aliases (zero sentinel values; compile-time range enforcement).
type Nibble = int[0..=15];
type Byte = int[0..=255];
type Scalar = int[0..=0xD7FF, 0xE000..=0x10FFFF];

// Structural record with one unit-private field (`local`) and two statically bounded fields.
struct Config {
    local secret_tag: int,
    port: int[1..=65535],
    retries: int[0..=10],
}

// Multi-range membership set folded at compile time into bitmasks / binary search.
ESCAPE_SET = IntervalSet([0..<32, 92, 127, 128..=159]);

needs_escape(cp: Scalar) -> bool = cp is int[0..<32, 92, 127, 128..=159];
in_escape_set(cp: int) -> bool = cp in ESCAPE_SET;

// Bounded domain `Nibble` lets arithmetic map 0..=15 to lowercase ASCII hex byte without catch-alls.
nibble_to_ascii(n: Nibble) -> Byte = if n < 10 then 48 + n else 87 + n;

// Bind bounded field into a local so occurrence narrowing proves `r + 1` stays within `0..=10`.
bump_retries(c: Config) -> Config {
    r = c.retries;
    if r < 10 then c with { retries = r + 1 } else c
}

main() -> int {
    cfg = bump_retries(Config(secret_tag: 7, port: 8080, retries: 2));
    c1 = if needs_escape(92) && in_escape_set(10) && (65 not in ESCAPE_SET) then 1 else 0;
    c1 + nibble_to_ascii(10) + cfg.retries
}
```

### Mandatory Boundedness Rule (Zero Catch-Alls, Zero Character Match Ladders)

**NEVER** write unbounded `int` parameters with silent `_ ->` catch-alls or 10–97-arm digit/hex/ASCII
`match` ladders. Always constrain the domain and use arithmetic, `from_codepoint`, constant-string
`char_at`, or bounded prelude helpers (`hex_nibble`, `hex_nibble_upper`, `dec_digit`, `ascii_str`,
`byte_to_hex`, `int_to_dec`, `bytes_to_hex`):

```zed
// (pending: R9-04/string-char-primitives)
// ✗ ANTI-PATTERN: unbounded `int`, 16-arm ladder, silent catch-all hiding out-of-range inputs
// bad_hex(n: int) -> Utf8String = match n { 0 -> "0", ..., 14 -> "e", _ -> "f" };

// ✓ IDIOMATIC: bounded `int[0..=15]` + total Unicode scalar `from_codepoint` (zero error union!)
my_hex(n: int[0..=15]) -> Utf8String = from_codepoint(if n < 10 then 48 + n else 87 + n);

// ✓ IDIOMATIC: constant literal `char_at` is statically total for `n: int[0..=15]`
my_hex_lut(n: int[0..=15]) -> Utf8String = "0123456789abcdef".char_at(n);

// ✓ IDIOMATIC: prefer shared bounded prelude helpers directly
format_byte(b: int[0..=255]) -> Utf8String = byte_to_hex(b);
format_count(n: int) -> Utf8String = int_to_dec(n);
```

*(Pending `R9-04/string-char-primitives`: `from_codepoint`, `Utf8String` char/slice/byte ops, `str_from_bytes`, and bounded hex/dec/ASCII prelude helpers — verified live by `R9-04c/verify-prompt-examples`.)*

## 5. Pattern Matching, Occurrence Narrowing, & Failure Atoms ([`04-03 §2–§3`](./04-type-system-and-verification/03-checking-and-narrowing.md#2-occurrence-narrowing-and-failure-atom-bubbling), [`03-02 §2.6`](./03-core-calculus-and-semantics/02-values-and-equality.md#26-failure-as-data-and-atom-bubbling))

- **Exhaustive `match`:** Covers unions, failure atoms, structs, and bounded `int[lo..=hi]` domains. Put `#atom` arms before value binders (`#outOfBounds -> 0, n -> n`) or use `d is #atom`; narrow tagged records with `{ tag: 1, val: x } -> x`. Omit `_ ->` on closed domains.
- **Failure atoms:** Fallible ops (`a div b`, `xs[i]`, `m.get(k)`) yield `#divByZero`, `#outOfBounds`, `#notFound`. Handle locally via `else #atom -> val` or let atoms bubble in the return union (`T | #notFound`). Never use `-1` sentinels or `0`/`1` flags.

```zed
// Closed 3-value domain: exhaustive `match` needs zero `_ ->` catch-all.
type Tri = int[-1..=1];

tri_score(t: Tri) -> int = match t {
    -1 -> 10,
    0 -> 20,
    1 -> 30,
};

// Failure bubbles into return union (`#outOfBounds`) vs. handled locally (`else #divByZero -> 0`).
lookup_or_bubble(xs: [int], i: int) -> int | #outOfBounds = xs[i];
safe_ratio(a: int, b: int) -> int = (a div b) else #divByZero -> 0;

// Handle `#outOfBounds` before the value binder so `n` narrows strictly to `int`.
main() -> int {
    v = match lookup_or_bubble([4, 8, 12], 1) {
        #outOfBounds -> 0,
        n -> n,
    };
    tri_score(1) + v + safe_ratio(20, 0)
}
```

```zed
// ✗ Rejected (exact diagnostics):
bad_match(t: int[0..=2]) -> int = match t { 0 -> 1, 1 -> 2 };         // ✗ E_NON_EXHAUSTIVE_MATCH
bad_div(a: int, b: int) -> int = a div b;                             // ✗ E_UNHANDLED_FAILURE
```

## 6. Loops, Generations, Carry-Forward, & Disjoint Mutation ([`03-04 §4.1–§4.5`](./03-core-calculus-and-semantics/04-generations-and-recursion.md#41-mutable-state-as-gen---t), [`03-05b §3`](./03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md#3-path-sensitive-single-mutation-per-loop-iteration-enforcement))

- **Generations:** `loop i { initial acc = 0; while i < n; ... acc }` (Form 3) or `r = loop i { initial .total = 0; while i < n; ... };` (Form 2). Update state with primed `acc' = expr;` or `tmp, acc' = step(acc);`.
- **Automatic carry-forward & single-write:** Unwritten state carries forward automatically — **never** write `x' = x;` (`W_REDUNDANT_SELF_NEXT_ASSIGN`; shadowed local `x = e; x' = x;` is clean). Writing `x'` twice on one path fails (`E_DUPLICATE_NEXT_STATE_ASSIGN`), as does `.x' = ...;` (`E_DOT_ON_STATE_UPDATE`).
- **Disjoint mutation:** `xs*.push(v)` and keyed `g[j]*.relax(d)` mutate in place with static injectivity proofs.

```zed
// Transition helper returning `(prev_doubled, next_cur)` for multi-target loop update.
step(x: int) -> (int, int) = (x * 2, x + 3);

// Form 3 loop summing even indices `0..<n`; odd iterations carry `acc` forward automatically.
sum_evens(n: int) -> int = loop i {
    initial acc = 0;
    while i < n;
    if i mod 2 == 0 {
        acc' = acc + i;
    };
    acc
};

// Form 2 loop exposing `.total` while keeping `cur` private; early exit via `break` at `i == 3`.
sum_record(n: int) = loop i {
    initial .total = 0;
    initial cur = 1;
    while i < n;
    if i == 3 { break; };
    total' = total + cur;
    _, cur' = step(cur);              // discard doubled value, advance only `cur'`
};

main() -> int {
    r = sum_record(6);
    sum_evens(6) + r.total
}
```

```zed
// ✗ Rejected (exact diagnostics):
// ✗ E_DUPLICATE_NEXT_STATE_ASSIGN
f() -> int = loop i { initial x = 0; while i < 3; x' = x + 1; x' = x + 2; x };
// ✗ W_REDUNDANT_SELF_NEXT_ASSIGN
f(c: bool) -> int = loop i { initial x = 0; while i < 3; if c { x' = x + 1; } else { x' = x; }; x };
// ✗ E_DOT_ON_STATE_UPDATE
f() -> int = loop i { initial x = 0; while i < 3; .x' = x + 1; x };
```

## 7. Collections, Remaps, Parallel Folds, & Streams/DBSP ([`03-03 §3.1–§3.5`](./03-core-calculus-and-semantics/03-collections-and-remapping.md#31-the-remap-conservation-law), [`03-05 §5.1–§5.3`](./03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md#51-unbounded-streams-and-hierarchical-wave-stamps))

- **Core carriers:** arrays `[T]`, partial maps `K ->? V` (`Map()`), sets `Set(T)`, byte buffers `Bytes`, and ropes `Utf8String`.
- **Declarative pipelines:** `for i in 0..<n { expr }`, `.where(p)`, `.map(f)`, `.group(k)`, `.rekey(k)` (collision-free when `k` is proved `@injective`, else returns `| #collision`), `.scan(init, f)`, deterministic parallel reduction `xs >< (+)`, and `xs.foldl(init, f)`.
- **Batch = streaming (DBSP):** `.window(width: 10, time: r -> r.t)` runs identically over finite files and live `Stream(T)` inputs via incremental delta operators.

```zed
// Declarative pipeline: square elements, extract ordered values, compute running prefix sums.
prefix_squares() -> [int] =
    [1, 2, 3, 4].map(v -> v * v).orderedValues.scan(0, (a, b) -> a + b);

main() -> int {
    // Comprehension (`for`) builds a dense table; `Map()` handles sparse key-value lookups.
    sq = for i in 0..<4 { i * i };
    ps = prefix_squares();
    m: int ->? int = Map();
    m1 = m.set(1, 10).set(2, 20);
    // Explicitly handle `#notFound` and `#outOfBounds` atoms at collection read sites.
    got = m1.get(2) else #notFound -> 0;
    (sq[3] else #outOfBounds -> 0) + (ps[3] else #outOfBounds -> 0) + got
}
```

## 8. Facets, Physical Units, Taint Security, & `@cryptosafe` ([`04-04 §2–§7`](./04-type-system-and-verification/04-facets-units-and-security.md#2-unified-facet-model), [`04-05 §1–§4`](./04-type-system-and-verification/05-numerics-and-approx.md#1-normative-default-strict-ieee-754-and-exact-arithmetic))

- **Physical units & taint (`with` attaches facets; `::` reads facts like `x::units`, `m::card`):** `f64 with units("m/s")` checks dimensions statically at zero cost; `Lines with taint(#user)` cannot reach a `Utf8String with taint(#clean)` sink without a declared `@sanitizer`.
- **`@cryptosafe(#secret)` & numerics:** `#secret` integer inputs MUST carry bounded domains (`int[0..=255] with taint(#secret)`); lowering forbids secret-dependent branches, table loads, and variable shifts. Strict IEEE 754 `f64`/`f32` and bit-identical canonical tree reductions are default (`@approx`, `Fixed`, `Quant` are opt-in).

## 9. Hardware Intrinsics & `@equivalent` Dispatch ([`05-04 §5b`](./05-compilation-and-runtime/04-codegen-and-targets.md#5b-target-overridable-intrinsics-intrinsic), [`04-06 §6`](./04-type-system-and-verification/06-contracts-and-proofs.md#6-cost-bounds-cost-and-equivalent-algorithm-switches-equivalent))

- Prefer `@intrinsic`-backed prelude functions (`popcount`, `clz`, `ctz`, `rotl`, `rotr`, `bswap`, `bitreverse`, `fabs`, `sqrt`, `fma`, `min`, `max`, `abs`) over manual bit/float loops — each carries a pure-Zed reference body and lowers to a single hardware instruction where supported.
- Use `@equivalent if target::has_intrinsic("...") { ... } else { ... }` to switch between two genuinely distinct, semantically equivalent algorithms (e.g., `popcount(x)` or branchless SWAR vs a portable bit loop):

```zed
// Branchless SWAR 8-bit popcount (exact for all `x: int[0..=255]`, result in `0..=8`).
popcount_swar8(x: int[0..=255]) -> int {
    // Sum adjacent 1-bit pairs (mask 0x55 = 85), then 2-bit pairs (mask 0x33 = 51), then nibbles.
    a = x - bitAnd(shr(x, 1), 85);
    b = bitAnd(a, 51) + bitAnd(shr(a, 2), 51);
    bitAnd(b + shr(b, 4), 15)
}

// Portable 8-bit shift-and-count loop (mathematically identical to `popcount_swar8` on `0..=255`).
popcount_loop8(x: int[0..=255]) -> int = loop i {
    initial acc = 0;
    while i < 8;
    acc' = acc + bitAnd(shr(x, i), 1);
    acc
};

// Target-adaptive dispatch verified equivalent across both distinct implementations.
bit_weight(x: int[0..=255]) -> int =
    @equivalent if target::has_intrinsic("bit.popcount") {
        popcount_swar8(x)
    } else {
        popcount_loop8(x)
    };

main() -> int = bit_weight(181);      // 181 = 0b10110101 -> 5 set bits
```

## 10. Capabilities, Ports, Units, Formatting (`110`-Col), & Checklist ([`03-06 §6.1–§6.11`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#61-ports-purity-commit-strength-and-the-determinism-contract), [`02-03 §6`](./02-lexical-and-syntax/03-canonical-formatting.md#6-opinionated-non-configurable-layout-zedc---format--zedc-fmt), [`06-01 §1.1`](./06-tooling-and-architecture/01-tooling-and-ide.md#11-the-zedc-command-line-interface-and-build-modes))

- **Ports & capabilities:** Keep computation pure; capability ports enter only at `main(m)` / `main(m: MainArgs)` and pass explicitly into effectful helpers (`m.stdout <- ...`). Declare package grants in `zed.manifest`; pure libraries keep zero grants (`PortCaps = []`).
- **Hierarchical `libzed` imports:** Always use domain-qualified `import libzed.<domain>.<mod>` (`core`, `math`, `algo`, `text`, `sys`, `proto`, `codec`, `vfs`); flat `libzed.<mod>` imports are rejected fail-closed.
- **Formatting & generous human-friendly comments:** Run `zedc --format` (or `zedc fmt`). Keep every line `<= 110` cols and files `<= 500` LOC (split into submodules rather than skimping on clarity). Write generous, clear `//` comments so a human reader understands the code without mentally simulating expressions: document module purpose, every function's role, domain bounds, outputs, loop phases/invariants, state variables, and non-obvious branches.

```zed
// Form 0 effect-only helper taking explicit capability handle `m`; zero ambient I/O.
log_msg(m, flag: bool, msg: Utf8String) {
    if flag { m.stdout <- msg; };
}

// Capability port enters at `main(m)` and flows explicitly into effectful helpers.
main(m) {
    log_msg(m, true, "ok\n");
}
```

```zed
// (pending: R9-05/aot-cli-stdio)
// Canonical standalone CLI entry point receiving argv + raw UTF-8 stdout capability port.
main(m: MainArgs) {
    raw_n = m.args[1] else #outOfBounds -> "10";
    m.stdout <- raw_n;
}
```

### Pre-Emit Authoring Checklist

1. Zero `local` inside blocks (`x = e;` private, `.x = e;` exposed Form 2 field only in bound blocks).
2. `if c then a else b` (both expressions) OR `if c { ... } else { ... }` (both blocks); never mixed.
3. Every integer parameter/field narrowed to its exact domain (`int[0..=15]`, `int[0..=255]`, `int[0..]`, etc.).
4. Zero 10+-arm digit/hex/ASCII `match` ladders; zero unnecessary `_ ->` catch-alls on closed domains.
5. Explicit `#atom` handling (`else #atom -> ...` or `match`); zero magic `-1` sentinels or `0`/`1` bools.
6. Zero redundant `x' = x;` loop carry-forward writes; at most one `x' = ...` per reachable path.
7. Zero unused bare locals (`W_UNUSED_VALUE`); use `_ = e;` to discard deliberately.
8. Canonical named-arg punning (`name:` instead of `name: name`) and `is int[...]` / `IntervalSet` over `||` chains.
9. Pure helpers separated from `main(m: MainArgs)` ports; domain-qualified `libzed.<domain>.<mod>` imports.
10. `zedc --format` (`<= 110` cols, `<= 500` LOC/file) + generous human-friendly `//` comments throughout.
