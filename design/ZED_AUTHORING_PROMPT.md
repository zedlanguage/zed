# Zed Authoring Prompt (Authoritative Idiomatic `DotAssign` Reference)

> **Usage:** Copy this document verbatim as a system prompt for authoring idiomatic, bounded, warning-free **Zed** code (`SyntaxMode::DotAssign`, **2-space** indent, `110`-col `CanonFmt`), including durable multi-module codebases (Section 10) and pure-Zed self-hosting compiler modules (`zed/selfhost/`). Every section links to [`design/`](./README.md).
> **Full Normative Grammar (PEG):** To check exact valid Zed syntax or lexical productions, read [`zed/grammar/syntax.peg`](../zed/grammar/syntax.peg), [`zed/grammar/lexical.peg`](../zed/grammar/lexical.peg), and [`zed/grammar/notation.peg`](../zed/grammar/notation.peg) ([online on GitHub](https://github.com/ZedPL/zedc/tree/main/zed/grammar)), or fetch MCP resources `zed://grammar/full` (`zed://grammar/syntax`, `zed://grammar/lexical`, `zed://grammar/notation`) / MCP prompt `zed-grammar` from `zedc mcp`.
> **Complete Compiler CLI Reference:** For every `zedc` global switch, subcommand, flag, shorthand, and environment variable, read [`docs/CLI_REFERENCE.md`](../docs/CLI_REFERENCE.md) ([online on GitHub](https://github.com/ZedPL/zedc/blob/main/docs/CLI_REFERENCE.md)), or fetch MCP resource `zed://docs/cli-reference` / MCP prompt `zed-cli` from `zedc mcp`.
> **Normative Docstring & Commenting Standard:** See [`06-01 §1.2 Normative Docstring & Commenting Standard`](./06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard) ([online on GitHub](https://github.com/ZedPL/zedc/blob/main/design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard)).

## Core Mental Model ([`01-01`](./01-philosophy-and-overview/01-design-philosophy.md))

1. **Acyclic value-dependency DAG:** Zero mutable places; bindings write once and execution follows data dependency (auto-parallelization, Perceus in-place reuse, bit-identical parallel reductions).
2. **Pure by default:** Zero ambient I/O. Capability ports enter only at `main(m)` / `main(m: MainArgs)` (`m.args`, `m.stdin`, `m.stdout`, `m.stderr`, `m.env`, `main::files`, binary `readBytes`/`writeBytes`/`readStdinBytes`), passed explicitly and governed by `zed.manifest` grants (`fs`/`port(Files)`, `pmu`/`bench`/`port(Pmu)`, etc.).
3. **Failure as data:** Fallible ops return `#atom` unions (`int | #divByZero`, `T | #outOfBounds`, `#ok(V) | #err(E)`). Handle in a single `else` clause (`else #atom -> fallback`, `else #a -> d1, #b -> d2`, `else { #a -> d1, #_ -> d2 }`) or exhaustive `match`; never invent `-1` sentinels or chain `else ... else ...`.
4. **Tight set-theoretic & bounded domains:** Constrain numeric params/fields (`int[0..=15]`, `int[0..=255]`, `int[0..<n]`, `int[0..]`, `int[0..=0xD7FF, 0xE000..=0x10FFFF]`, `f64[finite]`). Never accept unbounded `int` with silent `_ ->` catch-alls or hand-written character ladders.
5. **Default-local blocks (`DotAssign`):** Inside `{ ... }`, bare `x = e;` is ALWAYS local; leading `.x = e;` exposes a Form 2 block/record field. `local` is retired inside blocks (valid ONLY on unit top-level decls and private `struct` fields).
6. **`<= O(n log n)` & Perceus `RC=1` discipline:** Use iterative loops over flat `[T]` arenas + integer IDs, never unbounded recursion or `O(n^2)` scans, and never alias an array in its own `.set` error arm.

## 1. Default-Local & Dot-Exposed Blocks + Four-Form Rules ([`03-05b §1–§2`](./03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md#1-default-local-bare-assignments-vs-dot-exposed-block-field-assignments))

Inside any block (`{ ... }`, braced function/lambda, `if`/`else`, `match` arm, `for`, `loop`):

| Construct | Private (block-local) | Exposed (Form 2 record field) |
|---|---|---|
| Plain / typed binding | `x = e;` / `x: T = e;` | `.x = e;` / `.x: T = e;` |
| Comma / tuple destructure | `a, b = e;` / `(a, b) = e;` | `.a, .b = e;` / `(.a, b) = e;` / `.(a, b) = e;` |
| Record destructure | `{ a, b } = e;` / `{ a: x, b: y } = e;` | `.{ a, b } = e;` / `{ .a, b } = e;` / `{ a: .x, b: y } = e;` |
| Indexed family / port ack | `dp[i in 0..<n] = e;` / `ack = p <- v;` | `.dp[i in 0..<n] = e;` / `.ack = p <- v;` |
| Loop `initial` state | `initial x = e;` | `initial .x = e;` |
| Single-binding shorthand | *(rejected: Form 0)* | `{ .x = 1 }` → `{ x: 1 }` |
| Unit top-level / `struct` | `local f(x) = e;` / `local struct S` / `local type T` / `struct S { local k: Bytes }` | Bare top-level decls are public by default (`.x` rejected) |

**Four block forms ([`03-05b §2.1`](./03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks-part2.md#21-the-four-block-forms-under-default-local-polarity)):**
- **Form 0 (`Empty`):** `0` `.x`, `>= 0` locals, effectful (`x' =`, `break;`, port push), `0` bare tail. Unassignable in value position (`E_EMPTY_BLOCK_VALUE`); rejected when effectless (`E_DEAD_EFFECTLESS_BLOCK`).
- **Form 1 (`BareExpr`):** `0` `.x`, `0` locals, `0` `x' =`, `1` bare tail expression (zero-local Form 3).
- **Form 2 (`ExposedRecord`):** `>= 1` `.x = e;`, `0` bare tail → structural record `{ x: T, ... }`. **MUST** sit in a bindable value-consuming context (`r = { .x = 1; };`, return/arg/field/`.x`).
- **Form 3 (`MaskedBareExpr`):** `>= 1` locals or `x' = e;` + `1` bare tail expression → evaluates to that tail.

Inside blocks, every local must be bound above its use (top-down order), and same-block reads always use un-dotted `x` (never `.x`). Suppress intentional discards with `_ = expr;` or `_name = expr;`.

```zed
// Top-level `local` marks a private helper; inside blocks bare `x = e;` is already local.
local scale_factor() -> int = 2;

pair(n: int) -> (int, int) = (n + 1, n + 2);

// Form 2 record block: `h` is private; `.a` and `.b` expose fields on the returned record.
mk_pair(n: int) {
  h = n * scale_factor();
  .a = h;
  .b: int = h + 1;
}

// Mixed local/exposed comma, tuple, and record destructuring inside a Form 2 block.
combine(n: int) {
  .p, q = pair(n);
  (.r, s) = pair(q);
  .(u, v) = pair(s);
  { a: .rx, b: ry } = mk_pair(n);
  .{ a, b } = mk_pair(u);
  .total = p + r + u + v + rx + ry + a + b;
}

// Form 3 bare-return function consuming Form 2 records with zero `local` boilerplate.
main() -> int {
  w = combine(3);
  s = {
    .v = w.total + 7;
  };  // single-binding Form 2 block shorthand
  { v } = s;
  _ = v;  // explicit discard suppresses W_UNUSED_VALUE
  v
}
```
```zed
// ✗ Rejected (exact diagnostics):
main() -> int { local x = 1; x }                  // ✗ E_RETIRED_LOCAL_BINDING
.C = 1; main() -> int = 0;                        // ✗ E_TOP_LEVEL_DOT_BINDING
main() -> int { { .x = 1; }; 0 }                  // ✗ E_DOT_EXPOSED_UNBOUND_BLOCK
f(c: bool) -> int { if c { .x = 1; } else { .x = 2; }; 0 } // ✗ E_DOT_EXPOSED_UNBOUND_BLOCK
// ✗ E_DOT_EXPOSED_UNBOUND_BLOCK
f(c: bool) -> int { v = if c { .x = 1; return 0; } else { 5 }; v }
main() -> int { for i in 0..<3 { .x = i; }; 0 }   // ✗ E_DOT_EXPOSED_UNBOUND_BLOCK
// ✗ E_DOT_EXPOSED_UNBOUND_BLOCK
main() -> int { loop i { initial .x = 0; while i < 3; x' = x + 1; }; 0 }
main() -> int { .x = 1; x }                       // ✗ E_BLOCK_BARE_WITH_EXPOSED
main() -> int { x = 1; y = .x; y }                // ✗ E_LEADING_DOT_EXPR
main() -> int { ._ = 1; 0 }                       // ✗ E_DOT_WILDCARD
main() -> int { .(.a, b) = (1, 2); a + b }        // ✗ E_REDUNDANT_DOT_EXPOSURE
main() -> int { .(_, _) = (1, 2); 0 }             // ✗ E_EMPTY_DOT_EXPOSURE
main() -> int = { x = 1 };                        // ✗ E_DEAD_EFFECTLESS_BLOCK
f(m) { r = { m.stdout <- "a"; }; _ = r; }         // ✗ E_EMPTY_BLOCK_VALUE
main() -> int { 1; 2 }                            // ✗ E_MULTIPLE_BARE_EXPRESSIONS
main() -> int { dead = 1 + 2; 0 }                 // ✗ W_UNUSED_VALUE
```

## 2. Brace-Less `if..then..else`, Block `if`, & Branch Trichotomy ([`03-05b §4`](./03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks-part3.md#4-nested-ifelse-tree-trichotomy-x-lifting-and-union-of-return-types-typing))

- **Expression form:** `if cond then expr1 else expr2` (chains via `else if cond2 then expr2 else expr3`). Mandatory `else` (`E_IF_THEN_MISSING_ELSE`); both arms must be single non-block `Or` expressions (`{ a: 1 }` is a record literal, not a block). Parenthesize an error tail inside a branch: `if c then (f() else #e -> 0) else 1` (unparenthesized `else #e -> 0` attaches outside the whole `if`).
- **Block form:** `if cond { ... } else { ... }` (chains via `else if cond2 { ... } else { ... }`). One-armed `if cond { ... };` is valid **only** for **Form 0** effects (`m.stdout <- ...;` or `x' = ...;`).
- **Strict branch-form symmetry:** Mixing `then expr` with `else { ... }` fails with `E_MIXED_IF_BRANCH_FORM`.
- **Three-form trichotomy (`if` and `match`):** Every reachable arm in a nested `if..else` or `match` must agree on one shape: all **Form 0** (effect-only), all **Form 2** with identical lifted `.x` field sets (`E_BRANCH_EXPOSED_MISMATCH`), or all **Form 1 / Form 3** yielding union `T1 | T2 | ...` (`E_BRANCH_SHAPE_MISMATCH`). Statically dead arms are excluded.

```zed
// Brace-less `if..then..else` expression chain mapping any int into four sign buckets.
bucket(x: int) -> int = if x < 0 then -1 else if x == 0 then 0 else if x > 10 then 2 else 1;

// Nested Form 2 `if`: `base` stays private; all reachable arms lift identical `{ a, b }`.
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

// Form 1 bare-expr `if` returning `int | #neg`, plus Form 2 discriminated record union.
describe(x: int) -> int | #neg = if x < 0 { #neg } else if x == 0 { 0 } else { x * 2 };

tagged(c: bool) = if c {
  .tag = 1;
  .val = 33;
} else {
  .tag = 2;
  .val = "txt";
};

// Consume Form 2 lifted records and narrow `#neg` and tagged record unions exhaustively.
main() -> int {
  r = pick_fields(true, false);
  d = describe(4);
  n = match d { #neg -> 0, v -> v };
  t = tagged(true);
  k = match t { { tag: 1, val: x } -> x, { tag: 2, val: _ } -> 0 };
  bucket(-3) + r.a + r.b + n + k
}
```
```zed
// ✗ Rejected (exact diagnostics):
main() -> int = if true then 1;                          // ✗ E_IF_THEN_MISSING_ELSE
main() -> int = if true then 1 else { x = 1; x };        // ✗ E_MIXED_IF_BRANCH_FORM
f(c: bool) -> int { if c { 42 }; 0 }                     // ✗ E_BRANCH_SHAPE_MISMATCH
f(c: bool) = if c { .a = 1; .b = 2; } else { .a = 3; };  // ✗ E_BRANCH_EXPOSED_MISMATCH
f(c: bool) = if c { .a = 1; } else { 0 };                // ✗ E_BRANCH_SHAPE_MISMATCH
```

## 3. Functions, Punning, UFCS, Operators, & Overloads ([`02-02 §2–§3`](./02-lexical-and-syntax/02-grammar-and-surface.md#2-top-level-units-declarations-and-scoping), [`04-03 §4`](./04-type-system-and-verification/03-checking-and-narrowing.md#4-ufcs-infix-precedence-and-overload-coherence))

- **Arguments & canonical punning:** Function args accept positional prefix + named suffix (never positional after named, `E_POSITIONAL_AFTER_NAMED`); defaults use `k: int = 1`; `struct` constructors are **strictly named-only**. **Always pun matching names** — `CanonFmt` rewrites `x: x` → `x:` in calls `f(step:)`, struct ctors `Point(x:, y:)`, records `{ x:, y: }`, and patterns `{ x:, y: }` / `Point(x:, y:)`.
- **UFCS, member suffixes, & infix:**
  - `x.f(y)` lowers to `f(x, y)`; unary `x.prop` reads field `prop` if `x` guarantees it, else invokes zero-arg `prop(x)` (`xs.len`, `m.orderedValues`, `h.finish`).
  - `x?.field` propagates **loose** failure atoms without unwrapping (rejected on family data atoms declared in a `type`).
  - `a ~op~ b` = `op(a, b)` (parenthesize adjacent arithmetic, except RHS `-lit`); `x*.m(...)` is disjoint in-place mutation; `x::facet` reads facets (`::len`, `::domain`, `::frames`, `::units`, `::cost`).
- **Operators, tuples, & lambdas:** One-tuples retain trailing comma: `(a,)`. `&&`/`||` are sequential short-circuit; `&&&`/`|||` are parallel-eligible temporal short-circuit (never mix `&&`/`&&&` or `||`/`|||` unparenthesized). `/` is float/rat; Euclidean integer division/modulus are `div`/`mod` (`b == 0 -> #divByZero`). Concatenation is `++`. `^` is right-assoc tighter than unary `-` (write `(-1).abs`, never `-1.abs`). Single simple lambda param omits parens (`x -> x + 1`); multi/typed params take parens (`(a, b) -> a + b`).
- **Overloads & recursion:** Order-independent by parameter domain/names (`E_OVERLOAD_OVERLAP`); recursion uses structural/numeric descent, `@measure(e)`, or `@fuel(n)`.

```zed
// Parameter with default value (`step = 1`); callers may pass positionally or by name.
step_add(base: int, step: int = 1) -> int = base + step;

// Curried function returning a closure `(int) -> int`.
make_adder(k: int) -> int -> int = x -> k + x;

apply_twice(x: int, f: int -> int) -> int = f(f(x));

// Bounded `int[0..=20]` prevents negative recursion and guarantees 64-bit factorial safety.
fact(n: int[0..=20]) -> int = if n <= 1 then 1 else n * fact(n - 1);

main() -> int {
  step = 4;
  a = step_add(10, step:);  // canonical punning (`step: step` -> `step:`)
  b = 5.step_add(step: 3);  // UFCS (`step_add(5, step: 3)`)
  add10 = make_adder(10);  // curried closure `(int) -> int`
  c = add10(add10(1));
  d = apply_twice(2, x -> x * 3);  // inline lambda
  a + b + c + d + fact(5)
}
```

## 4. Set-Theoretic Types, Bounded Domains, `match`, & Failure Atoms ([`04-01 §1–§4`](./04-type-system-and-verification/01-set-theoretic-types.md#1-type-language-and-precedence), [`04-03 §2–§3`](./04-type-system-and-verification/03-checking-and-narrowing.md#2-occurrence-narrowing-and-failure-atom-bubbling), [`05-04 §5c`](./05-compilation-and-runtime/04-codegen-and-targets.md#5c-interval-sets-range-membership-and-switch-lowering))

- **Type combinators:** Union `A | B`, intersection `A & B`, difference `(A | B) \ C` (never mix `\` with `|`/`&` unparenthesized), complement `!T`. Generics use parentheses (`Map(K, V)`, `Set(T)`, `Stream(T)`), never `<...>`. Unions on arrow LHS require parens: `(int | #a) -> int`; single-tuple key uses `((A, B)) -> C`.
- **Structs & records:** `struct S { local tag: int, x: int }` supports width subtyping and functional update `s with { x = s.x + 1 }`. Braced `{ f: T }` is a structural record type; `{..}` is open record.
- **Bounded domains & `IntervalSet`:** `int[0..=15]`, `int[0..=255]`, `int[0..<n]`, `int[0..]`, `int[0..=0xD7FF, 0xE000..=0x10FFFF]`, `f64[finite]`. Multi-range `cp is int[0..<32, 92, 127, 128..=159]` (and `is not`) and `IntervalSet([...])` (`in`, `not in`, `.union`, `.intersect`, `.diff`) fold at PE time into 64-bit bitmasks, `.rodata` bitsets, or `O(log K)` binary search (and lower branchlessly under `@cryptosafe`).
- **Failure atoms, typed `?` holes, & algebraic unions:** Fallible ops (`a div b`, `xs[i]`, `m.get(k)`) yield `#divByZero`, `#outOfBounds`, `#notFound`. Algebraic results use bare or payload atoms (`#ok(V) | #err(E)`; reject `#e()`; use `#e(..)` in type position for any payload). Handle locally via `else #atom -> val` or `else (#a | #b) -> val` (bare `e else val` is `E_SYN_BARE_ELSE`; prefer explicit `#atom` over `else _ ->`), or let atoms bubble in return unions. Use `?` in expression or type-annotation positions for compiler-assisted typed holes (`E_TYPED_HOLE`), queried with sorted subtype-compatible in-scope candidates and verified repairs via `zedc query --holes --json [--dot-assign]`.
- **Exhaustive `match`:** Operator patterns **MUST** be parenthesized: `(a | b)`, `(0..=9)`, `(n is T)`, `(is T)`. Put `#atom` arms before value binders (`#outOfBounds -> 0, n -> n`), narrow tagged records with `{ tag: 1, val: x } -> x`, and omit `_ ->` on closed domains.

```zed
// Exact bounded domain aliases (zero sentinel values; compile-time range enforcement).
type Nibble = int[0..=15];

type Byte = int[0..=255];

type Scalar = int[0..=0xD7FF, 0xE000..=0x10FFFF];

// Structural record with a unit-private field (`local`) and two statically bounded fields.
struct Config { local secret_tag: int, port: int[1..=65535], retries: int[0..=10] }

// Multi-range membership set folded at compile time into bitmasks / binary search.
ESCAPE_SET = IntervalSet([0..<32, 92, 127, 128..=159]);

needs_escape(cp: Scalar) -> bool = cp is int[0..<32, 92, 127, 128..=159];

in_escape_set(cp: int) -> bool = cp in ESCAPE_SET;

// Bounded `Nibble` maps 0..=15 to lowercase ASCII hex byte with zero catch-alls.
nibble_to_ascii(n: Nibble) -> Byte = if n < 10 then 48 + n else 87 + n;

// Bind bounded field to a local so occurrence narrowing proves `r + 1` stays in `0..=10`.
bump_retries(c: Config) -> Config {
  r = c.retries;
  if r < 10 then c with { retries = r + 1 } else c
}

main() -> int {
  cfg = bump_retries(Config(secret_tag: 7, port: 8080, retries: 2));
  c1 = if needs_escape(92) && in_escape_set(10) && 65 not in ESCAPE_SET then 1 else 0;
  c1 + nibble_to_ascii(10) + cfg.retries
}
```

### Mandatory Boundedness, Symbolic Constants & Grouped Maps Rule (Zero Magic Numbers, Zero Catch-Alls, Zero Character Match Ladders)

1. **Zero bare magic numeric constants:** NEVER write bare integers when a constant has a domain or hardware meaning (e.g. `✗ op == 34 && inst.rn == 31 && inst.rd == 29` or `✗ op <= 3 || op >= 5 && op <= 8 || op == 30 || op == 32`). Every opcode, register, tag, flag, and wire code MUST carry a descriptive name.
2. **Use bare `#atom`s for internal discriminants; group numeric constant families into auto-total maps (or bijective maps `K <-> V`):**
   - If a tag/enum only exists inside Zed (no external numeric ABI/wire value), use bare atoms directly (`type LogicOp = #bic | #orn | #eon;`) — never integer codes.
   - If a constant family maps symbolic names to fixed numeric values (opcodes, registers, wire/ELF/Wasm/ABI constants), **NEVER** write flat `A64_LOGIC_BIC = 0; A64_LOGIC_ORN = 1; A64_LOGIC_EON = 2;` clusters — group them into a constant map `A64_LOGIC = { #bic -> 0, #orn -> 1, #eon -> 2 };` (or a bijective map `K <-> V` with `.inv`, which resolves before UFCS shadowing and constant-folds during elaboration, `#143`) and index directly via `A64_LOGIC[#bic]` or `A64_LOGIC[op]`. The static checker automatically proves in-domain lookups total (zero `#notFound`, zero `else` boilerplate), and universal PE (`S0`) folds constant-key lookups to bare immediates at compile time with zero runtime overhead.
   - Replace long numeric disjunction chains (`op == 30 || op == 32 || ...`) with named `IntervalSet`s, multi-range `is int[...]`, or atom sets.
3. **Preserve exact singleton types on named constants:** ALWAYS omit widening `: int` or `: int[lo..=hi]` annotations on top-level integer constants (write `A64_INSN_BYTES = 4;`, NEVER `A64_INSN_BYTES: int = 4;`) so `zed-check` retains exact singleton types (`int[4..=4]`) across workspace flattening without spurious `#divByZero` or shift-bound diagnostics.
4. **Zero unbounded catch-alls or character match ladders:** **NEVER** write unbounded `int` parameters with silent `_ ->` catch-alls or 10–97-arm digit/hex/ASCII `match` ladders (e.g. `✗ bad_hex(n: int) = match n { 0 -> "0", ..., 14 -> "e", _ -> "f" };`). Constrain the domain (`int[0..=15]`, `int[0..=255]`, `int[0..<n]`, `f64[finite]`) and use arithmetic, `from_codepoint`, constant `char_at`, or `zed/prelude/text.zed` (`hex_nibble`, `hex_nibble_upper`, `dec_digit`, `ascii_str`, `byte_to_hex`, `int_to_dec`, `bytes_to_hex`).

```zed
// Prefer bare atoms when an internal discriminant needs no wire integer encoding.
type LogicOp = #bic | #orn | #eon;

// Group related wire constants into auto-total maps (zero `#notFound` on domain keys!).
A64_LOGIC = { #bic -> 0, #orn -> 1, #eon -> 2 };

// Bijective map (`K <-> V`) makes forward and `.inv` inverse lookup statically total.
A64_REG = { #fp <-> 29, #lr <-> 30, #sp <-> 31 };

// Name every hardware/domain constant instead of scattering bare magic integers.
is_frame_reg(reg: int[0..=31]) -> bool {
  fp = A64_REG[#fp];
  lr = A64_REG[#lr];
  sp = A64_REG[#sp];
  reg == fp || reg == lr || reg == sp
}

logic_code(op: LogicOp) -> int = A64_LOGIC[op];

main() -> int {
  inv_reg = A64_REG.inv[30];
  logic_code(#orn) + A64_REG[inv_reg] + (if is_frame_reg(A64_REG[#sp]) then 10 else 0)
}
```
```zed
// ✓ IDIOMATIC: bounded `int[0..=15]` + total `from_codepoint` (zero error union!)
my_hex(n: int[0..=15]) -> Utf8String = from_codepoint(if n < 10 then 48 + n else 87 + n);

// ✓ IDIOMATIC: constant literal `char_at` is statically total for `n: int[0..=15]`
my_hex_lut(n: int[0..=15]) -> Utf8String = "0123456789abcdef".char_at(n);

// ✓ IDIOMATIC: compose bounded nibble/digit primitives
format_byte(b: int[0..=255]) -> Utf8String = my_hex(shr(b, 4)) ++ my_hex(bitAnd(b, 15));

format_digit(d: int[0..=9]) -> Utf8String = from_codepoint(48 + d);
```
```zed
// Closed 3-value domain: exhaustive `match` needs zero `_ ->` catch-all.
type Tri = int[-1..=1];

tri_score(t: Tri) -> int = match t { -1 -> 10, 0 -> 20, 1 -> 30 };

// Failure bubbles (`#outOfBounds`) vs. handled locally (`else #divByZero -> 0`).
lookup_or_bubble(xs: [int], i: int) -> int | #outOfBounds = xs[i];

safe_ratio(a: int, b: int) -> int = a div b else #divByZero -> 0;

// Handle `#outOfBounds` before the value binder so `n` narrows strictly to `int`.
main() -> int {
  v = match lookup_or_bubble([4, 8, 12], 1) { #outOfBounds -> 0, n -> n };
  tri_score(1) + v + safe_ratio(20, 0)
}
```

```zed
// ✗ Rejected (exact diagnostics):
bad_match(t: int[0..=2]) -> int = match t { 0 -> 1, 1 -> 2 };  // ✗ E_NON_EXHAUSTIVE_MATCH
bad_div(a: int, b: int) -> int = a div b;                      // ✗ E_UNHANDLED_FAILURE
bad_else(a: int, b: int) -> int = a div b else 0;              // ✗ E_SYN_BARE_ELSE
bad_hole(x: int) -> int = ?;                                   // ✗ E_TYPED_HOLE
```

## 5. Loops, Generations, Mutating Methods (`*.`), & `::frames` Lookback ([`03-04 §4.1–§4.6`](./03-core-calculus-and-semantics/04-generations-and-recursion.md#41-mutable-state-as-gen---t), [`03-05b §3`](./03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks-part2.md#3-path-sensitive-single-mutation-per-loop-iteration-enforcement))

- **Standard mutation notation (with vs. without leading `.`) & the two ways to read results out:** Inside `loop [t] { ... }`, bare `x` always reads step `t - 1` (pre-update) and `x'` defines step `t` (`x' = next;`, `x' <- e;`, or `x*.m(...)`). Any statement/expression in the loop except pre-step `while` guards (`E_GEN_PRIMED_READ`) may read `x'`, DAG-scheduled after `x'` computes (cycles fail with `E_GEN_BREAK_CHECKPOINT_CYCLE`). Never mix Form 2 dot-exposure and Form 3 bare tail (`E_BLOCK_BARE_WITH_EXPOSED`):
  1. **Form 3 — Bare trailing expression (no leading `.`):** Declare private `initial acc = 0;`, update `acc' = next;`, and end with a single bare tail **`acc'`** to return the **final** post-step value `s_N` (or `s_0` on `0` steps). **Trap:** ending with bare `acc` returns the **penultimate** value `s_{N-1}`!
  2. **Form 2 — Dot-exposed final-frame record (leading `.`):** Omit any bare tail and dot-expose state either on `initial .x = e0;` (read as `r.x` — works even when `x'` is updated inside `if`/`match` branches) or on a top-level update `.x' = next;` (read as `r.x'`; nested `.x' = ...;` inside `if`/`match` fails with `E_DOT_ON_STATE_UPDATE`), commonly extracted inline via `loop i { initial .out: [int] = []; ... out' = out.push(i); }.out` or `loop i { initial acc = 0; ... .acc' = acc + v; }.acc'`.
- **Mutating method calls (`inst*.method(...)`) — pure methods, zero `mut`:** Inside `method()` itself there is **no in-place mutation and no `mut` keyword** — write an ordinary pure method reading `this` and returning the updated value (`this with { ... }` or `S(...)`):
  - **State-only (`-> S`):** `c*.bump(d);` desugars to `c' = c.bump(d);`.
  - **State + return value (`-> (S, R)`):** `old = c*.take(d);` desugars to `(c', old) = c.take(d);` (commits `result.0` as `c'`, yields `result.1`).
  - **Nested paths & zero-alloc execution:** `outer.sub.c*.m(a)` / `g[j]*.m(a)` peels fields/indices, calls `m` once on the leaf, and rebuilds back to `outer'` / `g'`. Loop `Theta` SROA + hot inlining keeps fields in CPU registers (`0 B` heap), and heap-resident structs reuse dead `RC == 1` slots in place via Perceus.
- **Carry-forward & single-write:** Unwritten state carries forward automatically — **never** write `x' = x;` (`W_REDUNDANT_SELF_NEXT_ASSIGN`; shadowed local `x = f(); x' = x;` is clean). Writing `x'` twice on one path fails (`E_DUPLICATE_NEXT_STATE_ASSIGN`), as does nested/non-loop `.x' = ...;` (`E_DOT_ON_STATE_UPDATE`). `for x in xs { ... }` also supports `while`/`until`/`break;` stops.
- **Lookback, retention, & injective `for` waves:** Inside a named loop `w = loop t { ... }`, read earlier steps with proved lag `k >= 1` via `w::frames[t - k].x` and seed negative sentinels via `initial w::frames[-2].p = -1;`. Outside the loop, bound retained history with `w::frames with bound(k)` (`O(k)` ring; zero history allocated unless `::frames` is demanded in runtime code). `break;` checkpoints tag skipped step fields with `#skippedByBreak`. Disjoint batch mutation uses `xs*.push(v)` / `g[j]*.relax(d)` with static injectivity proofs.

```zed
// Transition helper returning `(prev_doubled, next_cur)` for multi-target loop update.
step(x: int) -> (int, int) = (x * 2, x + 3);

// Form 3 loop summing even `0..<n`; odd steps carry `acc` forward automatically.
sum_evens(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  if i mod 2 == 0 {
    acc' = acc + i;
  };
  acc'
};

// Form 2 loop exposing `.total` while keeping `cur` private; `break` exits at `i == 3`.
sum_record(n: int) = loop i {
  initial .total = 0;
  initial cur = 1;
  while i < n;
  if i == 3 {
    break;
  };
  total' = total + cur;
  _, cur' = step(cur);  // discard doubled value, advance only `cur'`
};

main() -> int {
  r = sum_record(6);
  sum_evens(6) + r.total
}
```

```zed
struct Counter { n: int, step: int }

// Pure methods (no `mut`): return `Counter` (`-> S`) or `(Counter, int)` (`-> (S, R)`).
Counter.bump(d: int) -> Counter = this with { n = this.n + d };

Counter.take(d: int) -> (Counter, int) = (this with { n = this.n + d }, this.n);

// Readout 1 (Form 3): private `initial c`, bare trailing `c'` returns final state.
count_tail(k: int) -> int {
  final_c = loop i {
    initial c = Counter(n: 0, step: 2);
    while i < k;
    c*.bump(c.step);
    c'
  };
  final_c.n
}

// Readout 2 (Form 2): dot-exposed final frame (`initial .c` -> `r.c`, `.seen'`).
count_frame(k: int) -> int {
  r = loop i {
    initial .c = Counter(n: 0, step: 2);
    initial seen = 0;
    while i < k;
    old = c*.take(c.step);
    .seen' = seen + old;
  };
  r.c.n + r.seen'
}

main() -> int = count_tail(4) + count_frame(4);
```

```zed
// ✗ Rejected (exact diagnostics):
// ✗ E_DUPLICATE_NEXT_STATE_ASSIGN
f() -> int = loop i { initial x = 0; while i < 3; x' = x + 1; x' = x + 2; x' };
// ✗ W_REDUNDANT_SELF_NEXT_ASSIGN
f(c: bool) = loop i { initial x = 0; while i < 2; if c { x' = 1; } else { x' = x; }; x' };
// ✗ E_DOT_ON_STATE_UPDATE
f(c: bool) -> int = loop i { initial x = 0; while i < 3; if c { .x' = x + 1; }; x' };
```

## 6. Collections, `as`/`into` Remaps, `><` Reductions, `.patch`/`.splice`, & `Stream`/DBSP ([`03-03 §3.1–§3.5`](./03-core-calculus-and-semantics/03-collections-and-remapping.md#31-the-remap-conservation-law), [`03-04 §4.5`](./03-core-calculus-and-semantics/04-generations-and-recursion.md#45-batch-mutation-patch-and-positional-edits-splice), [`03-05 §5.1–§5.3`](./03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md#51-unbounded-streams-and-hierarchical-wave-stamps))

- **Core carriers & methods:** Arrays `[T]` (`.push`, `.pop`, `.set`, `.slice`, `.concat`, `.len`, plus direct-array `O(1)` `0 B` `.first`/`.last`, `0 B` `.fold`/`.foldl`, fused `StrJoin` on `[Utf8String].concat(sep)`, and `O(N)` `ArrayPush` pure `.flatMap`, `#138`/`#144`), partial maps `K ->? V` / `Map(K, V)` and bijective maps `K <-> V` / `K <->? V` (`.inv` resolves before UFCS shadowing, `#143`; `Map()`, `.get`, `.set`, `.remove`, `.contains`), sets `Set(T)` (`.union`, `.intersect`, `.diff`), `Bytes`, ropes `Utf8String` (7 bounded primitives: `from_codepoint`, `.char_at`, `.slice`, `.byte_at`, `.len`/`.count`/`.byte_len`, `.bytes`, `str_from_bytes`; plus `.split`, `.lower`, `.upper`, `.trim`).
- **Declarative pipelines & `as`/`into` remapping:** `for i in 0..<n { e }`, `.where(p)`, `.whereMap(f)`, `for x in xs where match { ... }`, parallel temporal short-circuit quantifiers (`.any`, `.all`, `.none`, `.find`), `.map(f)`, `.group(k)`, `.rekey(k)` (collision-free if `@injective`, else `| #collision`), `.scan(init, f)` (optional `#canonicalTree` / `#parallel` / `#sequential`), `.sort(asc k1, desc k2)`, `.orderedValues`, `.foldl(init, f)`. General keyspace reshapes `m as (k -> v) into (k2 -> v2)` obey the **Remap Conservation Law** (repack/widen/truncate; silent key merging is rejected); output join terms support `&&` (inner), `&& ?` (left), `&& !` (anti-join), `||` (outer), and `==` (exact alignment).
- **Deterministic parallel reductions (`><`):** `xs >< (+) [policy]` where policy is `tree` (default canonical balanced binary tree — bit-identical floats across core counts, `O(ε log n)` error), `compensated` (Neumaier compensated sum on canonical tree, `O(ε)`), or `unordered` (opt-in reassociation). Operators never silently lift over loose failure atoms; split valid/failed entries with `.where` before folding.
- **Batch edits & streaming (DBSP):** `m.patch({ k -> #set(v) | #insert(v) | #delete })` performs atomic keyed updates; `xs.splice({ i -> [#set(v), #insert(w), #delete] })` performs positional edits without mid-wave index shifting. `Stream(T)` pipelines with `.window(width: 10, time: r -> r.t, lateness: 5, late: #drop)` run identically over finite files and live streams via incremental DBSP deltas.

```zed
// Declarative pipeline: square elements, extract ordered values, compute prefix sums.
prefix_squares() -> [int] {
  sq = [1, 2, 3, 4].map(v -> v * v).orderedValues;
  sq.scan(0, (a, b) -> a + b)
}

lookup_or_zero(m: int ->? int, k: int) -> int = m.get(k) else #notFound -> 0;

main() -> int {
  // Comprehension (`for`) builds a dense table; `Map()` handles sparse key-value lookups.
  sq = for i in 0..<4 { i * i };
  ps = prefix_squares();
  m: int ->? int = Map();
  m1 = m.set(1, 10).set(2, 20);
  // Explicitly handle `#notFound` and `#outOfBounds` atoms at collection read sites.
  got = lookup_or_zero(m1, 2);
  (sq[3] else #outOfBounds -> 0) + (ps[3] else #outOfBounds -> 0) + got
}
```

## 7. Advanced Constructs: Memoization, Grammars, Stores, Theories, Contracts, Intrinsics, FFI, & Resources

| Feature | Exact Surface Syntax & Normative Rules | Spec Link |
|---|---|---|
| **`@memoized`** | `@memoized f(n: int[0..]) -> int = ...;` / `@memoized for i in 0..<N { ... }`. Pure deterministic code only; SCC-invariant params auto-factored out of keys; single-free `@memoizationArena`. | [`05-05 §4`](./05-compilation-and-runtime/05-runtime-and-parallelism.md#4-memoization-memoized-and-unified-arena-taxonomy) |
| **Bijective Grammars** | `struct Vec3 grammar { "(" x: f64 "," y: f64 "," z: f64 ")" }` (phrase: `.parseText`/`.serializeText`; `p*`/`p+`/`p?`/`p sep ","`; `alpha`/`digit`/`alnum`/`space`/`any`; rejects nullable loops). `type Word = Utf8String matching grammar { alpha+ };` (exact tokens). Binary facets (`with bits(1..=64)`, `with bitorder(#msb \| #lsb)`, `with endian(#big \| #little)`, `with length(n)`) derive `.parseBytes`/`.serializeBytes` (never mix text & binary; see [`zed/lib/net/tcp_ip_stack.zed`](../zed/lib/net/tcp_ip_stack.zed)). | [`02-02 §7`](./02-lexical-and-syntax/02-grammar-and-surface.md#7-embedded-grammars-grammar---) |
| **Persistent Stores** | `m with store(file(path, codec))` / `store(postgres(...))` / `store(kv(...))`. Always partial `K ->? V`; requires `store(<backend>)` grant in `zed.manifest`. | [`03-06 §6.8`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md#68-stored-collections-and-schema-agreement) |
| **Theories, Models, `#chain`, `@decides`** | **No `theory`/`model` keywords:** a theory is an `interface Name(T) { op: ..., law assoc(...) = ... }`; a model is any struct/record value passed explicitly (zero global coherence search). `proof { a == b == c }` elaborates to `#chain`; `@decides(Theory)` registers a verified `#reflect` normalizer (proofs pin interface hashes, not provider impls). | [`04-01 §8`](./04-type-system-and-verification/01-set-theoretic-types.md#8-algebraic-theories-models-and-derivations), [`04-06 §4`](./04-type-system-and-verification/06-contracts-and-proofs.md#4-proof-values-lcf-tactics-proof-pins-and-holes) |
| **Contracts, Cost, & `@require`** | `@ensure(p)`, `@invariant(p)`, `@measure(e)` / `@fuel(n)`, `@exact` (exact preimage/enumeration), `@cost(O(n * log(n)))` / unit `@cost(#required);` (upper bounds only; never `Omega`/`Theta`/time units), `@require(@target(#gpu))` (promotes a `#hint` to a hard requirement). | [`04-06 §1, §6`](./04-type-system-and-verification/06-contracts-and-proofs.md#1-propositions-and-contracts) |
| **Facets, Units, Taint, Numerics, AD, `@cryptosafe`** | `f64 with units("m/s")`, `Lines with taint(#user)` + `@sanitizer`, `@cryptosafe(#secret)` (bounded `#secret` ints, branchless/cache-oblivious). Strict IEEE 754 default (`precision(#ieee)`); opt-in `@approx(relErr: 1e-4)` / `@exactEmulate(#ozaki2)` / `Fixed` / `Quant`; AD & symbolic (`jvp`, `vjp`, `grad`, `gradient`, `hvp`, `diff`, `derivative`, `integral`, `simplify`, `expand`, `nnf`, `anf`, `dnf`, `cnf`, `collect` — with unified functorial dimensional-unit propagation: `derivative` divides by $`\Delta(U_k)`$, `integral` multiplies by $`\Delta(U_0)`$ and checks constant `c`, `gradient` yields heterogeneous per-axis units, `degC` strips to `K`, logarithmic units fail closed); runtime staging (`mix`, `compile(...)`). | [`04-04 §2–§7`](./04-type-system-and-verification/04-facets-units-and-security.md#2-unified-facet-model), [`04-05 §1–§4, §9`](./04-type-system-and-verification/05-numerics-and-approx.md#1-normative-default-strict-ieee-754-and-exact-arithmetic) |
| **Hardware PMU / Bench Port (`port(Pmu)`)** | Capability-gated (`zed.manifest` grants `port(Pmu)` or aliases `pmu`/`bench`) `pmu_open()`, `pmu_start(h)`, `pmu_stop_read(h)` (`int[0..] \| #pmuUnavailable \| #pmuMultiplexed`), `pmu_close(h)`, `heap_alloc_bytes()`, `heap_live_objects()` (rejected in `@pure`/`@cryptosafe`; drives `zedc bench --require-pmu` / `zedc test --bench`). | [`03-06 §6.2`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#62-push-ports-pull-ports-and-ioreason) |
| **Binary File & Stdin I/O (`port(Files)` / `stdio`)** | Lossless raw byte I/O via `readBytes(path)` / `readFileBytes(path)` (`Bytes \| #notFound \| #permissionDenied \| #ioError \| #timeout`), `writeBytes(path, data)` / `writeFileBytes(path, data)` (`() \| #permissionDenied \| #ioError \| #timeout`), and `readStdinBytes(limit)` (governed by `PortCaps.read_paths`/`write_paths`, `--allow-read`/`--allow-write`, and `port(Files)` / `fs` / `stdio` grants). | [`03-06 §6.3`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#63-filesystem-operations-mainfiles-fsdir-delete) |
| **C FFI (`@foreign` / `@export("c")`)** | `@foreign("lib", "sym") f: (p: Ptr(T) with consumes()) -> i32 \| #lost;` (handles/isolated libs require `#lost`; pure stateless C adds `with commutes(#all)`). Ownership facets: `with release(f)`, `with keeps(x)`, `@borrowed`, `with held(by:, aligned:)`, `with handedBack()`, `with dropsHeld()`. `@export("c", name: "...")` exports `O(N)` single-arena DAG with `O(1)` `<prefix>_free()`. | [`05-06 §1–§3, §9`](./05-compilation-and-runtime/06-ffi-and-interoperability.md#1-foreign-declarations-placement-and-lost-portability) |
| **`PerceusResource`, `@idempotentWrite`, & EOP** | `interface ResourceSpec(R, Cfg, E) { init: ..., onError: ..., close: ... }` — Perceus `rc == 0` owns `close` (`idempotentWrite: true` by default via `close_once` latch; default `onError` never closes; linear commit/rollback protocols add `with mustConsume(by: [...], else: "...")`). `@idempotentWrite` (`idempotentWrite: bool`) obeys **$0 \not\equiv 1$** (rejected in speculation/`&&&`/`\|\|\|`, DCE, `t_min == 0` hoisting) vs **$1 \equiv 2$** (certifies `retry`, `repeat`, `hedge`, Tier-2 live rewind, write coalescing; non-idempotent EOP combinators fail closed with `E_EOP_NON_IDEMPOTENT_COMBINATOR`). EOP runtime & `libzed.sys.eop` primitives: `CancelGroup`/`CancelToken` (`on_interrupt`, `delay_virtual`/`delay_monotonic` -> `#cancelled`, N-way `race`), capability-scoped `SyncRefHandle` (pure CAS + strictly-once `FnOnce` effectful updates), `PersistStore`/`MemoryJournal`/`FileJournal` WAL, virtual `TestClock` (`#clockHang` + `TestAspectRunner`), plus `Schedule`, `WorkflowThunk`/`WorkflowRun`/`EffectContract`, `RateLimiter`/`Bulkhead`/`CircuitBreaker`, `SingleflightCache`, and `WireGraph`/`BoundConfig`. | [`05-09 §1–§4`](./05-compilation-and-runtime/09-perceus-resources-and-idempotency.md#1-universal-perceus-resource-protocol-perceusresource), [`05-05 §3.4`](./05-compilation-and-runtime/05-runtime-and-parallelism.md#34-pam-augmented-balanced-trees-inspector-executor-and-pure-speculation) |
| **Targets & Backends** | **Active (`release`):** `cpu` (`cranelift` + `pthreads` heartbeat work-stealing, plus `--backend pure-zed` zero-Cranelift native x86-64/ARM64 ELF64/Mach-O 64), `wasm` (`wami`, `--wasi`/`--standalone`), `gpu` (`mlir-llvm`, `--gpu-backend cuda\|spirv` for CUDA PTX & Vulkan SPIR-V), `c-library` (`--c-library`), and `--backend mlir-llvm`. **Planned (`TargetBlocker` fail-closed):** `mcu`, `hdl`, and `cluster`. | [`05-04 §3–§5`](./05-compilation-and-runtime/04-codegen-and-targets.md#3-additional-backend-paths-mlirllvm-wami-and-pure-zed-self-hosted) |

### Hardware Intrinsics & `@equivalent` Dispatch ([`05-04 §5b`](./05-compilation-and-runtime/04-codegen-and-targets.md#5b-target-overridable-intrinsics-intrinsic), [`04-06 §6`](./04-type-system-and-verification/06-contracts-and-proofs.md#6-cost-bounds-cost-and-equivalent-algorithm-switches-equivalent))

Prefer `@intrinsic("<id>")`-backed prelude functions (`popcount`, `clz`, `ctz`, `rotl`, `rotr`, `bswap`, `bitreverse`, `fabs`, `sqrt`, `fma`, `min`, `max`, `abs`) over manual bit/float loops, and compile portable multi-microarchitecture binaries with `zedc build --cpu-tiers <baseline,v2+,v3,v3+,crypto,v4,v4+|multi>` (x86-64 `X86_V4` & `v4+` decouple `SHA`, which is probed independently / in `crypto`; AArch64 supports `baseline`, `crypto`, and `sve2` via `ARM_SVE2` / `AARCH64_SVE2`). Gate `target::has_intrinsic("...")` strictly inside `@equivalent if ... { ... } else { ... }`:

```zed
// Branchless SWAR 8-bit popcount (exact for all `x: int[0..=255]`, result in `0..=8`).
popcount_swar8(x: int[0..=255]) -> int {
  // Sum 1-bit pairs (mask 0x55 = 85), then 2-bit pairs (mask 0x33 = 51), then nibbles.
  a = x - bitAnd(shr(x, 1), 85);
  b = bitAnd(a, 51) + bitAnd(shr(a, 2), 51);
  bitAnd(b + shr(b, 4), 15)
}

// Portable 8-bit shift-and-count loop (identical to `popcount_swar8` on `0..=255`).
popcount_loop8(x: int[0..=255]) -> int = loop i {
  initial acc = 0;
  while i < 8;
  acc' = acc + bitAnd(shr(x, i), 1);
  acc'
};

// Target-adaptive dispatch verified equivalent across both distinct implementations.
bit_weight(x: int[0..=255]) -> int = @equivalent if target::has_intrinsic("bit.popcount") {
  popcount_swar8(x)
} else { popcount_loop8(x) };

main() -> int = bit_weight(181);  // 181 = 0b10110101 -> 5 set bits
```

## 8. Pure-Zed Performance (`<= O(n log n)`), UMP / Perceus `RC=1` Idioms, & Anti-Patterns ([`05-01 §2.4`](./05-compilation-and-runtime/01-zir-and-memory.md#24-perceus-exact-rc-borrow-inference-and-in-place-reuse))

1. **The #1 Pure-Zed Perf Trap — UMP (Unified Memory Plan) & Perceus `RC=2` `.set` Copying:** Under UMP (compile-time Perceus elision, certified `RC=1` reuse, `Theta` SROA, scoped `RegionArena`, and zero-RAM fusion), referencing `xs` inside the `else` fallback of `xs.set(i, v)` (`✗ xs.set(i, v) else #outOfBounds -> xs`) keeps `xs` alive at `RC=2`, forcing an `O(n)` full-array copy on every update (`O(n^2)` in loops!). Always bounds-check **before** `.set` and return `[]` in the unreachable error arm so `xs` stays uniquely owned (`RC=1`, `O(1)` in-place reuse):

```zed
// ✓ IDIOMATIC (RC=1 -> O(1) Perceus in-place reuse; matches `zed/selfhost/ds/id.zed`):
set_int(xs: [int], idx: int, val: int) -> [int] = if idx >= 0 && idx < xs.len {
  xs.set(idx, val) else #outOfBounds -> []
} else { xs };

// Build a length-n table iteratively in O(n) with zero RC=2 copies and zero recursion.
main() -> int {
  arr = loop i {
    initial .out: [int] = [];
    while i < 4;
    out' = out.push(i);
  }.out;
  updated = set_int(arr, 2, 99);
  updated[2] else #outOfBounds -> 0
}
```

2. **Strictly iterative `<= O(n log n)` data structures:** Store AST/ZIR/type/graph nodes in flat `[Node]` arenas addressed by `int` / `NodeId` handles and traverse with explicit worklist loops (`initial stack = [root]; while stack.len > 0; ...`) — zero unbounded recursion, zero recursive `type` aliases where an arena belongs. Use `Map(K, V)` / `Set(T)` / `FastHashMap` / dense `[T]` tables / binary search / LSD radix sort (`ds.radix`) instead of nested `O(n^2)` scans. Never iterate unordered hash buckets in order-sensitive code without canonical sorting.
3. **Top Compiler-Verified Pitfalls (`// ✗` → `// ✓`):**
   - `local x = e;` inside a block → `x = e;` (or `.x = e;` to expose a Form 2 field).
   - `x' = x;` in loop branches → omit (auto carry-forward avoids `W_REDUNDANT_SELF_NEXT_ASSIGN`).
   - Dead bare local `t = compute();` or bare non-`Empty` expr stmt → use it or bind `_ = compute();` (avoids `W_UNUSED_VALUE`).
   - `xs.set(i, v) else #outOfBounds -> xs` → bounds-check first + `else #outOfBounds -> []` (`RC=1`).
   - `e else fallback`, `e else #a -> 1 else #b -> 2`, or `e else _ -> fallback` → single-`else` explicit atom(s) `e else #a -> 1, #b -> 2` or `e else { #a -> 1, #b -> 2 }` (`E_SYN_BARE_ELSE` / `E_SYNTAX_CHAINED_ELSE`; `else _ ->` is banned in `zed/selfhost/` hygiene).
   - `S(x: x, y: y)` → `S(x:, y:)` (`CanonFmt` punning).
   - **Zero bare magic numbers & flat integer enum clusters:** Never scatter raw numeric opcodes/registers/tags across conditions (`op == 34 && inst.rn == 31`) or define flat `PREFIX_A = 0; PREFIX_B = 1;` clusters. Use bare `#atom`s for internal discriminants, group related numeric wire/hardware constants into maps (`A64_LOGIC = { #bic -> 0, #orn -> 1, #eon -> 2 }`) or bijective maps (`K <-> V` with `.inv`), and use `IntervalSet` / `is int[...]` / atom sets instead of long `op == ... || op == ...` disjunctions.
   - **No trivial 1-line constructor/method-forwarding wrappers:** Never define tiny boilerplate passthroughs such as `interval_set_empty() = IntervalSet.empty()`, `interval_set_union(a, b) = a.union(b)`, or `foo_new(x) = Foo(x:)` — call `IntervalSet.empty()`, `a.union(b)`, and `Foo(x:)` directly inline at the use site!
   - **Leverage Zed's declarative compiler pushdowns:** Write `struct ... grammar { ... }` instead of manual byte/text scanners, `.map`/`.where`/`.foldl`/`><`/`for` pipelines (auto-fused in registers with zero intermediate RAM) instead of hand-allocated temp vectors, built-in `vjp`/`jvp`/`grad`/`hvp` and `with units(...)` instead of hand-rolled derivatives/scaling, and clean mathematical recurrences (`fib`, `lev`, affine wavefronts) rather than hand-unrolled C-style boilerplate.
   - `import libzed.foo;` → domain-qualified `import libzed.<domain>.<mod>;` (`core`, `math`, `algo`, `text`, `sys`, `proto`, `codec`, `vfs`).

## 9. Formatting (`CanonFmt`), `ZedDoc` (`--strict-links`), & `zed/selfhost/` Porting Rules ([`02-03 §4–§6`](./02-lexical-and-syntax/03-canonical-formatting.md#4-canonical-layout-spacing-and-punctuation-rules), [`03-06 §6.1`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#61-ports-purity-commit-strength-and-the-determinism-contract), [`06-01 §1.1–§1.2`](./06-tooling-and-architecture/01-tooling-and-ide.md#11-the-zedc-command-line-interface-and-build-modes), [`06-02 §2.1`](./06-tooling-and-architecture/02-self-hosting-and-bootstrap.md#21-bootstrap-philosophy-and-scope))

- **`CanonFmt(DotAssign)` 0-drift rules (`zedc fmt` / `zedc --format`):**
  - Strictly **2 ASCII spaces** per indent (`CANON_INDENT_WIDTH = 2`, NOT 4), **`<= 110` cols** (`CANON_LINE_WIDTH = 110`), LF endings, single trailing `\n`, `<= 500` LOC/file, `<= 80` LOC/fn.
  - Flush colons (`x: int = 1;`), tight `^` (`2^32`), tight ranges (`0..<n`), tight `.` on exposed targets (`.x = e;`), canonical punning (`x:` not `x: x`), trailing commas on multi-line lists only (except `(a,)`), consecutive top-level `import` declarations packed with no blank line between them, and one blank line between the import block and all other top-level declarations.
- **`zedc doc --test --document-private --strict-links --dot-assign` hygiene:**
  - Start every module with `//!` module docs and put `///` directly above **every** top-level decl (including `local`).
  - Recognized sections: `## Type Params`, `## Params`, `## Fields`, `## Variants`, `## Returns`, `## Fails`, `## Invariants`, `## Laws`, `## Examples`, `## Notes`. Every `- [name]: ...` bullet in `## Params` / `## Type Params` / `## Fields` **MUST** match an actual param/field name on that declaration.
  - **`[sym]` vs `` `code` ``:** Unescaped `[target]` outside backticks is a **checked cross-link** (`[param]`, `[field]`, `[#atom]`, `[Type]`, `[Type.method]`, `[Type::field]`, `[mod.sym]`). Wrap non-link brackets (`[int]`, `xs[i]`, `int[0..=15]`, `[0, n)`) in backticks `` `...` `` so `--strict-links` reports **0** unresolved links.
  - Doc fences: ```` ```zed ```` is compiled and run by `zedc doc --test`; tag compile-only snippets ```` ```zed no-run ```` and illustrative sketches ```` ```zed pseudo ````.
- **Essential `zedc` verification & agent-review commands ([`docs/CLI_REFERENCE.md`](../docs/CLI_REFERENCE.md), [`06-01 §1.1`](./06-tooling-and-architecture/01-tooling-and-ide.md#11-the-zedc-command-line-interface-and-build-modes)):**
  - `zedc skill --full` — prints this exact embedded authoring prompt (`--json`, `zedc.skill.v1`).
  - `zedc mcp` — stdio MCP server exposing 19 compiler/LSP tools plus resources `zed://prompt/authoring`, `zed://docs/cli-reference`, `zed://grammar/full` (`syntax`/`lexical`/`notation`), and `zed://skills/index` (and prompts `zed-authoring`, `zed-engineering`, `zed-cli`, `zed-grammar`, `zed-skill`).
  - `zedc explain --json <CODE>` — offline `O(1)` lookup across all **`393`** cataloged diagnostic codes (`crates/zed-diag/src/diag_catalog*.rs`).
  - `zedc spec <file> --dot-assign --json` / `zedc context <file> --budget <N> --dot-assign --json` — compiler-verified signature/effect/capability/contract extraction (`zedc.spec.v1`) and `O(V + E)` BFS token-budgeted digests (`zedc.context.v1`).
  - `zedc diff <old> <new> --json --dry-run --dot-assign` — α-invariant semantic diff with **`capability_escalation`** authority auditing and deterministic external effect-plan preview.
  - `zedc query <file> --holes --json --dot-assign` — enumerates every typed `?` hole (`E_TYPED_HOLE`) with expected types, sorted subtype-compatible candidates, and verified repairs.
  - `zedc test <file> [--distrust] [--hostile] [--fault-all] [--bench --require-pmu] --dot-assign` — boundary probing, 6-profile hostile environment checks, bounded exhaustive multi-fault site exploration, and hardware-PMU scaling (`zedc bench <file> --require-pmu --dot-assign`).
  - `zedc check-exe <binary> <source-or-zir> --dot-assign --json` — audits standalone AOT ELFs (`< 1 MB`, `0` compiler symbols, `0` host RPATHs, `zedc.check_exe.v1`).
  - `zedc cover` / `zedc live-debug` / `zedc repl` / `zedc lsp` — static reachability & failure-atom coverage, time-travel `Replay`/`Continue` & `--debug-nan-origin` debugging, interactive multi-line JIT REPL (`MultiLineBuffer`), and stdio LSP server.
- **Capabilities & `zed/selfhost/` 1-to-1 Rust-to-Zed porting rules:**
  - Pure compiler packages (`zed/selfhost/{span,diag,intern,hash,num,ds,syntax,types,domains,resolve,zir,kernel,verify,check,stage,opt,codegen,driver,rt}`) keep `PortCaps = []` (`zed.manifest` has `version` + `compiler` only); host/OS I/O stays strictly inside designated I/O boundaries (`main(m: MainArgs)` / `libzed-io-sys`).
  - Use selective package imports (`import syntax.token.{Token, TokenKind};` — acyclic, zero wildcards) and domain-qualified `import libzed.<domain>.<mod>;`.
  - Include `//! Mirrors: crates/zed-<crate>/src/<path>.rs` in the module header; mirror Rust data models and algorithms 1-to-1 with zero shims or incomplete code; return updated state by value `(next_state, out)` or `#ok(val) | #err(Err)`; keep **100%** of modules transitively reachable from tests; verify **4-way differential parity** (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` debug bytes, `0` RPATH, `0` compiler symbols, `live_objects() == 0`) and `1x -> 8x` PMU scaling (`<= 9.0x`).

```zed
// Form 0 effect-only helper taking explicit capability handle `m`; zero ambient I/O.
log_msg(m, flag: bool, msg: Utf8String) {
  if flag {
    m.stdout <- msg;
  };
}

// Capability port enters at `main(m)` and flows explicitly into effectful helpers.
main(m) {
  log_msg(m, true, "ok\n");
}
```

```zed
// Canonical standalone CLI entry point receiving argv + raw UTF-8 stdout capability port.
main(m: MainArgs) {
  raw_n = m.args[1] else #outOfBounds -> "10";
  m.stdout <- raw_n;
}
```

## 10. Durable Software Engineering Standards (Moderate-to-Large Codebases)

> **Scope:** Apply the engineering rules in this section whenever writing **durable** software (moderate-to-large codebases, reusable libraries, services, compilers, or long-lived modules). Quick throwaway one-liners, exploratory REPL sessions, and ad-hoc just-in-time scripts do not need full multi-ring planning or PMU suites — though idiomatic Zed syntax, bounded types, and clean error handling remain good practice everywhere.

1. **Nested-Ring Multi-Level DAG Architecture ([`make-no-mistakes`](https://github.com/ZedPL/make-no-mistakes)):** Before implementing a moderate-to-large codebase, structure the architecture explicitly across **three strictly acyclic DAG levels**:
   - **Outer level — Nested Architectural Rings / Phases (`R0 -> R1 -> ...` / `P0 -> P1 -> ...`):** Layer from the foundational axiomatic core outward so every inner ring is a complete, independently verified working system that outer rings extend without breaking invariants or introducing unconstrained layer-skipping edges.
   - **Middle level — Goal / Module DAG:** Organize packages and modules into a transitively reduced acyclic dependency graph with disjoint ownership boundaries and thin acyclic facades (zero circular dependencies, zero backdoor layer bypasses).
   - **Inner level — Task / Source-File Sub-DAG:** Decompose each goal/module into an acyclic sub-DAG of cohesive source files and tasks, pairing every decomposition level with matching V-model verification and per-node falsifiability negative controls.
2. **Strict File & Function Modularity (No God-Files):** Keep every durable source file **`<= 500` LOC** (`OVER_500 = 0`), every production function **`<= 80` LOC**, and lines **`<= 110` cols** (`zedc fmt` / `CanonFmt`). Split cleanly along cohesive responsibilities before crossing ceilings.
3. **DRY, Library-First Reuse, & Downward Layer Promotion:**
   - Before writing any utility, data structure, parser, codec, or algorithm, **always search** `zed/prelude`, `zed/lib` (standard library), `libzed` (`libzed.<domain>.<mod>`), and lower architectural layers of the current project first.
   - Whenever newly written code is generally useful beyond one caller, **push it down** into the appropriate lower ring/layer or extract it into an existing or new reusable library rather than copy-pasting across sibling modules. Keep a single source of truth for constants, schemas, grammars, and state machines.
4. **Thorough Testing, Near-Perfect Coverage, Negative Controls, & Differential Parity:**
   - Write comprehensive unit, edge-case, property/oracle, and integration tests targeting **near-perfect coverage** (`>= 95.0%` unrounded regions, functions, and lines on durable modules; zero skipped, ignored, or flaky tests).
   - Pair every invariant, check, and optimization gate with **fail-closed negative controls** proving the test catches regressions; use `zedc cover` (static branch reachability & witness synthesis), `zedc test --mutate` (boundary mutation testing), and `--distrust`/`--hostile`/`--fault-all` hardening probes.
   - Verify **differential parity** across execution tiers (`--interp == --opt off == --opt release == stripped AOT ELF`, checking zero memory leaks / `live_objects == 0` and clean standalone binary footprint).
5. **Asymptotic `<= O(n log n)` Scaling Benchmarks (`1x -> 8x` Hardware-PMU Discipline):**
   - Benchmark every non-trivial algorithm, pass, codec, and data structure at **`1x -> 8x` input scale** (`zedc bench --require-pmu`, pinned to a quiet core, measuring retired CPU instructions and heap bytes).
   - Keep each layer **`<= O(n log n)`** so composing layers preserves `~O(n log n)` end-to-end scaling: **`<= 9.0x` preferred (`< 10.5x` hard cap)** for `O(n)` / `O(n log n)`, **`<= 1.5x`** for `O(1)`, and **`<= 2.0x`** for `O(log n)`.
   - Declare explicit heap-allocation expectations (`0 B` on `O(1)` / fused / register-resident hot paths), keep all setup/teardown outside measured closures, and include a synthetic `O(n^2)` negative control proving the benchmark gate rejects quadratic blowups.
6. **Well-Commented Code & Normative Markdown Docstrings ([`06-01 §1.2`](./06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard) / [online](https://github.com/ZedPL/zedc/blob/main/design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard)):**
   - Open every durable module with `//!` module docs and precede every top-level declaration (plus non-obvious struct fields) with Markdown-formatted `///` docstrings (`## Type Params`, `## Params`, `## Fields`, `## Returns`, `## Fails`, `## Invariants`, `## Laws`, `## Examples`, `## Notes`), using checked `[sym]` cross-links and backticking non-link brackets (`[int]`, `xs[i]`, `int[0..=15]`).
   - Verify zero unresolved links and passing executable doc fences via `zedc doc --test --document-private --strict-links --dot-assign`.
   - Use inline `//` comments to explain *why* (invariants, complexity guarantees, boundary proofs, Perceus ownership), never to restate obvious code.
7. **Idiomatic Zed, Static Totality, Capabilities, Determinism, Security, & Sealing Discipline:**
   - **Static totality & zero-panic proofs:** Prove array bounds, map membership, non-zero divisors, and state invariants statically via refinement types (`int[0..<xs.len]`, `int[1..]`, `where`, `@ensure`, `lemma(...)`) rather than masking defects with silent `else #outOfBounds -> sentinel` fallbacks or unreachable traps; if `zedc` cannot statically prove a site safe, tighten types/preconditions or fix the bug.
   - **Maximal idiomatic Zed syntax & semantics:** Use bare `#atom` discriminants, grouped auto-total constant maps / bijective maps (`K <-> V` with `.inv`), `IntervalSet` / multi-range `is int[...]`, `struct ... grammar { ... }` bijective codecs, declarative `.where`/`.map`/`.foldl`/`><` pipelines (auto-fused without intermediate allocations via UMP), pure `inst*.method()` updates with `RC=1` Perceus reuse, canonical punning (`x:`), zero bare magic numbers, zero trivial 1-line forwarding wrappers, packed imports, and zero compiler warnings (`zedc fmt --check`, `zedc check --deny-warnings --dot-assign`).
   - **Explicit capabilities & determinism:** Keep core modules strictly pure (`PortCaps = []`), pass I/O/clocks/RNG explicitly through typed ports from `main(m: MainArgs)`, test deterministically with `test with p = ...` doubles, never depend on hash iteration order or wall-clock time in semantic output (sort canonically; use `>< (+) tree`), and audit authority changes with `zedc ports` and `zedc diff`.
   - **Security & constant-time boundaries:** Tag untrusted external inputs `with taint(...)` cleared only via `@sanitizer`; mark secret-bearing cryptographic code `@cryptosafe(#secret)` (bounded integers, branchless/cache-oblivious); never hardcode local host paths or secrets.
   - **Verify-before-sealing & hygiene:** Independently verify every claim, optimization, and audit finding against actual source, tests, coverage, and PMU measurements before committing, and clean up temporary build/scratch artifacts once sealed.

### Pre-Emit Authoring Checklist

1. Zero `local` inside blocks (`x = e;` private; `.x = e;` exposed only in bindable Form 2 blocks).
2. `if c then a else b` (both expressions) OR `if c { ... } else { ... }` (both blocks); never mixed; `if`/`match` arms agree on exact exposed `.x` fields.
3. Every integer parameter/field narrowed (`int[0..=15]`, `int[0..=255]`, `int[0..]`, etc.); zero character `match` ladders or catch-alls on closed domains; zero bare magic numeric constants or flat `PREFIX_A = 0; PREFIX_B = 1;` clusters (use bare `#atom`s, grouped maps `{ #k -> v }` / bijective maps `K <-> V`, and `IntervalSet` / atom sets).
4. Explicit `#atom` handling (`else #outOfBounds -> ...`, `else #a -> d1, #b -> d2`, `else { #a -> d1, #_ -> d2 }`, or `match`); zero bare `else`, zero chained `else ... else ...`, zero `else _ ->` in `zed/selfhost/`, zero `-1` sentinels.
5. Zero redundant `x' = x;` writes (`W_REDUNDANT_SELF_NEXT_ASSIGN`); at most one `x' = ...` per path (`E_DUPLICATE_NEXT_STATE_ASSIGN`).
6. Zero unused bare locals or discarded expr statements (`W_UNUSED_VALUE`); use `_ = e;` deliberately.
7. Bounds-check before `.set` with `else #outOfBounds -> []` (`RC=1` in-place reuse); iterative flat-arena algorithms strictly `<= O(n log n)`.
8. Canonical punning (`name:` not `name: name`), parenthesized operator patterns (`(a | b)`, `(0..=9)`), `is int[...]` / `IntervalSet` methods directly inline, and zero trivial 1-line constructor/forwarding wrapper functions.
9. Pure modules (`PortCaps = []`) separated from `main(m: MainArgs)` / `libzed-io-sys`; selective imports & `libzed.<domain>.<mod>`; `//! Mirrors:` header in `zed/selfhost/`.
10. **Always auto-format with `zedc fmt <file.zed>` (NEVER manually wrap 110-col lines or hand-format `.zed` files):** Build or invoke `zedc fmt <path/to/file.zed>` (edits IN-PLACE, 1 file per call; e.g. `./build/cargo/release/zedc fmt foo.zed`) and verify 0-drift with `zedc fmt --check <path/to/file.zed>` (`CanonFmt(DotAssign)`, `2`-space indent, `<= 110` cols, `<= 500` LOC/file, `<= 80` LOC/fn) + `///` docs passing `zedc doc --test --document-private --strict-links --dot-assign` (wrap non-link `[...]` in backticks).
11. **For durable moderate-to-large codebases (Section 10):** Enforce nested-ring / goal-module / task-file acyclic DAG architecture (`make-no-mistakes`), `<= 500` LOC/file, DRY stdlib-first reuse + downward layer promotion, `>= 95%` unit/property/negative-control coverage, `1x -> 8x` `<= O(n log n)` (`<= 9.0x`) hardware-PMU scaling benchmarks, Markdown `///`/`//!` docstrings per [`06-01 §1.2`](./06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard), static totality, and explicit capability isolation.
