# 2. Values, Equality, Order, and Failure Semantics

This chapter specifies Zed's unified value and morphism model, keypath
provenance, structural equality, natural and declared total orders, IEEE
754-2019 floating-point conformance, static float hazard tracking, and
failure-as-data semantics.

---

## 2.1 Values, Domains, Facets, and Morphisms

**Normative.** Every runtime entity in Zed is an immutable value belonging to a
semantic domain (type) and optionally carrying compile-time metadata facets
attached via `with f(...)` (read via `::f`; see
[Part IV: Facets, Units & Security](../04-type-system-and-verification/04-facets-units-and-security.md)).

### One Primitive, Many Faces

All composite data structures, functions, streams, and state histories are faces
of a single mathematical abstraction: a **morphism** (partial or total function)
`K ⇀ V` from keys to values.

| Surface Face | Morphism View | Key Domain `K` | Storage / Evaluation Strategy |
|---|---|---|---|
| Scalar (`int`, `rat`, `f64`, `bool`, `atom`) | Constant family `() -> V` | Unit `()` | Register / immediate value |
| Tuple `(v0, v1, ...)` | Positional product | Finite rank `0..<n` | Unboxed flat struct |
| Record / Struct `{ x: a, y: b }` | Labelled product | Finite field set `{#x, #y}` | Unboxed flat struct |
| Array `[v0, v1, ...]` | Dense rank family | Integer interval `int[0..<n]` | Contiguous vector / persistent tree |
| Map `{ k -> v }` | Sparse keyed family | Arbitrary key type `K` (`K ->? V`) | Hash / ordered B-tree / PAM tree |
| Set `Set(K)` | Partial self-map | `K ->? K` | Key-only set / bitset |
| Function `K -> V` | Intensional morphism | Parameter domain `K` | Compiled closure / lookup table |
| Stream `Stream(V)` | Append-only sequence | Unbounded `Seq` / wave keys | Demand-driven incremental pipeline |
| Mutable variable (in `loop`) | Generation history | `Gen -> V` (`int[0..<len]`) | Inferred retention ring / in-place reuse |
| Stored collection (`with store(...)`) | External morphism | Primary key `K ->? V` | Database / file / KV port boundary |

Because stored collections and computed functions share the same morphism
abstraction (`int[0..<n] -> V` is the same type whether stored as an array or
computed by a function), the compiler may choose materialization, fusion, or
demand-driven recomputation purely by cost without altering program meaning.

### Blocks, Exposed Bindings, `local` Masking, and `return`

**Normative.** A block `{ ... }` introduces a lexical scope whose statements execute in data-dependency order (never by written order alone, except where `@after`, loop steps, or sequential port rules apply). Inside any block, bare `x = e;` bindings are **private (block-local) by default**, while leading-dot `.x = e;` bindings explicitly **expose** fields on a Form 2 structural record block (`local` is retired inside blocks with `E_RETIRED_LOCAL_BINDING` and reserved for unit top-level items and private `struct` fields; see [Default-Local & Dot-Exposed Blocks](./05-default-local-and-dot-exposed-blocks.md)). **Every** block type in Zed — bare blocks `{ ... }`, `if`/`else` and nested `if..else` branches, `match` arm blocks, `loop` bodies, `for` bodies, and braced function, method, and lambda bodies — obeys one uniform four-form value and effect rule:

0. **Form 0 — Functionally empty (effect-only) block:** Contains **no** bare (non-assignment) expression, **no** `return`, and **zero** dot-exposed `.x = e;` bindings — i.e., either `{}` or containing only bare block-local bindings plus effect/control statements. From an external value perspective, such a block is empty and produces no value:
   - **Cannot be assigned (`E_EMPTY_BLOCK_VALUE`):** A functionally empty block (or a conditional whose branches are functionally empty) **MUST NOT** be assigned to a variable (`x = {};`, `x = { a = 1; };`, `x = if c { m.stdout <- "hi"; };`) or used in any expression/value position.
   - **Must have an observable side effect (`E_DEAD_EFFECTLESS_BLOCK`):** Every explicit functionally empty block **MUST** write to an external port directly or call code carrying the compiler-inferred **`writesExternal`** effect fact (directly or transitively; see [Ports, Purity, and Implicit External-Effect Facts](./06-ports-capabilities-and-units.md#implicit-external-effect-facts-readsexternal-and-writesexternal)), OR perform an enclosing-loop/stream control or state effect (`break;`, `emit e;`, primed update `x' = e;` / `x' <- e;`, or mutating `x*.m(...);`). Pure or read-only (`readsExternal` without `writesExternal`) functionally empty blocks — such as `{}`, `{ a = 1; }`, `{ _ = now(); }`, or `if c { t = f(x); };` — can have no observable effect and are **statically rejected**. When compile-time `GuardSelect` pruning or call-site specialization eliminates the `writesExternal` arm of an otherwise well-formed conditional (`if DEBUG { m.stdout <- msg; };` or `maybeLog(false)`), the specialized site propagates `!writesExternal` upward (pure no-op) without retroactively triggering `E_DEAD_EFFECTLESS_BLOCK` on the conditional or callee.
1. **Form 1 — Bare-expression block:** Contains zero assignments and exactly one bare (non-assignment) expression `e` (or one explicit `return e;` export; no `;` is needed after a single expression in a block). The block evaluates to `e`:
   ```zed
   x = if c { 5 } else { 10 };
   ```
2. **Form 2 — Exposed-bindings (record) block (no bare expression):** Contains **no** bare (non-assignment) expression or `return`, and one or more dot-exposed `.x = e;` bindings (if there is only one binding, no trailing `;` is needed: `{ .a = 1 }`). **Bare local (`step = 1;`) and dot-exposed (`.a = step;`) assignments freely coexist in Form 2:** dot-exposed bindings become the fields of the block's returned closed structural record (`x.a`, `x.b`), while bare local bindings remain private helpers hidden from the returned record and excluded from branch field-set agreement:
   ```zed
   x = if c {
     step = 1;
     .a = step;
     .b = step + 1;
   } else {
     .a = 2;
     .b = 10;
   };
   // x.a and x.b are directly readable; `step` is block-local and unreachable on `x`.
   ```
   - **Exact branch shape agreement, nested `if..else` collapsing, and one-armed `if`:** Across any conditional (`if`/`else`, `else if` chain, nested `if..else` tree, or `match`), **all reachable branches MUST agree on their external block shape**:
     - **Functionally empty vs. value/record (`E_BRANCH_SHAPE_MISMATCH`):** If any branch is functionally empty (Form 0), **every** branch MUST be functionally empty (no `.x` exposed assignments and no bare expression), and the conditional itself is functionally empty (cannot be assigned). Similarly, mixing a bare-expression branch (Form 1/3) with an exposed-bindings record branch (Form 2) is rejected (`E_BRANCH_SHAPE_MISMATCH`).
     - **One-armed `if` (no `else`):** An `if c { ... };` without an `else` branch behaves as if its `else` were an implicit empty block `{}`. That forces the `then` block to be **functionally empty** (cannot contain `.x` exposed assignments or a bare expression), forbids assigning the `if`, and requires the `then` block to have an observable effect (`writesExternal`, `break;`, `emit`, or loop generation update) or be statically rejected (`E_DEAD_EFFECTLESS_BLOCK`).
     - **Exposed-bindings branch agreement (`E_BRANCH_EXPOSED_MISMATCH`):** When branches are Form 2 exposed-bindings blocks, **every reachable leaf branch MUST expose the exact same set of `.x` field names**. Nested `if..else` trees collapse directly to the leaf block that satisfied all conditions so the outer conditional evaluates to one flat record exposing those bindings (`x.a`, `x.b`), typed as the set-theoretic union of the leaf branches' closed record types (`{ a: T1, b: U1 } | { a: T2, b: U2 }`) so cross-field branch correlation is preserved for occurrence narrowing.
   - **Loops (`loop` and `for`):** Applying Form 2 to a `loop` body exposes `initial .x = e;` generation variables and dot-exposed `.f = e;` step bindings on both the final value (`r.a`, `r.b`) and every retained frame (`r::frames[i].a`, `r::frames[i].b`), while bare `initial` and bare step bindings remain private helpers (`initial tmp = ...;`, `h = ...;`). Applying Form 2 to a `for` body yields a collection whose element at each key is the exposed-bindings record.
3. **Form 3 — Local helpers plus one final bare (non-assignment) expression:** Contains one or more bare local bindings (or outer-loop `x' = e;` updates) **and** exactly one bare (non-assignment) expression `e` (or `return e;`). Bare assignments are private by default with zero `local` clutter:
   ```zed
   y = if c {
     tmp = 2;
     tmp + 3
   } else {
     tmp = 4;
     tmp + 6
   };
   ```
   - **Rich compile-time rejection (`E_BLOCK_BARE_WITH_EXPOSED`):** Mixing one or more dot-exposed `.x = e;` bindings with a bare (non-assignment) expression (or `return e;`) in **any** block — including `loop` and `for` bodies — is a compile-time error showing both the `.x` binding and the bare expression with verified closed repairs (remove the leading `.` to keep it block-local, or remove the bare expression to return the Form 2 exposed-field record).
   - **At most one bare (non-assignment) expression per block (`E_MULTIPLE_BARE_EXPRESSIONS`):** A block may contain **at most one** bare (non-assignment) expression (counting the trailing expression, explicit `return e;`, and any value-producing expression statement `e;` — excluding statement-only forms such as bindings, `_ = e;`, `initial`, `while`/`until`/`break;`, `emit`, port pushes `p <- e;`, mutating `x*.m();` calls, and functionally empty statement-form `if c { ... };` conditionals). Having two or more bare (non-assignment) expressions in the same block is a compile-time error showing both bare expressions' source lines with verified closed repairs.
   - **Bare-expression `loop`/`for` bodies:** A `loop` or `for` body in Form 1 or Form 3 (containing zero `.x` exposed bindings plus one bare (non-assignment) expression) evaluates each step/iteration to that single expression value rather than an exposed-bindings record.
- `return` is an **export declaration**, not an early control-flow jump: every other statement in the block still runs on the same control path (so updates or pushed acknowledgments inside the block are not bypassed by `return`). Wildcard discards (`_ = e;`) bind no name and never expose a field.
- The sole exception to a functionally empty block being unassignable as a program result is `main`, whose top-level Form 0 body (when it writes to a port / carries `writesExternal`) defaults to exit status `0` (a pure effectless `main() {}` is still rejected; write `main() = 0;` or `main() { 0 }`).

### Calls, Named Parameters, and Uniform Access

**Normative.**

1. **Universal positional and named calls:** Every function, method, and lambda
   parameter may be passed positionally, by parameter name (`name: expr`) in
   any order, or as a positional prefix followed by a named suffix (no
   positional argument may follow a named argument; `E_POSITIONAL_AFTER_NAMED`).
   Because callers may name any public parameter, renaming any public parameter
   changes the unit's public interface content address (see
   [Section 6.11](./06-ports-capabilities-and-units.md#611-compilation-units-imports-and-content-address-pins)).
2. **Arrow type parameter names:** Arrow types are either all-named
   (`(a: T, b: U) -> R`, allowing `_` wildcard slots) or all-unnamed
   (`(T, U) -> R`); half-named arrows are rejected (`E_HALF_NAMED_ARROW`).
   Subtyping stays purely structural on underlying arrow types, while an
   orthogonal check rejects overlapping misaligned parameter names
   (`E_PARAM_NAME_OVERLAP_MISMATCH`).
3. **Callee-places-arguments:** Named arguments may be written in any order at
   the call site; the callee evaluates caller arguments in strict written order
   and binds each name to its declared slot. Trailing ellipsis (`f(a: 1, ...)`)
   performs partial application / currying on the omitted parameters.
   Struct constructors (`Point(x: 1, y: 2)`) remain strictly named-only
   (`E_POSITIONAL_CTOR`).
4. **Uniform Function Call Syntax (UFCS):** `x.f(args...)` resolves to
   `f(x, args...)` when `x` has no field `f` (or invokes a method `T.f`), giving
   a single left-to-right pipeline notation for fields, methods, and functions.
5. **Lambdas and closures:** `x -> e` and `(a, b) -> e` construct lexical
   closures. Lambda parameter names shadow outer bindings of the same name.
6. **Struct constructors and type parameters:** A struct `struct Pair(T) { fst: T, snd: T }`
   exposes a constructor `Pair(fst: a, snd: b)` whose type parameters are
   inferred from arguments or written explicitly when needed.
7. **Graphs as ID-indexed morphisms:** Zed values are strictly acyclic (no
   mutable pointer cycles). Cyclic graphs are modeled cleanly as morphisms
   `NodeId -> Node` where edges store `NodeId` keys, keeping structural
   equality, hashing, serialization, and memory reuse total and deterministic.

---

## 2.2 Keypaths, Fact Addresses, and Provenance

**Normative.** Every element computed inside any nested collection, loop, or
call occupies a unique coordinate called its **keypath**:

```text
keypath ::= []                         -- top-level scalar or root binding
          | [c1, c2, ..., ck]          -- sequence of frame coordinates / keys
```

Where each coordinate `c_i` is one of:
- a collection key `k` (for `fam`, `reindex`, `discard`, `for`, `map`),
- a generation step `t` (for `gen` / `loop`),
- a hierarchical wave stamp `(a, c1, ..., cm)` (for streams),
- a record field label or tuple index, or
- for port writes and logs, the frame's static call/site rank (see
  [Section 6.6](./06-ports-capabilities-and-units.md#66-ordered-output-port-commutation-seeded-prng-and-pure-regions)).

### Fact Address

A **fact address** is the pair:

```text
FactAddress = (static_node_addr, dynamic_keypath)
```

where `static_node_addr` is the alpha-invariant BLAKE3 content address of the
ZIR definition node and `dynamic_keypath` is the runtime keypath of the entry.
Every computed value in a Zed execution is uniquely identified by its fact
address.

### Opaque `::origin` and the No-Hidden-Keys Rule

- **`::origin` is opaque diagnostic metadata:** Every value conceptually
  carries its provenance `v::origin`, inspectable only as a build-dependent
  diagnostic string (`v::origin.show`, `v::keypath`) in diagnostics, logs, and
  interactive tooling. Programs cannot pattern-match or branch semantically on
  `::origin`, preserving referential transparency and optimization freedom.
- **No-hidden-keys rule:** A collection never synthesizes hidden internal keys
  (pointer addresses, hash bucket indices, insertion-order counters). Every key
  in a keypath is one of: (1) a key written or computed by the program, (2) a
  dense rank in `0..<n`, or (3) an explicit `Seq` origin key.

**Rationale.** Fact addresses unify three compiler mechanisms without duplicate
machinery:
1. **Failure forensics:** Any `#atom` failure carries its exact keypath back to
   the offending input key.
2. **Incremental recomputation:** `@memoized` caches and DBSP incremental delta
   graphs index cached facts by `(static_node_addr, dynamic_keypath)`
   ([Chapter 5](./05-streams-waves-and-dbsp.md)).
3. **Deterministic parallelism and distribution:** Sharding a family by keypath
   prefix and deriving seeded PRNG counters from keypaths yield identical
   results across any core count.

---

## 2.3 Structural Equality and Total Order

### Structural Equality (`==`, `!=`)

**Normative.** Equality `==` is structural across every data carrier (`a != b`
is identically `!(a == b)`):

- **Exact scalars:** `Int` (mathematical equality), `Rat` (reduced rational
  equality), `Bool`, `char8`/`char16`/`char32` (exact scalar value).
- **Strings:** Code-point-by-code-point equality (`Utf8String`, `Utf16String`,
  `Utf32String`) or byte-by-byte equality (`U8String`). `==` **never** performs
  implicit Unicode normalization (`"é"` in NFC `!=` `"e\u{0301}"` in NFD;
  normalize explicitly via `::nfc` / `::nfd` before comparing when needed).
- **IEEE floats (`f64`, `f32`, `f16`, `bf16`):** Standard IEEE 754 equality:
  `-0.0 == +0.0` is `true`, `NaN == NaN` is `false`, `NaN != NaN` is `true`.
- **Atoms:** Equal iff tag names match and all payload elements are equal.
- **Tuples and records:** Equal iff arities/field sets match and every
  corresponding element/field is equal.
- **Families:** Equal iff their key domains are equal and `m1[k] == m2[k]` for
  every `k ∈ dom(m1)`.
- **Functions:** Comparing opaque closures for equality is rejected unless
  restricted to a finite decidable domain (extensionality is undecidable in
  general).

### Natural Total Order vs Value Equality

**Normative.** Keys, sorting (`.sort`, `.orderedValues`), and ordered maps
require a strict total order (`surface_order`), whereas numeric comparison
operators (`<`, `<=`, `>`, `>=`, `==`) obey IEEE 754 value semantics.

| Carrier | Value Equality (`==`) | Key / Sort Total Order (`surface_order`) |
|---|---|---|
| `Int`, `Rat` | Mathematical `=` | Mathematical `<` |
| `Bool` | `false == false`, `true == true` | `false < true` |
| `f64`, `f32`, `f16`, `bf16` | `-0.0 == +0.0`; `NaN != NaN` | IEEE `totalOrder`: `-Inf < finite < -0.0 < +0.0 < finite < +Inf < canonical NaN` |
| `Utf8String` / `Utf16String` / `Utf32String` | Exact code-point equality | Lexicographic Unicode scalar value order (identical to UTF-8 unsigned byte order) |
| `U8String` / `Bytes` | Byte-for-byte equality | Lexicographic unsigned byte order |
| Tuples / Records | Componentwise `==` | Lexicographic by index (tuple) or declared/canonical field order (record) |
| Atoms / Unions | Tag + payload `==` | Tag order (lexicographic or declared `order(#declared)`), then payload lexicographically |

**Important Distinction (`-0.0` vs `+0.0`).** Under `==`, `-0.0 == +0.0` is
`true`. Under key and sort ordering (`surface_order`), `-0.0 < +0.0` ensures a
strict total order with unique canonical keys and deterministic tie-breaking.
For `min(a, b)` and `max(a, b)`, Zed implements **IEEE 754-2019 `minimum` and
`maximum`**: `-0.0 < +0.0` (so `min(-0.0, +0.0) == -0.0` and
`max(-0.0, +0.0) == +0.0`) AND **NaN propagates** (`min(x, NaN) == NaN`,
`max(NaN, x) == NaN`).

### Declared `order(...)` Facets

**Normative.** A type or level without a natural order (such as a union or
unordered key type) may attach a total order via the `order(...)` facet:

- `order(by)` specifies a total comparator or key projection (`asc` / `desc`).
- `order(#declared)` on a union type orders variants in their written
  declaration order, breaking ties within a variant by its payload order.
- A partial declared order must be completed (either statically proved total or
  completed with a tie-breaker) before any order-sensitive operation
  (`.orderedValues`, `fold` on floats, `#keypath` port push) accepts it.

---

## 2.4 IEEE 754-2019 Conformance and Floating-Point Formats

**Normative.** Strict IEEE 754-2019 binary floating-point arithmetic is Zed's
unconditional default (`f64` for untyped float literals unless narrowed by
context). There is no implicit fast-math flag or silent reassociation.

### Supported Binary Formats

| Type | IEEE Format | Width | Exponent Bits | Significand Precision `p` | Narrow-Eval Guarantee (`P >= 2p + 2`) |
|---|---|---|---|---|---|
| `f128` | binary128 | 128-bit | 15 | 113 | Hardware `f128` or bit-exact IEEE quad software lowering |
| `f64` | binary64 | 64-bit | 11 | 53 | Native hardware `f64` |
| `f32` | binary32 | 32-bit | 8 | 24 | Native hardware `f32` (`f64` intermediate `P=53 >= 50` exact for `+,-,*`; exact for `/,sqrt` by Figueroa's theorem; `fma` native or Dekker-exact) |
| `f16` | binary16 | 16-bit | 5 | 11 | Hardware `f16` or exact single-rounding via `f32` (`P=24 >= 24`) |
| `bf16` | bfloat16 | 16-bit | 8 | 8 | Hardware `bf16` or exact single-rounding via `f32` (`P=24 >= 18`) |

For the complete 15-format modern CPU/GPU floating-point spectrum (`f128` down to `f4e2m1` plus `e8m0` block scales) and sub-byte/fixed-width integer quantization carriers (`i1..=i128`, `u1..=u128`, `t1_58`), see [Numerics, Precision, and Quantization §6](../04-type-system-and-verification/05-numerics-and-approx.md#6-explicit-quantization-storage-and-compute-descriptors-quant).

**Rationale (Figueroa Double-Rounding Theorem).** On targets lacking native
`f16` or `bf16` arithmetic instructions, promoting operands to `f32`, performing
a single `f32` operation, and rounding once to the narrow format incurs zero
double-rounding error whenever `P >= 2p + 2` (Figueroa 1995) — satisfied by
both `bf16` (`24 >= 18`) and `f16` (`24 >= 24`) for `+`, `-`, `*`, `/`, and
`sqrt`, yielding bit-identical results across every CPU and GPU target.

### Clause-by-Clause IEEE 754-2019 Conformance

| Aspect | Normative Rule |
|---|---|
| Rounding mode | `roundTiesToEven` (default everywhere); alternative modes only via explicit library operations |
| Signed zero | Preserved faithfully (`+0.0 + (-0.0) == +0.0`, `(-0.0) + (-0.0) == -0.0`, `1.0 / (-0.0) == -Inf`). Additive identity of float `fold` is `-0.0` (see [Section 3.4](./03-collections-and-remapping.md#34-reductions-canonical-trees-and-scans)). |
| Subnormals | Gradual underflow preserved (flush-to-zero and denormals-are-zero are forbidden under default IEEE semantics) |
| NaN canonicalization | Every NaN-producing operation emits the format's single **canonical quiet NaN** bit pattern (sign 0, all-ones exponent, MSB significand 1, remaining payload bits 0). Signaling NaNs never trap; foreign sNaNs are quieted and canonicalized at the FFI boundary. |
| NaN-in-NaN-out | Strict propagation across numeric operations, including `min`, `max`, `pow(1.0, NaN) == NaN`, `pow(NaN, 0) == NaN`, and elementwise numeric tuples/vectors; `hypot(±Inf, NaN) == +Inf` follows IEEE 754-2019 / C99 (while `hypot` on finite + `NaN` yields canonical `NaN`). |
| Contraction / FMA | Never silently contracted (`a * b + c` performs two roundings). Fused multiply-add is written explicitly as `fma(a, b, c)`. |
| Reassociation | Forbidden on standard floats; reductions use the deterministic canonical balanced binary-decomposition tree ([Section 3.4](./03-collections-and-remapping.md#34-reductions-canonical-trees-and-scans)). |
| Opt-in tradeoffs | Approximate math (`@approx`), fixed-point (`Fixed(m, n)`), and quantized (`Quant`) types are explicit opt-in annotations verified against error bounds in [Part IV](../04-type-system-and-verification/05-numerics-and-approx.md). |

---

## 2.5 Static Float Hazard Facts and `@checked` Float Types

**Normative.** Because standard floats follow IEEE 754-2019, dividing `0.0 / 0.0`
produces canonical `NaN` rather than trapping. To make numerical hazards visible
at compile time without breaking IEEE semantics, the domain analyzer tracks six
static float hazard facts on every floating-point value:

| Hazard Fact | Trigger Condition | Corresponding `@checked` Atom |
|---|---|---|
| `nan()` | Indeterminate form (`0.0 / 0.0`, `Inf - Inf`, `sqrt(-1.0)`, NaN operand) | `#NaN` |
| `overflow()` | Finite inputs whose rounded magnitude reaches `±Inf` | `#overflow` |
| `divByZero()` | Non-zero finite dividend divided by `±0.0` | `#divByZero` |
| `underflow()` | Non-zero exact result rounds into subnormal range or to `±0.0` | `#underflow` |
| `lossOfPrecision()` | Catastrophic cancellation or precision drop exceeding tracked tolerance | `#lossOfPrecision` |
| `inexact()` | Exact mathematical value is not exactly representable in the target format | `#inexact` |

### `@checked` Float Types

When a computation requires floating-point hazards to surface as explicit data
failures rather than `NaN`/`±Inf`, it uses a `@checked` float carrier (e.g.,
`@checked f64`, or selective `@checked(#NaN | #overflow) f64`):

- Arithmetic on `@checked` floats produces `T | #NaN | #overflow | #divByZero`
  (restricted to the hazards not statically proved impossible by interval
  arithmetic).
- Where static domain proofs exclude a hazard (e.g., `x: f64[1.0..10.0]`
  divided by `y: f64[2.0..5.0]`), the corresponding failure atom is **deleted**
  from the result type at compile time with zero runtime check.
- Where a hazard remains possible, the caller handles it explicitly with
  `else #NaN -> ...` or `match` (whereas `FloatClass` classification returns `#nan`).

### Standard Library Float Functions

| Function | Domain Notes & Special Values |
|---|---|
| `sqrt(x)` | `sqrt(-0.0) == -0.0`; `x < 0.0` yields canonical `NaN` (`nan()` / `#NaN`) |
| `log(x)`, `log2(x)`, `log10(x)` | `x == 0.0` yields `-Inf` (`divByZero()`); `x < 0.0` yields `NaN` (`nan()`) |
| `asin(x)`, `acos(x)` | `abs(x) > 1.0` yields `NaN` (`nan()`) |
| `pow(x, y)` | NaN-in-NaN-out (`pow(1.0, NaN) == NaN`, `pow(NaN, 0.0) == NaN`); `pow(x, 0) == 1.0` for non-NaN `x`; integer-exponent `f64 ^ Int` uses accurate double-double exponentiation |
| `hypot(x, y)` | Overflow-free scaling; IEEE 754-2019 / C99 `hypot(±Inf, NaN) == +Inf`, finite + `NaN` yields canonical `NaN` |
| `atan2(y, x)` | IEEE 754-2019 quadrant-preserving signed-zero semantics; NaN-in-NaN-out |
| `fma(a, b, c)` | Single rounding of exact `a * b + c` |
| `min(a, b)`, `max(a, b)` | IEEE 754-2019 `minimum`/`maximum` (`-0.0 < +0.0`, NaN-propagating) |
| `floor`, `ceil`, `trunc`, `round` | Preserve `-0.0` and `±Inf`; `round` uses ties-to-even (with explicit `roundAway` for ties-away-from-zero) |

---

## 2.6 Failure as Data and Atom Bubbling

**Normative.** Zed has **no exceptions, no panics, and no hidden throw
channels**. Every runtime failure is an ordinary tagged atom value (such as
`#divByZero`, `#notFound`, `#outOfBounds`, `#invalid`, `#ioError(...)`).

### Loose Atoms vs Named Atom Families

- **Loose failure atoms** (`#notFound`, `#outOfBounds`, `#divByZero`, `#invalid`,
  `#ioError(...)`, `#timeout`, `#full`, `#badEncoding(...)`, `#syntaxError(...)`,
  `#parseError(...)`, `#exists`, `#missing`, `#skippedByBreak`, `#fuelExhausted`)
  are not wrapped in a closed nominal type and **bubble automatically** through
  strict expressions and `map` when not explicitly consumed.
- **Named atom families** (declared closed unions such as `type IoReason = ...`,
  `type Signal = ...`, `type FileKind = #file | #dir | #link | #other`, or user
  `type Color = #red | #green | #blue`) are ordinary algebraic values; they
  never bubble implicitly and are inspected with `match` or `==`.

### Explicit `else` Recovery (No Bare `else`)

**Normative.** Recovery from loose failure atoms uses `else` with an **explicit
atom pattern list**:

```zed
// Single atom recovery
rate = total / count else #divByZero -> 0r;

// Multiple atom recovery
cfg = main::files["app.json"] else (#notFound | #ioError | #badEncoding) -> "{}";
```

- Writing bare `e else d` without a pattern + `->` is a fail-closed parse
  error (`E_SYN_BARE_ELSE`), and chaining `e else ... else ...` is rejected
  (`E_SYNTAX_CHAINED_ELSE`); combine distinct atom fallbacks into one `else`
  clause (`e else #a -> d1, #b -> d2` or braced `e else { #a -> d1, #b -> d2 }`).
  Explicit wildcard `e else #_ -> d` (or `e else _ -> d`) is accepted as an
  explicit catch-all, while listing the exact failure atom(s) (`else #atom -> d`,
  `else (#a | #b) -> d`, or multi-arm `else #a -> d1, #b -> d2`) is strongly
  preferred (and mandatory in self-hosted `zed/selfhost/` code) so adding a new
  failure mode upstream never disappears silently into an unrelated fallback.
- An `else` clause listing an atom statically proved absent from `e`'s type
  emits an **unreachable `else` diagnostic** (with repair removing the dead
  atom).
- Atoms in `e` that are **not** listed in `else (...)` pass through unchanged
  and keep bubbling.

### All-or-Failures Argument Bubbling and `#errs` Merge

When a strict operation or call receives multiple operands:

- If exactly one operand yields a loose failure atom `#a` (and all others yield
  valid values), the operation produces `#a` without executing its body.
- If multiple independent operands fail (e.g., `f(a, b)` where `a` yields
  `#notFound` and `b` yields `#divByZero`), the failures merge into
  `#errs(items)` carrying the deduplicated set of failure atoms and their
  keypath origin sets, preserving sibling errors rather than masking one behind
  another.
- A static type error in a sibling operand is never masked by a runtime failure
  in another operand.

### The Ten Hard Boundaries Where Bubbling Stops

Loose failure atoms stop bubbling at exactly **ten boundaries**:

1. **`else #a -> d`**: Consumes listed atoms and evaluates `d`; unlisted atoms
   continue bubbling.
2. **`match e { ... }`**: Scrutinee is inspected directly as data; arms match
   atoms explicitly.
3. **`e is T` / `e is #a`**: Tests atom membership and returns a `bool`.
4. **`==` and `!=`**: Compare atoms structurally as values (`#notFound == #notFound`
   is `true`).
5. **Tuple construction `(e1, e2)`**: Stores each operand's value (or atom) in
   its tuple slot without aborting the tuple.
6. **Record construction `{ f: e }` and `r with { f = e }`**: Stores atoms in
   their fields without failing the surrounding record.
7. **Family / array / map construction and `fam` / `for` bodies**: An entry
   expression yielding `#a` stores `#a` at that key `k` rather than collapsing
   the entire family (so per-key failures remain inspectable with
   `m.where(v -> v is #atom)`).
8. **Callee parameters admitting the atom**: Calling `f(x)` where `f`'s
   parameter type explicitly includes `#a` (or `FoldOp::Func` with
   `consumes_atoms == true`) passes `#a` directly into `f`.
9. **Short-circuit logic and conditionals (`&&`, `||`, `implies`, `if`)**:
   Follow the exact truth table below.
10. **Loop guards and unread port acknowledgments**: A guard (`while`/`until`)
    yielding an atom terminates the loop and returns that atom as the loop's
    value; an unread failing push acknowledgment bubbles out of its enclosing
    block as that block's value.

### Short-Circuit Atom Truth Table

**Normative.** Short-circuit operators evaluate left-to-right and stop when the
left operand determines the Boolean result, even if the right operand would
fail:

| Expression | Left = `false` | Left = `true` | Left = `#a` |
|---|---|---|---|
| `lhs && rhs` | `false` (`rhs` skipped) | `rhs` (yields `#b` if `rhs == #b`) | `#a` (`rhs` skipped) |
| `lhs \|\| rhs` | `rhs` (yields `#b` if `rhs == #b`) | `true` (`rhs` skipped) | `#a` (`rhs` skipped) |
| `lhs.implies(rhs)` | `true` (`rhs` skipped) | `rhs` (yields `#b` if `rhs == #b`) | `#a` (`rhs` skipped) |
| `if c { t } else { f }` | evaluates `f` (`t` skipped) | evaluates `t` (`f` skipped) | `#a` (both skipped) |

### Parallel Temporal Short-Circuit Operators (`&&&` and `|||`)

**Normative.** Whereas `&&` and `||` serialize operands in strict left-to-right source order, Zed provides parallel **temporal short-circuit** Boolean operators **`&&&`** (parallel AND) and **`|||`** (parallel OR):

```zed
ok = checkFast(x) &&& checkHeavyA(x) &&& checkHeavyB(x);

found = searchIndexA(q) ||| searchIndexB(q) ||| searchIndexC(q);
```

1. **Flat N-ary parallel eligibility, cost-gated splitting, and temporal cancellation:**
   - A homogeneous chain `e_1 &&& e_2 &&& ... &&& e_k` (`k >= 2`) flattens into a single N-ary unordered conjunction (`ParAnd`), and `e_1 ||| e_2 ||| ... ||| e_k` flattens into a single N-ary unordered disjunction (`ParOr`).
   - **Permission, not mandatory thread spawning:** Writing `&&&` or `|||` authorizes unordered concurrent evaluation and temporal cancellation, but does **not** force the compiler or runtime to spawn OS tasks for minuscule operands. The static execution planner ([Part V, 05 §3.5](../05-compilation-and-runtime/05-runtime-and-parallelism.md#35-static-operand-level-fork-point-planning-speculative-branching-and-coarsened-sub-dag-chunk-scheduling)) evaluates cheap operands (`W_ub < tau_fork`) inline first (in ascending cost order as a zero-overhead fast filter) and only emits a `CancelGroup` / stealable fork over the remaining `>= 2` nontrivial operands (`>= tau_fork`, or behind a `ForkMode::Guarded` runtime size predicate). Static checking rules (effect/port restrictions, non-narrowing, symmetric constant pruning) always hold uniformly regardless of whether a site lowers inline or forks.
   - **Temporal short-circuiting:** When nontrivial operands execute concurrently under a `CancelGroup`, as soon as **any** operand finishes with the absorbing value (`false` for `&&&`, `true` for `|||`), the group immediately cancels/kills all remaining sibling tasks (recursively cancelling nested parallel tasks) because those branches can no longer change the Boolean outcome, waits for structured teardown so all Perceus reference counts drain cleanly (`live_objects() == 0`), and returns that absorbing Boolean. If no operand produces the absorbing value, the expression returns `true` (for `&&&`) or `false` (for `|||`) once all `k` operands complete.
2. **Strict static effect and port-order restrictions via backward demand-cone tracing (checked post-specialization):**
   - **General concurrent-operand rule vs. cancellable `&&&`/`|||` (Normative):** Because Zed evaluates expressions and statements in **data-dependency / demand-driven (lazy / pull) order** rather than textual line order and is free to parallelize across **any** operator (`x + y`, `f(x, y)`, `(x, y)`, `[x, y]`), **two unordered sibling demand cones** anywhere in Zed **MUST NOT** both carry `writesExternal`, both carry `readsOrderDependentExternal`, or mix a write with an order-dependent read (`E_CONCURRENT_EXTERNAL_EFFECT`; see [Section 6.1](./06-ports-capabilities-and-units.md#implicit-external-effect-facts-readsexternal-and-writesexternal)):
     ```zed
     x = readPort();

     y = readPort();

     z1 = x + y;  // REJECTED (E_CONCURRENT_EXTERNAL_EFFECT): x and y are unordered lazy reads!

     z2 = f(x) &&& f(y);  // REJECTED (E_PAR_BOOL_ORDER_DEPENDENT_READ): same race + cancellation hazard!
     ```
     For non-cancelling operators like `+`, sequencing `y = @after(x) readPort();` establishes a strict order `x ≺ y` so `z1 = x + y;` becomes valid (both operands execute unconditionally without cancellation). For **cancellable** `&&&` and `|||`, a sibling short-circuiting can kill an unforced read or write before or mid-flight, so **even a single** unforced `writesExternal` or `readsOrderDependentExternal` anywhere in $`\text{DemandCone}(e_i)`$ is forbidden — backward demand tracing (`O(V + E)` memoized) stops **only** at strict pre-evaluation boundaries: strict function/wave/generation inputs, or bindings explicitly sequenced and forced **prior to the `&&&`/`|||` expression itself** via `@after(...)` (`x = readPort(); y = @after(x) readPort(); @after(y) (f(x) &&& f(y))`). Every expression and unforced binding in $`\text{DemandCone}(e_i)`$ **MUST** satisfy both rules below:
   - **No external writes (`E_PAR_BOOL_WRITES_EXTERNAL`):** Nothing in $`\text{DemandCone}(e_i)`$ **MAY** carry `writesExternal`. Because operands run concurrently and may be cancelled at arbitrary points when a sibling short-circuits, external writes would cause unpredictable, schedule-dependent side effects. The error diagnostic **MUST** explain this reason explicitly, render the demand trace chain (`operand -> binding -> callee -> write site`), and offer replacing `&&&`/`|||` with sequential `&&`/`||`.
   - **No order-dependent external reads (`E_PAR_BOOL_ORDER_DEPENDENT_READ`):** Nothing in $`\text{DemandCone}(e_i)`$ **MAY** carry `readsExternal` **unless** every reachable external read is statically classified as **order-independent** (`orderIndependentRead`, e.g., OS entropy `randomBytes`, immutable `main::args`, snapshot `m.env`, or a read-only port explicitly declared `with orderIndependent()` / `commutes(#interchangeable)` excluding clocks; see [Section 6.1](./06-ports-capabilities-and-units.md#implicit-external-effect-facts-readsexternal-and-writesexternal)). Order-dependent ports (`m.stdin`, `main::files`, `fs::dir`, stores, clocks `now()`/`wallTime()`/`systemZone()`, sockets, child process streams, unannotated `@foreign`) are statically rejected — even when written in earlier unforced bindings (`x = readPort(); y = readPort(); f(x) &&& f(y)`) — because under lazy/pull evaluation concurrent branches can still demand reads from the same port in a race-condition-dependent order (or cancel a branch before/during a read), causing downstream logic to behave indeterminately. The error diagnostic **MUST** explain this reason explicitly (including why an unforced earlier binding does not serialize lazy reads), render the demand trace chain (`operand -> unforced binding -> port read`), and offer **sound** repairs: replacing `&&&`/`|||` with sequential `&&`/`||`, or explicitly pre-sequencing and forcing the reads before the parallel Boolean expression with `@after(...)` (never merely hoisting into a plain unforced binding!).
   - **Dead-branch & specialization synergy:** Because effect checks settle after `CompileDag` specialization quiescence ([Part V, 02 §2.10](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md#210-call-site-polyvariant-specialization-canonical-post-fold-deduplication-and-quiescent-fact-wave-propagation)), a specialized call whose external write or order-dependent read branch was statically pruned (`maybeLog(false)`) satisfies both `E_CONCURRENT_EXTERNAL_EFFECT` and `E_PAR_BOOL_*` cleanly.
3. **Symmetric compile-time constant pruning & narrowing rules:**
   - Unlike sequential `&&`/`||`, `&&&` and `|||` are **symmetric** on compile-time absorbing constants: if **any** operand in `e_1 &&& ... &&& e_k` is statically proved `false` (or `true` in `|||`), **all** sibling operands — both to the left and to the right — are statically pruned by `GuardSelect` (contributing zero runtime tasks and zero propagated facts/taints/reads).
   - **No cross-operand narrowing:** Because operands run concurrently, `e_i` does **not** narrow variables inside sibling `e_j` (`x != 0 &&& 10 / x > 2` does not prove `x != 0` in the right operand; use sequential `&&` when left-to-right guard narrowing is required).
   - **Downstream narrowing preserved:** After `e_1 &&& ... &&& e_k` evaluates to `true` (e.g., in the `then` branch of `if (a &&& b)`), all operands' truth facts hold simultaneously; after `e_1 ||| ... ||| e_k` evaluates to `false` (e.g., in the `else` branch of `if (a ||| b)`), all operands' negated facts hold simultaneously.
4. **Failure atoms and `@cryptosafe`:**
   - On failure-free `bool` operands, `&&&` and `|||` are **100% deterministic** across any core count (matching `&&`/`||` on all terminating inputs, and terminating whenever any operand yields the absorbing Boolean even if a sibling would diverge).
   - If an operand yields a loose failure atom `#a` before any absorbing Boolean arrives, the task group cancels remaining siblings and bubbles `#a` (or `#errs(...)` if multiple fail concurrently before cancellation takes effect). The rare absorbing-Boolean-vs-failure race on operands with unhandled failure atoms is enumerated explicitly in the Determinism Contract ([Section 6.1](./06-ports-capabilities-and-units.md#determinism-contract)); `--strict` warns on unhandled failure atoms inside `&&&`/`|||` offering `else #a -> ...`.
   - Inside `@cryptosafe`, `&&&`/`|||` on secret operands automatically executes full-scan branch-free (`ctselect`, zero temporal cancellation) with a build note so secret timing is never leaked.

### Operations That Always Fail (and Six Explicit Limits)

**Normative.** If static domain analysis proves that an operation can **only**
produce a failure atom for every reachable input — such as `x / 0`,
`xs[xs::len]` on `0..<xs::len`, or `#insert` at a key proved present — the
compiler **rejects the program at compile time** as an operation that always
fails.

This rejection is bounded by six explicit limits so legitimate idioms remain
writable:
1. Explicit atom literals (`#invalid`, `#notFound`) are values, not failing
   operations.
2. Unreachable branches narrowed away by prior conditions (`if false { ... }`)
   are checked for deadness rather than always-fail.
3. Generic or polymorphic definitions are checked against their declared
   interface bounds, not only concrete empty instantiations.
4. Test tables explicitly expecting a failure atom (`"bad" -> #invalid`) accept
   the expected failure row.
5. External port failures (`#ioError`, `#timeout`) are never proved "always
   failing" from static domains alone unless a declared test double forces them.
6. Explicit `#bug(...)` assertions follow the `--strict` rule below.

### `#bug`, `--strict`, and `@cryptosafe` Branchless Atoms

- **`#bug(msg:, at:)`:** Represents a programmer-asserted invariant failure. In
  standard builds it evaluates to a `#bug` failure atom; under `--strict`, any
  reachable `#bug` not statically discharged as unreachable is a **compile-time
  error**.
- **`@cryptosafe` branchless atoms:** Inside a `@cryptosafe` function,
  producing, testing, or recovering from secret-dependent failure atoms compiles
  to constant-time branchless tagged selections (evaluating both branches and
  masking with zero secret-dependent control flow or memory access; see
  [Part IV: Facets, Units & Security](../04-type-system-and-verification/04-facets-units-and-security.md)).

---

## 2.7 Signals as a Closed Atom Union

**Normative.** Operating-system signals are represented everywhere — in child
process exit statuses (`#signal(Signal)`) and `main` signal handlers
(`with handles(#sigint)`) — by the closed prelude union `Signal`:

```zed
type Signal = #sigint
  | #sigterm
  | #sighup
  | #sigkill
  | #sigquit
  | #sigpipe
  | #sigabrt
  | #sigsegv
  | #sigfpe
  | #sigill
  | #sigbus
  | #sigalrm
  | #sigusr1
  | #sigusr2
  | #sigchld
  | #sigstop
  | #sigtstp
  | #sigcont
  | #sigxcpu
  | #sigxfsz
  | #other(number: int);
```

Because `Signal` is a named atom family, programs inspect it with exhaustive
`match` without coupling to platform-specific signal numbers (only `#other(number:)`
exposes raw host signal numbers for non-standard signals).

---

## Cross-References

- Kernel evaluation rules for equality, ordering, and bubbling:
  [Section 1.8](./01-kernel-calculus.md#18-reference-evaluator-operational-semantics-items-aj)
- Floating-point reductions and canonical balanced trees:
  [Section 3.4](./03-collections-and-remapping.md#34-reductions-canonical-trees-and-scans)
- Domains, interval narrowing, and `@approx` / `Fixed` / `Quant`:
  [Part IV: Numerics & Approx](../04-type-system-and-verification/05-numerics-and-approx.md)
- Signal handling on `main` and child processes:
  [Section 6.4](./06-ports-capabilities-and-units.md#64-main-entry-point-resource-limits-and-signals)
