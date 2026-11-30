# I.3 — Open Design Questions & Surface Ratifications

[Specification Index](../README.md) › [Part I](README.md) › Open Design Questions & Surface Ratifications

This chapter records the genuine open design questions and upcoming surface-API ratification items that remain under review ahead of their target implementation layers (`R1`–`R9`). Every item below has a defined **working default** so implementation proceeds deterministically without blocking, while preserving explicit decision points before each ring is sealed.

---

## 1. Open Language-Design Questions

| # | Target Ring | Topic | Options Under Review | Current Working Default |
|---:|---|---|---|---|
| **Q1** | `R6` / `R7` / `R9` | **Strict float refinements vs. checked float operations & opt-in approximation** | Strict IEEE 754 `f64`/`f32` is the inviolable default everywhere (`P13(2)` forbids ambient semantic mode switches). Open question: whether strict non-NaN / finite arithmetic is expressed solely through explicit refined float types (`f64[nonNaN]`, `f64[finite]`) combined with `@checked` (surfacing `#NaN`, `#inf`, `#overflow`, `#divByZero`, `#underflow`, `#lossOfPrecision`), or whether additional scoped type constructors are warranted alongside opt-in `@approx(relErr:, absErr:)`, `Fixed(m, n)`, and `Quant(...)` facets. | Use explicit refined float types (`f64[nonNaN]`, `f64[finite]`) and `@checked` for strict error-surfacing arithmetic; keep `@approx`, `Fixed(m, n)`, and `Quant(...)` strictly opt-in and tracked via the precision facet lattice ([IV.5](../04-type-system-and-verification/05-numerics-and-approx.md)). |
| **Q2** | `R1` / `R4` | **Empty codomain functions (`int -> Never`) vs. diverging functions** | Under set-theoretic typing, a total function type whose codomain is empty (`Never`) has no inhabitants when its domain is non-empty, whereas a genuinely diverging function (`spin(x) = spin(x)`) never returns. Options: **(a)** keep `D -> Never` empty when `D != Never` and type diverging definitions via call-site return types or an explicit divergence facet; **(b)** introduce a dedicated non-termination carrier distinct from `Never`. | **(a)** `D -> Never` is empty for non-empty `D`; non-terminating loops and recursive functions are accepted in normal mode (with termination warning) and rejected under `--total` unless termination is proved. |
| **Q3** | `R4` | **Lattice fixpoint syntax for cyclic recursive functions (`with join(op)`)** | Monotone recursive definitions such as shortest-path equations can converge on a finite-height lattice even when call dependencies cycle. Options: **(a)** add an optional `with join(op)` clause on recursive function declarations (requiring a proved semilattice join `op`) that elaborates to lattice `fix`; **(b)** restrict recursive functions to definedness `fix` and guide cyclic monotone computations to `loop` via diagnostic repairs. | **(b)** Keep definedness-only recursion for functions through `R4` admission; evaluate adding `with join(op)` once `R4` lattice `loop` semantics are exercised. |
| **Q4** | `R4` | **Within-step speculation past a `break;` checkpoint** | Inside a `loop` or `for` body containing `break;`, a checkpoint barrier (`U_k`) ensures that only the decision closure runs before deciding whether to break, leaving skipped bindings at `#skippedByBreak` and uncommitted primed updates untouched. Options: **(a)** permit optional compiler speculation of pure, provably non-failing bindings past a `break;` checkpoint; **(b)** forbid speculation past a stop barrier by default. | **(b)** Nothing is speculated past a `break;` checkpoint by default; `U_k` barriers strictly isolate post-break work. |
| **Q5** | `R1` / `R2` | **Signed vs. unsigned width labels in widening notices** | When an integer domain fits both a signed and an unsigned fixed width (for example `0..=127` fitting both `i8` and `u8`), widening notices report a human-readable width label. Options: **(a)** prefer signed labels (`i8`, `i16`, `i32`, `i64`); **(b)** prefer unsigned labels (`u8`, `u16`, `u32`, `u64`) whenever `min >= 0`. | **(a)** Prefer signed width labels (`i8`, `i16`, `i32`, `i64`) unless the binding explicitly carries an unsigned alias. |
| **Q6** | `R2` | **Type-alias transparency in printed diagnostics** | Given `type MyNum = int;` and `n: MyNum`, `MyNum` is set-theoretically identical to `int`. Open question: when `n + n` is inferred and printed in a diagnostic or inlay hint, should it print `MyNum` or canonical `int`? | Preserve the alias name along unchanged data flow and for operations explicitly declaring `MyNum`; print canonical `int` after generic numeric operations unless ascribed. |
| **Q7** | `R2` | **Loose vs. family atom marking when extracting shared diagnostic type parts** | When a diagnostic prints a large type using a local part (`with type Part1 = int \| #x`) and offers pasting `type Part1 = int \| #x;` at top level, a top-level `type` declaration marks `#x` as a *family* atom (data), whereas `#x` in the original expression may have been a *loose* failure atom. Options: **(a)** `is` tests narrow values while preserving the tested value's loose/family marking and diagnostics explicitly distinguish loose atoms in suggested top-level aliases; **(b)** require explicit syntax to declare a reusable union of loose atoms. | **(a)** Preserve the tested value's loose/family atom marking across `is` narrowing and avoid turning loose failure atoms into family atoms in suggested top-level repair snippets. |

---

## 2. Upcoming Surface-API Ratification Queue

Before sealing each target layer below, the exact standard-library or surface-API shape for the following seven items **SHOULD** be ratified against corpus and real-world usability:

| # | Target Ring | Surface Area | Working Design Pending Ratification |
|---:|---|---|---|
| **S1** | `R2` / `R3` | **List rest & open record patterns** | `[first, ..rest]` (rekeying `rest` from `0`) and open structural record patterns `{ x:, y: }` ignoring unmentioned fields (already parsed by `syntax.peg`: `ListPat`, `RecordPat`). |
| **S2** | `R4` | **Sequence batch editing (`splice`)** | `s.splice({ b -> #delete, c -> #insert(9) })` as a single typed map of `Edit` actions alongside `patch` for parallel sequence updates. |
| **S3** | `R2` / `R7` | **String & untyped JSON prelude helpers** | `stripPrefix` on `Utf8String`, and `JsonValue` helper functions (`field`, `at`, `text`, `number`, `bool`, `entries`, `items`) chained with `?.` for schema-free JSON traversal alongside `Json.decode` for typed decoding. |
| **S4** | `R2` / `R6` | **Short-circuit logical implication (`p.implies(q)`)** | Currently `p.implies(q)` desugars to `if p { q } else { true }` (evaluating `q` only where `p` holds). Ratify whether to keep the prelude method special form or replace it with a dedicated law-context form or operator. |
| **S5** | `R5` | **Durable I/O defaults & `#interrupted` retry** | Make `durable()` an explicit opt-in facet on file/store ports rather than the default, and handle POSIX `EINTR` (`#interrupted`) internally inside the port runtime rather than surfacing `#interrupted` on every port read. |
| **S6** | `R6` | **`@cryptosafe` stack locking & branchless error paths** | Pin exact platform guarantees for `@cryptosafe(#t)`: locked stack pages where OS permissions allow, deterministic zeroization on return, and branchless secret-independent error reporting. |
| **S7** | `R9` | **Ecosystem target & library ordering** | Confirm priority order across `R9` ecosystem milestones (LSP/Agent API, Wasm/MCU backends, MLIR/LLVM GPU lowering, and Ring-9 ecosystem libraries) once self-hosting (`R8`) seals. |

---

## 3. Closed Decisions (Reference Summary)

> **Note (informative):** The following foundational design choices are **settled** and normative across all chapters of this specification:
> - **Polynomial core domains:** Core checking (`R1`–`R5`) uses strictly polynomial domains (intervals, finite sets, congruences, IEEE `totalOrder` floats, `O(n log n)` difference/UTVPI/acyclic linear systems, and Bourdoncle WTO) with deterministic structural refusal and zero wall-clock caps.
> - **Explicit atom patterns on `else`:** Bare `e else d` is a static error; every fallback names its atom(s) (`e else #notFound -> d`, `e else (#a | #b) -> d`).
> - **Two-way atom model:** Atoms are either *loose* (failure atoms propagating through `?.`) or *family* (data atoms declared in a `type` union). Empty payload `#e()` is rejected in favor of bare `#e`; `#e(..)` matches `#e` with any payload or none.
> - **Lean ASCII lexer & core strings:** Identifiers are strictly ASCII (`[A-Za-z_][A-Za-z0-9_]*` plus optional `'`); all 12 `Bidi_Control` code points and non-NFC files are lexical errors. Core built-in text types are `Utf8String`, `Bytes`, and `char32` (with `U8String`, `Utf16String`, `Utf32String`, `char8`, and `char16` provided as standard-library / codec carriers).
> - **Pure `@memoized`:** `@memoized` is permitted exclusively on pure, deterministic, non-FFI functions.
> - **Compile-time `::zir` introspection only:** Code analysis, symbolic math, and automatic differentiation inspect canonical `::zir`, `::residual`, `::shape`, and `::constraints` exclusively (zero raw-source AST reflection and zero runtime reflection).
