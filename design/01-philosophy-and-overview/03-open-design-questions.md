# I.3 — Open Design Questions & Surface Ratifications

[Specification Index](../README.md) › [Part I](README.md) › Open Design Questions & Surface Ratifications

This chapter records the remaining open language-design questions and ecosystem surface-API ratification items, alongside the closed foundational decisions settled across the specification. Every open item below has a defined **working default** so implementation proceeds deterministically without blocking.

---

## 1. Open Language-Design Questions

| # | Scope | Topic | Options Under Review | Current Working Default |
|---:|---|---|---|---|
| **Q3** | **Post-v1 Evaluation** | **Lattice fixpoint syntax for cyclic recursive functions (`with join(op)`)** | Monotone recursive definitions such as shortest-path equations can converge on a finite-height lattice even when call dependencies cycle. Options: **(a)** add an optional `with join(op)` clause on recursive function declarations (requiring a proved semilattice join `op`) that elaborates to lattice `fix`; **(b)** restrict recursive functions to definedness `fix` and guide cyclic monotone computations to `loop` via diagnostic repairs. | **(b)** Keep definedness-only recursion for functions; guide cyclic monotone fixpoints to `loop` via diagnostic repairs unless `with join(op)` is ratified later. |

---

## 2. Ecosystem Surface-API Ratification Queue

The following surface-API items remain open for ratification against ecosystem libraries and real-world ergonomics:

| # | Scope | Surface Area | Working Design Pending Ratification |
|---:|---|---|---|
| **S3** | **Prelude & Ecosystem** | **String & untyped JSON prelude helpers** | `stripPrefix` on `Utf8String`, and `JsonValue` helper functions (`field`, `at`, `text`, `number`, `bool`, `entries`, `items`) chained with `?.` for schema-free JSON traversal alongside `Json.decode` for typed decoding. |
| **S4** | **Prelude & Contracts** | **Short-circuit logical implication (`p.implies(q)`)** | Currently `p.implies(q)` desugars to `if p { q } else { true }` (evaluating `q` only where `p` holds). Ratify whether to keep the prelude method special form or replace it with a dedicated law-context form or operator. |
| **S7** | **Targets & `libzed`** | **Ecosystem target & library ordering** | Active `release` targets are `cpu` (`cranelift` + `pthreads`, plus `--backend pure-zed`), `wasm` (`wami`), `gpu` (`mlir-llvm`: CUDA PTX + Vulkan SPIR-V), and `c-library`, alongside `--backend mlir-llvm`; `mcu`, `hdl`, and `cluster` remain planned (`TargetBlocker` fail-closed). Confirm priority order for planned targets and `libzed` ecosystem libraries. |

---

## 3. Closed Decisions (Reference Summary)

> **Note (informative):** The following foundational design choices are **settled** and normative across all chapters of this specification:
> - **Polynomial core domains:** Core static checking uses strictly polynomial domains (intervals, finite sets, congruences, IEEE `totalOrder` floats, `O(n log n)` difference/UTVPI/acyclic linear systems, and Bourdoncle WTO) with deterministic structural refusal and zero wall-clock caps.
> - **Strict IEEE 754 default (`Q1`, settled):** Strict IEEE 754 `f64`/`f32` is the inviolable default everywhere (`P13(2)` forbids ambient semantic mode switches); `@checked` surfaces float failure atoms (`#NaN`, `#inf`, `#overflow`, `#divByZero`, `#underflow`, `#lossOfPrecision`), while `@approx(relErr:, absErr:)`, `Fixed(m, n)`, and `Quant(...)` are strictly opt-in and tracked via the precision facet lattice ([IV.5](../04-type-system-and-verification/05-numerics-and-approx.md)).
> - **Empty codomain functions (`Q2`, settled):** `D -> Never` is empty for non-empty `D`; non-terminating loops and recursive functions are accepted in normal mode (with termination warning) and rejected under `--total` unless termination is proved.
> - **No speculation past `break;` (`Q4`, settled):** Nothing is speculated past a `break;` checkpoint by default; `U_k` barriers strictly isolate post-break work.
> - **Signed width labels & alias transparency (`Q5`, `Q6`, `Q7`, settled):** Widening notices prefer signed labels (`i8`..`i64`) unless explicitly unsigned; type aliases preserve their alias spelling along unchanged data flow and print canonical types after generic numeric operations; `is` narrowing and shared diagnostic type parts preserve loose vs. family atom marking without converting loose failure atoms into family atoms.
> - **List rest, open record patterns & sequence batch edits (`S1`, `S2`, settled):** `[first, ..rest]` (rekeying `rest` from `0`), open structural record patterns `{ x:, y: }`, and typed `Edit`-map `splice`/`patch` batch edits are ratified and implemented.
> - **Opt-in `durable()` & constant-time `@cryptosafe` (`S5`, `S6`, settled):** `durable()` is an explicit opt-in facet on file/store ports while POSIX `EINTR` is retried internally; `@cryptosafe(#t)` enforces deterministic zeroization on return and branchless secret-independent lowering.
> - **Explicit atom patterns on `else`:** Bare `e else d` is a static error (`E_SYN_BARE_ELSE`) and chained `else ... else ...` is rejected (`E_SYNTAX_CHAINED_ELSE`); every fallback names its atom(s) in a single `else` clause (`e else #notFound -> d`, `e else (#a | #b) -> d`, `e else #a -> d1, #b -> d2`, or explicit atom wildcard `e else #_ -> d`).
> - **Two-way atom model:** Atoms are either *loose* (failure atoms propagating through `?.`) or *family* (data atoms declared in a `type` union). Empty payload `#e()` is rejected in favor of bare `#e`; `#e(..)` matches `#e` with any payload or none.
> - **Lean ASCII lexer & core strings:** Identifiers are strictly ASCII (`[A-Za-z_][A-Za-z0-9_]*` plus optional `'`); all 12 `Bidi_Control` code points and non-NFC files are lexical errors. Core built-in text types are `Utf8String`, `Bytes`, and `char32` (with `U8String`, `Utf16String`, `Utf32String`, `char8`, and `char16` provided as standard-library / codec carriers).
> - **Pure `@memoized`:** `@memoized` is permitted exclusively on pure, deterministic, non-FFI functions.
> - **Compile-time `::zir` introspection only:** Code analysis, symbolic math, and automatic differentiation inspect canonical `::zir`, `::residual`, `::shape`, and `::constraints` exclusively (zero raw-source AST reflection and zero runtime reflection).
