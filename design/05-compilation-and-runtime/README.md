# Part V: Compilation and Runtime

This part specifies how verified Zed programs are represented in intermediate form, staged and partially evaluated, optimized with independently checkable certificates, lowered to native and heterogeneous targets, executed by the runtime and memory system, and integrated with foreign code and libraries.

Part V is normative for compiler and runtime implementations across core and optional language strata and follows the crate layering and engineering invariants in [RUST_STANDARDS.md](../../RUST_STANDARDS.md).

## Reading Guide

| Chapter | Document | Normative Scope |
|---|---|---|
| 5.1 | [01-zir-and-memory.md](./01-zir-and-memory.md) | Canonical RVSDG ZIR (`zed-zir`), explicit `EdgeFact` annotations, α-invariant BLAKE3 content addressing, lossless codecs, legalization, dominator tail-lambda contification, construction-rank acyclicity, Perceus exact RC/borrow/reuse, arenas, regions, stack bounds, and `@cryptosafe` secret wiping. |
| 5.2 | [02-interleaved-check-pe-dag.md](./02-interleaved-check-pe-dag.md) | Fact-level interleaved checking and partial evaluation (`zed-stage`), zero-duplication PE-blocker barrier, dynamic Check-to-PE promotion, `GuardSelect` pruning, `PreSpecZir` vs `ResidualZir`, unified `mix` staging, Futamura projections, `--total`/`@total` termination, and resource verdicts. |
| 5.3 | [03-optimization-and-certs.md](./03-optimization-and-certs.md) | 28-law algebraic catalog, two-tier e-graph saturation with flattened AC multisets, abelian/ring normal forms, Weld loop and builder fusion, parallelization and fixpoint synthesis dispatch, NTT+CRT exact convolution, rope slice rewrites, witness-carrying certificates (`zed-opt` / `zed-verify`), debug-build location filtering, and cross-compiler survey methodology. |
| 5.4 | [04-codegen-and-targets.md](./04-codegen-and-targets.md) | SSA Cranelift JIT/AOT lowering (`zed-codegen`), $`\mathbf{S}_0`$ `TargetSpec` runtime specialization (`< 1 MB` standalone binaries and `536 B` Tier-0 static-syscall Linux ELF64 executables), DWARF 5, ZIR-level ThinLTO/WHOPR linking, MLIR/LLVM and pure-Zed self-hosted backends, 15-float + sub-byte integer lowering (`low_float_emit`), all 7 compilation targets, zero-external-SDK 6-target native + `wasm32-wasip1` cross-compilation, port capability matrices, and constant-time `@cryptosafe` lowering. |
| 5.5 | [05-runtime-and-parallelism.md](./05-runtime-and-parallelism.md) | 16-byte `Word` runtime ABI (`zed-rt`), 6 compiler-chosen execution strategies, heartbeat work-stealing, deterministic placement approximation, symbolic+calibrated cost models, `@memoized` and `@memoizationArena` with automatic SCC-invariant factoring, unified arena taxonomy, DBSP/Adapton incremental execution, live edits, and fault tolerance/robustness primitives. |
| 5.6 | [06-ffi-and-interoperability.md](./06-ffi-and-interoperability.md) | `@foreign` calls and structs, ownership and lifetime facets, resource and library-state tokens, DAG-postorder stop-release protocol, dedicated OS threads, isolated child processes, OS sandboxing (`restrict`), opaque/integer handles, callbacks, FP-environment isolation, and symmetric `O(N)` DAG-preserving C library export (`--c-library`). |
| 5.7 | [07-reactivity-and-staging-theory.md](./07-reactivity-and-staging-theory.md) | Unified theory of reactivity, soft-reactive hoisting, compile-time LUT partial evaluation, the five-tier `ChangeStratum` lattice ($`\mathbf{S}_0 \lt \mathbf{I}_1 \lt \mathbf{L}_d \lt \mathbf{W}_D \lt \mathbf{H}_\infty`$), forward hot-path transitive closure, four-axis `ReactivityProfile` (`#tiny`/`#balanced`/`#throughput`/`#playground`), closed-form admission inequalities, immediate-vs-stored-vs-retained mode unification, cross-port `RetainedPort` staging (Rule 6), and the live documentation playground workbench. |
| 5.8 | [08-inverse-futamura-and-live-evolution.md](./08-inverse-futamura-and-live-evolution.md) | Post-bootstrap inverse-Futamura compiler-as-interpreter (`interpret_source`, `compile_source_to_{zir,native}`, `interpret_zir`, `compile_zir_to_native`), W^X dynamic code splicing (`LiveCodeTable`), reactive single-function `Source -> ZIR -> Native` early-cutoff swapping and old-version dropping, leak-free Perceus value/schema/closure reconciliation (`ReconcileState`), and 4-tier cooperative safepoint pause / OSR / pure wind-back & replay / effect-boundary resume (`LivePatchEngine`). |
| 5.9 | [09-perceus-resources-and-idempotency.md](./09-perceus-resources-and-idempotency.md) | Extensible Perceus-managed resource protocol (`ResourceSpec` with custom `init`, default non-closing `onError`, and default-idempotent `close` governed purely by Perceus `rc == 0` with zero `try-with-resources`), plus the first-class `idempotentWrite` effect trait on `writesExternal` (algebraic $0 \not\equiv 1$ vs. $1 \equiv 2$ boundary, fail-closed composition law, mandatory rejection in speculative execution / DCE / 0-trip hoisting, and 8 sound uses across error handling, `retry`/`hedge`, Tier-2 live-patch rewind, distributed recovery, and write coalescing). |
| 5.10 | [10-unified-memory-plan.md](./10-unified-memory-plan.md) | **The Unified Memory Plan (UMP):** Grand unifying allocation-as-residualized-demand framework combining algebraic Map/Set/Array producer–consumer allocation elision (Laws M1–M3), producer–consumer state-machine product co-specialization (M4), inter-procedural SROA, generalized stack/region-arena placement, polyvariant Perceus ownership specialization (`Unique`/`Borrowed`/`KnownShared`/`Dynamic`), post-Perceus PE (`rc == 1`, CoW, `TryReuse`, `DismantleTake`, `Drop` elision), tiny-TCB `zed-verify` certificates, and `libzed.fuzz_smt` + poisoned-heap 4-way differential fuzzing. |

## End-to-End Compilation and Execution Pipeline

```text
  Source & Imports
        │
        ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │  Interleaved Check ↔ PE CompileDag (zed-check L2 ↔ zed-stage L3)    │
  │  • PE-barrier zero-duplication PE-before-Check scheduling           │
  │  • Dynamic Check → PE promotion & GuardSelect dead-arm pruning      │
  │  • PreSpecZir (::zir) ──▶ mix staging ──▶ ResidualZir (::residual)  │
  └─────────────────────────────────────────────────────────────────────┘
        │  validated RVSDG ZirModule + EdgeFacts + α-invariant BLAKE3
        ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │  Proof-Carrying Optimization (zed-opt L3 ──▶ zed-verify L3)         │
  │  • Contification (Fluet-Weeks/Kennedy) + 28 laws + 2-tier e-graph   │
  │  • Weld fusion, parallel/fixpoint synthesis, string-slice rewrites  │
  │  • Independent certificate verification (zed-verify ≠ zed-opt)      │
  └─────────────────────────────────────────────────────────────────────┘
        │  certified ZirModule + verified Perceus RC/borrow/reuse plan
        ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │  Legalization, Lowering & Linking (zed-codegen L4, zed-driver L4)   │
  │  • Cranelift SSA JIT/AOT, pure-Zed 7-target backend, MLIR/LLVM, WAMI│
  │  • Targets: Native, Wasm, GPU, Distributed, HDL, C Library, MCU     │
  │  • Content-addressed ZIR ThinLTO/WHOPR + LLD standalone linking     │
  └─────────────────────────────────────────────────────────────────────┘
        │  executable / library / Wasm / kernel
        ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │  Standalone Native Runtime (zed-rt, zero workspace dependencies)    │
  │  • 16B Word ABI, exact RC (zero cycle GC), Perceus reuse, slabs     │
  │  • 6 execution strategies, heartbeat work-stealing, @memoized       │
  │  • DBSP/Adapton incremental waves, capability ports, FFI isolation  │
  └─────────────────────────────────────────────────────────────────────┘
```

## Normative Conventions

1. **Normative vs. Rationale:** Requirement statements written with **must**, **must not**, **shall**, or inside numbered specification rules are normative. Blocks marked `> **Note (Rationale):**` or subsections titled **Design Rationale** explain motivation, trade-offs, and implementation guidance without adding extra language obligations.
2. **Strict Layering:** Every runtime artifact (`zed-rt`) has zero dependencies on compiler, solver, or code-generator crates. Every verification pass (`zed-verify`) depends exclusively on foundation and IR crates (`zed-ds`, `zed-hash`, `zed-intern`, `zed-num`, `zed-span`, and `zed-zir`)—never on `zed-kernel`, `zed-domains`, `zed-opt`, `zed-stage`, or `zed-check`—so a defect in an optimizer, solver, or checker cannot mask itself during verification.
3. **Numeric and Failure Defaults:** Strict IEEE 754 semantics with canonical quiet NaN and `totalOrder` apply everywhere by default across Zed's 15-format floating-point spectrum (`f128`, `f64`, `f32`, `tf32`, `f16`, `bf16`, `f8e4m3`, `f8e4m3fn`, `f8e4m3fnuz`, `f8e5m2`, `f8e5m2fnuz`, `f6e2m3`, `f6e3m2`, `f4e2m1`, `e8m0`), alongside exact arbitrary-precision `int`/`rat` and fixed-width/sub-byte integers (`i1..=i128`, `u1..=u128`, `t1_58`); relaxed precision is strictly opt-in via `@approx(...)`, `Fixed(m, n)`, or `Quant(...)` (see [05-numerics-and-approx.md](../04-type-system-and-verification/05-numerics-and-approx.md)). Every failure-handling branch in Zed code uses explicit single-`else` multi-arm failure-atom matching (`expr else #atom -> fallback` or `expr else #a -> x, #b -> y, #_ -> z`; never chained `else ... else ...`).
4. **Complexity and Refusal Contract:** All compiler analyses and solvers operate within `O((V + E) log V)` or documented polynomial bounds with deterministic structural refusal on inputs outside their tractable fragment (see [02-domains-and-solvers.md](../04-type-system-and-verification/02-domains-and-solvers.md)).

## Cross-Part Links

- **Master Specification Index:** [design/README.md](../README.md)
- **Part I — Philosophy & Overview:** [01-design-philosophy.md](../01-philosophy-and-overview/01-design-philosophy.md), [02-language-overview.md](../01-philosophy-and-overview/02-language-overview.md)
- **Part III — Core Calculus & Semantics:** [01-kernel-calculus.md](../03-core-calculus-and-semantics/01-kernel-calculus.md), [04-generations-and-recursion.md](../03-core-calculus-and-semantics/04-generations-and-recursion.md), [05-streams-waves-and-dbsp.md](../03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md), [06-ports-capabilities-and-units.md](../03-core-calculus-and-semantics/06-ports-capabilities-and-units.md)
- **Part IV — Type System & Verification:** [02-domains-and-solvers.md](../04-type-system-and-verification/02-domains-and-solvers.md), [04-facets-units-and-security.md](../04-type-system-and-verification/04-facets-units-and-security.md), [05-numerics-and-approx.md](../04-type-system-and-verification/05-numerics-and-approx.md), [06-contracts-and-proofs.md](../04-type-system-and-verification/06-contracts-and-proofs.md)
- **Part VI — Tooling & Architecture:** [02-self-hosting-and-bootstrap.md](../06-tooling-and-architecture/02-self-hosting-and-bootstrap.md), [03-compiler-architecture.md](../06-tooling-and-architecture/03-compiler-architecture.md)
- **Part VII — Bibliography:** [bibliography.md](../07-references/bibliography.md)
