[Zed Language Specification](../README.md) › [Part VI — Tooling, Self-Hosting, and Compiler Architecture](README.md) › **03 — Compiler Architecture and Verification**

# 3. Compiler Architecture and Verification

This chapter specifies the end-to-end compilation pipeline and trust boundaries, the 6-layer acyclic workspace and ecosystem architecture, the conceptual language strata, the 31-program falsification corpus, the compositional `O(n log n)` hardware-PMU scaling and engineering discipline, and the permanent differential-oracle and independent-audit verification model.

---

## 3.1 End-to-End Pipeline, Trust Boundaries, and Six-Layer Acyclic DAG

Every Zed program flows through a deterministic, acyclic pipeline backed by one canonical intermediate representation (`ZIR`):

```text
Source (.zed)
  -> zed-syntax   (PEG-verified lexer, Pratt arena parser, 110-col CanonFmt)
  -> zed-resolve  (lexical scopes, acyclic unit DAG, capability grants, @hash)
  -> zed-check <-> zed-stage
                  (interleaved bidirectional set-theoretic typing, O(n log n)
                   domains, narrowing, PerceusResource/idempotentWrite effects,
                   ChangeStratum reactivity, and compile-time mix staging)
  -> zed-zir      (canonical RVSDG IR, alpha-invariant BLAKE3 hashes,
                   post-spec tree-shaking, dominator contification, Perceus RC)
  -> zed-opt      (28 algebraic laws, Weld fusion, loop/init hoisting, e-graph
                   saturation, balanced-tree reductions, certificate emission)
  -> zed-verify   (tiny-TCB certificate checker + Lean 4 --trust=0 proofs)
  -> zed-codegen  (15-float + sub-byte int lowering, multi-tier @intrinsic,
                   adaptive IntervalSet/LUT, Cranelift JIT/AOT + LLD, pure-Zed
                   6-native + wasm32-wasip1 linkers, MLIR/LLVM, CUDA/SPIR-V)
  -> zed-rt       (S0 TargetSpec-specialized < 1 MB exact RC runtime, 536 B
                   Tier-0 ELF64, work-stealing, ZEDRLOG3 replay, Linux PMU)
```

Three architectural trust boundaries are enforced mechanically across the compiler:

1. **Standalone Runtime Isolation (`zed-rt`):** `zed-rt` has **zero** compiler dependencies (depends only on minimal OS/ISA primitives). Compiled AOT executables link only the $`\mathbf{S}_0`$ `TargetSpec`-specialized runtime (collapsing unused subsystems to `0 B` and emitting `536 B` Tier-0 static-syscall Linux ELF64 binaries when `main` folds to constant I/O), produce stripped binaries under `< 1 MB`, contain `0` compiler symbols and `0` host `DT_RPATH`/`DT_RUNPATH` entries, and assert exact `live_objects() == 0` teardown.
2. **Independent Tiny-TCB Proof Verification (`zed-verify` + Lean 4):** `zed-verify` depends strictly downward on canonical IR (`zed-zir`) and foundation crates; it is mechanically forbidden by `xtask check-dag` from depending on `zed-opt`, `zed-check`, `zed-domains`, or `zed-stage`, sharing zero rewrite or solver code with the components whose outputs it audits. Core replay and pre-`v0.0.1` semantic soundness theorems (`1,327` zero-trust theorems with matching `#guard_msgs in #print axioms` guards (through Wave 13; `verify/lean/baseline.lock` tracks the live merged baseline), zero `sorryAx` — including `OutcomeDisjointRestitution`, `SmallBytesRegPack`, `StrictIeeeUnroll4`, `FlatSlabBorrowedRetain`, `AdStrictIeeeCse`, `BiMapInvolutionSubtype`, `HwFloorCeilTrunc`, `NestedRecordThetaSroa`, `InlineSmallStrSliceSplit`, `LemireFastModCmov`, `MlirRuntimeBoundsCap`, `UnionReuseOwnedPromotion`, `HeartbeatDequeWavefront`, `IntDomainHullSpanUnion`, `DbspEmptyDeltaMonotonic`, `LineIndexBimapSoundness`, `MutMethodForm23Bisim`, `CrossFnStreamFusion`, `TwoAxisSpecSoundness`, `StdlibPushdownEquiv`, `SwarTextScanSoundness`, `Slicing8Crc32Deflate`, `RecordWithSroaBisim`, `Stage1ConcatLinear`, `CodecGrammarZeroAlloc`, `SelfhostFixpointWheeler`, `InnerLicmAffineIvSr`, `CryptosafeHoistSwarAscii`, `StrSplitJoinStreaming`, `Unroll4TailPerceusRc`, `StaticStrEqRodata`, and `BytesConcatPerceusGrowth`) are machine-checked in Lean 4 (`v4.36.0`, `lean --trust=0 -DwarningAsError=true`) under `verify/lean/ZedVerify.lean`.
3. **Permanent 4-Way (and Multi-Target) Differential Oracle:** End-to-end programs execute across four core paths (`zed-kernel` == Pre-PE JIT == Post-PE JIT == Stripped AOT ELF `< 1 MB`), extended to 5-way parity on WebAssembly (`wasmtime` + V8 `node`) and 6-tier parity across MLIR/LLVM + live CUDA and Vulkan/SPIR-V GPUs.

### Six-Layer Strictly Acyclic 22-Crate Workspace DAG

The bootstrap compiler workspace (and its 1-to-1 self-hosted mirror under `zed/selfhost/`) is partitioned into a **six-layer strictly acyclic workspace DAG**: five compiler/runtime layers (`Layer 0` through `Layer 4`, 20 crates) plus `Layer 5` workspace verification tooling (`zed-benchkit` and `xtask`, 2 crates), for **22 crates** in total.

**Normative Dependency Rules:**

1. **Strict downward flow:** Dependencies flow strictly downward (`Layer 5 -> Layer 4 -> Layer 3 -> Layer 2 -> Layer 1 -> Layer 0`). Cycles and upward imports are forbidden and statically rejected by `cargo run -p xtask -- check-dag`.
2. **Runtime isolation:** `zed-rt` has **zero** compiler dependencies and links into standalone stripped AOT binaries under `< 1 MB`.
3. **Proof-kernel isolation:** `zed-verify` depends strictly downward on canonical IR (`zed-zir`) and foundation crates; it MUST NEVER depend on `zed-opt`, `zed-check`, `zed-domains`, or `zed-stage`.
4. **Zero `dylib` hacks:** All workspace library crates compile as standard static libraries linked with `ld.lld` (fast incremental dev builds with `opt-level = 0`, modular crate boundaries, and shared content-addressed build caching).
5. **Strict `unsafe` confinement:** `#![forbid(unsafe_code)]` is the workspace default across **19 of 22 crates**. Only the three low-level runtime, JIT/ABI, and hardware-counter crates (`zed-rt`, `zed-codegen`, `zed-benchkit`) may use `unsafe_code = "deny"` with explicit `#[expect(unsafe_code, reason = "...")]` and `// SAFETY:` comments on every `unsafe` block.

```mermaid
flowchart TB
    subgraph L4["Layer 4 — Runtime, Native Codegen & Driver"]
        zedc["zedc (CLI)"]
        driver["zed-driver (DAG Orchestrator)"]
        codegen["zed-codegen (Cranelift JIT+AOT)"]
        rt["zed-rt (Standalone < 1 MB Runtime)"]
    end

    subgraph L3["Layer 3 — Staging, Optimization & Sealed Verifier"]
        stage["zed-stage (CompileDag & PE)"]
        opt["zed-opt (Algebraic Rewrites & E-Graph)"]
        verify["zed-verify (Isolated Proof Kernel)"]
    end

    subgraph L2["Layer 2 — Static Semantics & Typed Elaboration"]
        check["zed-check (Bidirectional Checker & Elaborator)"]
        resolve["zed-resolve (Lexical & Module Resolver)"]
        types["zed-types (Hash-Consed Set-Theoretic Types)"]
    end

    subgraph L1["Layer 1 — Syntax, Kernel, Domains & Canonical IR"]
        syntax["zed-syntax (Lexer, Parser, Formatter)"]
        kernel["zed-kernel (7-Generator Definitional Oracle)"]
        domains["zed-domains (O(n log n) Exact & Relational Core)"]
        zir["zed-zir (Canonical RVSDG IR & Static RC)"]
    end

    subgraph L0["Layer 0 — Zero-Dependency Foundations"]
        span["zed-span"]
        intern["zed-intern"]
        hash["zed-hash"]
        num["zed-num"]
        diag["zed-diag"]
        ds["zed-ds (Arenas, BitSet, UF, SCC, WTO, Dom)"]
    end

    subgraph L5["Layer 5 — Workspace Verification Tooling"]
        xtask["xtask (6-Layer DAG, MathJax & Hygiene Auditor)"]
        benchkit["zed-benchkit (Dual-Metric 1x vs 8x Harness)"]
    end

    zedc --> driver
    driver --> codegen
    driver --> stage
    driver --> opt
    driver --> verify
    driver --> check
    codegen --> zir
    codegen --> rt
    stage --> check
    stage --> zir
    opt --> zir
    verify --> zir
    check --> resolve
    check --> types
    check --> domains
    check --> zir
    types --> domains
    resolve --> syntax
    syntax --> L0
    kernel --> L0
    domains --> L0
    zir --> L0
```

### Crate Responsibility Matrix

| Layer | Crate | Core Responsibilities | `unsafe` Policy |
| --- | --- | --- | --- |
| **Layer 0** | `zed-span` | Compact `Copy` byte spans, source file IDs, and line/column offset tables. | `forbid` |
| **Layer 0** | `zed-intern` | Deterministic symbol interner (`SymId`: 4-byte `Copy` handle) for identifiers and atoms. | `forbid` |
| **Layer 0** | `zed-hash` | BLAKE3 content addressing, α-invariant structural hashing, and `FastHashMap` lookup tables. | `forbid` |
| **Layer 0** | `zed-num` | Exact arbitrary-precision `Int`, exact `Rat`, complete 15-format CPU/GPU floating-point spectrum (`f128`..`f4e2m1` + `e8m0`), and fixed-width/sub-byte integer family (`i1..=i128`, `u1..=u128`, `t1_58`). | `forbid` |
| **Layer 0** | `zed-diag` | Typed diagnostic structures, provenance span chains, and closed repair-menu representations. | `forbid` |
| **Layer 0** | `zed-ds` | Shared reusable data structures: typed `Arena<Id, T>`, `BitSet`, `UnionFind`, iterative Tarjan SCC, Bourdoncle WTO, Cooper-Harvey-Kennedy dominators, radix sort, persistent trees. | `forbid` |
| **Layer 1** | `zed-syntax` | `O(n)` modular lexer, recursive-descent/PEG parser, and minimal-parenthesis canonical formatter. | `forbid` |
| **Layer 1** | `zed-kernel` | Lazy demand-driven 7-generator definitional interpreter (`G1`–`G10`), canonical balanced-tree float folds, transactional `fix`, permanent semantic oracle. | `forbid` |
| **Layer 1** | `zed-domains` | Exact unbounded scalar intervals (`int` and IEEE `totalOrder` floats), congruences, finite sets, and tractable `O(n log n)` difference/UTVPI/acyclic linear core with deterministic structural refusal. | `forbid` |
| **Layer 1** | `zed-zir` | Canonical RVSDG intermediate representation, structural validator, dominator-based contification, and type-driven static Perceus RC planner. | `forbid` |
| **Layer 2** | `zed-types` | Hash-consed set-theoretic types (unions, intersections, negations, records, arrows), semantic subtyping, and emptiness checks. | `forbid` |
| **Layer 2** | `zed-resolve` | `O(1)` undo-trail `ScopeStack` lexical resolution, `O(log F)` foreign symbol lookup, CSR `scope_edges`, zero-alloc export hashing (`#145`), module/unit graph linking, capability grants, prelude loading, and `@hash` pin resolution. | `forbid` |
| **Layer 2** | `zed-check` | Bidirectional type checking, occurrence-typing narrowing, exhaustiveness & witness synthesis, failure-atom bubbling, verified repair menus, and typed AST-to-ZIR elaboration. | `forbid` |
| **Layer 3** | `zed-stage` | Fact-level `CompileDag` zero-duplication scheduler, barrier-aware check/PE interleaving, `mix` specialization, and explicit deterministic `StageLimits(W, M)`. | `forbid` |
| **Layer 3** | `zed-opt` | 28-law algebraic rewriter, Weld builder fusion, congruence-closure e-graph saturation, and rewrite certificate generation. | `forbid` |
| **Layer 3** | `zed-verify` | Sealed, independent certificate checker and proof kernel validating every optimization certificate, law witness, and refinement proof. | `forbid` |
| **Layer 4** | `zed-rt` | Standalone `< 1 MB` runtime: Perceus RC allocator & in-place reuse, iterative drop, work-stealing scheduler, DBSP deltas, port adapters. | `deny` (audited) |
| **Layer 4** | `zed-codegen` | Single SSA Cranelift JIT + AOT backend consuming verified typed ZIR, DWARF 5 emission, and LLD object linking. | `deny` (audited) |
| **Layer 4** | `zed-driver` | End-to-end compilation pipeline, caching, multi-unit orchestration, and 4-way differential oracle harness. | `forbid` |
| **Layer 4** | `zedc` | Command-line interface binary exposing all `zedc` subcommands. | `forbid` |
| **Layer 5 (Tooling)** | `zed-benchkit` | Hardware `perf_event` retired-instruction and heap-allocation `1x` vs. `8x` scaling harness. | `deny` (audited) |
| **Layer 5 (Tooling)** | `xtask` | Automated workspace verification: 6-layer crate DAG check, lint hygiene, format/clippy/test/doc orchestration. | `forbid` |

### Repository & Companion Ecosystem Layout

The Zed toolchain spans three coordinated repositories under the `ZedPL` organization:

- **[`ZedPL/zedc`](https://github.com/ZedPL/zedc)** — Self-contained compiler, runtime, verification kernel, and specification:
  - `design/` — Authoritative 7-part language specification and [`ZED_AUTHORING_PROMPT.md`](../ZED_AUTHORING_PROMPT.md).
  - `RUST_STANDARDS.md` — Mandatory ownership, complexity, coverage, and lint standards for the bootstrap host.
  - `verify/lean/` — Machine-checked Lean 4 (`--trust=0`) soundness proofs for `zed-verify`.
  - `zed/` — PEG grammars (`grammar/`), embedded prelude (`prelude/`), 31-program falsification corpus (`corpus/`), pure-Zed self-hosting compiler (`selfhost/`), pure-Zed native/multi-target backends and 7-target zero-external-SDK linkers (`backend/`, `backend/link/`), ecosystem & pure-Zed flagship ML libraries (`lib/`, including deterministic `PortCaps = []` `lib/ml/llama/`, `lib/ml/torch/`, and `lib/ml/jax/`), and tooling (`tooling/`, including the VS Code extension `tooling/vscode_ext/` under publisher `zedpl`).
  - `docs/site/` — Interactive breadth-first documentation site with live Wasm-backed reactive playgrounds and visualizers.
  - `editors/textmate/` — TextMate grammar (`zed.tmLanguage.json`).
- **[`ZedPL/libzed`](https://github.com/ZedPL/libzed)** — 8-domain pure-Zed standard library (`core`, `math`, `algo`, `text`, `sys`, `proto`, `codec`, `vfs`) with full unit and hardware-PMU scaling benchmark suites.
- **[`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks)** — Cross-language benchmark suite comparing native Zed against C, C++, Rust, Go, Java, Julia, and Python across multi-domain workloads.

---

## 3.2 Conceptual Language Strata (Core to Advanced)

Zed is organized into **strictly conservative conceptual strata** ordered from simplest core language constructs to advanced verification, staging, self-hosting, and multi-target tooling (`[Ghuloum]`). Every outer stratum strictly extends every inner stratum without invalidating or reinterpreting valid inner programs (`P13(3)`):

```mermaid
flowchart LR
    S1["1. Foundation & Kernel"] --> S2["2. Pure Core & Native Execution"]
    S2 --> S3["3. Structs, Match & Modules"]
    S3 --> S4["4. Collections, Joins & Parallelism"]
    S4 --> S5["5. Generations, Recursion & Reuse"]
    S5 --> S6["6. Streams, Ports & DBSP"]
    S6 --> S7["7. Facets, Units, Math & Proofs"]
    S7 --> S8["8. Universal PE, E-Graphs & FFI"]
    S8 --> S9["9. Self-Hosting, Targets & Tooling"]
```

### Stratum Definitions and Conformance Invariants

| Stratum | Key Mechanisms | Conformance Criteria |
| --- | --- | --- |
| **1. Foundation & 7-Generator Core Kernel** | Layer-0 foundations (`zed-span`, `zed-diag`, `zed-intern`, `zed-hash`, `zed-num`, `zed-ds`); lazy demand-driven 7-generator `zed-kernel` (`G1`–`G10`, canonical balanced-tree float folds, transactional `fix`); verified PEG grammar ([lexical.peg](../../zed/grammar/lexical.peg), [syntax.peg](../../zed/grammar/syntax.peg), [notation.peg](../../zed/grammar/notation.peg)), 31-program corpus harness, and `O(n)` `zed-syntax` lexer/parser/110-col `CanonFmt`. | `zed-kernel` passes all `G1`–`G10` laws and finite-model checks; `zed-syntax` parses all grammar files and all 31 corpus programs with minimal-parenthesis fixed-point formatting; every crate meets PMU scaling and coverage criteria. |
| **2. Pure Expression Core & Native JIT/AOT** | Exact unbounded scalar and tractable `O(n log n)` relational domains (`zed-domains`); hash-consed set-theoretic `zed-types`; canonical RVSDG `zed-zir` + static RC planner; `zed-resolve`; bidirectional `zed-check` (narrowing, single-`else` multi-arm `else #a -> x, #b -> y, #_ -> z`, verified repair menus, typed AST-to-ZIR elaboration); interleaved Check/PE foundation (`zed-stage` `CompileDag`); standalone `< 1 MB` `zed-rt`; native SSA JIT+AOT `zed-codegen` + linking; `zed-driver`/`zedc`. | Every core scalar/function program passes bit-identically under the 4-way oracle (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`); zero live-object leaks; zero duplicate check evaluations (`<= 1` per specialization instance). |
| **3. Data Modeling, Pattern Matching & Modules** | Open/closed structural `struct`, width subtyping, `with { ... }` updates, algebraic unions, exhaustive `match` with set-theoretic narrowing and concrete missing-case witnesses, `O(1)` dense `br_table` switch lowering, UFCS methods, `~infix~`, arrow-intersection overloads; written signatures & `@checked` numeric types; multi-unit linking, transitive capability grants, `@hash` `zed.pins`, compiled BLAKE3 standard prelude ([core.zed](../../zed/prelude/core.zed), [math.zed](../../zed/prelude/math.zed)), dominator contification, and zero-frame tail-call lowering. | Passes the 4-way oracle; pre-optimization ZIR of expression-core programs stays byte-identical; exhaustive `match` emits exact missing-case witnesses with zero exponential or-pattern blowup. |
| **4. Collections, Remap, Grouping, Joins & Multicore Parallelism** | Persistent flat vectors/ropes `[T]`, `Map(K, V)`, `Set(T)`, ranges, `Utf8String`, `Bytes`; keypath provenance, remap law, grouping and witness catalog, 3-region joins, sequences, `sort`, scans, combiner synthesis; calculus register (`as ... into ...`) and reduction policies (`unordered`, `tree`, `compensated`); 28-law algebraic rewriter + Weld builder fusion (`zed-opt`) + isolated `zed-verify` with 3-opcode Farkas/Chvátal linear replay and Lean 4 audit; outcome-conditioned RC restitution, `RepairSafety` taxonomy, canonical-source agent CLI (`explain`/`skills`/`view`/`query`/`edit`/`dev`/`mem`/`size`/`targets`); work-stealing fork-join scheduler (`zed-rt`), heartbeat coarsening, bit-identical multicore float folds. | Word count in `<= 3` non-blank lines; histogram scatter/filter plans converge; float folds bit-identical at 1, 8, and 16 threads; `>= 60%` 16-core parallel efficiency; `zed-verify` and Lean 4 conformance vectors audit clean. |
| **5. Generations, Loops, Recursion & Perceus In-Place Reuse** | Acyclic DAG loops/generations (`loop`, `loop t`, sentinel `initial`, clean upstream-closure `U_k` `break;`, `while`/`until`, `::frames`, `for` with stops, indexed definitions); `.patch`/`.splice` on persistent augmented trees; general recursion, `mu`-types, `.fold`/`.map` on recursive unions, field-wise SCC splitting, termination admission; Perceus refcount-1 in-place reuse, residual-shell field takes (`DismantleTake`/`DropResidual`), Value-Hole TRMC, Frame Callables (`REFCOUNT_FRAME`), zero-allocation intrusive `DropQueue`, exit-time OS reclaim. | Edit-distance and parent-chain spellings converge to identical optimized ZIR; 100,000-node recursive `.fold` runs in constant stack with zero heap-allocated drop queue. |
| **6. Streams, Waves, Ports, Codecs & DBSP Incrementality** | Capability-based Ports + deterministic test doubles + lossless codecs (`via`/`then`); `store(...)` schemas, `PerceusResource` / `@idempotentWrite`, and resilience policies (`retry`, `hedge`, `breaker`, `rate`, `bound`, `peers`); ordered streams/waves, push/pull fusion, DBSP linear/bilinear deltas, incremental folds & semi-naive `fix`, derived queue capacities, backlinks; `@memoized` cache (`@memoizationArena` lifetimes, zero LRU/size eviction) and dirty-cone recomputation. | `>= 10x` speedup over full recompute at 1% dirty on reactive benchmarks (`<= 2x` cold overhead); bit-exact deterministic `ZEDRLOG3` replay; `incremental == batch == kernel`. |
| **7. Facets, Units, Linear Algebra, Symbolic Math & Proof Verification** | On-demand introspection (`::zir`, `::shape`, `::fields`, `::constraints`); unified well-typed `Facet(E, V)` and `Reduction(E, R, V)`; physical units over $\mathbb{Q}^n$ + affine `units("degC")`, taint lattice (`#clean < #untrusted`) and `@sanitizer`; `inexact` precision-safety facets and explicit opt-in `@approx` / `Fixed(m, n)` / `Quant(...)` annotations across all 15 float formats (`f128`..`f4e2m1` + `e8m0`) and fixed-width/sub-byte integers (`i1..=i128`, `u1..=u128`, `t1_58`) with strict IEEE 754 preserved by default; number algebras (`complex`, `quat`, `oct`), shape-checked linear algebra, AD (`grad`/`jvp`/`vjp`/`hvp`), symbolic math; `@erased` ghost fields & abstract interface predicates, `law`/`proof { }`, canonical `zed.proof` + `--replay-only` + interface-pinned proof reuse, `@ensure`/`@invariant`, `@measure`/`--total`, `@cost`/`@equivalent`/`@fused`/`@noalloc`/`@preallocated`/`@stack`, static Taylor error bounds, sealed `zed-verify` proof kernel. | Mutated proofs rejected by `zed-verify` with 0 false accepts; imported packages pass `--replay-only` with search disabled; deleting algebraic claims never alters accepted outputs; core-program ZIR byte-identical when opt-in verification forms are unused. |
| **8. Universal PE (`mix`), E-Graph Saturation, SIMD & C FFI** | Cross-compiler optimization survey guiding phase ordering; dual-strategy lowering (layout-polymorphic witness tables vs. monomorphized speed path); Universal Partial Evaluation (`mix`, Futamura projections, runtime `compile`, `ChangeStratum` reactivity & `ReactivityProfile`, $`\mathbf{S}_0`$ `TargetSpec` runtime specialization & `536 B` Tier-0 ELF64, multi-layer `Check <-> mix <-> Spec` on `CompileDag` with `StageLimits(W, M)`); bijective `struct T grammar { ... }`; algebraic theories, models, `#chain` derivations, `@decides` normalizers; e-graph equality saturation (`zed-opt`) emitting `zed-verify` certificates; multi-tier `@intrinsic` / `--cpu-tiers`, adaptive `IntervalSet`/LUT, SIMD & quantized lowering; symmetric `O(N)` DAG-preserving C FFI (`@foreign`, `@export("c")`), Sealed Object Boundary, cryptographic native-bundle locks. | All 31/31 corpus programs pass; regex specializes with zero interpretive residue; `Unspecialized == Specialized` oracle parity holds; e-graph certificates audit clean in `zed-verify`; C export passes C11/C++11 layout static assertions, exact symbol allowlists, `O(N)` shared-DAG export size, and sanitizer checks. |
| **9. Self-Hosting, Multi-Target Lowering & Developer Tooling** | 8-domain `libzed` standard library (`core`/`math`/`algo`/`text`/`sys`/`proto`/`codec`/`vfs`) + capability-gated `Pmu` port; 1-to-1 pure-Zed self-hosted compiler (`zed/selfhost/`) with `@cost(#required);` and `#bug(m)` invariants plus 103 pure-Zed selfhost verification/benchmark modules and 11 gap-closure modules; zero-external-SDK 7-target pure-Zed backends (`{linux, macos, windows} x {x86_64, aarch64}` + `wasm32-wasip1` / `wasm32-wasi`), WasmGC/SIMD128, MLIR/LLVM, live CUDA/Vulkan GPU, C-library export; incremental dirty-cone `zedc lsp`/`mcp`/REPL/debugger/`ZedDoc`, inverse-Futamura live evolution (`Replay`/`Continue`), `zedc test --mutate`/verification hardening (`--distrust`/`--hostile`/`--fault-all`), interactive Wasm documentation workbench, and self-checked metatheory. | Three-stage bit-identical fixpoint (`stage2 == stage3`) under `PATH=/nonexistent`, Wheeler DDC (`stage2 == alt-stage2`), 1-worker == 32-worker determinism, 1–16 core scaling parity, static musl binary with zero `PT_INTERP`/`DT_NEEDED`, all targets passing the permanent differential oracle, and Lean 4 `--trust=0` audit green. |

### Normative Five Conformance Conditions per Stratum

A language stratum is conformant if and only if **all five conditions** hold simultaneously:

1. **End-to-end semantic parity:** All forms in the stratum parse, check, interpret in `zed-kernel`, and compile natively (JIT and AOT), with the 4-way differential oracle agreeing bit-for-bit.
2. **Closed verified repair menus:** Every diagnostic rejection emitted by the stratum offers a verified repair menu expressible in that stratum or a simpler core stratum.
3. **Full test, scaling, and coverage compliance:** Every unit test, property test, `1x` vs. `8x` hardware-PMU scaling test, documentation code fence, and corpus program exercising the stratum passes cleanly.
4. **Inner-stratum immutability (monotonicity):** Every simpler stratum's tests still pass, and the pre-optimization canonical ZIR of every simpler-stratum program is **byte-identical** — adding advanced forms or rules MUST NEVER alter the inferred types, domains, facets, or canonical ZIR of programs that do not use them.
5. **Acceptance preservation:** The stratum's own acceptance criteria pass, and every simpler stratum's acceptance checks re-run and pass.

### Acyclic Subsystem Dependency Discipline

Within the compiler, subsystems form a transitively reduced, acyclic prerequisite graph audited against both module imports and semantic dependencies:

- **Typed IR strictly before codegen:** Scalar domains precede relational domains; `zed-types` establishes unboxed-scalar vs. RC-managed heap classification mirrored by `zed-zir`; `zed-check` performs typed AST-to-ZIR elaboration before `zed-codegen` ever emits machine code.
- **No circular cross-stratum dependencies:** Every compiler subsystem sits strictly in one layer — coverage and live replay tooling sit at the outer tooling layer rather than creating back-edges into type checking or streams; `@decides` normalizers sit strictly after `mix`; C FFI sits after facets and preallocation.

---

## 3.3 The 31-Program Falsification Corpus

Each corpus program isolates a load-critical semantic, algebraic, or compilation mechanism and fails if that mechanism regresses:

| # | Corpus Program | Primary Mechanism Tested | Conceptual Stratum |
| --- | --- | --- | --- |
| 1 | Word count | Concise grouping/reduction (`<= 3` non-blank lines excluding imports & `main`) | Collections & Parallelism |
| 2 | Histogram (scatter vs. filter) | Plan convergence between `group` scatter and filter spellings | Collections & Parallelism |
| 3 | Edit distance (memoized vs. wavefront) | Plan convergence between top-down memoized and bottom-up wavefront | Generations & Reuse |
| 4 | Running variance | Scan + tupling synthesis | Collections & Parallelism |
| 5 | Maximum-prefix-sum | Constructive associative combiner synthesis (`[ThirdHom]`) | Collections & Parallelism |
| 6 | Matrix multiply | Remap spelling, calculus-register spelling, and `a.matmul(b)` | Collections / Linear Algebra |
| 7 | JSON parser | Bijective `struct T grammar { ... }` round-trip and error recovery | Universal PE & Grammars |
| 8 | Fused percent + UTF-8 decoding | Zero intermediate allocations across chained byte/UTF-8 stages | Generations & Reuse |
| 9 | Canonical-form string equality | Equivalence without materializing the canonical intermediate string | Collections & Parallelism |
| 10 | Staged regular expression | Partial evaluation (`mix`) specializing static regex to native matcher | Universal PE & Grammars |
| 11 | State-machine text pass | Parallel prefix scan over finite transition-function monoid (`[ScanFSM]`) | Collections & Parallelism |
| 12 | Grammar-table recurrence | Indexed recurrence with disjoint region partitions | Generations & Reuse |
| 13 | Union-find | Monotone `fix` specification lowered to certified union-find | Generations & Reuse |
| 14 | Agglomerative clustering | Incremental all-pairs reuse under `@memoized` | Streams, Ports & DBSP |
| 15 | Spreadsheet engine | Incremental reactive dirty-cone dependency graph | Streams, Ports & DBSP |
| 16 | Reactive game tick | Generations, input ports, and event coalescing | Streams, Ports & DBSP |
| 17 | Streaming sensor pipeline | Batch-to-streaming equivalence with waves and windows | Streams, Ports & DBSP |
| 18 | Windowed word frequency over socket | Compile-time frontier completion over network streams | Streams, Ports & DBSP |
| 19 | Bank ledger with insufficient funds | Failure atoms as data under `.patch`, plus split-and-reduce vs. unlifted `fold` | Generations & Reuse |
| 20 | Input-sanitization taint demo | Prelude taint lattice (`#clean < #untrusted`): static rejection then sanitized fix | Facets, Units & Proofs |
| 21 | Stats module with demand pruning | Mean, stddev, and covariance sharing one demand-pruned subgraph | Collections & Parallelism |
| 22 | Top-K by score | Sort pruning to partial selection | Collections & Parallelism |
| 23 | The join zoo | All 3-region join triples, disjoint concatenation, range-algebra domains | Collections & Parallelism |
| 24 | Prefix-sum + binary search | Rank domains, monotone narrowing, and sentinels | Generations & Reuse |
| 25 | Autocorrelation | Implicit valid-range shifted join | Collections & Parallelism |
| 26 | Heat-diffusion stencil | Wavefront skewing on generation grid | Generations & Reuse |
| 27 | Parent-chain walk | Three distinct surface spellings converging to byte-identical optimized ZIR | Generations & Reuse |
| 28 | Precedence-climbing loop | Modular wraparound and inclusive termination guard | Generations & Reuse |
| 29 | Late-arrival sensor deduplication | Overtaking waves and explicit window policy | Streams, Ports & DBSP |
| 30 | Tiny client/server auto-split RPC | Keypath graph cut and grammar-serialized RPC boundary | Universal PE & FFI |
| 31 | Tiny expression-language typechecker | `group` + `#collision` symbol table, recursive AST passes, inference `fix`, fact-addressed diagnostics (self-hosting canary) | Generations & Reuse |

**Corpus Coverage:** **27 / 31** exercise the core pure/collections/generations/streams semantics, **1 / 31** (`#20`) isolates opt-in security taint facets, and **3 / 31** (`#7`, `#10`, `#30`) isolate universal PE (`mix`), bijective grammars, and auto-split RPC.

---

## 3.4 Engineering Standards, Complexity Discipline, and On-Demand Properties

The compiler codebase enforces eight binding standards codified in [RUST_STANDARDS.md](../../RUST_STANDARDS.md) and checked mechanically by `cargo run -p xtask -- check`:

1. **Fix ownership and layout rather than fighting the borrow checker:** Resolve borrow conflicts in exact order: (1) narrow borrows, (2) split disjoint struct fields, (3) move in place (`std::mem::take`/`replace`), (4) store graphs/ASTs/IR in flat owning `Vec<T>` arenas addressed by `Copy` `u32` IDs, (5) clone only for genuine semantic ownership transfer. Never use fake-`async` `Box::pin(dyn Future)` recursion trampolines — use explicit heap-backed iterative `Vec<WorkItem>` worklists so arbitrarily deep inputs never overflow the native call stack.
2. **Bottom-up DRY & modular size discipline across the DAG:** Before implementing any algorithm or data structure, reuse it from a lower layer (generalizing cleanly there if needed). Any reusable primitive needed by two or more crates lives **once** in `zed-ds` or the appropriate lower layer. Production `.rs` and `.zed` files stay `<= 500` LOC and production functions `<= 80` LOC, with canonical 110-column formatting (`cargo fmt` / non-configurable `zedc fmt`).
3. **Zero hidden global state:** No `thread_local!`, `OnceLock`, `RefCell`, `Cell`, or global `static Mutex<...>`/`RwLock` caches or ambient flags in compiler crates, zero interior mutability in map/set keys (`0` Clippy `ignore-interior-mutability` exemptions), and one mathematical `Eq`/`Ord`/`Hash`.
4. **Strict determinism:** Never iterate unordered hash maps in order-sensitive paths without sorting by a canonical key; intern identifiers and atoms as 4-byte `SymId` handles.
5. **Typed errors and zero production panics:** Every library crate exposes a typed error enum; workspace-wide `unwrap_used = "deny"`, `expect_used = "warn"`, `panic = "warn"`, `allow_attributes = "deny"`, and zero `#[ignore]` tests.
6. **Strict `unsafe` boundaries:** `#![forbid(unsafe_code)]` on all 19 compiler, solver, kernel, and tooling crates; narrow `#[expect(unsafe_code, reason = "...")]` blocks with explicit `// SAFETY:` proofs only in `zed-rt`, `zed-codegen`, and `zed-benchkit`.
7. **Zed-esque Rust (bootstrap-ready style):** Write every compiler pass as a pure value-to-value transformation taking immutable references to upstream arenas and returning deterministic outputs plus structured `DiagBag` diagnostics over flat indexed tables and algebraic enums — avoiding lifetime-soup borrow webs, proc-macro magic, `Rc`/`Arc`, or interior mutability — so each module translates mechanically 1-to-1 into pure self-hosted Zed.
8. **Compositional `O(n log n)` scaling, tractable fragments, and zero behavior-changing thresholds:**

### Normative Compositional `O(n log n)` Hardware-PMU Dual-Metric Scaling Standard

- **Default complexity ceiling:** Every compiler pass, solver path, optimizer pass, pure-Zed stdlib algorithm, and runtime operation MUST scale as `O(n log n)` or better in its input size.
- **Hardware-PMU `1x -> 8x` dual-metric check (`zed-benchkit` & `zedc bench --require-pmu`):** Every scaling benchmark runs at `1x` vs. `8x` input scale under pinned Linux `perf_event_open` hardware counters (`ZED_BENCH_REQUIRE_PMU=1`, `--profile bench-test -- --test-threads=1`, rejecting kernel counter multiplexing fail-closed) measuring **both** `RetiredInstructions` **and** total heap-allocated bytes:
  - **`O(n)` / `O(n log n)`:** `ratio(8n / n) <= 9.0x` preferred target, `< 10.5x` hard ceiling.
  - **`O(log n)`:** `ratio(8n / n) <= 2.0x`.
  - **`O(1)`:** `ratio(8n / n) <= 1.5x` with `BytesExpectation::ExpectZero` (`0 -> 0 B`).
  - **Fixture isolation & mandatory negative controls:** All fixture construction and teardown execute strictly outside measured closures. Every scaling suite MUST include active negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`, guarded with `black_box`) proving every assertion can genuinely fail. Scaling ceilings MUST NEVER be disabled or widened to mask regressions.
- **Tractable fragments and deterministic structural refusal:** For NP-complete or provably superlinear problems (such as general Presburger integer arithmetic, full Boolean-combination regular-tree emptiness `[HosoyaVouillonPierce]`, or exact heterogeneous placement), the compiler MUST:
  1. Identify the largest practical fragment **provably solved exactly in `O(n log n)`** (for example, intervals, congruences, finite sets, difference constraints, UTVPI, and acyclic linear systems).
  2. **Deterministically refuse** inputs outside that fragment with a clear structural diagnostic and closed repair menu — NEVER heuristic wall-clock timeouts, silent unsound approximations, or arbitrary iteration cutoffs.
  *(The sole compilation resource switch is partial evaluation's explicit deterministic `StageLimits(W, M)` work/memory limit in `zed-stage`, which decides only whether a static call evaluates at build time or remains dynamic at run time and never alters semantics or rejects a valid program.)*
- **Strict `O(n^2)` and `O(n^3)` exceptions:** `O(n^2)` is permitted ONLY when all `n^2` pairs must genuinely be examined individually and no index, tree, or hash structure can reduce it (with an inline proof comment). `O(n^3)` is forbidden except in provably irreducible cases (such as matrix-chain DP or cyclic semiring star closure `[Kerr]`), explicitly bounded and justified inline.
- **Zero behavior-changing thresholds:** Algorithm outputs, precision, completeness, ordering, and diagnostics MUST NEVER change across any input-size threshold, iteration cap, or arbitrary cutoff.
  - **Sole quasi-exception — strictly equal-output performance crossovers:** Switching between two algorithms `A` and `B` at a crossover size is permitted ONLY when `A` and `B` exhibit dramatically crossing performance curves AND carry an **inline mathematical proof that `A(x) == B(x)` for every input `x`**, backed by differential tests straddling the crossover size, with the crossover constant target-calibrated and never altering semantics or depending on active instrumentation.

### Normative Six On-Demand Pull Properties

Compilation computes types, required domain constraints, definedness obligations, and binding times eagerly. Six expensive properties MUST be computed strictly in **on-demand pull mode** only on nodes upstream of an actual read and memoized by content address:

| # | Pull Property | Triggering Reads |
| --- | --- | --- |
| 1 | **Provenance** | `::origin`, `@log`, debug/audit scopes, or failure atoms reaching output. |
| 2 | **Cost & depth** | `f::cost`, `f::depth`, `@cost` assertions, or placement planner queries. |
| 3 | **Algebraic proof expansion** | Fold synthesis, algebraic rewrite application, certificate emission, or explicit metadata reads. |
| 4 | **Rejection derivations** | Causal derivation trees constructed solely when a static rejection is reported. |
| 5 | **Introspection projections** | `::zir`, `::residual`, `::shape`, `::fields`, and `::constraints` reads. |
| 6 | **Exact preimages (`@exact`)** | Scopes explicitly annotated with `@exact`. |

---

## 3.5 Verification Model, Permanent Differential Oracle, and Audit Discipline

### V-Model Independent Verification

Compiler development follows a strict V-model verification discipline:

- **Disjoint implementation and adversarial verification:** Every compiler module is verified independently against the specification, adversarial edge cases, mutation testing (`zedc test --mutate`), deterministic boundary/fault probing (`--distrust`, `--hostile`, `--fault-all`), hardware-PMU scaling stress tests, and diagnostic negative controls rather than self-certified solely by happy-path unit tests.
- **Document-first test suite:** Every ```` ```zed ```` code fence in the specification and repository Markdown documents is lexed, parsed, checked, and executed (`zedc doc --test --document-private --strict-links --dot-assign`); every `✗` marker MUST match its expected rejection rule and site.
- **Minimal-parenthesis formatting fixed point:** Formatting any parsed program or printed diagnostic type MUST round-trip to an identical AST and re-format to itself with zero redundant parentheses (`CanonFmt` 0-drift within 110 columns).
- **Consolidated `>= 95.0%` coverage bar:** Consolidated `--all-features` `llvm-cov` coverage requires **`>= 95.0%` unrounded per-file** across regions, functions, and lines across production compiler crates, paired with the 31-program falsification corpus and `zed-evals` zero-shot learnability harness.

### Permanent 4-Way (and Multi-Target) Differential Oracle

Every valid program, language example, and corpus fixture executes across **four independent core paths**, asserted bit-for-bit identical (and extended to 5-way parity on WebAssembly `wasmtime`/`node` and 6-tier parity across MLIR/LLVM + live CUDA/Vulkan SPIR-V GPUs):

```mermaid
flowchart LR
    Src["Zed Source"] --> Check["zed-check (Typed ZIR)"]
    Check --> Kernel["1. zed-kernel (Definitional Oracle)"]
    Check --> PrePE["2. Native JIT (Pre-PE ZIR)"]
    Check --> PE["zed-stage / zed-opt + zed-verify"]
    PE --> PostPE["3. Native JIT (Post-PE / Optimized ZIR)"]
    PE --> AOT["4. Stripped AOT Native Binary (< 1 MB)"]
    Kernel --> Eq{"Bit-Identical Output & Exit Code"}
    PrePE --> Eq
    PostPE --> Eq
    AOT --> Eq
```

### Continuous Verification Checklist

Before any change lands on the main branch, all of the following MUST pass cleanly offline:

1. **Static & formal checks:** `cargo fmt --all -- --check`, `cargo run -p xtask -- check-dag` (6-layer acyclicity, zero `dylib`s, zero interior-mutability exemptions, prose/model-name hygiene), `cargo run -q -p xtask -- check-mathjax` (MathJax TeX and GFM table column/pipe validation), `cargo clippy --workspace --all-targets --all-features -- -D warnings`, `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps --all-features`, and `lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean`.
2. **Tests, coverage & executable docs:** `cargo test --workspace` with `0` failed and `0` `#[ignore]`d tests, `zedc doc --test --document-private --strict-links --dot-assign`, and `>= 95.0%` unrounded per-file `llvm-cov` coverage (regions, functions, lines) on modified production files.
3. **Hardware-PMU `1x -> 8x` dual-metric scaling:** Pinned `zed-benchkit` and `zedc bench --require-pmu` suites under `--profile bench-test -- --test-threads=1` (`<= 9.0x` preferred, `< 10.5x` hard limit; `<= 2.0x` for `O(log n)`; `<= 1.5x` + `0 -> 0 B` for `O(1)`).
4. **Monotonicity, 4-way oracle & binary hygiene:** Core pre-optimization canonical ZIR snapshot byte-identity, permanent 4-way (and multi-target) differential oracle parity, and standalone stripped AOT binary verification (`< 1 MB`, `0` compiler symbols, `0` RPATHs, `live_objects() == 0`).

### Independent Peer Audit & Mandatory Regression Discipline

**Normative:** Major compiler subsystems, pure-Zed mirrors, backend emitters, and standard-library modules undergo independent blind adversarial review auditing **correctness, completeness, algorithmic optimality, test rigor, and hardware-PMU scaling discipline**:

1. **Independent merit evaluation:** Audit recommendations **MUST NEVER** be accepted at face value. Every reported finding MUST be independently reproduced and judged on its own merits against actual source code, the formal specification in [`design/`](../README.md), and [`RUST_STANDARDS.md`](../../RUST_STANDARDS.md) — rejecting false positives or specification-inconsistent suggestions with concrete justification.
2. **Mandatory Audit Regression Rule:** Whenever an audit uncovers a confirmed defect, that proves the existing tests or benchmarks missed it. Every confirmed fix **MUST** therefore add a dedicated, non-vacuous regression unit test and/or hardware-PMU scaling benchmark reproducing that exact defect class.
3. **Full downstream re-verification:** Every retroactive fix or hardening patch **MUST** pass `>= 95.0%` unrounded coverage on modified files, all downstream workspace unit and integration tests, permanent 4-way differential-oracle checks, and `1x -> 8x` hardware-PMU scaling suites before landing.
