[Zed Language Specification](../README.md) › [Part VI — Tooling, Self-Hosting, and Compiler Architecture](README.md) › **03 — Compiler Architecture and Verification**

# 3. Compiler Architecture and Verification

This chapter specifies the workspace architecture of the bootstrap Zed compiler (`Zed₀`), the ten strictly nested architectural layers (`R0`–`R9`), the 31-program falsification corpus, the compositional `O(n log n)` scaling and engineering discipline, and the permanent differential-oracle verification model.

---

## 3.1 Five-Layer Acyclic 22-Crate Workspace DAG

The bootstrap compiler workspace is partitioned into **five strictly acyclic compiler layers** (`Layer 0` through `Layer 4`, 20 compiler/runtime crates) plus **two workspace tooling crates** (`zed-benchkit` and `xtask`), for **22 crates** in total.

**Normative Dependency Rules:**

1. **Strict downward flow:** Dependencies flow strictly downward (`Layer 4 -> Layer 3 -> Layer 2 -> Layer 1 -> Layer 0`). Cycles and upward imports are forbidden and statically rejected by `cargo run -p xtask -- check-dag`.
2. **Runtime isolation:** `zed-rt` has **zero** compiler dependencies (depends only on minimal platform/system primitives) and links into standalone stripped AOT binaries under `< 1 MB`.
3. **Proof-kernel isolation:** `zed-verify` depends strictly downward on canonical IR (`zed-zir`) and foundation crates; it MUST NEVER depend on `zed-opt` or `zed-check`, sharing zero rewrite or solver code with the components whose outputs it audits.
4. **Zero `dylib` hacks:** All workspace library crates compile as standard static Rust libraries (`rlib`) linked with `ld.lld` on stable Rust (`edition = "2024"`).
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

    subgraph Tooling["Workspace Verification Tooling"]
        xtask["xtask (DAG, Lint & Plan Auditor)"]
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
| **Layer 0** | `zed-num` | Exact arbitrary-precision `Int`, exact `Rat`, and strict IEEE 754 `f16`/`bf16`/`f32`/`f64` total-order arithmetic. | `forbid` |
| **Layer 0** | `zed-diag` | Typed diagnostic structures, provenance span chains, and closed repair-menu representations. | `forbid` |
| **Layer 0** | `zed-ds` | Shared reusable data structures: typed `Arena<Id, T>`, `BitSet`, `UnionFind`, iterative Tarjan SCC, Bourdoncle WTO, Cooper-Harvey-Kennedy dominators, radix sort, persistent trees. | `forbid` |
| **Layer 1** | `zed-syntax` | `O(n)` modular lexer, recursive-descent/PEG parser, and minimal-parenthesis canonical formatter. | `forbid` |
| **Layer 1** | `zed-kernel` | Lazy demand-driven 7-generator definitional interpreter (`G1`–`G10`), canonical balanced-tree float folds, transactional `fix`, permanent semantic oracle. | `forbid` |
| **Layer 1** | `zed-domains` | Exact unbounded scalar intervals (`int` and IEEE `totalOrder` floats), congruences, finite sets, and tractable `O(n log n)` difference/UTVPI/acyclic linear core with deterministic structural refusal. | `forbid` |
| **Layer 1** | `zed-zir` | Canonical RVSDG intermediate representation, structural validator, dominator-based contification, and type-driven static Perceus RC planner. | `forbid` |
| **Layer 2** | `zed-types` | Hash-consed set-theoretic types (unions, intersections, negations, records, arrows), semantic subtyping, and emptiness checks. | `forbid` |
| **Layer 2** | `zed-resolve` | Lexical scope resolution, module/unit graph linking, capability grants, prelude loading, and `@hash` pin resolution. | `forbid` |
| **Layer 2** | `zed-check` | Bidirectional type checking, occurrence-typing narrowing, exhaustiveness & witness synthesis, failure-atom bubbling, verified repair menus, and typed AST-to-ZIR elaboration. | `forbid` |
| **Layer 3** | `zed-stage` | Fact-level `CompileDag` zero-duplication scheduler, barrier-aware check/PE interleaving, `mix` specialization, and explicit deterministic `StageLimits(W, M)`. | `forbid` |
| **Layer 3** | `zed-opt` | 28-law algebraic rewriter, Weld builder fusion, congruence-closure e-graph saturation, and rewrite certificate generation. | `forbid` |
| **Layer 3** | `zed-verify` | Sealed, independent certificate checker and proof kernel validating every optimization certificate, law witness, and refinement proof. | `forbid` |
| **Layer 4** | `zed-rt` | Standalone `< 1 MB` runtime: Perceus RC allocator & in-place reuse, iterative drop, work-stealing scheduler, DBSP deltas, port adapters. | `deny` (audited) |
| **Layer 4** | `zed-codegen` | Single SSA Cranelift JIT + AOT backend consuming verified typed ZIR, DWARF 5 emission, and LLD object linking. | `deny` (audited) |
| **Layer 4** | `zed-driver` | End-to-end compilation pipeline, caching, multi-unit orchestration, and 4-way differential oracle harness. | `forbid` |
| **Layer 4** | `zedc` | Command-line interface binary exposing all `zedc` subcommands. | `forbid` |
| **Tooling** | `zed-benchkit` | Hardware `perf_event` retired-instruction and heap-allocation `1x` vs. `8x` scaling harness. | `deny` (audited) |
| **Tooling** | `xtask` | Automated workspace verification: crate DAG check, lint hygiene, `plan_dag.md` audit, format/clippy/test/doc orchestration. | `forbid` |

---

## 3.2 Ten Strictly Nested Architectural Layers (`R0`–`R9`)

Zed is constructed as **ten strictly nested architectural layers** (`R0` through `R9`), where each layer is a complete, natively compiled, verified language extending every layer beneath it without invalidating them (`[Ghuloum]`). See [docs/plan_dag.md](../../docs/plan_dag.md) for live module-level tracking.

```mermaid
flowchart LR
    R0["R0: Foundation & Kernel"] --> R1["R1: Pure Core & JIT/AOT"]
    R1 --> R2["R2: Structs, Unions & Modules"]
    R2 --> R3["R3: Collections, Joins & Parallelism"]
    R3 --> R4["R4: Generations, Recursion & FIP"]
    R4 --> R5["R5: Streams, Ports & DBSP"]
    R5 --> R6["R6: Facets, Math & Proofs"]
    R6 --> R7["R7: Staging, E-Graph & FFI"]
    R7 --> R8["R8: Self-Hosting (Zed0)"]
    R8 --> R9["R9: Tooling, Extra Targets & Ecosystem"]
```

### Layer Definitions and Acceptance Criteria

| Layer | Name & Scope | Key Deliverables | Completion Criteria |
| --- | --- | --- | --- |
| **`R0`** | **Foundation & 7-Generator Core Kernel** | Layer-0 crates (`zed-span`, `zed-diag`, `zed-intern`, `zed-hash`, `zed-num`, `zed-ds`); lazy demand-driven 7-generator `zed-kernel` (`G1`–`G10`, canonical balanced-tree float folds, transactional `fix`); verified PEG grammar ([lexical.peg](../../zed/grammar/lexical.peg), [syntax.peg](../../zed/grammar/syntax.peg), [notation.peg](../../zed/grammar/notation.peg)), 31-program corpus harness, and `O(n)` `zed-syntax` lexer/parser/formatter. | `zed-kernel` passes all `G1`–`G10` laws and finite-model checks; `zed-syntax` parses all grammar files and all 31 corpus programs with minimal-parenthesis fixed-point formatting; every crate meets scaling and coverage criteria. |
| **`R1`** | **Core Pure Expression Language & Native Cranelift JIT/AOT** | Exact unbounded scalar and tractable `O(n log n)` relational domains (`zed-domains`); hash-consed set-theoretic `zed-types`; canonical RVSDG `zed-zir` + static RC planner; `zed-resolve`; bidirectional `zed-check` (narrowing, `else #atom -> fallback`, verified repair menus, typed AST-to-ZIR elaboration); interleaved Check/PE foundation (`zed-stage` `CompileDag`); standalone `< 1 MB` `zed-rt`; single SSA Cranelift JIT+AOT `zed-codegen` + LLD linking; `zed-driver`/`zedc`. | Every `R1` scalar/function example passes bit-identically under the 4-way oracle (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`); zero live-object leaks; zero duplicate check evaluations (`<= 1` per specialization instance). |
| **`R2`** | **Data Modeling, Pattern Matching & Modules** | Open/closed structural `struct`, width subtyping, `with { ... }` updates, algebraic unions, exhaustive `match` with set-theoretic narrowing and concrete missing-case witnesses, `O(1)` dense `br_table` switch lowering, UFCS methods, `~infix~`, arrow-intersection overloads; written signatures & `@checked` numeric types; multi-unit linking, transitive capability grants, `@hash` `zed.pins`, compiled BLAKE3 standard prelude ([core.zed](../../zed/prelude/core.zed), [math.zed](../../zed/prelude/math.zed)), dominator contification, and zero-frame tail-call lowering. | Every `R2` example passes the 4-way oracle; `R1` canonical pre-optimization ZIR snapshots remain byte-identical; exhaustive `match` emits exact missing-case witnesses with zero exponential or-pattern blowup. |
| **`R3`** | **Collections, Remap, Grouping, Joins & Multicore Parallelism** | Persistent flat vectors/ropes `[T]`, `Map(K, V)`, `Set(T)`, ranges, `Utf8String`, `Bytes`; keypath provenance, remap law, grouping and witness catalog, 3-region joins, sequences, `sort`, scans, combiner synthesis; calculus register (`as ... into ...`) and reduction policies (`unordered`, `tree`, `compensated`); 28-law algebraic rewriter + Weld builder fusion (`zed-opt`) + isolated `zed-verify` with 3-opcode Farkas/Chvátal linear replay and early Lean 4 audit; outcome-conditioned RC restitution, `RepairSafety` taxonomy, canonical-source agent CLI (`explain`/`skills`/`view`/`query`/`edit`/`dev`/`mem`/`size`/`targets`); work-stealing fork-join scheduler (`zed-rt`), heartbeat coarsening, bit-identical multicore float folds. | **11 / 31 corpus programs pass** (`#1, #2, #4, #5, #6, #9, #11, #21, #22, #23, #25`); word count in `<= 3` non-blank lines; histogram scatter/filter plans converge; float folds bit-identical at 1, 8, and 16 threads; `>= 60%` 16-core parallel efficiency; `zed-verify` and Lean 4 conformance vectors audit clean. |
| **`R4`** | **Generations, Loops, Recursion & Perceus In-Place Reuse** | Acyclic DAG loops/generations (`loop`, `loop t`, sentinel `initial`, clean upstream-closure `U_k` `break;`, `while`/`until`, `::frames`, `for` with stops, indexed definitions); `.patch`/`.splice` on persistent augmented trees; general recursion, `mu`-types, `.fold`/`.map` on recursive unions, field-wise SCC splitting, termination admission; Perceus refcount-1 in-place reuse, residual-shell field takes (`DismantleTake`/`DropResidual`), Value-Hole TRMC, Frame Callables (`REFCOUNT_FRAME`), zero-allocation intrusive `DropQueue`, exit-time OS reclaim. | **21 / 31 corpus programs pass** (`#3, #8, #12, #13, #19, #24, #26, #27, #28, #31` added, including the tiny typechecker self-hosting canary); edit-distance and parent-chain spellings converge to identical optimized ZIR; 100,000-node recursive `.fold` runs in constant stack with zero heap-allocated drop queue. |
| **`R5`** | **Streams, Waves, Ports, Codecs & DBSP Incrementality** | Capability-based Ports + deterministic test doubles + lossless codecs (`via`/`then`); `store(...)` schemas and resilience policies (`retry`, `hedge`, `breaker`, `rate`, `bound`, `peers`); ordered streams/waves, push/pull fusion, DBSP linear/bilinear deltas, incremental folds & semi-naive `fix`, derived queue capacities, backlinks; `@memoized` cache (`@memoizationArena` lifetimes, zero LRU/size eviction) and dirty-cone recomputation. | **27 / 31 corpus programs pass** (`#14, #15, #16, #17, #18, #29` added — 100% of core corpus); `>= 10x` speedup over full recompute at 1% dirty on reactive benchmarks (`<= 2x` cold overhead); bit-exact deterministic replay. |
| **`R6`** | **Facets, Units, Linear Algebra, Symbolic Math & Proof Verification** | On-demand introspection (`::zir`, `::shape`, `::fields`, `::constraints`); unified well-typed `Facet(E, V)` and `Reduction(E, R, V)`; physical units over `ℚⁿ` + affine `°C`, taint lattice (`#clean < #untrusted`) and `@sanitizer`; `inexact` precision-safety facets and explicit opt-in `@approx` / `Fixed(m, n)` / `Quant(...)` annotations (strict IEEE 754 `f64`/`f32` preserved by default); number algebras (`complex`, `quat`, `oct`), shape-checked linear algebra, AD (`jvp`/`vjp`/`hvp`), symbolic math; `@erased` ghost fields & abstract interface predicates, `law`/`proof { }`, canonical `zed.proof` + `--replay-only` + interface-pinned proof reuse, `@ensure`/`@invariant`, `@measure`/`--total`, `@cost`/`@equivalent`/`@fused`/`@noalloc`/`@preallocated`/`@stack`, static Taylor error bounds, sealed `zed-verify` proof kernel. | **28 / 31 corpus programs pass** (`#20` taint demo added); mutated proofs rejected by `zed-verify` with 0 false accepts; imported packages pass `--replay-only` with search disabled; deleting algebraic claims never alters accepted outputs; inner-layer ZIR byte-identical when `R6` forms are unused. |
| **`R7`** | **Staging (`mix`), E-Graph Equality Saturation, SIMD & C FFI** | Cross-compiler optimization survey guiding phase ordering; dual-strategy lowering (layout-polymorphic witness tables vs. monomorphized speed path); direct memoized partial evaluation (`mix`, Futamura projections, runtime `compile`, multi-layer `Check <-> mix <-> Spec` on `CompileDag` with `StageLimits(W, M)`); bijective `struct T grammar { ... }`; algebraic theories, models, `#chain` derivations, `@decides` normalizers (strictly after `mix`); e-graph equality saturation (`zed-opt`) emitting `zed-verify` certificates; SIMD, CPU quantized/fixed-point lowering (`@approx`/`Fixed`/`Quant`), cost-driven placement; symmetric `O(N)` DAG-preserving C FFI (`@foreign`, `@export("c")`), Sealed Object Boundary, cryptographic native-bundle locks, and zero-preprocessor `variants` directories. | **31 / 31 corpus programs pass** (`#7` JSON grammar, `#10` staged regex, `#30` auto-split RPC added); regex specializes with zero interpretive residue; `Unspecialized == Specialized` oracle parity holds; e-graph certificates audit clean in `zed-verify`; C export passes C11/C++11 layout static assertions, exact symbol allowlists, `O(N)` shared-DAG export size, and sanitizer checks. |
| **`R8`** | **Self-Hosting Bootstrap (`Zed₀` & `libzed` Core)** | Pre-bootstrap `libzed` standard-library core (`R8-00`) authored after auditing all 22 Rust `zedc` crates (core data structures, graphs, exact math, hashing, text/intern/diag, codecs, CLI, capability I/O beyond `zed/prelude/`); mechanical 1-to-1 port of the modular compiler crates and runtime into Zed atop `libzed` with `@cost(#required);` and `#bug(m)` invariants, retaining only the minimal `zed-clif` shim until `R9`; hermetic `PATH=/nonexistent` build invariance, structured `scope`/`premises` TCB reports, and post-link TCB machine-code verification. | **Three-stage byte-identical fixpoint & 1–16 core scaling parity:** `stage2 == stage3` bit-for-bit, exact functional/output equivalence between Rust-compiled `zedc` and self-compiled `zedc` across all 31 corpus programs and self-compilation, total compilation-time scaling measured across 1–16 cores for both compilers as the apples-to-apples baseline, 1-worker == 32-worker deterministic builds, `PATH=/nonexistent` & pre/post BLAKE3 identity invariance, post-link TCB verification clean, Diverse Double-Compiling (DDC) succeeds, and `Zed₀` retires cleanly to `rust-bootstrap`. |
| **`R9`** | **Stdlib Push-Down, Tooling, Extra Targets & Ecosystem** | Post-bootstrap `libzed` push-down (`R9-00`, completed: reusable subsystems extracted into the standalone sibling `libzed` repository resolved via `ZED_LIBZED_DIR` / `zed.manifest` with domain-qualified `import libzed.<domain>.<mod>` across `core`/`math`/`algo`/`text`/`sys`/`proto`/`codec`/`vfs`, rejecting flat `libzed.<mod>` fail-closed, shrinking `zedc` and enriching `libzed` with verified fixpoint equivalence and 1–16 core scaling); incremental dirty-cone LSP, Agent JSON API, `zedc cover`, `zedc test --mutate`, `zedc rewrite --verify-equiv`, `zed-evals` zero-shot agent harness, VS Code extension, visual DAG margin, live programming (`Replay`/`Continue`), sketchbook, live documents, interactive breadth-first Wasm user documentation site (`R9-01c`: showcase overview, topic/sub-topic treeview, live real-time editable examples with guided experiments, multi-level `Map` `colspan` table visualizers, and graphical visualizers); extra backends written once in Zed (`#wasm`, MLIR/LLVM, pure-Zed lowering + `O(N log N)` SSA linear-scan register allocation + patchable `UnitImage` Fast Dev Link removing `zed-clif` and Rust completely, `#gpu` segmented kernels with opt-in quantization and Ozaki II `fp64` emulation, `#cluster` distributed waves, `#mcu` fixed-point/CORDIC) with structured `TargetBlocker` contracts; static single-binary LTO release; `@cryptosafe` constant-time pipeline, self-checked metatheory, and standard library ecosystem. | `R9-00` shrinks `zedc` and expands `libzed` with zero equivalence or 1–16 core scaling regression; `R9-01c` verifies 100% of live interactive examples and visualizers against browser Wasm & oracle parity; LSP work scales with dirty cone (`<= 9.0x` at 8x unrelated units); all targets pass the permanent differential oracle; fresh clone builds `zedc` with zero Rust toolchain; static musl binary has zero `PT_INTERP`/`DT_NEEDED`; self-check report verified against Lean 4 (`--trust=0`). |

### Normative Five Completion Conditions per Layer

A layer `Rk` is complete if and only if **all five conditions** hold simultaneously:

1. **End-to-end semantic parity:** All forms of `Rk` parse, check, interpret in `zed-kernel`, and compile natively (JIT and AOT), with the 4-way differential oracle agreeing bit-for-bit.
2. **Closed verified repair menus:** Every diagnostic rejection that `Rk` can emit offers a verified repair menu expressible in `Rk` or an inner layer.
3. **Full test, scaling, and coverage compliance:** Every unit test, property test, `1x` vs. `8x` dual-metric scaling test, documentation code fence, and corpus program enabled at `Rk` passes cleanly.
4. **Inner-layer immutability (monotonicity):** Every inner layer's tests still pass, and the pre-optimization canonical ZIR of every inner-layer program is **byte-identical** — adding an outer layer's forms or rules MUST NEVER alter the inferred types, domains, facets, or canonical ZIR of programs that do not use them.
5. **Acceptance preservation:** `Rk`'s own acceptance criteria pass, and every inner layer's acceptance checks re-run and pass.

### Intra-Layer Dependency Discipline

Within every layer, implementation modules form a transitively reduced, acyclic prerequisite graph audited against both Cargo imports and semantic dependencies:

- **Typed IR strictly before codegen (`R1`):** Scalar domains precede relational domains; `zed-types` establishes unboxed-scalar vs. RC-managed heap classification mirrored by `zed-zir`; `zed-check` performs typed AST-to-ZIR elaboration before `zed-codegen` ever emits machine code.
- **No circular cross-layer dependencies:** Every compiler subsystem sits strictly in a single layer — `zedc cover` and live replay sit in `R9` tooling rather than creating back-edges into `R2` or `R5`; algebraic theories (`@decides`) sit strictly after `mix` in `R7`; C FFI sits after facets and preallocation in `R7`.

---

## 3.3 The 31-Program Falsification Corpus

Each corpus program isolates a load-critical semantic, algebraic, or compilation mechanism and fails if that mechanism regresses:

| # | Corpus Program | Primary Mechanism Tested | Enabled At |
| --- | --- | --- | --- |
| 1 | Word count | Concise grouping/reduction (`<= 3` non-blank lines excluding imports & `main`) | `R3` |
| 2 | Histogram (scatter vs. filter) | Plan convergence between `group` scatter and filter spellings | `R3` |
| 3 | Edit distance (memoized vs. wavefront) | Plan convergence between top-down memoized and bottom-up wavefront | `R4` |
| 4 | Running variance | Scan + tupling synthesis | `R3` |
| 5 | Maximum-prefix-sum | Constructive associative combiner synthesis (`[ThirdHom]`) | `R3` |
| 6 | Matrix multiply | Remap spelling, calculus-register spelling, and `R6` `a.matmul(b)` | `R3` (`R6`) |
| 7 | JSON parser | Bijective `struct T grammar { ... }` round-trip and error recovery | `R7` |
| 8 | Fused percent + UTF-8 decoding | Zero intermediate allocations across chained byte/UTF-8 stages | `R4` |
| 9 | Canonical-form string equality | Equivalence without materializing the canonical intermediate string | `R3` |
| 10 | Staged regular expression | Partial evaluation (`mix`) specializing static regex to native matcher | `R7` |
| 11 | State-machine text pass | Parallel prefix scan over finite transition-function monoid (`[ScanFSM]`) | `R3` |
| 12 | Grammar-table recurrence | Indexed recurrence with disjoint region partitions | `R4` |
| 13 | Union-find | Monotone `fix` specification lowered to certified union-find | `R4` |
| 14 | Agglomerative clustering | Incremental all-pairs reuse under `@memoized` | `R5` |
| 15 | Spreadsheet engine | Incremental reactive dirty-cone dependency graph | `R5` |
| 16 | Reactive game tick | Generations, input ports, and event coalescing | `R5` |
| 17 | Streaming sensor pipeline | Batch-to-streaming equivalence with waves and windows | `R5` |
| 18 | Windowed word frequency over socket | Compile-time frontier completion over network streams | `R5` |
| 19 | Bank ledger with insufficient funds | Failure atoms as data under `.patch`, plus split-and-reduce vs. unlifted `fold` | `R4` |
| 20 | Input-sanitization taint demo | Prelude taint lattice (`#clean < #untrusted`): static rejection then sanitized fix | `R6` |
| 21 | Stats module with demand pruning | Mean, stddev, and covariance sharing one demand-pruned subgraph | `R3` |
| 22 | Top-K by score | Sort pruning to partial selection | `R3` |
| 23 | The join zoo | All 3-region join triples, disjoint concatenation, range-algebra domains | `R3` |
| 24 | Prefix-sum + binary search | Rank domains, monotone narrowing, and sentinels | `R4` |
| 25 | Autocorrelation | Implicit valid-range shifted join | `R3` |
| 26 | Heat-diffusion stencil | Wavefront skewing on generation grid | `R4` |
| 27 | Parent-chain walk | Three distinct surface spellings converging to byte-identical optimized ZIR | `R4` |
| 28 | Precedence-climbing loop | Modular wraparound and inclusive termination guard | `R4` |
| 29 | Late-arrival sensor deduplication | Overtaking waves and explicit window policy | `R5` |
| 30 | Tiny client/server auto-split RPC | Keypath graph cut and grammar-serialized RPC boundary | `R7` |
| 31 | Tiny expression-language typechecker | `group` + `#collision` symbol table, recursive AST passes, inference `fix`, fact-addressed diagnostics (self-hosting canary) | `R4` |

**Cumulative Enablement:** `R3`: **11 / 31** · `R4`: **21 / 31** · `R5`: **27 / 31** *(100% of core corpus)* · `R6`: **28 / 31** · `R7`: **31 / 31** *(100% of full corpus)*.

---

## 3.4 Engineering Standards, Complexity Discipline, and On-Demand Properties

The bootstrap Rust codebase enforces eight binding standards codified in [RUST_STANDARDS.md](../../RUST_STANDARDS.md) and checked mechanically by `cargo run -p xtask -- check`:

1. **Fix ownership and layout rather than fighting the borrow checker:** Resolve borrow conflicts in exact order: (1) narrow borrows, (2) split disjoint struct fields, (3) move in place (`std::mem::take`/`replace`), (4) store graphs/ASTs/IR in flat owning `Vec<T>` arenas addressed by `Copy` `u32` IDs, (5) clone only for genuine semantic ownership transfer. Never use fake-`async` `Box::pin(dyn Future)` recursion trampolines — use explicit iterative `Vec<WorkItem>` worklists.
2. **Bottom-up DRY across the DAG:** Before implementing any algorithm or data structure, reuse it from a lower crate layer (generalizing cleanly there if needed). Any reusable primitive needed by two or more crates lives **once** in `zed-ds` or the appropriate lower layer. Target `<= 500–800 LOC` per file and `<= 60–100 LOC` per function.
3. **Zero hidden global state:** No `thread_local! { RefCell<...> }`, no global `static Mutex<...>` caches or ambient flags, no interior mutability in map/set keys (`0` Clippy `ignore-interior-mutability` exemptions), and one mathematical `Eq`/`Ord`/`Hash`.
4. **Strict determinism:** Never iterate unordered hash maps in order-sensitive paths without sorting by a canonical key; intern identifiers and atoms as 4-byte `SymId` handles.
5. **Typed errors and zero production panics:** Every library crate exposes a `thiserror` enum; zero production `.unwrap()`, `panic!()`, `todo!()`, `unimplemented!()`, `dbg!()`, `#[allow(...)]`, or `#[ignore]` tests.
6. **Strict `unsafe` boundaries:** `#![forbid(unsafe_code)]` on all 19 compiler, solver, kernel, and tooling crates; audited `unsafe` with `// SAFETY:` proofs only in `zed-rt`, `zed-codegen`, and `zed-benchkit`.
7. **Zed-esque Rust (bootstrap-ready style):** Write every compiler pass as a pure value-to-value transformation over flat indexed tables, algebraic enums, and explicit `Result` returns — avoiding lifetime-soup borrow webs, proc-macro magic, `Rc`/`Arc`, or interior mutability — so each module translates mechanically 1-to-1 into self-hosted Zed (`R8`).
8. **Compositional `O(n log n)` scaling, tractable fragments, and zero behavior-changing thresholds:**

### Normative Compositional `O(n log n)` Dual-Metric Scaling Standard

- **Default complexity ceiling:** Every compiler pass, solver path, optimizer pass, and runtime operation MUST scale as `O(n log n)` or better in its input size.
- **Dual-metric `1x` vs. `8x` check (`zed-benchkit`):** Every pass carries a scaling benchmark measuring **both** CPU work (hardware `perf_event` retired instructions / wall time) **and** total allocated heap bytes at input sizes `n` and `8n`:
  - **Preferred target:** `ratio(8n / n) <= 9.0x` (theoretically `8 * log(8n) / log(n)`).
  - **Hard ceiling:** `ratio(8n / n) < 10.5x`.
  - Scaling benchmarks MUST NEVER be disabled or widened to mask regressions.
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

## 3.5 Verification Model, Permanent Differential Oracle, and Seal Discipline

### V-Model Independent Verification

Compiler development follows a strict V-model verification discipline:

- **Disjoint implementation and adversarial verification:** Every compiler module is verified independently against the specification, adversarial edge cases, scaling stress tests, and diagnostic negative controls rather than self-certified solely by happy-path unit tests.
- **Document-first test suite:** Every ```` ```zed ```` code fence in the specification and repository Markdown documents is lexed, parsed, checked, and executed at its enabling layer; every `✗` marker MUST match its expected rejection rule and site.
- **Minimal-parenthesis formatting fixed point:** Formatting any parsed program or printed diagnostic type MUST round-trip to an identical AST and re-format to itself with zero redundant parentheses.

### Permanent 4-Way Differential Oracle

From `R1` onward, every enabled program, language example, and corpus fixture executes across **four independent paths**, asserted bit-for-bit identical:

```mermaid
flowchart LR
    Src["Zed Source"] --> Check["zed-check (Typed ZIR)"]
    Check --> Kernel["1. zed-kernel (Definitional Oracle)"]
    Check --> PrePE["2. Cranelift JIT (Pre-PE ZIR)"]
    Check --> PE["zed-stage / zed-opt + zed-verify"]
    PE --> PostPE["3. Cranelift JIT (Post-PE / Optimized ZIR)"]
    PE --> AOT["4. Stripped AOT Native ELF (< 1 MB)"]
    Kernel --> Eq{"Bit-Identical Output & Exit Code"}
    PrePE --> Eq
    PostPE --> Eq
    AOT --> Eq
```

### Seal Checklist

Before any milestone is sealed and committed to the main branch, all of the following MUST pass cleanly offline:

1. `cargo run -p xtask -- check` (enforcing `check-dag` 5-layer acyclicity, zero `dylib`s, zero interior-mutability exemptions, structural + semantic `docs/plan_dag.md` audit, `cargo fmt --check`, `cargo clippy --workspace --all-targets -- -D warnings`, `cargo test --workspace` with `0` ignored tests, and `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps`).
2. `zed-benchkit` dual-metric `1x` vs. `8x` scaling benchmarks under `--profile bench-test` (`<= 9.0x` preferred, `< 10.5x` hard limit).
3. Inner-layer pre-optimization canonical ZIR snapshot byte-identity verification.
4. Permanent 4-way differential oracle parity and stripped standalone AOT binary size verification (`< 1 MB`).

### Standing Retroactive Re-Verification Policy

**Normative:** Whenever any already-sealed task, crate, or architectural layer (`R0`–`R9`) is modified retroactively — whether for an architectural upgrade, security hardening, or off-DAG cross-review back-patch remediation — the change **MUST**:

1. Be tracked explicitly in [`docs/plan_dag.md`](../../docs/plan_dag.md) (under the off-DAG cross-review log for background audit back-patches, or as an explicit task when changing forward scope — never folded silently into an unrelated wavefront task).
2. Pass independent adversarial verification and `llvm-cov` coverage (`>= 95%` regions, functions, and lines) on the modified crate(s) and every directly affected contract.
3. Pass **all downstream workspace unit tests, integration tests, permanent 4-way differential-oracle checks, and `1x`-vs-`8x` hardware-PMU scaling benchmarks across all 22 crates** when landing each back-patch wave.

### Pipelined N-1 Ring Cross-Review Rule (Off-DAG)

**Normative:** Multi-vendor external auditing for architectural rings (`R3`–`R9`) executes **off-DAG, pipelined one ring behind active code creation (`N-1`)** and is tracked in the dedicated non-DAG `## Pipelined Cross-Review (Off-DAG)` section of [`docs/plan_dag.md`](../../docs/plan_dag.md) so cross-review **never appears as blocking nodes on the code-creation DAG** and never stalls forward development:

1. **Immediate ring advancement and background audit launch:** As soon as ring `R(k)` passes its own correctness, coverage (`>= 95%` R/F/L), permanent 4-way differential-oracle parity, and `1x`-vs-`8x` hardware-PMU scaling suites, implementation immediately advances into ring `R(k+1)` while `R(k)`'s off-DAG cross-review launches in parallel behind it.
2. **Multi-vendor independent review scope:** At least **three independent external reviewers** — paired with a parallel independent orchestrator review completed before inspecting any peer report — audit every crate, module, unit/integration test, and hardware-PMU scaling benchmark introduced or modified across `R(k)` for **correctness, completeness, algorithmic optimality, test rigor, and scaling discipline**.
3. **Independent merit evaluation:** Audit recommendations **MUST NEVER** be accepted at face value. Every reported finding MUST be independently verified and judged on its own merits against actual source code, the formal specification in [`design/`](../README.md), and [`RUST_STANDARDS.md`](../../RUST_STANDARDS.md) — rejecting false positives or specification-inconsistent suggestions with concrete justification.
4. **Concurrent back-patching and monotone convergence:** Every confirmed finding is back-patched into `R(k)` concurrently with `R(k+1)` implementation under the Standing Retroactive Re-Verification Policy (covered by regression tests and verified across all downstream workspace tests, `llvm-cov`, 4-way differential oracle, and `1x`-vs-`8x` hardware-PMU scaling benchmarks when each back-patch wave lands), iterating across monotone review rounds until converged with zero open confirmed findings (with ring `R9`'s cross-review converging before final completion).
