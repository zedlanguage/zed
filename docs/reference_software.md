# Reference Software to Consult for `libzed` and Application-Layer Code

Curated list of external software systems, libraries, and architectures to consult:

1. **Before & during standard-library design (`R8-00` `libzed` bootstrap core and `R9-00` `libzed` push-down):** to identify high-value reusable abstractions, data types, traits/interfaces, serialization formats, and numerical/runtime primitives that belong in `libzed` rather than being re-invented per application.
2. **During application-layer & ecosystem implementation (`R9-02c` `flagship-apps`, `ring2-crypto`, `ecosys-audit`):** to serve as concrete architecture benchmarks, conformance targets, and real-world stress tests exercising Zed's compiler, type/domain/unit system, AD engine, parallelism, and native/GPU/Wasm backends.

> **Usage rule:** Consult these projects for architectural structure, API ergonomics, edge-case coverage, and conformance criteria. All Zed standard-library and application implementations are authored idiomatically in pure Zed, exercising Zed's native static proofs, Perceus memory management, deterministic parallelism, and verification pipeline.

---

## Numerical Computing, Tensors & Automatic Differentiation

### 1. FrankenTorch
- **URL:** <https://frankentorch.com/>
- **Domain:** Clean-room memory-safe tensor library and deterministic autograd engine (PyTorch-class tensor metadata, device/dispatch architecture, CPU/accelerator kernels, serialization, and `nn`/`optim`/`data` layers).
- **Why consult for `libzed` (`R8-00` / `R9-00`):**
  - Core tensor metadata, shape/stride/view descriptors, broadcasting rules, and zero-copy slicing primitives layered cleanly atop Zed's dependent shapes (`[T; d1, ..., dk]`) and `ZirLayout`.
  - Deterministic Autograd Contract (DAC) conventions: replayable gradient-graph provenance, checkpointing/serialization interfaces, and reproducible keyed PRNG state (`seededRandom`) across training/evaluation pipelines.
  - Modular separation between core tensor descriptors, backend dispatch, lossless tensor/checkpoint codecs (`R5-01b`), data-loading streams (`R5-02a`), and differentiable optimizer/loss building blocks.
- **Zed capabilities exercised in application-layer work (`R9-02c`):**
  - **Automatic differentiation (`R6-02b`):** Forward-mode (`jvp`), reverse-mode (`vjp`), forward-over-reverse Hessian-vector products (`hvp`), Griewank–Walther binomial Revolve & online `Theta` checkpointing, kink (`#notDifferentiable`) propagation, and bit-exact symbolic-vs-AD parity.
  - **Linear algebra & layout lowering (`R6-02a`, `R7-02b`, `R9-02b`):** Dependent tensor shapes, hierarchical `ZirLayout` / GF(2) bank-conflict-free swizzles, cache-blocked SIMD/GPU contractions, and read-only DLPack v1.0 interoperability (`R7-03a`).
  - **Numerical precision & quantization (`R6-01b`, `R6-03`, `R9-02b`):** Strict IEEE `f64` default with opt-in `@approx` + `FPTaylor` error bounds, `Fixed(m, n)`, and `Quant` (`i1`/`t1_58`/`i2`/`i4`/`i8`/`fp4`/`fp6`/`fp8`/MXFP/NVFP4).
  - **Determinism & leak freedom:** 1-core == N-core bit-identical gradient parity, `live_objects() == 0`, and hardware-PMU `1x -> 8x` scaling across tensor sizes and graph depths.

---

## Graph Algorithms & Network Analysis

### 2. FrankenNetworkX
- **URL:** <https://franken-networkx.com/>
- **Domain:** High-performance, memory-safe, behavior-compatible graph algorithms and network analysis library (drop-in NetworkX-class graph data structures, shortest paths, centrality/PageRank, connectivity/SCC, flows/matching, community detection, and deterministic serialization).
- **Why port / consult for `libzed` & ecosystem (`R9-02c` / post-bootstrap ports):**
  - Clean stress test of Zed's flat CSR and persistent adjacency representations, deterministic traversal/tie-break ordering (`PMap`/`PSet`/ordered edges), and exact observable error semantics via typed `#atom` failure unions rather than dynamic exceptions.
  - High-value benchmark suite for graph-theoretic kernels (Dijkstra, Bellman-Ford, Tarjan SCC, Bourdoncle WTO, PageRank, betweenness/closeness centrality, max-flow, isomorphism/matching) verifying `O(V + E)` / `O((V + E) log V)` hardware-PMU scaling and deterministic multi-core parallelism (`fam` / `ParFork` / `DagSchedule`).
  - Concrete target for porting into pure idiomatic Zed (`DotAssign`) as a flagship graph library and C-ABI/Python-interoperable native backend (`--c-library`).

---

## Native Backend Lowering, Encoders & Machine-Code Verification

### 3. NoCompiler ("Not Only Compilers")
- **URL:** <https://github.com/h5i-dev/NoCompiler>
- **Domain:** Typed assembly framework (`RV64`, `AArch64`, experimental `Thumb-2`), computed x86-64/AArch64/RV64 machine-code encoders (`nocompiler-asm`), and Lean-4-proved binary memory-safety & relational machine-code equivalence verification (`nocompiler-typed`, `nocompiler-rel`).
- **Why consult for Zed's pure-Zed lowering backend (`R9-02c/pure-zed-be`) & post-link TCB audit (`R8-02/ddc-audit`):**
  - **ISA-generic `MOp` micro-operation verification layer (`IsaLowering`):** Proves typed and relational checker soundness once over deterministic micro-ops (`set_reg`, `load`, `store`, `flags`, `branch`, `guard`, `opaque`, `sys`, `ite`), leaving each ISA only `lower_exact`, `lower_access`, and `lower_sys`.
  - **Self-certifying backend architecture:** Treats compiler facts (Zed's `EdgeFact`, Perceus ownership, `TerminationCert`, `@cryptosafe` secret bits) as untrusted per-PC hints + zero-search cutting-plane Presburger certificates re-checked directly on decoded linked ELF `.text` words, removing the instruction selector, register allocator, and linker from the TCB.
  - **Relational equivalence (`Meets` + `PartialEquiv` => `TotalRefine` & `RelSim`):** Shared DAG equivalence for straight-line kernels, cut-point affine/degree-2 invariants + nonlinear hint lemmas (`rowMajor`/`mulLe`), `bv_decide` on loop-free branch pairs, and segment-by-segment whole-program replacement with dead-register/dead-stack maps — directly applicable to `pure-zed-be` vs Cranelift/LLVM bring-up, `--cpu-tiers`/`@intrinsic` multi-versioning parity, and `LivePatchEngine` hot-swaps.
  - **Algorithmic instruction encoding (`nocompiler-asm/src/x86.rs`):** Computes REX/ModRM/SIB prefixes from operand width and register numbers instead of error-prone opcode tables, enforces `decode(encode(i)) == i`, and differential-tests every encoding and single-bit flip against `llvm-mc` and QEMU.
  - **Opaque deterministic footprint (`unmodeledStep`) & dual Lean proof mode:** Abstracts unmodeled register-only FP/SIMD steps by exact memory/PC footprint, and pairs fast `native_decide` with strict `--kernel-only` reduction (refusing `@[implemented_by]`/`@[extern]` inside checkers).
- **Gaps relative to Zed to address ourselves:** No instruction selector/register allocator of its own (wraps `clang`/`rustc`), no Lean x86-64 semantics yet, and no `@cryptosafe` constant-time leakage model, multicore/atomic RC, jump tables, or auto-vectorized loops (Zed will extend `MOp` with 1-bit `#secret` PC/address-independence and DOIT/DIT/`Zkt` checks).
