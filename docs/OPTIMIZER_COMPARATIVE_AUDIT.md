# Wave O13: Comprehensive MLIR / LLVM / GCC / Cranelift Comparative Optimizer Audit

**Base Commit:** `0f714848e879f3569a8078dcb331bfaa4924f709`
**Scope:** Live audit of optimization passes and lowering heuristics across **MLIR**, **LLVM** (`-O2`/`-O3`), **GCC** (`-O2`/`-O3`), and **Cranelift** (`opt_level=speed`) against `zedc`'s static proof system (`zed-domains`, `zed-check`, `zed-stage`, `zed-opt`, `zed-codegen`, `zed/selfhost/`, and `zed/backend/`).

---

## 1. Zed's Structural Advantages Over Traditional C/C++/Rust Compilers

Traditional compilers (LLVM, GCC, MLIR's C/C++ frontends, and Cranelift's standalone IR) operate on mutable, aliasing, effect-untracked, partial IR and must spend significant compile time reconstructing facts that Zed already proves statically in `O(V + E)` / `O(n log n)` before codegen:

1. **Product Abstract Domain (`crates/zed-domains/src/product.rs`, `interval.rs`, `congruence.rs`, `float_interval.rs`, `utvpi.rs`, `diff_graph.rs`, `wto_solver.rs`, `shapes.rs`, `injective.rs`):** Every `ValueId` carries an `EdgeFact` (`IntInterval`, `Congruence` `a mod m`, `FloatInterval` with signed-zero/NaN tracking, `UTVPI` relational constraints, `DiffGraph` bounds, `ShapeEnv` tensor dimensions).
2. **Purity, Totality & Acyclic DDG (`crates/zed-stage/src/purity.rs`, `dag.rs`, `mix.rs`, `crates/zed-check/`):** Pure computations have zero side effects, zero hidden global mutation, and zero pointer aliasing.
3. **Linear / Perceus Uniqueness (`crates/zed-opt/src/reuse.rs`, `crates/zed-codegen/src/ssa_restitute.rs`):** In-place mutation (`ArraySet`, `RecordWith`, `TryReuse`) is statically tracked via Perceus reference counting and dismantle-take analysis rather than speculative alias analysis.
4. **Zero-Cost Stage-0 Partial Evaluation (`crates/zed-stage/src/mix.rs`, `spec.rs`, `interval_set_pe.rs`, `tree_shake.rs`):** Static/dynamic binding-time separation (`bta.rs`) specializes configuration, grammars, and dispatch tables ahead of codegen.
5. **Fail-Closed `@cryptosafe` Isolation (`crates/zed-codegen/src/approx_math/plan.rs`, `gpu.rs`, `zed/backend/x64_full/superopt.zed`, `arm64_full/superopt.zed`, `wasm_full/superopt.zed`):** Secret-dependent branches, non-DOIT/DIT instructions, approximate float math, and GPU offloads are statically forbidden under `@cryptosafe`.

---

## 2. Classification Matrix: MLIR, LLVM, GCC & Cranelift Passes vs. `zedc`

### Category 1: Already Implemented in `zedc` (Verified Against Live Source)

| Pass / Heuristic | Reference Compiler(s) | Live `zedc` Implementation (Rust + Selfhost) | Notes & Proof Advantage |
| --- | --- | --- | --- |
| **SCCP / Value Range Propagation (VRP / CVP)** | LLVM `SCCP`/`CVP`, GCC `vrp`/`evrp`, MLIR `sccp` | `crates/zed-domains/src/{interval.rs,congruence.rs,product.rs,wto_solver.rs}`, `crates/zed-codegen/src/{proof_opts.rs,proof_fold.rs}`, `zed/selfhost/codegen/proof_opts.zed` | Runs on product domain (`IntInterval × Congruence × UTVPI × FloatInterval`); elides overflow, div-by-zero, bounds checks, and dead `Gamma` arms in `O(V + E)`. |
| **GVN / Local Value Numbering (CSE) & DCE** | LLVM `GVN`/`ADCE`, GCC `fre`/`dce`, Cranelift `egraph` | `crates/zed-codegen/src/proof_opts.rs` (`NodeOptInfo::{is_dead, cse_alias}`), `crates/zed-opt/src/egraph.rs`, `crates/zed-opt/src/stream_fuse_cse.rs` | Purity makes CSE/DCE exact without memory-SSA aliasing checks. |
| **E-Graph Equality Saturation / Algebraic Laws** | Cranelift `egraph` / ISLE, MLIR `canonicalize` | `crates/zed-opt/src/{egraph.rs,laws.rs,symbolic.rs,proof_catalog.rs}` | Bounded fuel-capped saturation preserving `O(n log n)` compile budget. |
| **Constant-Divisor Euclidean Magic Multiply (`FastDiv`)** | LLVM `DAGCombiner` (`BuildSDIV`), GCC `expmed` | `crates/zed-codegen/src/{ssa_fast_div.rs,ssa_prim_euclid.rs}` (`compute_euclid_magic`, `emit_const_euclid_div`, `emit_const_euclid_mod_pos`), `zed/selfhost/codegen/ssa_fast_div.zed` | Exact Euclidean `div`/`mod` across full `i64` (including `i64::MIN`) using `umulhi` + `ushr` with zero branches and Lean 4 `--trust=0` proofs. |
| **Bitvector Peephole / Superoptimizer Catalog** | Souper, LLVM `InstCombine`, Cranelift ISLE | `crates/zed-opt/src/bv_peephole.rs` (`BvPeepholeRule`), `zed/backend/{x64_full,arm64_full,wasm_full}/{superopt.zed,superopt_peephole.zed}` | Offline Z3-mined & Lean 4 `--trust=0` proved (`x64` LEA-chains/BMI1/BMI2/DOIT, `arm64` `ADD LSL`/`CSNEG`/`CSEL`/`UBFX`, `wasm` constant-time idioms). |
| **Loop Fusion & Stream Deforestation** | MLIR `linalg-fuse`, LLVM `LoopFusion`, GHC stream fusion | `crates/zed-opt/src/{fuse.rs,stream_fuse.rs,rec_fuse.rs,fold_plan.rs}` | Acyclic pure streams fuse without legality alias checks; emits certified zero-allocation pipelines. |
| **LICM / Invariant Hoisting** | LLVM `LICM`, GCC `lim`, MLIR `loop-invariant-code-motion` | `crates/zed-opt/src/hoist.rs`, `crates/zed-codegen/src/loop_gen_body.rs` | Pure invariants hoist unconditionally with zero store-aliasing proofs needed. |
| **SLP & Loop Auto-Vectorization** | LLVM `SLPVectorizer`/`LoopVectorize`, GCC `tree-vect`, MLIR `vector` | `crates/zed-opt/src/{slp_vec.rs,vectorize.rs,intrinsic_vec.rs}`, `crates/zed-codegen/src/{ssa_slp.rs,simd.rs,ssa_vec_backends.rs,quant_simd.rs}` | No runtime alias-versioning epilogue needed for pure disjoint arrays. |
| **2D Hyperplane Wavefront Tiling & Boundary Unswitching** | MLIR `affine-loop-tile`/`linalg-tile`, Pluto polyhedral | `crates/zed-codegen/src/{wavefront_tiled.rs,wavefront_tiled_ir.rs,ssa_gen.rs}`, `crates/zed-rt/src/wavefront_tile.rs`, `zed/selfhost/codegen/wavefront_tiled.zed` | Declarative 2D families lower to `256×256` L1-resident wavefront tiles with unswitched interior loops. |
| **Tail Call Optimization, Contification & TRMC** | LLVM `TailCallElim`, GCC `sibcall`, MLton contification | `crates/zed-codegen/src/{tail_call.rs,tail_lower.rs,tail_return_call.rs,tail_borrow.rs,trmc_validate.rs}`, `crates/zed-opt/src/rec_fuse_lower_trmc.rs` | Self-recursive tail calls lower to zero-frame loop headers; local tail lambdas contify in `O(V + E)`. |
| **In-Place Functional Reuse (Perceus / FBIP)** | Koka Perceus, Lean 4 RC reuse | `crates/zed-opt/src/{reuse.rs,reuse_parity.rs}`, `crates/zed-codegen/src/{ssa_restitute.rs,ssa_flat_else.rs}` | Eliminates heap churn via `RcOp::TryReuse` and fused `ElseHandle(ArraySet)` in-place mutation. |
| **Partial Evaluation, Specialization & Tree Shaking** | MLIR `inline`/`spec`, LLVM `IPSCCP`/`GlobalDCE`, Graal PE | `crates/zed-stage/src/{mix.rs,spec.rs,spec_dedup.rs,tree_shake.rs,interval_set_pe.rs}`, `crates/zed-codegen/src/{tree_shake_cg.rs,rt_archive_prune.rs}` | Produces `< 1 MB` stripped AOT ELFs with zero compiler/runtime dead symbols. |
| **Pattern Match Decision Trees & Range/Interval Sets** | GCC `switchconv`, LLVM `SwitchToLookupTable`, Maranget | `crates/zed-codegen/src/{match_plan.rs,match_gen.rs}` (`interval_set.rs`) | Compiles dense/sparse matches into balanced range trees and bitsets. |
| **Linear Algebra & Approximate Math Lowering** | MLIR `linalg`/`math`, LLVM `fast-math` | `crates/zed-codegen/src/{linalg.rs,approx_math.rs,mlir.rs}`, `crates/zed-opt/src/{ad_opt.rs,bilinear_lower.rs}` | Domain-bounded polynomial/PWL approximations with strict `@cryptosafe` fail-closed refusal. |
| **Trivial Pure `Gamma` -> Branchless `select`** | LLVM `SimplifyCFG` (`SpeculativelyExecuteBB`), GCC `ifcvt` | `crates/zed-codegen/src/ssa_flat_else.rs` (`try_emit_select_gamma`) | Handles 1-level `<= 3`-op pure unboxed `Gamma`s; extended in Wave O13 (below). |

---

### Category 2: Trivial / High-ROI in `zedc` Thanks to Zed's Static Proofs

These passes are expensive or fragile in LLVM/GCC/MLIR (requiring alias analysis, SCEV, or speculative poison/undef tracking) but become **exact, `O(1)`-per-node, zero-SMT** rewrites in `zedc`:

| Pass / Superoptimization | Why Costly in LLVM / GCC / Cranelift | Why Trivial & Exact in `zedc` | Est. Speedup & Status |
| --- | --- | --- | --- |
| **1. Single-Unsigned-Compare Range Check Fusion** `(x >= lo && x <= hi) -> (x - lo) <=u (hi - lo)`, `(x >= lo && x < hi) -> (x - lo) <u (hi - lo)`, `(x < lo \|\| x > hi) -> (x - lo) >u (hi - lo)` | LLVM `InstCombine`/`SimplifyCFG` must chase CFG diamonds across `and`/`or` PHI nodes and guard against poison/undef. | ZIR `PrimOp::And`/`Or` directly connects two pure `icmp` producers on the same `ValueId` with constant `lo <= hi`. Z3 + Lean 4 prove exact 64-bit 2's-complement equivalence for *all* `lo <=s hi` (including `i64::MIN`..`i64::MAX`). | **1.15×–1.40×** on branch-heavy parsers/classifiers (halves compare+branch count). **Implemented in Wave O13 (`ssa_range_opt.rs`).** |
| **2. Extended Branchless `select` / `cmov` / `csel` (Nested Pure `Gamma`s, `clamp`, Shifts, `@cryptosafe`)** | LLVM `SimplifyCFG` / GCC `ifcvt` must prove speculative safety (no traps, no memory faults, no UB) and often misses nested `clamp` diamonds or breaks constant-time by inserting branches. | Zed's `NodeOptInfo::elide_overflow` + purity + `IntInterval` shift-range proofs (`0 <= k < 64`) guarantee zero traps; 1-level nested pure scalar `Gamma`s (e.g., `clamp(x, lo, hi)`, 3-way `signum`) lower directly to branchless `select` (`cmov`/`csel`), preserving `@cryptosafe` DOIT/DIT timing. | **1.5×–3.0×** on unpredictable branches (`clamp`, median, binary-search step) + mandatory `@cryptosafe` hardening. **Implemented in Wave O13 (`ssa_range_opt.rs`).** |
| **3. Domain-Driven Redundant Bitmask Elimination** (`x & ((1 << k) - 1) -> x` when `IntInterval` proves `0 <= x <= mask`) | LLVM `InstCombine` runs recursive `computeKnownBits` (capped at depth 6, exponential worst-case) and misses relational/interval bounds. | `EdgeFact` already stores `IntInterval` `[lo, hi]` on every `ValueId`; checking `mask >= 0 && (mask & (mask + 1)) == 0 && lo >= 0 && hi <= mask` is `O(1)` per `BitAnd` node. | **1.05×–1.20×** in bit-packed codecs, UTF-8 decoders, and hash tables. **Implemented in Wave O13 (`ssa_range_opt.rs`).** |
| **4. Bit-Manipulation & LEA Address-Arithmetic Superopt Idioms** (`x * k + y` for `k ∈ {2,3,4,5,8,9}`, `rotl`/`rotr` from `(x << k) \| (x >>> (64-k))`, `blsr` `x & (x-1)`, `blsi` `x & -x`) | Cranelift ISLE only matches local single-block trees; LLVM `DAGCombiner` struggles when shifts are guarded by signed overflow/UB checks. | `opt.elide_overflow` + `IntInterval` (`0 < k < 64`, `x >= 0` for `shr`) let `ssa_range_opt.rs` emit native `rotl`/`rotr`, shift-add LEA sequences, and `blsr`/`blsi` directly in Cranelift IR and `zed/backend/{x64_full,arm64_full,wasm_full}/superopt.zed`. | **1.10×–1.35×** in crypto hashes (ChaCha/BLAKE3), bitsets, and strided indexing. **Implemented in Wave O13 (`ssa_range_opt.rs` + `zed/backend/`).** |
| **5. Congruence-Driven Alignment & Mod-Free Vector Epilogues** | LLVM `LoopVectorize` emits scalar peel + epilogue loops unless alignment/trip-count divisibility is proven by SCEV. | `zed-domains/src/congruence.rs` (`a mod m`) statically proves trip counts `N ≡ 0 (mod 4/8)` and strided offsets, allowing zero-epilogue SIMD loops in `O(1)` lookup. | **1.10×–1.25×** on small/medium SIMD kernels (Wave O14 candidate). |
| **6. Injective-Map / Bijection Bounds & Lookup Elimination** | No equivalent in LLVM/GCC/MLIR (requires global dataflow invariants). | `zed-domains/src/injective.rs` tracks bijective/injective index maps, enabling deduplication and collision-free direct-indexed tables in `O(1)`. | **1.2×–2.0×** on relational joins & sparse tables (Wave O14 candidate). |
| **7. Zero-Alias Store-to-Load Forwarding Across Pure Functional Updates** | LLVM `DSE`/`GVN` requires `MemorySSA` + `BasicAA`/`TBAA` (`O(n^2)` worst case). | Perceus unique `ArraySet`/`RecordWith` chains have explicit SSA dataflow edges; forwarding `ArrayGet(ArraySet(a, i, v), i) -> v` is `O(1)` on the ZIR graph. | **1.15×–1.50×** on functional array update loops (Wave O14 candidate). |

---

### Category 3: Still Hard or Low-ROI in `zedc` (Honest Assessment)

| Pass / Heuristic | Reference Compiler(s) | Why Hard or Low-ROI in `zedc` |
| --- | --- | --- |
| **Interprocedural PGO / AutoFDO & BOLT Binary Layout** | LLVM `PGO`/`BOLT`, GCC `-fprofile-use` | Requires runtime hardware PMU/instrumentation feedback loops; violates single-pass deterministic AOT compilation unless gated as an explicit opt-in profile artifact. |
| **Speculative Devirtualization & Polymorphic Inline Caches (PICs)** | LLVM `WholeProgramDevirt`, V8/Graal | Zed has no open class inheritance hierarchy; Stage-0 `mix` + closed sum-type `Gamma` dispatch already resolves static call targets. |
| **General Polyhedral Loop Scheduling (Arbitrary Non-Affine / Multi-Statement ILP)** | MLIR `affine` + ISL/Pluto | Relies on integer linear programming (`NP-hard` worst case), violating Zed's strict `O(n log n)` compile-time budget. Zed's declarative 2D wavefront tiling (`wavefront_tiled.rs`) captures 90%+ of practical stencil/DP wins deterministically. |
| **Aggressive C-Pointer TBAA / Alias Speculation & Runtime Overlap Versioning** | LLVM `ScopedNoAliasAA`, GCC `-fstrict-aliasing` | Unnecessary in Zed: pure immutable values never alias mutably, and Perceus uniqueness guarantees disjointness at compile time. |
| **Machine-Level Register Allocation & Post-RA Instruction Scheduling** | LLVM `GreedyRA`/`MachineScheduler`, GCC `IRA`/`LRA` | Handled by Cranelift's `regalloc2` in the Rust compiler and by `zed/backend/{x64_full,arm64_full}/` linear-scan + superopt peepholes in selfhost; duplicating full out-of-order CPU pipeline models in middle-end ZIR yields negative ROI. |
| **Auto-Parallelization of Arbitrary Imperative Pointer Loops** | GCC `graphite`/`autopar`, Polly | Zed expresses parallelism explicitly and deterministically via `ParFold` (`ssa_par_fold.rs`) and `ParFork` (`par_fork_plan.rs`, `ssa_par_fork.rs`) with proved purity/associativity. |

---

## 3. Zed Invariant Vetting Matrix

Every Wave O13 optimization and every Category-2 roadmap item was vetted against all six hard `zedc` invariants:

| Invariant | Verification Criteria | Wave O13 Status |
| --- | --- | --- |
| **`O(n log n)` Compile Budget** | All new lowering passes in `ssa_range_opt.rs` perform bounded `O(1)` producer lookups (depth `<= 2`) per ZIR node — strictly `O(V + E)` total. | **PASS** |
| **Zero Online SMT** | All bitvector equivalences are verified *offline* with Z3 and machine-checked in `verify/lean/ZedVerify.lean` (`--trust=0`); zero solver calls at compile time. | **PASS** |
| **Bit-Exact Determinism** | No hash-iteration nondeterminism, no floating-point reassociation, canonical NaN preserved at boundaries. | **PASS** |
| **`< 1 MB` Stripped AOT ELF** | Zero new runtime symbols added; emitted Cranelift IR is *smaller* than unoptimized lowering (fewer branches and compares). | **PASS** |
| **`@cryptosafe` Constant-Time Isolation** | Range-check fusion (`isub` + `icmp ule`) and branchless `select` (`cmov`/`csel`) eliminate secret-dependent branches; trapping ops (`Div`/`Mod`) are strictly excluded from speculative `select` evaluation. | **PASS** |
| **Zero Live Objects (`live_objects() == 0`)** | All Wave O13 lowering rules operate exclusively on unboxed scalars (`I64`, `F64`, `F32`, `Bool`, `Atom`) with zero heap allocations or RC mutations. | **PASS** |
