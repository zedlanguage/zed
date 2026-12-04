# Zed Implementation Plan DAG

Authoritative plan for Zed's 10 strictly-nested architectural layers (`R0`–`R9`),
viewed live by [`make-no-mistakes`](https://github.com/zedlanguage/make-no-mistakes) on `http://localhost:4317/` and
verified for acyclicity, level monotonicity, status consistency, and
transitive reduction by `cargo run -p xtask -- check-dag`.

Current wave: Wave 12d (5/10 Rings Complete: R0–R4 100% Done! 43/67 Macro Goals, 195/307 Tasks; Ring R5 active [R5-02a & R5-01a 100% Done! R5-01b/codec-trait Done, bin-codecs & text-codecs unlocked! R5-03/ddg-rt-wave Done, ddg-zir-ir active, ddg-static-gen unlocked!] while pipelining off-DAG R0–R3-02h R7 [DRV+CHK+XTASK sealed, ZIR final track active], R3 R3 [T2+T1a+T3+XTASK sealed, T1b final track active], R4 R1 100% SEALED [Round-2 4-seat cross-review active!]; Historical #1077 Audit Backfills 12/12 100% Sealed!)

## Status

### Wave 12d Active — `5/10` Rings (`R0`–`R4` 100% Complete), `42/64` Macro Goals, `191/292` Tasks Done Across All `64/64` Sub-DAGs

- **Rings `R0`–`R3` (`37/63` macro goals) + Ring-`R4` foundations (`R4-01a/gen-ast`, `R4-02a/mu-types`) sealed and pushed (`f483117a2`, `b9cd12ec4` — full 22-crate workspace + `ZED_BENCH_REQUIRE_PMU=1` + `lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean` PASS):**
  - **`R3-03a1` (`fold-rt`, `2d3c1e281`) Done:** canonical balanced-tree and compensated float fold planner/runtime in `crates/zed-opt`.
  - **`R3-03b1` (`cert-schema` + `farkas-cert`, `3f48e2f36`) Done:** self-contained `zed-verify` certificate IR, 3-opcode Farkas/Gomory-Chvatal linear contradiction verifier (zero `zed-domains`/`zed-opt` dep), and machine-checked Lean 4 `--trust=0` soundness proof (`verify/lean/ZedVerify.lean`).
  - **`R3-04` (`share-ana` `cd087ec1e`, `heartbeat` `3f3a3ce1b`, `par-fold` `1f455a10b`) Done:** static thread-escape share analysis, lock-free Chase–Lev + heartbeat promotion scheduler, and canonical-tree parallel reductions in `crates/zed-rt`.
  - **`R3-02b2` (`seq-order`, `scan-comb`, `join-3reg`, `join-codegen`, `eb14d3cbf`) 100% Done:** persistent `WB(3, 2)` `PamSeq`, `O(1)` shared-subtree structural `pmap_struct_diff`, stable-key `Seq` order lattice, prefix scan lowering / combiner synthesis, 3-region binary/n-way PAM joins & range-algebra domains, native Cranelift JIT/AOT lowering.
  - **`R3-03a2` (`laws-28` + `weld-fuse` `f2433d801`) 100% Done:** 28-law deterministic iterative RVSDG algebraic rewrite engine + all-5-builder vertical/horizontal Weld fusion pass emitting `VerifyCert`s and `FusionCert`s.
  - **`R3-03b2` (`law-replay` `7c191813b`, `fuse-check` `71e621eab`, `mutation-audit` `dba44a1a3`) 100% Done:** independent tiny-TCB 28-law replay, Weld fusion equivalence + Perceus RC audit, unified snapshot-free `verify_combined_cert`, and `320` adversarial certificate mutations with `0` false accepts.
  - **`R4-01a/gen-ast` + `R4-02a/mu-types` (`f483117a2`) Done:** full generation/loop AST (`loop [t]`, `initial [with carryForward]`, `frames[-k]`, `while`/`until`/`break`, `*.`, `with bound(n)`) in `zed-syntax` and contractive regular recursive `TypeNode::Mu`/`MuVar` + coinductive semantic subtyping/emptiness in `zed-types`.
  - **Retroactive sealed enhancements (`adf271b1c`, `f76bc43af`, `246b03ab4`, `1cfa07225`) Done:** Witness Catalog Entry 10 GF(2) bit-swizzle + `is_affine` guard, `zed-benchkit` `black_box`/`keep` + `ThroughputReport`, opt-in `Severity::Remark` (`--remarks`/`--deny-warnings`), per-function CLIF/`vcode` inspection (`zedc inspect`), and finite `BilinearCert` / Ozaki II / complexity-floor design updates.
- **Active code-creation frontier (on-DAG, Ring `R5` Wave 12c):**
  - **Ring `R4` 100% COMPLETE (`R4-01a` `22046a2a6`, `R4-02a` `492e32d4c`, `R4-01b` `8264ce536`, `R4-02b` sealed — `5/10` Rings `R0`–`R4`, `41/63` macro goals, `185/287` tasks Done!):** generations, loops, `::frames` windows, `.patch`/`.splice`, wavefront skewing, `mu`-types, structural termination + tiny-TCB `TerminationCert`, whole-loop/TRMC/`REFCOUNT_FRAME` Perceus reuse, zero-alloc intrusive `DropQueue`, recursive deforestation/TRMC/stream fusion + tiny-TCB `RecFuseCert`, and the full `R4` corpus + 100k-node constant-stack `.fold` + `#31` tiny typechecker self-hosting canary are all sealed!
  - **Ring `R5` active (`43/64` macro goals, `194/292` tasks Done: `R5-02a` 100% Done [`zset`, `delay-op` `714823a96`, `stream-fuse` `4d391b103`]; `R5-01a` 100% Done [`port-types` `53002740a`, `resilience` `b674c38ac`, `net-proc` `d75f68b9c`, `test-doubles` `c6dc9241b`, `port-audit` + DDG `F-20` sealed] — unlocking `R5-01b` codecs!; `R5-03/ddg-rt-wave` `dd651c686` Done!):** signed integer-weight Z-set deltas, DBSP `Z^-1` delay & wave epoch scheduler, verified push-pull stream fusion, capability ports, store/resilience combinators + `O(1)` persistent AVL snapshot `StoreTxn`, sandboxed fs/net/proc/Threefish/log hosts, deterministic test doubles + `ZEDRLOG3` wave-boundary replay, and `d`-D hyperplane wavefronts / scoped Naiad cycles.
- **Active background cross-review & regression backfills (off-DAG, never blocking forward code creation):**
  - **`R0–R3-02h` Round-6 `3/3` sealed (`R6-CONV-ZIR` `30b66c17a`, `R6-CONV-DRV` `91cafdb37`, `R6-CONV-CHK` `de0f95fe6`); Round-7 4-reviewer convergence audit adjudicated (`META7.md`), `R7-CONV-DRV` (`338c9b231`) & `R7-CONV-CHK` sealed, `R7-CONV-ZIR` & `R7-CONV-XTASK` queued behind `R4-R1-T6a`.**
  - **`R3` Round-2 `3/3` + `R3R2-20` sealed (`3cf3a5238`, `d8e0ef4a3`, `087dc5d87`, `de0f95fe6`); Round-3 4-reviewer convergence audit running at `de0f95fe6`.**
  - **`R4` Round-1 multi-reviewer cross-review (`5/7` tracks sealed: `T3b`, `T1`, `T2`, `T5a`, `T3a`; `T4` active, `T5b`/`T6` queued next):** running concurrently with Ring `R5` code creation (N-1 pipelining).
  - **Audit Regression Backfills (`12/12` 100% Sealed: `BF-1`..`BF-4-A311`):** all `121` historical audit regression test & hardware-PMU scaling gaps closed under Standing Rule `#1077`!

## How to read it

- `Level` is the exact longest-path depth from a root (`0` for items with `none`).
- `Needs` lists only direct, irredundant code-creation prerequisites (strict transitive reduction, iterated to fixpoint) and never skips intermediate rings (`ring_index(B) <= ring_index(A) + 1` — funnel any cross-ring dependency into a natural upper-bound closing task in `ring(A) + 1` and remove transitively implied direct edges).
- Item IDs carry their nested architectural layer ring (`R0`–`R9`); every outer layer strictly nests all inner layers without invalidating them.
- `## Module sub-DAGs` lists internal Rust module dependency sub-DAGs inside macro items (`Parent` must match an item ID above; intra-parent `Needs` use the same transitive-reduction and status rules).
- **Off-DAG Pipelined Cross-Review & Retroactive Re-Verification:** Multi-reviewer cross-review runs **off-DAG, pipelined one ring behind active code creation** — it is intentionally excluded from `## Items by level` and `## Module sub-DAGs` so auditing and back-patching never stall forward DAG tasks. Instead, every cross-review round and retroactive back-patch wave is tracked explicitly in `## Pipelined Cross-Review (Off-DAG)` below, independently verified on its own merits against source, `design/`, and `RUST_STANDARDS.md`, and required to pass all downstream workspace tests, `>= 95%` R/F/L `llvm-cov`, 4-way differential parity, and `1x`-vs-`8x` hardware-PMU scaling benchmarks whenever a back-patch lands.
- Title prefixes indicate live status in this authoritative plan:
  - `Done:` — verified, committed, and pushed.
  - `Verified:` — passed verification and queued for batched wave commit (no active owner).
  - `Verifying [worker]:` — implementation complete and currently under active verification.
  - `Active [worker]:` — currently being built or repaired by that worker.
  - `Blocked [reason]:` — held on an explicit blocker.
  - `Waiting:` / `Deferred:` — intentionally deferred.
  - *(no prefix)* — scheduled (`Ready` automatically once every prerequisite is `Done:`).
- Every milestone must pass `cargo run -p xtask -- check`, `>= 90–95%` coverage, and strict `1x` vs `8x` scaling (`<= 9.0x` goal, `< 10.5x` hard limit) via `zed-benchkit` before being marked `Done:`.

## Rings

| Ring | Title |
|---|---|
| R0 | Foundation & Kernel |
| R1 | Core Pure Language & Native JIT/AOT |
| R2 | Data Modeling, Match & Modules |
| R3 | Collections, Joins & Multicore Parallelism |
| R4 | Generations, Loops, Recursion & Reuse |
| R5 | Streams, Waves, Ports & DBSP |
| R6 | Facets, Units, Linear Algebra & Proofs |
| R7 | Staging, E-Graph, SIMD & C FFI |
| R8 | Self-Hosting Bootstrap |
| R9 | Tooling, Extra Targets & Ecosystem |

## Items by level

| Level | Id | Title | Size | Hard | Needs | Files |
|---|---|---|---|---|---|---|
| 0 | R0-01 | Done: Clean 5-layer strictly acyclic 21-crate workspace DAG, LLD config, strict lints, zed-benchkit, and xtask | M | no | none | `Cargo.toml`, `.cargo/config.toml`, `clippy.toml`, `crates/zed-benchkit`, `crates/xtask` |
| 1 | R0-02 | Done: Public RUST_STANDARDS.md, README.md, authoritative R0-R9 docs/plan_dag.md, and standalone tools/dagview | S | no | R0-01 | `RUST_STANDARDS.md`, `README.md`, `docs/plan_dag.md`, `tools/dagview/` |
| 2 | R0-03 | Done: zed-span and zed-diag SourceMap, O(1) block-indexed LineIndex, DiagDoc, verified repairs, plain/ANSI/JSON renderers | M | no | R0-02 | `crates/zed-span`, `crates/zed-diag` |
| 2 | R0-04 | Done: zed-intern and zed-hash arena interner, O(L) SymSpell index, dense SymMap/SymSet, framed BLAKE3 digests | M | no | R0-02 | `crates/zed-intern`, `crates/zed-hash` |
| 2 | R0-05 | Done: zed-num exact Int/Rat, canonical f64/f32/f16/bf16, double-double pow, and refusal-safe CRT | M | no | R0-02 | `crates/zed-num` |
| 2 | R0-06 | Done: zed-syntax PEG grammar verifier, 31-program corpus harness, modular lexer/Pratt parser, round-trip formatter | L | no | R0-02 | `crates/zed-syntax`, `zed/grammar/`, `zed/corpus/` |
| 2 | R0-07 | Done: zed-kernel 7-generator lazy evaluator (fam, reindex, discard, fold, fix, gen, port) and G1-G10 laws | L | yes | R0-02 | `crates/zed-kernel` |
| 2 | R0-08 | Done: zed-ds shared Layer-0 DRY arenas, bitsets, union-find, Tarjan SCC, Bourdoncle WTO, dominators, and radix sort | M | no | R0-02 | `crates/zed-ds` |
| 2 | R1-03a | Done: zed-rt standalone <1 MB native runtime core: precise RC heap, rope strings, tuples, atoms, closures, and guarded stack | L | yes | R0-02 | `crates/zed-rt` |
| 3 | R1-01 | Done: zed-syntax full R1 expression, pattern, type, and error-recovery syntax polish | S | no | R0-03, R0-04, R0-06 | `crates/zed-syntax` |
| 3 | R1-02a | Done: zed-domains exact unbounded intervals (int and IEEE totalOrder floats), congruences, finite sets, and Bourdoncle WTO solver | L | yes | R0-05, R0-08 | `crates/zed-domains` |
| 3 | R1-03b | Done: zed-rt deterministic R1 capability ports (stdio, files, clocks), main resource limits, and replay log | M | yes | R1-03a | `crates/zed-rt` |
| 3 | R1-06a | Done: zed-zir canonical RVSDG nodes/regions, alpha-invariant BLAKE3 content addressing, and structural validator | L | yes | R0-03, R0-04, R0-05, R0-07, R0-08 | `crates/zed-zir` |
| 4 | R1-02b | Done: zed-domains tractable O(n log n) relational core: difference constraints, UTVPI, and acyclic linear systems with structural refusal | L | yes | R1-02a | `crates/zed-domains` |
| 4 | R1-05 | Done: zed-resolve lexical scopes, shadowing, unit/import resolution, and acyclic dependency graph | M | no | R0-08, R1-01 | `crates/zed-resolve` |
| 5 | R1-04 | Done: zed-types set-theoretic type arena, semantic subtyping, emptiness checking, and canonical type printing | L | yes | R0-03, R0-04, R1-02b | `crates/zed-types` |
| 6 | R1-06b | Done: zed-zir Perceus borrow inference and exact RC insertion/drop memory planner | L | yes | R1-04, R1-06a | `crates/zed-zir` |
| 6 | R1-07a | Done: zed-check local bidirectional R1 type checker, occurrence narrowing, failure-atom bubbling (else #atom -> d), and verified repairs | L | yes | R1-04, R1-05 | `crates/zed-check` |
| 7 | R1-07b | Done: zed-check R1 AST-to-ZIR elaboration and kernel oracle translation | M | yes | R1-06b, R1-07a | `crates/zed-check` |
| 8 | R1-07c | Done: Interleaved Check/PE compilation DAG foundation: barrier-aware zed-check cone entry points, zed-stage CompileDag scheduler, and R1 pure constant/call PE | M | yes | R1-07b | `crates/zed-check`, `crates/zed-stage` |
| 8 | R1-08a | Done: zed-codegen SSA Cranelift JIT backend lowering typed ZIR functions and closures to native machine code | L | yes | R1-03b, R1-07b | `crates/zed-codegen` |
| 9 | R1-08b | Done: zed-codegen AOT ELF/DWARF5 object emission and LLD standalone native executable linking | L | yes | R1-08a | `crates/zed-codegen` |
| 10 | R1-09 | Done: End-to-end R1 milestone: DAG-driven zedc run/build/fmt/test/replay with permanent differential oracle (JIT == AOT == kernel) and scaling checks | M | no | R1-07c, R1-08b | `crates/zed-driver`, `crates/zedc` |
| 11 | R2-01 | Done: R2 structural structs, width subtyping, record updates (with), UFCS methods, infix calls, and overloads | L | yes | R1-09 | `crates/zed-syntax`, `crates/zed-types`, `crates/zed-check` |
| 11 | R2-03 | Done: R2 units/modules, acyclic imports, capability grants, and @hash pinning (zed.pins) | M | no | R1-09 | `crates/zed-resolve`, `crates/zed-driver`, `crates/zedc` |
| 12 | R2-02 | Done: R2 algebraic unions, exhaustive match with set-theoretic narrowing, and redundancy diagnostics | M | yes | R2-01 | `crates/zed-types`, `crates/zed-check`, `crates/zed-rt`, `crates/zed-codegen`, `crates/zed-driver`, `crates/zed-stage` |
| 13 | R2-04 | Done: R2 prelude standard library written in Zed and contified tail-call lambdas | M | no | R2-02, R2-03 | `zed/prelude/`, `crates/zed-resolve`, `crates/zed-driver`, `crates/zed-zir`, `crates/zed-codegen` |
| 14 | R3-01 | Done: R3 flat persistent vectors, ropes, Map(K,V), Set(T), ranges, Utf8String, and Bytes | L | yes | R2-04 | `crates/zed-types`, `crates/zed-zir`, `crates/zed-check`, `crates/zed-kernel`, `crates/zed-rt`, `crates/zed-codegen`, `crates/zed-driver`, `crates/zed-stage` |
| 15 | R3-02a | Done: R3 keypath provenance, remap law, grouping, and witness catalog | L | yes | R3-01 | `crates/zed-kernel`, `crates/zed-domains`, `crates/zed-check`, `crates/zed-zir` |
| 16 | R3-02b1 | Done: R3 persistent weight-balanced augmented trees (PAM) with monoid summary tags in zed-rt | M | yes | R3-02a | `crates/zed-rt` |
| 17 | R3-02h | Done: R3 sealed-layer soundness, Layer-0 hardening, Perceus+ RC restitution, and canonical-source agent diagnostics/CLI | L | yes | R3-02b1 | `crates/zed-check`, `crates/zed-types`, `crates/zed-stage`, `crates/zed-zir`, `crates/zed-codegen`, `crates/zed-diag`, `crates/zed-driver`, `crates/zedc`, `crates/zed-ds`, `crates/zed-intern`, `crates/zed-num`, `crates/zed-span`, `crates/zed-benchkit`, `crates/zed-rt` |
| 18 | R3-02b2 | Done: R3 ordered sequences, prefix scans, and 3-region relational joins | L | yes | R3-02h | `crates/zed-check`, `crates/zed-rt`, `crates/zed-codegen`, `crates/zed-driver` |
| 18 | R3-03a1 | Done: R3 canonical balanced-tree reductions and compensated float fold planner/runtime in zed-opt | M | yes | R3-02h | `crates/zed-opt` |
| 18 | R3-03b1 | Done: zed-verify self-contained certificate schema, 3-opcode Farkas/Gomory-Chvatal verifier (zero zed-domains/zed-opt dep), and Lean 4 --trust=0 scaffold | M | yes | R3-02h | `crates/zed-verify`, `verify/lean/` |
| 19 | R3-03a2 | Done: R3 28 algebraic rewrite laws over RVSDG with certificates and Weld builder loop/map-filter-fold fusion | L | yes | R3-02b2, R3-03a1 | `crates/zed-opt`, `crates/zed-zir`, `crates/zed-codegen` |
| 19 | R3-04 | Done: zed-rt heartbeat work-stealing parallel scheduler, share-analyzed atomic/non-atomic RC, and bit-identical parallel float folds | L | yes | R3-03a1 | `crates/zed-rt`, `crates/zed-zir`, `crates/zed-codegen` |
| 20 | R3-03b2 | Done: zed-verify independent 28-law replay, Weld fusion equivalence checker, and adversarial certificate mutation audit | L | yes | R3-03a2, R3-03b1 | `crates/zed-verify` |
| 21 | R4-01a | Done: R4 acyclic DAG generations and loops (initial w::frames[-1], for/while/until) with U_k break checkpoints | L | yes | R3-03b2, R3-04 | `crates/zed-syntax`, `crates/zed-check`, `crates/zed-zir` |
| 21 | R4-02a | Done: R4 recursive functions, mu-types, and structural termination admission and descent checks | L | yes | R3-03b2, R3-04 | `crates/zed-types`, `crates/zed-check`, `crates/zed-verify` |
| 22 | R4-01b | Done: R4 generation history windows, patch/splice, and parallel sequence updates | M | yes | R4-01a | `crates/zed-zir`, `crates/zed-rt`, `crates/zed-codegen` |
| 22 | R4-02b | Done: R4 Perceus in-place reuse specialization, Value-Hole TRMC, Frame Callables, intrusive DropQueue, and recursive container fusion | L | yes | R4-01a, R4-02a | `crates/zed-zir`, `crates/zed-opt`, `crates/zed-rt` |
| 23 | R5-01a | Done: R5 capability-based Ports (stdio, fs, clock, process, net, structured logging) and deterministic test doubles | M | no | R4-01b, R4-02b | `crates/zed-rt`, `crates/zed-driver` |
| 23 | R5-02a | Done: R5 ordered streams, waves, push-pull fusion, and DBSP incremental delta operators | L | yes | R4-01b, R4-02b | `crates/zed-zir`, `crates/zed-opt`, `crates/zed-rt` |
| 24 | R5-01b | Active: R5 lossless binary and text codecs with verified round-trip decoders | M | no | R5-01a | `zed/prelude/`, `crates/zed-rt` |
| 24 | R5-03 | Active: R5 Three-Tier Algebraic DDG Stratification Generalization (R0-R5 Tier 1-3 fail-closed soundness, dynamic patch/splice, d-D hyperplane wavefronts, scoped Naiad cycles, ZIR VersionRank, tiny-TCB TraceOrderCert, and Lean 4 --trust=0 proof) | L | yes | R5-02a | `crates/zed-check`, `crates/zed-zir`, `crates/zed-verify`, `crates/zed-rt`, `verify/lean/ZedVerify.lean`, `crates/zed-driver` |
| 25 | R5-02b | R5 @memoized fact-address cache, dirty-cone recomputation, and all 27 core corpus + 20 Power Gallery programs passing (verified under TraceOrderCert) | L | yes | R5-01b, R5-03 | `crates/zed-rt`, `crates/zed-driver`, `zed/corpus/` |
| 26 | R6-01a | R6 physical units of measure with lossless rescaling, affine/log, and user facets | M | no | R5-02b | `crates/zed-domains`, `crates/zed-types`, `crates/zed-check` |
| 27 | R6-01b | R6 taint, capability, ordering, inexact-arithmetic safety facets, and opt-in precision-tradeoff, quantization, and integerization annotations (strict IEEE fp64 default) | M | yes | R6-01a | `crates/zed-types`, `crates/zed-check` |
| 27 | R6-02a | R6 number and linear algebra facets, tensor shapes, and structured matrices | M | yes | R6-01a | `crates/zed-domains`, `crates/zed-check`, `crates/zed-codegen` |
| 28 | R6-02b | R6 symbolic differentiation and reverse/forward-mode automatic differentiation | M | yes | R6-02a | `crates/zed-zir`, `crates/zed-opt`, `crates/zed-check` |
| 29 | R6-03 | R6 @ensure/@invariant discharge ladder, FPTaylor static error-bound proofs, shipped zed.proof --replay-only, @erased ghost fields, and sealed zed-verify proof kernel | L | yes | R6-01b, R6-02b | `crates/zed-verify`, `crates/zed-check` |
| 30 | R7-00 | Cross-compiler optimization and lowering survey (LLVM, GCC, MLIR, Cranelift): map passes made trivial by Zed static proofs and design optimal phase-ordering and pure-Zed backend strategy | M | yes | R6-03 | `crates/zed-opt`, `crates/zed-codegen` |
| 30 | R7-01 | R7 zed-stage direct memoized partial evaluation (mix / Futamura projection with explicit W/M limits) and proof-backed zedc rewrite --verify-equiv | L | yes | R6-03 | `crates/zed-stage`, `crates/zed-driver` |
| 30 | R7-03a | R7 symmetric O(N) DAG-preserving C FFI, Sealed Object Boundary, native-bundle DT_NEEDED audit, and target variants | M | yes | R6-03 | `crates/zed-codegen`, `crates/zed-rt` |
| 31 | R7-02a | R7 zed-opt congruence-closure equality-saturation e-graph emitting zed-verify certificates | L | yes | R7-00 | `crates/zed-opt`, `crates/zed-verify` |
| 32 | R7-02b | R7 Dual-Strategy Lowering, CPU SIMD vectorization, opt-in quantization/fast-approx lowering, and cost-driven multicore/GPU placement solver | L | yes | R7-02a | `crates/zed-opt`, `crates/zed-codegen` |
| 33 | R7-03b | R7 embedded PEG user grammars, persistent stores, and algebraic theories (all 31 corpus programs passing) | L | yes | R7-01, R7-02b, R7-03a | `crates/zed-syntax`, `crates/zed-stage`, `zed/corpus/` |
| 34 | R8-00 | R8 libzed bootstrap standard-library core: study all Rust zedc crates to inventory required non-prelude stdlib modules and author core libzed (data structures, graphs, exact math, hashing, UTF-8/span/intern, diag, codecs, CLI, capability I/O) needed to bootstrap zedc | L | yes | R7-03b | `libzed/` |
| 35 | R8-01 | R8 core modular compiler crates reimplemented in Zed atop libzed bootstrap core (direct 1-to-1 port from Zed-esque Rust) | L | yes | R8-00 | `zed/`, `libzed/` |
| 36 | R8-02 | R8 self-hosting bootstrap milestone: hermetic stage1 -> stage2 -> stage3 fixpoint, exact Rust-zedc vs self-compiled-zedc equivalence proof, 1-to-16 core compilation-time scaling benchmark, TCB reports, and post-link TCB machine-code verification | L | yes | R8-01 | `crates/zedc`, `zed/` |
| 37 | R9-00 | R9 post-bootstrap libzed push-down: audit self-hosted zedc for generally useful reusable subsystems, extract them down into libzed atop the bootstrap core to shrink zedc and enrich the standard library, and re-verify bootstrap equivalence and 1-to-16 core scaling | L | yes | R8-02 | `libzed/`, `zed/compiler/` |
| 38 | R9-01a | R9 incremental LSP server, Patchable UnitImages + Prelinked-Host Fast Dev Link, Agent JSON API, and zed-evals corpus harness | M | no | R9-00 | `zed/` |
| 38 | R9-02a | R9 WebAssembly (WasmGC/WASI, SIMD128 i4/t1_58 LUTs) and FPU-less MCU/HDL Fixed(m, n) auto-integerization/CORDIC compilation backend | M | no | R9-00 | `zed/` |
| 38 | R9-02b | R9 MLIR/LLVM optimizing backend and GPU/distributed execution targets | L | yes | R9-00 | `zed/` |
| 39 | R9-01b | R9 interactive REPL/script runner, zedc doc, and live sketchbook/debugger | M | no | R9-01a | `zed/` |
| 39 | R9-02c | R9 Ring-2 ecosystem libraries, pure-Zed native lowering, and flagship real-world applications | L | yes | R9-02b | `zed/`, `libzed/` |
| 40 | R9-01c | R9 interactive breadth-first user documentation site: showcase overview, topic/sub-topic treeview, live in-place editable Wasm examples with real-time outputs and guided experiments, multi-level Map colspan table visualizers, and graphical visualizers | L | no | R9-01b, R9-02a | `docs/site/`, `zed/tooling/docs_site.zed` |

## Module sub-DAGs

| Parent | Id | Title | Needs | Files |
|---|---|---|---|---|
| R0-01 | ws-layout | Done: 5-layer workspace manifest, LLD linker config, and strict clippy/rust lint policy | none | `Cargo.toml`, `.cargo/config.toml`, `clippy.toml` |
| R0-01 | crate-stubs | Done: Acyclic crate manifests and safe-Rust entry skeletons across Layers 0 to 4 | ws-layout | `crates/*/Cargo.toml`, `crates/*/src/lib.rs` |
| R0-01 | benchkit | Done: Multi-point retired-instruction and heap-byte 1x-vs-8x scaling harness | crate-stubs | `crates/zed-benchkit/src/lib.rs` |
| R0-01 | xtask-cli | Done: Workspace DAG checker, hygiene scanner, coverage runner, and plan validator | benchkit | `crates/xtask/src/main.rs`, `crates/xtask/src/plan_dag.rs` |
| R0-02 | standards | Done: Public Rust engineering rules, crate layering invariants, and project README | none | `RUST_STANDARDS.md`, `README.md` |
| R0-02 | plan-doc | Done: Authoritative R0-R9 implementation plan DAG and ring definitions | standards | `docs/plan_dag.md` |
| R0-02 | dag-viewer | Done: Standalone live DAG viewer integration and repository pointer | plan-doc | `tools/dagview/README.md` |
| R0-03 | span | Done: Copy FileId, BytePos, Span, LineCol, and SpanError handles | none | `crates/zed-span/src/lib.rs` |
| R0-03 | line-index | Done: O(1) 64-byte block-indexed LineIndex and UTF-8 boundaries | span | `crates/zed-span/src/line_index.rs` |
| R0-03 | source | Done: Immutable SourceFile and SourceMap registry | line-index | `crates/zed-span/src/source.rs` |
| R0-03 | repair | Done: Verified TextEdit, RepairOption, and Repair menus | span | `crates/zed-diag/src/repair.rs` |
| R0-03 | model | Done: Pure immutable DiagDoc, DiagBag, Severity, and labels | repair | `crates/zed-diag/src/model.rs` |
| R0-03 | render-text | Done: Deterministic plain and ANSI diagnostic renderers | source, model | `crates/zed-diag/src/render_text.rs` |
| R0-03 | render-json | Done: Structured JSON diagnostic and repair renderer | source, model | `crates/zed-diag/src/render_json.rs` |
| R0-04 | interner | Done: Contiguous UTF-8 arena StringInterner and Copy SymId | none | `crates/zed-intern/src/interner.rs`, `crates/zed-intern/src/error.rs` |
| R0-04 | sym-tables | Done: Dense O(1) SymMap and bitset SymSet side-tables | interner | `crates/zed-intern/src/sym_map.rs`, `crates/zed-intern/src/sym_set.rs` |
| R0-04 | rolling | Done: Case-folded rolling prefix hashes and OSA edit distance | none | `crates/zed-intern/src/rolling.rs` |
| R0-04 | spelling | Done: O(L) SymSpell deletion-neighborhood typo index | sym-tables, rolling | `crates/zed-intern/src/spelling/mod.rs` |
| R0-04 | domain | Done: Typed Domain tags and Digest parsing errors | none | `crates/zed-hash/src/domain.rs`, `crates/zed-hash/src/error.rs` |
| R0-04 | digest | Done: 32-byte Digest and typed ContentAddress | domain | `crates/zed-hash/src/digest.rs` |
| R0-04 | hasher | Done: Domain-separated length-framed BLAKE3 FramedHasher | digest | `crates/zed-hash/src/hasher.rs` |
| R0-04 | det-map | Done: Fixed-seed DetHasher, SplitMix64, and FastHashMap | none | `crates/zed-hash/src/det.rs`, `crates/zed-hash/src/util.rs` |
| R0-05 | int | Done: Exact unbounded Int with inline i64 fast path | none | `crates/zed-num/src/int.rs`, `crates/zed-num/src/int/convert.rs` |
| R0-05 | arith | Done: Exact gcd, lcm, egcd, roots, and refusal-safe CRT | int | `crates/zed-num/src/arith.rs` |
| R0-05 | float | Done: Canonical totalOrder CanonF64 and CanonF32 wrappers | int | `crates/zed-num/src/float.rs` |
| R0-05 | pow | Done: Double-double exact f64 ^ Int exponentiation | float | `crates/zed-num/src/float/pow.rs` |
| R0-05 | float16 | Done: Canonical IEEE binary16 and bfloat16 types | float | `crates/zed-num/src/float16.rs` |
| R0-05 | rat | Done: Canonical reduced exact rational Rat | arith, float16 | `crates/zed-num/src/rat.rs` |
| R0-05 | rat-sort | Done: Exact cross-type numeric ordering and sorting | rat | `crates/zed-num/src/rat/sort.rs` |
| R0-06 | token | Done: TokenKind, Keyword, FloatSuffix, and SyntaxError | none | `crates/zed-syntax/src/token.rs`, `crates/zed-syntax/src/error.rs` |
| R0-06 | lexer | Done: Modular lexer and literal scanner with recovery | token | `crates/zed-syntax/src/lexer/mod.rs`, `crates/zed-syntax/src/lexer/literal.rs` |
| R0-06 | ast | Done: Flat-arena AstArena with Copy ExprId, PatId, TypeId | token | `crates/zed-syntax/src/ast/mod.rs` |
| R0-06 | parser | Done: Pratt expression and recursive-descent parser | lexer, ast | `crates/zed-syntax/src/parser/mod.rs` |
| R0-06 | format | Done: Minimal-parentheses round-trip AST formatter | ast | `crates/zed-syntax/src/format/mod.rs` |
| R0-06 | peg | Done: PEG grammar parser, compiler, engine, and verifier | none | `crates/zed-syntax/src/peg/mod.rs` |
| R0-06 | diag | Done: Structured syntax diagnostics and verified repairs | token | `crates/zed-syntax/src/diag.rs` |
| R0-06 | corpus | Done: 31-program corpus manifest and round-trip harness | parser, format, peg, diag | `crates/zed-syntax/src/corpus.rs` |
| R0-07 | error | Done: BuiltinAtoms and typed KernelError | none | `crates/zed-kernel/src/error.rs` |
| R0-07 | value | Done: Canonical Value, IEEE totalOrder, and failure atom merge | error | `crates/zed-kernel/src/value.rs` |
| R0-07 | term | Done: Flat TermArena and 7-generator AST (Fam..Port) | value | `crates/zed-kernel/src/term.rs` |
| R0-07 | port | Done: PortHost, MemoryPorts, and pure-region guards | value | `crates/zed-kernel/src/port.rs` |
| R0-07 | prim | Done: Scalar primitive operations and exact powers | term | `crates/zed-kernel/src/prim.rs` |
| R0-07 | reduce | Done: Canonical balanced-tree folds and compensated float sums | prim | `crates/zed-kernel/src/reduce.rs` |
| R0-07 | analysis | Done: Free-variable, pattern binding, and eager port analysis | term, port | `crates/zed-kernel/src/analysis.rs` |
| R0-07 | family | Done: Demand-driven FamilyArena, discard, fold, and streams | term | `crates/zed-kernel/src/family.rs`, `crates/zed-kernel/src/family_demand.rs` |
| R0-07 | eval | Done: Explicit-frame iterative evaluator, Fix schedules, and Gen | analysis, family, reduce | `crates/zed-kernel/src/eval.rs`, `crates/zed-kernel/src/fix.rs` |
| R0-08 | id | Done: Copy u32 Id trait and NodeId handle | none | `crates/zed-ds/src/id.rs` |
| R0-08 | arena | Done: Flat owning Arena<Id, T> and DenseMap<Id, V> | id | `crates/zed-ds/src/arena.rs` |
| R0-08 | bitset | Done: Word-parallel u64 BitSet with ascending BitSetOnes | id | `crates/zed-ds/src/bitset.rs` |
| R0-08 | union-find | Done: Path-halving union-by-rank UnionFind | id | `crates/zed-ds/src/union_find.rs` |
| R0-08 | graph | Done: CSR DiGraph, Kahn topo_sort, and cycle witness | id | `crates/zed-ds/src/graph.rs` |
| R0-08 | radix | Done: Stable O(n) in-place LSD radix sort (u32/u64) | none | `crates/zed-ds/src/radix.rs` |
| R0-08 | scc | Done: Iterative stack-safe Tarjan SCC decomposition | graph | `crates/zed-ds/src/scc.rs` |
| R0-08 | wto | Done: Iterative Bourdoncle Fig. 4 weak topological order | graph | `crates/zed-ds/src/wto.rs` |
| R0-08 | dom | Done: Cooper-Harvey-Kennedy dominators, Euler O(1), and frontiers | graph | `crates/zed-ds/src/dom.rs` |
| R0-08 | lib | Done: Public zed-ds API, DsError, and 7 scaling checks | arena, bitset, union-find, radix, scc, wto, dom | `crates/zed-ds/src/lib.rs`, `crates/zed-ds/tests/scaling.rs` |
| R1-03a | word | Done: 16-byte #[repr(C)] tagged Word ABI and scalar ops | none | `crates/zed-rt/src/word.rs` |
| R1-03a | heap | Done: Single-allocation RC heap, iterative drop, and Perceus reuse | word | `crates/zed-rt/src/heap.rs`, `crates/zed-rt/src/heap_raw.rs` |
| R1-03a | rope | Done: AVL-balanced immutable UTF-8 rope strings | heap | `crates/zed-rt/src/rope.rs`, `crates/zed-rt/src/rope_balance.rs` |
| R1-03a | objects | Done: Tuples, arrays, boxed ints, atoms, and closures | heap | `crates/zed-rt/src/objects.rs` |
| R1-03a | stack | Done: Explicit StackGuard and per-execution RtContext | heap | `crates/zed-rt/src/stack.rs` |
| R1-03a | abi | Done: Unmangled extern C zed_rt_* entrypoints and scaling checks | rope, objects, stack | `crates/zed-rt/src/abi.rs`, `crates/zed-rt/src/abi_objects.rs` |
| R1-01 | squirrel-lr | Done: Bounded Squirrel LR memoization in PEG engine and verifier | none | `crates/zed-syntax/src/peg/engine.rs`, `crates/zed-syntax/src/peg/verify.rs` |
| R1-01 | expr-polish | Done: R1 expressions, else-arms, and call argument polish | none | `crates/zed-syntax/src/parser/expr.rs`, `crates/zed-syntax/src/parser/expr_primary.rs` |
| R1-01 | pat-ty | Done: R1 pattern and type expression recovery polish | none | `crates/zed-syntax/src/parser/pat.rs`, `crates/zed-syntax/src/parser/ty.rs` |
| R1-01 | decl-stmt | Done: R1 declaration and block statement recovery | expr-polish, pat-ty | `crates/zed-syntax/src/parser/decl.rs`, `crates/zed-syntax/src/parser/stmt.rs` |
| R1-01 | diag-repairs | Done: Structured syntax repair menus and corpus regression suite | squirrel-lr, decl-stmt | `crates/zed-syntax/src/diag.rs`, `crates/zed-syntax/src/corpus.rs` |
| R1-02a | bound | Done: Exact unbounded Int and totalOrder Float interval endpoints | none | `crates/zed-domains/src/bound.rs` |
| R1-02a | interval | Done: IntInterval and IEEE totalOrder FloatInterval lattice ops | bound | `crates/zed-domains/src/interval.rs`, `crates/zed-domains/src/float_interval.rs` |
| R1-02a | congruence | Done: Exact modulus-residue Congruence lattice and CRT meet | bound | `crates/zed-domains/src/congruence.rs` |
| R1-02a | finite-set | Done: Bounded canonical FiniteSet domain for atoms and small enums | bound | `crates/zed-domains/src/finite_set.rs` |
| R1-02a | product | Done: Granger reduced product across interval, congruence, and sets | interval, congruence, finite-set | `crates/zed-domains/src/product.rs` |
| R1-02a | wto-solver | Done: Bourdoncle WTO chaotic fixpoint solver using zed-ds | product | `crates/zed-domains/src/wto_solver.rs` |
| R1-02b | refusal | Done: Structural refusal classifier for intractable relational systems | none | `crates/zed-domains/src/refusal.rs` |
| R1-02b | constraint | Done: Canonical linear, difference, and UTVPI constraint IR | none | `crates/zed-domains/src/constraint.rs` |
| R1-02b | diff-graph | Done: Sparse difference-constraint graph and shortest-path feasibility | constraint, refusal | `crates/zed-domains/src/diff_graph.rs` |
| R1-02b | utvpi | Done: Doubled-variable O(n log n) UTVPI closure and tightening | diff-graph | `crates/zed-domains/src/utvpi.rs` |
| R1-02b | acyclic-lin | Done: Acyclic linear substitution solver over exact Rat | constraint, refusal | `crates/zed-domains/src/acyclic_lin.rs` |
| R1-02b | preimage | Done: Backward preimage narrowing over relational constraints | utvpi, acyclic-lin | `crates/zed-domains/src/preimage.rs` |
| R1-03b | port-cap | Done: Capability token descriptors for stdio, fs, and clocks | none | `crates/zed-rt/src/port_cap.rs` |
| R1-03b | limits | Done: Main resource budget counters (memory, steps, file handles) | none | `crates/zed-rt/src/limits.rs` |
| R1-03b | stdio-fs | Done: Deterministic buffered stdio, file, clock port hosts, and C ABI | port-cap, limits | `crates/zed-rt/src/ports.rs`, `crates/zed-rt/src/abi_ports.rs` |
| R1-03b | replay-log | Done: Deterministic binary event recorder and offline replay driver | stdio-fs | `crates/zed-rt/src/replay_codec.rs`, `crates/zed-rt/src/replay.rs` |
| R1-06a | ir | Done: Flat ZirModule arena, RegionId, NodeId, RVSDG ops, and EdgeFacts | none | `crates/zed-zir/src/ir.rs`, `crates/zed-zir/src/facts.rs` |
| R1-06a | builder | Done: Scoped RVSDG region builder with structured control flow | ir | `crates/zed-zir/src/builder.rs` |
| R1-06a | validate | Done: Iterative acyclicity, port arity, and Euler dominance validator | ir | `crates/zed-zir/src/validate.rs`, `crates/zed-zir/src/validate_arity.rs` |
| R1-06a | hash | Done: Alpha-invariant canonical BLAKE3 content addressing | validate | `crates/zed-zir/src/hash.rs`, `crates/zed-zir/src/hash_region.rs` |
| R1-06a | pretty | Done: Lossless round-trip S-expression text and binary ZIR codecs | hash | `crates/zed-zir/src/codec_text.rs`, `crates/zed-zir/src/codec_bin.rs`, `crates/zed-zir/src/pretty.rs` |
| R1-04 | carrier | Done: Wide CarrierMask bitset and scalar/heap RC classification | none | `crates/zed-types/src/carrier.rs` |
| R1-04 | arena | Done: Hash-consed TypeArena, Copy TypeId, and canonical TypeNode | carrier | `crates/zed-types/src/arena.rs`, `crates/zed-types/src/arena_ops.rs`, `crates/zed-types/src/int_set.rs`, `crates/zed-types/src/float_domain.rs` |
| R1-04 | dnf | Done: Canonical union, intersection, and complement DNF normalizer | arena | `crates/zed-types/src/dnf.rs`, `crates/zed-types/src/dnf_scalar.rs`, `crates/zed-types/src/dnf_atom.rs`, `crates/zed-types/src/dnf_compound.rs` |
| R1-04 | empty | Done: Exact semantic emptiness decision procedure with domain witnesses | dnf | `crates/zed-types/src/empty.rs`, `crates/zed-types/src/empty_tuple.rs`, `crates/zed-types/src/empty_coll.rs`, `crates/zed-types/src/empty_fn.rs` |
| R1-04 | subtype | Done: Semantic subtyping (A <= B iff A & !B is empty) | empty | `crates/zed-types/src/subtype.rs` |
| R1-04 | print | Done: Deterministic canonical type formatter and diff renderer | subtype | `crates/zed-types/src/print.rs`, `crates/zed-types/src/print_doc.rs` |
| R1-05 | scope | Done: Model handles, lexical scopes, prelude merging, and O(L) typo index | none | `crates/zed-resolve/src/model.rs`, `crates/zed-resolve/src/scopes.rs`, `crates/zed-resolve/src/suggest.rs` |
| R1-05 | unit | Done: Unit table, selective imports, capability grants, and visibility exports | scope | `crates/zed-resolve/src/units.rs`, `crates/zed-resolve/src/imports.rs` |
| R1-05 | dep-graph | Done: Acyclic unit import graph via zed-ds topo_sort and Tarjan SCC | unit | `crates/zed-resolve/src/units.rs` |
| R1-05 | diag | Done: Iterative AST lookup, UFCS/overload resolution, and diagnostics | dep-graph | `crates/zed-resolve/src/lookup.rs`, `crates/zed-resolve/src/walk.rs`, `crates/zed-resolve/src/walk_aux.rs` |
| R1-06b | liveness | Done: Backward demand and last-use analysis over ZIR regions | none | `crates/zed-zir/src/rc_liveness.rs`, `crates/zed-zir/src/facts.rs` |
| R1-06b | borrow | Done: Perceus borrowed-vs-owned parameter mode inference | liveness | `crates/zed-zir/src/rc_borrow.rs` |
| R1-06b | rc-insert | Done: Exact dup/drop insertion, alias refinement, and in-place reuse pairing | borrow | `crates/zed-zir/src/rc_insert.rs`, `crates/zed-zir/src/rc_reuse.rs`, `crates/zed-zir/src/rc_alias.rs`, `crates/zed-zir/src/rc_model.rs` |
| R1-06b | mem-verify | Done: Static RC balance and zero-leak verification pass | rc-insert | `crates/zed-zir/src/rc_verify.rs`, `crates/zed-zir/src/rc_verify_modes.rs` |
| R1-07a | env | Done: Type environment, dual-trail TrialTx, and AST type lowering | none | `crates/zed-check/src/env.rs`, `crates/zed-check/src/tx.rs`, `crates/zed-check/src/ty_lower.rs` |
| R1-07a | narrow | Done: Occurrence typing, preimage refinement, and forward domain ops | env | `crates/zed-check/src/narrow.rs`, `crates/zed-check/src/ops.rs` |
| R1-07a | infer | Done: Iterative bidirectional synthesis, checking, and overload/UFCS calls | narrow | `crates/zed-check/src/infer.rs`, `crates/zed-check/src/calls.rs`, `crates/zed-check/src/infer_decl.rs` |
| R1-07a | failure | Done: Failure-atom bubbling (else #atom -> d) and exhaustiveness | infer | `crates/zed-check/src/failure.rs`, `crates/zed-check/src/infer_else.rs` |
| R1-07a | repairs | Done: TyDoc diagnostics and verified closed repair menus | failure | `crates/zed-check/src/repairs.rs`, `crates/zed-check/src/diag.rs` |
| R1-07b | lower-expr | Done: Typed expression and pattern elaboration into RVSDG ZIR | none | `crates/zed-check/src/elab/lower_expr.rs`, `crates/zed-check/src/elab/lower_ty.rs` |
| R1-07b | lower-closure | Done: Minimal free-variable closure conversion holding per-object refcounts (no full-env capture) | lower-expr | `crates/zed-check/src/elab/lower_closure.rs` |
| R1-07b | kernel-bridge | Done: Direct typed AST to zed-kernel TermArena oracle translator | none | `crates/zed-check/src/elab/kernel_bridge.rs`, `crates/zed-check/src/elab/kernel_bridge_ops.rs` |
| R1-07b | elab-check | Done: Elaboration structural validation and parity harness | lower-closure, kernel-bridge | `crates/zed-check/src/elab/verify.rs`, `crates/zed-check/src/elab/mod.rs` |
| R1-07c | cone-check | Done: Barrier-aware zed-check incremental cone entry points and GuardSelect narrowing skipping PE-blocked nodes | none | `crates/zed-check/src/cone.rs` |
| R1-07c | compile-dag | Done: Fact-level interleaved Check/PE CompileDag, zero-duplication pe_dirty barrier, and Tarjan SCC stratification | cone-check | `crates/zed-stage/src/dag.rs`, `crates/zed-stage/src/dag_build.rs`, `crates/zed-stage/src/pe_barrier.rs` |
| R1-07c | r1-pe-eval | Done: Pure R1 constant and checked-call PE via zed-kernel with StageLimits(W, M) and zero-duplication assertions | compile-dag | `crates/zed-stage/src/eval_r1.rs`, `crates/zed-stage/src/pipeline.rs`, `crates/zed-stage/src/residual.rs` |
| R1-08a | abi-map | Done: Zed 16-byte Word and zed_rt_* runtime symbol declarations | none | `crates/zed-codegen/src/abi_map.rs`, `crates/zed-codegen/src/rt_symbols.rs`, `crates/zed-codegen/src/rt_shims.rs` |
| R1-08a | ssa-lower | Done: RVSDG ZIR region-to-Cranelift SSA CFG translator | abi-map | `crates/zed-codegen/src/ssa_lower.rs`, `crates/zed-codegen/src/ssa_entry.rs`, `crates/zed-codegen/src/ssa_ctrl.rs`, `crates/zed-codegen/src/ssa_prim.rs` |
| R1-08a | closure-gen | Done: Closure environment packing and indirect call codegen | ssa-lower | `crates/zed-codegen/src/closure_gen.rs` |
| R1-08a | proof-opts | Done: Proof-driven lowering optimizations using EdgeFact unboxed scalars, trap elision, Perceus reuse, and pure DCE | ssa-lower | `crates/zed-codegen/src/proof_opts.rs`, `crates/zed-codegen/src/proof_fold.rs` |
| R1-08a | jit-module | Done: Cranelift JITModule compilation and entrypoint execution | closure-gen, proof-opts | `crates/zed-codegen/src/jit.rs` |
| R1-08b | obj-emit | Done: Cranelift ObjectModule ELF relocatable emission | none | `crates/zed-codegen/src/obj_emit.rs` |
| R1-08b | dwarf5 | Done: SourceMap span to DWARF5 line-program debug info | obj-emit | `crates/zed-codegen/src/dwarf5.rs` |
| R1-08b | rt-archive | Done: Static libzed_rt.a bundling and entry shim generation | obj-emit | `crates/zed-codegen/src/rt_archive.rs` |
| R1-08b | lld-link | Done: Standalone <1 MB native binary linking via LLD | dwarf5, rt-archive | `crates/zed-codegen/src/lld_link.rs` |
| R1-09 | pipeline | Done: End-to-end interleaved DAG compile pipeline (parse -> resolve -> CompileDag(check <-> PE) -> ZIR -> codegen) | none | `crates/zed-driver/src/pipeline.rs`, `crates/zed-driver/src/diag_bridge.rs` |
| R1-09 | cli | Done: zedc run, build, fmt, test, and replay commands | pipeline | `crates/zedc/src/main.rs`, `crates/zedc/src/commands.rs` |
| R1-09 | oracle | Done: Permanent differential test oracle (JIT == AOT == kernel) | pipeline | `crates/zed-driver/src/oracle.rs` |
| R1-09 | scale-suite | Done: End-to-end 1x-vs-8x compiler, runtime, and zero-duplication check-count scaling suite | cli, oracle | `crates/zed-driver/tests/scaling.rs` |
| R2-01 | struct-ty | Done: Canonical structural record types and width subtyping | none | `crates/zed-types/src/record.rs`, `crates/zed-types/src/empty_record.rs` |
| R2-01 | with-update | Done: Record with-update elaboration, field projection, and ZIR/kernel lowering | struct-ty | `crates/zed-check/src/record.rs`, `crates/zed-check/src/record_expr.rs`, `crates/zed-check/src/record_ctor.rs` |
| R2-01 | ufcs-overload | Done: UFCS method lookup, infix calls, and unambiguous overload coherence | with-update | `crates/zed-check/src/ufcs.rs`, `crates/zed-check/src/ufcs_buckets.rs`, `crates/zed-check/src/ufcs_coherence.rs` |
| R2-02 | union-narrow | Done: Set-theoretic tagged union narrowing across match arms | none | `crates/zed-types/src/union.rs`, `crates/zed-types/src/union_tracker.rs`, `crates/zed-types/src/union_witness.rs` |
| R2-02 | exhaust | Done: Emptiness-based match exhaustiveness and redundancy checks | union-narrow | `crates/zed-check/src/match_check.rs`, `crates/zed-check/src/match_pat.rs`, `crates/zed-check/src/match_bind.rs`, `crates/zed-check/src/match_sound.rs`, `crates/zed-check/src/match_repairs.rs` |
| R2-02 | switch-gen | Done: Decision-tree match lowering to dense jump tables | exhaust | `crates/zed-rt/src/record.rs`, `crates/zed-codegen/src/match_plan.rs`, `crates/zed-codegen/src/match_gen.rs`, `crates/zed-driver/src/value_codec.rs` |
| R2-03 | unit-loader | Done: Multi-file unit discovery, visibility-checked imports, and acyclic import DAG | none | `crates/zed-resolve/src/cycles.rs`, `crates/zed-driver/src/workspace_loader.rs`, `crates/zed-driver/src/unit_link.rs` |
| R2-03 | cap-grants | Done: Explicit capability grant checking along the unit import DAG with repair diagnostics | unit-loader | `crates/zed-resolve/src/grants.rs`, `crates/zed-resolve/src/grants_graph.rs`, `crates/zed-resolve/src/manifest.rs`, `crates/zed-driver/src/workspace_diags.rs` |
| R2-03 | hash-pins | Done: Framed BLAKE3 @hash content addressing and canonical zed.pins lockfile verification | cap-grants | `crates/zed-resolve/src/pins.rs`, `crates/zed-resolve/src/export_hash.rs`, `crates/zed-driver/src/pin_ops.rs`, `crates/zedc/src/pkg_commands.rs` |
| R2-04 | prelude-core | Done: Core scalar, comparison, ordering, option, and failure-handling prelude library in Zed | none | `zed/prelude/core.zed`, `zed/prelude/math.zed` |
| R2-04 | prelude-load | Done: Precompiled prelude unit interface embedding and deterministic module linking | prelude-core | `crates/zed-driver/src/prelude.rs`, `crates/zed-resolve/src/prelude_load.rs` |
| R2-04 | contify-zir | Done: Dominator-based direct-style tail-lambda contification analysis and ZIR rewrite | none | `crates/zed-zir/src/contify.rs` |
| R2-04 | tail-codegen | Done: Zero-frame tail-call lowering in Cranelift and R2 baseline ZIR snapshot parity harness | prelude-load, contify-zir | `crates/zed-codegen/src/tail_call.rs`, `crates/zed-codegen/src/tail_lower.rs`, `crates/zed-driver/tests/r2_parity.rs` |
| R3-01 | pvec | Done: Flat persistent radix-balanced vectors in zed-rt | none | `crates/zed-rt/src/pvec.rs` |
| R3-01 | pmap-set | Done: Canonical HAMT and B-tree Map(K,V) and Set(T) | pvec | `crates/zed-rt/src/pmap.rs` |
| R3-01 | bytes-range | Done: Zero-copy Bytes slices and exact Range iterators | none | `crates/zed-rt/src/bytes.rs` |
| R3-01 | coll-codegen | Done: Native Cranelift JIT/AOT collection lowering and R3-01 4-way differential parity | pmap-set, bytes-range | `crates/zed-codegen/src/coll_ops.rs`, `crates/zed-driver/tests/r3_collections.rs` |
| R3-02a | keypaths | Done: Immutable keypath provenance descriptors, origin tracking, and on-demand lineage maps | none | `crates/zed-kernel/src/keypath.rs`, `crates/zed-kernel/src/lineage.rs`, `crates/zed-zir/src/keypath.rs`, `crates/zed-zir/src/keypath_lineage.rs` |
| R3-02a | witness-cat | Done: Nine algebraic injectivity witnesses and deterministic structural collision checks | none | `crates/zed-check/src/witness.rs`, `crates/zed-domains/src/injective.rs` |
| R3-02a | remap-check | Done: Remap law typing for rekey, inverse, image, and collision atom bubbling | keypaths, witness-cat | `crates/zed-check/src/remap.rs` |
| R3-02a | group-check | Done: Keyed grouping, nested morphism inference, and calculus-register as/into elaboration | remap-check | `crates/zed-check/src/group.rs` |
| R3-02a | remap-zir | Done: Canonical ZIR lowering for reindex, group, and discard nodes with witness certificates | group-check | `crates/zed-zir/src/remap.rs`, `crates/zed-check/src/elab/lower_remap.rs`, `crates/zed-kernel/src/remap_prims.rs` |
| R3-02b1 | pam-tree | Done: Persistent weight-balanced augmented trees (PAM) with monoid summary tags in zed-rt | none | `crates/zed-rt/src/pam.rs`, `crates/zed-rt/src/pam_ops.rs` |
| R3-02h | soundness-check | Done: Close remaining confirmed soundness fixes across sealed zed-check, zed-types, zed-stage, zed-codegen, and zed-kernel (else/match payload and not_atom soundness, float eq/ne narrow, Euclidean div and positive-modulus mod, fail-closed StageLimits, congruence/singleton fixes, defensive cov top-up) | none | `crates/zed-check`, `crates/zed-types`, `crates/zed-stage`, `crates/zed-codegen`, `crates/zed-kernel`, `zed/prelude/math.zed` |
| R3-02h | layer0-harden | Done: Close confirmed Layer-0 audit fixes (Lengauer-Tarjan dom, loop-nesting-forest wto, terminal-safe zed-diag escaping/tabs/truncation, NaN^0 and crt/crt_many validation, zed-span line breaks, zed-intern spelling buckets, zed-benchkit WorkExpectation and PMU toggle) | none | `crates/zed-ds`, `crates/zed-diag`, `crates/zed-intern`, `crates/zed-num`, `crates/zed-span`, `crates/zed-benchkit` |
| R3-02h | rc-restitute | Done: Outcome-Conditioned Argument Restitution (polynomial per-discriminant untouched-parameter masks for ElseHandle/Gamma) and Field Takes From Dying Aggregates / Residual Shells (ownership_slots bitmasks) | soundness-check | `crates/zed-zir/src/rc_borrow.rs`, `crates/zed-zir/src/rc_reuse.rs`, `crates/zed-zir/src/rc_verify.rs`, `crates/zed-codegen/src/ssa_ctrl.rs` |
| R3-02h | diag-cli-agent | Done: RepairSafety taxonomy on RepairOption, active_constraints in failure JSON, zedc explain, version-locked embedded zedc skills, canonical-source zedc view/edit --expect-hash/dev --json, zedc mem/size --json, and zedc targets [--json] + TargetBlocker | soundness-check, layer0-harden | `crates/zed-diag`, `crates/zed-check/src/repairs.rs`, `crates/zed-driver`, `crates/zedc` |
| R3-02b2 | seq-order | Done: Stable-key Seq order relation, chunkBy, sort pruning, and range-slice views | none | `crates/zed-rt/src/seq.rs`, `crates/zed-check/src/order.rs` |
| R3-02b2 | scan-comb | Done: Prefix scan lowering, tupling, and associative combiner synthesis | seq-order | `crates/zed-check/src/scan.rs`, `crates/zed-zir/src/scan.rs` |
| R3-02b2 | join-3reg | Done: Three-region binary and n-way relational joins, diff, and range-algebra join domains | seq-order | `crates/zed-check/src/join.rs`, `crates/zed-rt/src/join.rs` |
| R3-02b2 | join-codegen | Done: Native Cranelift lowering for PAM trees, scans, joins, and corpus parity checks | scan-comb, join-3reg | `crates/zed-codegen/src/coll_ops.rs`, `crates/zed-driver/tests/r3_joins.rs` |
| R3-03a1 | fold-rt | Done: Canonical balanced-tree and compensated float fold planner/runtime in zed-opt | none | `crates/zed-opt/src/fold_plan.rs` |
| R3-03a2 | laws-28 | Done: 28 algebraic rewrite laws over RVSDG with certificates | none | `crates/zed-opt/src/laws.rs` |
| R3-03a2 | weld-fuse | Done: Builder-based loop and map-filter-fold fusion pass | laws-28 | `crates/zed-opt/src/fuse.rs` |
| R3-03b1 | cert-schema | Done: Self-contained ZIR rewrite, fusion, and algebra certificate IR decoupled from zed-opt | none | `crates/zed-verify/src/cert.rs` |
| R3-03b1 | farkas-cert | Done: Three-opcode Farkas and Gomory-Chvatal linear contradiction verifier in zed-verify (zero zed-domains dep) plus Lean 4 --trust=0 audit scaffold | cert-schema | `crates/zed-verify/src/farkas.rs`, `verify/lean/ZedVerify.lean` |
| R3-03b2 | law-replay | Done: Independent structural replay verifier for all 28 algebraic rewrite laws | none | `crates/zed-verify/src/law_replay.rs` |
| R3-03b2 | fuse-check | Done: Independent Weld builder fusion equivalence and memory-plan audit pass | none | `crates/zed-verify/src/fuse_check.rs` |
| R3-03b2 | mutation-audit | Done: Adversarial negative-control certificate mutation suite ensuring zero false accepts | law-replay, fuse-check | `crates/zed-verify/tests/mutation_audit.rs` |
| R3-04 | share-ana | Done: Static thread-escape share analysis for RC specialization | none | `crates/zed-zir/src/share.rs` |
| R3-04 | heartbeat | Done: Heartbeat work-stealing deque and task promotion scheduler | share-ana | `crates/zed-rt/src/heartbeat.rs` |
| R3-04 | par-fold | Done: Bit-identical parallel tree reduction runtime | heartbeat | `crates/zed-rt/src/par_fold.rs` |
| R4-01a | gen-ast | Done: Generation frames[-1] and for/while/until syntax lowering | none | `crates/zed-syntax/src/ast/gen.rs` |
| R4-01a | gen-check | Done: Acyclic generation index and U_k break-checkpoint typing | gen-ast | `crates/zed-check/src/gen.rs` |
| R4-01a | gen-zir | Done: RVSDG theta-loop region lowering with checkpoint slots | gen-check | `crates/zed-zir/src/theta.rs` |
| R4-02a | mu-types | Done: Contractive regular recursive mu-types, unfolding, and coinductive semantic subtyping | none | `crates/zed-types/src/mu.rs`, `crates/zed-types/src/empty_mu.rs` |
| R4-02a | rec-scc | Done: Mutual-recursion SCC typing, field-wise SCC splitting, and WTO widening fixpoints | mu-types | `crates/zed-check/src/rec.rs`, `crates/zed-check/src/fix_check.rs` |
| R4-02a | fold-map-rec | Done: Recursive union fold/map elaboration with constant-stack Euler-tour contraction | rec-scc | `crates/zed-check/src/rec_fold.rs`, `crates/zed-zir/src/rec.rs` |
| R4-02a | descent-table | Done: Closed-catalog structural and ranking-measure table inference with closed-form call bounds | rec-scc | `crates/zed-check/src/descent.rs`, `crates/zed-check/src/call_bound.rs` |
| R4-02a | term-verify | Done: Independent termination obligation checking in zed-verify and CompileDag Effects publication | fold-map-rec, descent-table | `crates/zed-verify/src/termination.rs`, `crates/zed-stage/src/rec_effects.rs` |
| R4-01b | frame-ring | Done: Guarded k-frame ring buffers and uniform frames[-k] outOfBounds window indexing | none | `crates/zed-rt/src/frame_ring.rs`, `crates/zed-zir/src/frames.rs` |
| R4-01b | patch-splice | Done: Persistent augmented-tree patch and splice bulk updates with failure-as-data preservation | none | `crates/zed-rt/src/patch.rs`, `crates/zed-zir/src/patch.rs` |
| R4-01b | par-seq-upd | Done: Wavefront skewing and parallel sequence update lowering for stencil and DP loops | frame-ring, patch-splice | `crates/zed-codegen/src/loop_gen.rs`, `crates/zed-rt/src/wavefront.rs` |
| R4-01b | gen-parity | Done: Edit-distance, heat-stencil, and parent-chain convergence tests plus scaling suite | par-seq-upd | `crates/zed-driver/tests/r4_generations.rs` |
| R4-02b | reuse-opt | Done: Whole-loop and recursive Perceus reuse token pairing, Value-Hole TRMC constructor-tail lowering, and Frame Callables (REFCOUNT_FRAME) | none | `crates/zed-opt/src/reuse.rs`, `crates/zed-zir/src/reuse_loop.rs` |
| R4-02b | iter-drop | Done: Constant-stack iterative RC drop worklists, zero-alloc intrusive DropQueue via rc == 0 word, and exit-time OS reclaim fast path | none | `crates/zed-rt/src/iter_drop.rs` |
| R4-02b | rec-fuse | Done: Deforestation, Value-Hole TRMC fusion, and recursive container stage fusion with verified certificates | reuse-opt | `crates/zed-opt/src/rec_fuse.rs` |
| R4-02b | r4-corpus | Done: End-to-end R4 corpus suite including 100k-node constant-stack fold and tiny typechecker canary | iter-drop, rec-fuse | `crates/zed-driver/tests/r4_corpus.rs` |
| R5-01a | port-types | Done: Capability port types, InStream/OutStream descriptors, purity-region effect tags, and linear mustConsume(by:, else:) + optional onAbort resource token checking (E_UNCONSUMED_RESOURCE) | none | `crates/zed-rt/src/port_types.rs`, `crates/zed-check/src/ports.rs`, `crates/zed-zir/src/validate_ports.rs` |
| R5-01a | net-proc | Done: Sandboxed filesystem, process spawn, TCP/UDP socket, clock, and structured log hosts | port-types | `crates/zed-rt/src/port_net.rs`, `crates/zed-rt/src/port_proc.rs` |
| R5-01a | resilience | Done: Declarative store schemas (with mustConsume(by: [commit, rollback]) StoreTxn), and port retry, hedge, breaker, rate, bound, and timeout policies | port-types | `crates/zed-rt/src/port_policy.rs`, `crates/zed-rt/src/store.rs` |
| R5-01a | test-doubles | Done: Deterministic in-memory port test doubles and bit-exact wave-boundary event recorder | net-proc, resilience | `crates/zed-rt/src/port_mock.rs`, `crates/zed-driver/src/port_replay.rs` |
| R5-01a | port-audit | Done: Capability isolation, replay determinism, nonblocking verification, and persistent-snapshot base_gen StoreTxn::get isolation with checked_add generation overflow | test-doubles | `crates/zed-driver/tests/r5_ports.rs`, `crates/zed-rt/src/store.rs`, `crates/zed-rt/src/store_txn.rs` |
| R5-01b | codec-trait | Done: Lossless Codec(W, V, E) protocol and via/then port composition combinators | none | `zed/prelude/codec.zed`, `crates/zed-check/src/codec.rs` |
| R5-01b | bin-codecs | Done: Endian-pinned integer, float (canonical NaN), zigzag/minimal-length varint, zero-copy fixed/length-prefixed/delimited framing, strict hex/base64 binary codecs, and zero-parse embedded prelude config | codec-trait | `zed/prelude/codec_bin.zed`, `crates/zed-rt/src/codec_bin.rs`, `crates/zed-resolve/src/prelude_load.rs`, `crates/zed-driver/src/workspace_loader.rs` |
| R5-01b | text-codecs | UTF-8 line, CSV, delimited, and escaped text codecs with exact failure positions | codec-trait | `zed/prelude/codec_text.zed`, `crates/zed-rt/src/codec_text.rs` |
| R5-01b | codec-verify | Property-tested round-trip decode(encode(v)) == v and malformed-input fuzz harness | bin-codecs, text-codecs | `crates/zed-driver/tests/r5_codecs.rs` |
| R5-02a | zset | Done: Signed integer-weight Z-set delta representation | none | `crates/zed-rt/src/zset.rs` |
| R5-02a | delay-op | Done: Bounded DBSP Z^-1 delay state and wave epoch scheduler | zset | `crates/zed-rt/src/dbsp.rs` |
| R5-02a | stream-fuse | Done: Push-pull stream fusion and shared indexed arrangements | delay-op | `crates/zed-opt/src/stream_fuse.rs` |
| R5-03 | ddg-static-gen | Fail-closed Tier 1-3 zed-check generalization: cyclic Decl::Bind rejection, local IndexedDef and mutual/capturing local fns without artificial pure edges, exhaustive IndexedDef/loop lookback/retention with bounded dynamic frames[t - k], checkpoints.acyclic enforcement, fail-closed #assertEmpty + ancestor branch exclusivity, algebraic injectivity for keyed *. writes, strict T-Fix monotonicity/totality/ACC, multi-var/conditional loop variants, wired port purity/mustConsume, and surface dynamic patch/splice lowering | none | `crates/zed-check/src/infer_decl/order.rs`, `crates/zed-check/src/rec/wto.rs`, `crates/zed-check/src/infer_local_decl.rs`, `crates/zed-check/src/elab/lower_local_decl.rs`, `crates/zed-check/src/gen/`, `crates/zed-check/src/fix_check/`, `crates/zed-check/src/descent/`, `crates/zed-check/src/ports.rs`, `crates/zed-check/src/coll_ops.rs` |
| R5-03 | ddg-zir-ir | ZIR DdgEdgeRank/VersionRank EdgeFact metadata, unified validate_module plan invocation, SliceLastK and DynamicLookback frame validation, dynamic RVSDG-keyed PatchPlan/SplicePlan generalization, and StreamPlan EnterScope/LeaveScope + scope-aligned joins + Naiad Delta(C) > 0 cycle validator | none | `crates/zed-zir/src/facts.rs`, `crates/zed-zir/src/validate.rs`, `crates/zed-zir/src/frames_validate.rs`, `crates/zed-zir/src/patch.rs`, `crates/zed-zir/src/patch_validate.rs`, `crates/zed-zir/src/stream_ir.rs`, `crates/zed-zir/src/stream_ir_validate.rs` |
| R5-03 | ddg-rt-wave | Done: Generalized d-D hyperplane wavefront runtime scheduler (n . d_k >= 1), scoped EnterScope/LeaveScope Naiad PathGraph summaries with Delta(C) > 0 cycle rejection, and static witness binding for NestedFixRunner | none | `crates/zed-rt/src/wavefront.rs`, `crates/zed-rt/src/dbsp_wave.rs`, `crates/zed-rt/src/dbsp_fix.rs` |
| R5-03 | ddg-trace-cert | ZIR-bound TerminationCert (binding BoundedLoop to Theta guards/updates and jointly certifying embedded Theta loops in recursive SCCs), unified tiny-TCB TraceOrderCert verifier across DDG Tiers 1-3 (zero zed-check/zed-opt/zed-domains dep), and Lean 4 --trust=0 sound_trace_order_cert proof | ddg-zir-ir | `crates/zed-verify/src/termination_zir.rs`, `crates/zed-verify/src/termination_check.rs`, `crates/zed-verify/src/trace_order.rs`, `verify/lean/ZedVerify.lean` |
| R5-03 | ddg-strat-audit | End-to-end 3-Tier DDG stratification conformance suite, adversarial TraceOrderCert and TerminationCert mutation audit (0 false accepts), 4-way differential parity (< 1 MB stripped AOT ELF, 0 compiler symbols, live_objects() == 0), and pinned hardware-PMU 1x-vs-8x scaling suite | ddg-static-gen, ddg-rt-wave, ddg-trace-cert | `crates/zed-driver/tests/ddg_stratification.rs`, `crates/zed-verify/tests/trace_order_mutation.rs` |
| R5-02b | fact-cache | BLAKE3 fact-address memo table with @memoizationArena lifetimes | none | `crates/zed-rt/src/memo.rs` |
| R5-02b | dirty-cone | Incremental dependency-cone invalidation and replay enforcing TraceOrderCert version-rank consistency | fact-cache | `crates/zed-driver/src/dirty_cone.rs` |
| R5-02b | gallery-suite | 27 core corpus + 20 Power Gallery verification harness under 4-way parity and TraceOrderCert across DDG Tiers 1-3 | dirty-cone | `zed/corpus/` |
| R6-01a | facet-core | Well-typed Facet(E, V) and Reduction(E, R, V) registry with content-addressed reduction order | none | `crates/zed-types/src/facet.rs`, `crates/zed-check/src/facet.rs` |
| R6-01a | unit-algebra | Exact rational exponent-vector dimensional analysis over Q^n and SI/byte/time tables | none | `crates/zed-domains/src/units.rs` |
| R6-01a | affine-log | Lossless rescaling, affine temperature offsets, logarithmic units, and canonical printing | unit-algebra | `crates/zed-domains/src/units_affine.rs` |
| R6-01a | where-refine | Transparent/opaque where refinements, interface contracts, and on-demand introspection reads | facet-core | `crates/zed-check/src/where_refine.rs`, `crates/zed-check/src/introspect.rs` |
| R6-01a | unit-check | Bidirectional unit unification, forbidding lossy bit-to-byte casts, and user-facet law checks | affine-log, where-refine | `crates/zed-check/src/unit_check.rs`, `crates/zed-driver/tests/r6_units.rs` |
| R6-01b | taint-facet | Monotone taint lattice (#clean < #untrusted), sanitizer boundaries, and Corpus #20 check | none | `crates/zed-check/src/taint.rs` |
| R6-01b | order-cap | Ordering-preservation, nonblocking, and capability-flow safety facets | none | `crates/zed-check/src/order_facet.rs` |
| R6-01b | inexact-lat | Extended precision-contamination flow lattice (#exact < #ieee < #approx < #quantized) preventing silent leaks | none | `crates/zed-check/src/inexact.rs` |
| R6-01b | fixed-quant | Fixed(m, n) overflow-checked Q-format types and Quant(elem, scale, rounding) descriptors for i1/t1_58/i2/i4/i8/fp4/fp6/fp8 (incl. CDNA3 #fp8_e4m3fnuz, #fp8_e5m2fnuz, #fp8_e3m4)/MXFP/NVFP4 with static storageOnly carrier guards | inexact-lat | `crates/zed-types/src/quant.rs`, `crates/zed-check/src/quant.rs` |
| R6-01b | approx-annot | Generalized @approx(relErr, absErr, prefer, strategy) checking and zed-kernel reference oracle parity | taint-facet, order-cap, fixed-quant | `crates/zed-check/src/approx.rs`, `crates/zed-driver/tests/r6_safety_facets.rs` |
| R6-02a | div-alg | Complex, quaternion, and octonion Cayley-Dickson division algebras with exact algebraic property flags | none | `zed/prelude/algebras.zed`, `crates/zed-check/src/algebras.rs` |
| R6-02a | tensor-shape | Dependent shape syntax [T; d1, ..., dk], affine size unification, and per-level unit maps | none | `crates/zed-domains/src/shapes.rs`, `crates/zed-check/src/tensor.rs` |
| R6-02a | layout-facet | Hierarchical mixed static/dynamic (Shape, Stride) + GF(2) swizzle #hint layout(...) algebra (coalesce, compose, zippedDivide, blockedProduct, tile, distribute, isAffine) verified via Witness Catalog Entries 2/7/8/10 with zero-copy remap transposes | tensor-shape | `crates/zed-check/src/layout.rs`, `crates/zed-zir/src/layout.rs` |
| R6-02a | linalg-ops | Tensor contraction matmul, dot, cross(3/7), solve, inv, and structured matrix dispatch | div-alg, layout-facet | `zed/prelude/linalg.zed`, `crates/zed-check/src/linalg.rs` |
| R6-02a | linalg-lower | Native Cranelift and BLAS-compatible lowering for dense contractions, cache-blocked affine tiles (rejecting stride-stepping on is_affine == false swizzles), and shape parity tests | linalg-ops | `crates/zed-codegen/src/linalg.rs`, `crates/zed-driver/tests/r6_linalg.rs` |
| R6-02b | sym-expr | Canonical symbolic expression algebra, polynomial normalization, and algebraic simplification | none | `crates/zed-opt/src/symbolic.rs` |
| R6-02b | fwd-jvp | Forward-mode Jacobian-vector product (jvp) dual-number ZIR transformation | sym-expr | `crates/zed-zir/src/ad_jvp.rs`, `crates/zed-check/src/ad.rs` |
| R6-02b | rev-vjp | Reverse-mode vector-Jacobian product (vjp) adjoint tape and higher-order hvp composition | fwd-jvp | `crates/zed-zir/src/ad_vjp.rs`, `crates/zed-opt/src/ad_opt.rs` |
| R6-02b | ad-verify | Finite-difference, symbolic-vs-AD parity, and linear-scaling checkpointing tests | rev-vjp | `crates/zed-driver/tests/r6_ad.rs` |
| R6-03 | proof-kernel | Sealed LCF-style tiny-TCB Proof constructor kernel and O(|cert|) exact-integer BilinearCert replayer (zero zed-opt/zed-domains dep) with isolated verification rules | none | `crates/zed-verify/src/proof_kernel.rs`, `crates/zed-verify/src/bilinear.rs` |
| R6-03 | discharge-ladder | Multi-rung @ensure, @invariant, @exhaustive, and algebraic-claim obligation discharge with diagnostic-only callLocation caller spans (erased from value/hash semantics) and @deprecated(use:) W_DEPRECATED BehaviorPreserving repairs | proof-kernel | `crates/zed-check/src/obligations.rs`, `crates/zed-verify/src/discharge.rs` |
| R6-03 | fptaylor-bounds | First-order symbolic Taylor static roundoff/quantization error bounds for @approx and Fixed(m, n) | proof-kernel | `crates/zed-verify/src/fptaylor.rs`, `crates/zed-check/src/error_bounds.rs` |
| R6-03 | cost-plan | On-demand work/depth/memory cost domain checks for @cost, @noalloc, @preallocated, @fused, and @stack | proof-kernel | `crates/zed-check/src/cost_check.rs`, `crates/zed-verify/src/cost_cert.rs` |
| R6-03 | proof-replay | Shipped canonical zed.proof (including TraceOrderCert), mandatory --replay-only cold-cache dependency replay, interface-pinned provider proof reuse, @erased ghost fields, and Lean 4 audit expansion (sound_farkas_cert, sound_bilinear_cert, sound_trace_order_cert) | proof-kernel | `crates/zed-verify/src/proof_replay.rs`, `crates/zed-check/src/erased.rs`, `verify/lean/ZedVerify.lean` |
| R6-03 | tactics-audit | Optional certificate-producing Omega/Presburger tactics, BilinearCert conformance vectors (Strassen/Gauss/Karatsuba/Toom-Cook), and zero-false-accept proof mutation suite | discharge-ladder, fptaylor-bounds, cost-plan, proof-replay | `crates/zed-verify/src/tactics.rs`, `crates/zed-verify/tests/proof_audit.rs` |
| R7-00 | survey-llvm-gcc | Survey LLVM and GCC middle-end/codegen optimization passes and phase ordering | none | `crates/zed-opt/src/strategy.rs` |
| R7-00 | survey-mlir-clif | Survey MLIR dialect lowerings and Cranelift ISLE/egraph/regalloc passes | none | `crates/zed-codegen/src/strategy.rs` |
| R7-00 | zed-trivial-proofs | Classify optimizations trivialized or accelerated to O(n log n) by Zed static proofs, including compiler-derived safe domain/pointer niche unboxing (EdgeFact.domain + CarrierMask) and DdgEdgeRank/TraceOrderCert unlocks (alias-free vectorization, lock-free hyperplane wavefront tiling, zero-check bounded dynamic lookbacks) | survey-llvm-gcc, survey-mlir-clif | `crates/zed-opt/src/proof_catalog.rs` |
| R7-00 | zed-opt-strategy | Design optimal per-phase lowering and optimization strategy for R7 e-graph and R9 pure-Zed backend plus exhaustive wildcard-free TargetProfile / TargetHooks capability manifest and algebraic/I/O complexity-floor policy (Kerr/Hong-Kung/IEEE/NTT, forbidding compile-time tensor-rank search, border-rank degenerations, and galactic crossovers) | zed-trivial-proofs | `crates/zed-opt/src/strategy.rs`, `crates/zed-codegen/src/strategy.rs` |
| R7-01 | bta-graph | Multi-stage RVSDG binding-time reachability, T::shape triggers, and finite-domain specialization admission | none | `crates/zed-stage/src/bta.rs` |
| R7-01 | mix-eval | Direct memoized partial evaluator (mix) with content-addressed residual cache, deterministic W/M accounting, and proof-backed zedc rewrite --verify-equiv | bta-graph | `crates/zed-stage/src/mix.rs`, `crates/zed-stage/src/memo.rs` |
| R7-01 | interleave-sched | Multi-layer Check <-> mix <-> Spec orchestration over CompileDag with zero-duplication barrier, f::residual, and deterministic parallel scheduling of disjoint ready Once cones over R3-04 heartbeat workers with deadlock-free cycle waiters | mix-eval | `crates/zed-stage/src/interleave.rs` |
| R7-01 | rt-compile | Runtime compile Futamura projection keyed by static-input content address with taint check and fallback | interleave-sched | `crates/zed-stage/src/rt_compile.rs` |
| R7-01 | stage-suite | Corpus #10 regex specialization, self-interpreter optimality, zero-duplication assertions, 1-thread == N-thread bit-exact parallel cone parity, and 1x-vs-8x scaling | rt-compile | `crates/zed-stage/tests/staging.rs` |
| R7-03a | c-layout | C11/C++11 ABI struct layout solver, alignment checks, and foreign signature verification | none | `crates/zed-check/src/ffi.rs`, `crates/zed-codegen/src/c_abi.rs` |
| R7-03a | foreign-call | @foreign import lowering (incl. linear mustConsume handles with fallible C finalizers), Sealed Object Boundary (local-binding verified symbol allowlist), cryptographic native-bundle locks with DT_NEEDED closure audit (.note.zed.native), and variants = "..." target directories | c-layout | `crates/zed-codegen/src/ffi_call.rs`, `crates/zed-rt/src/ffi_handle.rs` |
| R7-03a | dag-export | Symmetric O(N) flat-arena @export("c") serialization preserving shared DAG identity, C header emission, and optional zero-copy read-only DLPack v1.0 (DLManagedTensorVersioned + DLPACK_FLAG_BITMASK_READ_ONLY + held(by:) deleter) capsules | c-layout | `crates/zed-rt/src/ffi_arena.rs`, `crates/zed-codegen/src/ffi_export.rs` |
| R7-03a | proc-isolate | Process-isolated foreign library boundary (isolate: true) turning foreign crashes into failure values | foreign-call | `crates/zed-rt/src/ffi_isolate.rs` |
| R7-03a | ffi-audit | C11 static_assert layout tests, Sealed Object Boundary and .note.zed.native closure checks, read-only DLPack v1.0 round-trips with live_objects() == 0, O(N) shared-DAG scaling, and ASan/UBSan interop suite | dag-export, proc-isolate | `crates/zed-driver/tests/r7_ffi.rs` |
| R7-02a | egraph-core | Flat-arena e-class/e-node congruence closure reusing zed-ds UnionFind with canonical hashing | none | `crates/zed-opt/src/egraph/core.rs` |
| R7-02a | ematch-rules | Pattern compiler and deterministic rule scheduler over algebraic and proof-enabled laws | egraph-core | `crates/zed-opt/src/egraph/rules.rs`, `crates/zed-opt/src/egraph/ematch.rs` |
| R7-02a | cost-extract | Cost-guided acyclic e-graph extraction and Newton fixpoint acceleration | ematch-rules | `crates/zed-opt/src/egraph/extract.rs`, `crates/zed-opt/src/newton_fix.rs` |
| R7-02a | egraph-cert | Compact union-explanation proof certificate emitter and independent zed-verify replay checker verifying TraceOrderCert exact-version and trace-acyclicity preservation under rewrite | cost-extract | `crates/zed-opt/src/egraph/cert.rs`, `crates/zed-verify/src/egraph_verify.rs` |
| R7-02a | egraph-scale | Multi-spelling ZIR convergence tests and strict 1x-vs-8x e-graph saturation scaling suite | egraph-cert | `crates/zed-opt/tests/egraph_scaling.rs` |
| R7-02b | simd-vec | Loop and SLP auto-vectorization over RVSDG regions for x86 AVX2/AVX-512 and ARM NEON/SVE with EVL predicated tails, 3-region tile_middle_unswitch_boundaries, loop-invariant FastDiv, single-branch UInt(idx) < UInt(len) bounds checks, hierarchical ZirLayout register tiling, verified Tier-3 d-D hyperplane wavefront SIMD lanes, and exhaustive TargetHooks | none | `crates/zed-opt/src/vectorize.rs`, `crates/zed-codegen/src/simd.rs` |
| R7-02b | quant-lut | CPU SIMD lowering for i1 XNOR-popcnt, t1_58/i2/i4 PSHUFB/VPERMB/TBL dynamic shuffles/interleave/popcnt LUTs, i8 VNNI/SDOT, and Fixed(m, n) | simd-vec | `crates/zed-codegen/src/quant_simd.rs` |
| R7-02b | approx-math | Vectorized Remez minimax polynomials, PWL LUTs, Newton-refined @approx non-matmul math, checked-in BilinearCert exact-ring templates (Gauss complex 3-mul, de Groote quat 8-mul, Karatsuba/Toom-Cook, exact-ring Strassen-Winograd above @equivalent crossover), and @approx+FPTaylor-checked float Strassen | simd-vec | `crates/zed-codegen/src/approx_math.rs`, `crates/zed-opt/src/bilinear_lower.rs` |
| R7-02b | place-solver | Dual-Strategy Lowering (layout-polymorphic witness tables and Sealed Result Rows), compiler-derived safe domain/pointer niche unboxing (NichedI64/NichedPtr/NichedF64), DdgEdgeRank/TraceOrderCert antichain-guided multicore/GPU placement, and auto-RPC keypath cut solver | simd-vec | `crates/zed-opt/src/placement.rs`, `crates/zed-opt/src/rpc_cut.rs`, `crates/zed-codegen/src/abi_map.rs` |
| R7-02b | simd-verify | Differential error-bound, BilinearCert exact-ring/float-approx, and niche 4-way parity against zed-kernel, FastDiv boundary parity, checked-in zed.pins/@equivalent autotuning manifests, throughput benchmarks, and scaling checks | quant-lut, approx-math, place-solver | `crates/zed-driver/tests/r7_simd_place.rs` |
| R7-03b | user-grammar | Bijective struct grammar parser/printer compilation with error recovery and Corpus #7 JSON round-trip | none | `crates/zed-syntax/src/user_grammar.rs`, `crates/zed-stage/src/grammar_mix.rs` |
| R7-03b | persist-store | Typed store(...) persistent schema bindings, transactional commits, and migration checks | none | `crates/zed-check/src/store_schema.rs`, `crates/zed-rt/src/persist_store.rs` |
| R7-03b | theories | Algebraic theory/model declarations, #chain equational derivations, and staged @decides normalizers | none | `crates/zed-check/src/theories.rs`, `crates/zed-stage/src/decides.rs` |
| R7-03b | rpc-split | Auto-split client/server RPC codegen over grammar-serialized keypath cuts for Corpus #30 | user-grammar, persist-store | `crates/zed-driver/src/rpc_split.rs` |
| R7-03b | corpus-31 | Full 31/31 falsification corpus native verification, convergence, and scaling suite | theories, rpc-split | `crates/zed-driver/tests/corpus_all_31.rs` |
| R8-00 | libzed-audit | Study all 22 Rust zedc crates to inventory every reusable data structure, graph/math algorithm, codec, interning/text, diagnostic, CLI, and capability I/O primitive needed in libzed beyond zed/prelude/ to bootstrap zedc | none | `libzed/docs/bootstrap_manifest.md` |
| R8-00 | libzed-ds-math | Author pure libzed data structures and algorithms (flat arenas, dense maps/sets, bitsets, union-find, Tarjan SCC, Bourdoncle WTO, dominators, radix sort), exact unbounded math, and BLAKE3 framed hashing modules in Zed | libzed-audit | `libzed/src/ds.zed`, `libzed/src/graph.zed`, `libzed/src/num.zed`, `libzed/src/hash.zed` |
| R8-00 | libzed-text-diag | Author libzed UTF-8/span/line-index, arena string interner and SymSpell index, structured diagnostics/repair-menu renderers, binary/text codecs, and CLI parsing modules in Zed | libzed-audit | `libzed/src/text.zed`, `libzed/src/intern.zed`, `libzed/src/diag.zed`, `libzed/src/codec.zed`, `libzed/src/cli.zed` |
| R8-00 | libzed-io-sys | Author capability-safe libzed filesystem, path, process, structured logging, atomic workspace staging, and deterministic parallel worklist utilities needed by zedc | libzed-audit | `libzed/src/fs.zed`, `libzed/src/proc.zed`, `libzed/src/log.zed`, `libzed/src/parallel.zed` |
| R8-00 | libzed-verify | Verify the complete libzed bootstrap core under Rust zedc (4-way differential parity, >= 95% coverage, live_objects() == 0, pinned 1x-vs-8x PMU scaling) and tag the libzed bootstrap-core baseline | libzed-ds-math, libzed-text-diag, libzed-io-sys | `libzed/tests/` |
| R8-01 | zed-l0 | Self-hosted Layer-0 compiler-specific span, diag, intern, hash, num, and shared data structure bindings built atop libzed bootstrap core | none | `zed/compiler/span.zed`, `zed/compiler/ds.zed`, `zed/compiler/num.zed` |
| R8-01 | zed-l1 | Self-hosted Layer-1 lexer/parser/formatter, 7-generator kernel, domains, and canonical ZIR | zed-l0 | `zed/compiler/syntax.zed`, `zed/compiler/domains.zed`, `zed/compiler/zir.zed` |
| R8-01 | zed-l2 | Self-hosted Layer-2 set-theoretic types, unit resolver, and bidirectional checker/elaborator | zed-l1 | `zed/compiler/types.zed`, `zed/compiler/resolve.zed`, `zed/compiler/check.zed` |
| R8-01 | zed-l3 | Self-hosted Layer-3 interleaved CompileDag/mix stager, e-graph optimizer, and sealed verifier (including 1-to-1 fail-closed TraceOrderCert verifier) | zed-l2 | `zed/compiler/stage.zed`, `zed/compiler/opt.zed`, `zed/compiler/verify.zed` |
| R8-01 | zed-rt-port | Self-hosted libzed runtime modules and minimal Cranelift FFI codegen shim | zed-l0 | `zed/rt/libzed.zed`, `zed/compiler/clif_shim.zed` |
| R8-01 | zed-driver-port | Self-hosted incremental driver, CLI frontend, and @cost(#required) compiler scaling annotations | zed-l3, zed-rt-port | `zed/compiler/driver.zed`, `zed/compiler/zedc.zed` |
| R8-02 | stage1-build | Compile self-hosted Zed compiler sources with Rust host zedc to produce stage1 binary | none | `zed/bootstrap/stage1.zed` |
| R8-02 | stage2-3-fix | Build stage2 with stage1 and stage3 with stage2 under hermetic PATH=/nonexistent invariance, proving bit-for-bit stage2 == stage3 fixpoint | stage1-build | `zed/bootstrap/fixpoint.zed` |
| R8-02 | ddc-audit | Diverse double-compiling verification, structured scope/premises TCB reports (including TraceOrderCert self-verification of the compiled compiler), post-link native machine-code verification of TCB-critical zed-verify/zed-rt routines, and 31/31 corpus parity | stage2-3-fix | `zed/bootstrap/ddc.zed` |
| R8-02 | equiv-scale-bench | Prove exact functional and output equivalence between Rust-compiled zedc and self-compiled zedc across full self-compilation and all 31 corpus programs, and benchmark total compilation time scaling from 1 to 16 cores for both compilers as the pre-extraction apples-to-apples baseline | stage2-3-fix | `zed/bootstrap/equiv_scale_bench.zed` |
| R8-02 | rust-retire | Tag reproducible rust-bootstrap release chain, author BOOTSTRAP.md, and seal Zed0 | ddc-audit, equiv-scale-bench | `BOOTSTRAP.md`, `zed/bootstrap/manifest.zed` |
| R9-00 | stdlib-extract-audit | Post-bootstrap audit of self-hosted zedc to catalog every generally useful reusable component missing from libzed (incremental CompileDag/dirty-cone engine, PEG grammar runtime, graph/WTO/fixpoint/domain/e-graph libraries, content-addressed caches, diff/patch engines) | none | `libzed/docs/extract_plan.md` |
| R9-00 | libzed-pushdown | Extract and generalize all cataloged reusable components into modular, zero-compiler-dependency libzed packages atop the R8-00 bootstrap core with unit tests, >= 95% coverage, and pinned 1x-vs-8x PMU scaling suites | stdlib-extract-audit | `libzed/src/`, `libzed/tests/` |
| R9-00 | zedc-rebind | Refactor self-hosted zedc to import the pushed-down libzed libraries, deleting duplicated compiler-internal code and verifying measured compiler footprint reduction | libzed-pushdown | `zed/compiler/` |
| R9-00 | post-extract-reverify | Re-run hermetic stage2 == stage3 fixpoint bootstrap, re-prove exact equivalence against the R8-02 Rust-zedc baseline across all 31 corpus programs, and re-benchmark 1-to-16 core compilation-time scaling to verify zero regression after push-down | zedc-rebind | `zed/bootstrap/post_extract_verify.zed` |
| R9-01a | lsp-core | Dirty-cone incremental workspace analysis server over CompileDag with Patchable UnitImages, Prelinked-Host Fast Dev Link (zero LLD), and sub-millisecond edits | none | `zed/tooling/lsp_core.zed` |
| R9-01a | lsp-features | Hover types/domains/units, go-to-definition, semantic tokens, inlay facts, and live diagnostics | lsp-core | `zed/tooling/lsp_handlers.zed` |
| R9-01a | agent-api | Structured JSON diagnostics, verified closed repair menus, automated patch-apply RPC, and zero-shot zed-evals learnability harness over the 31-program corpus | lsp-core | `zed/tooling/agent_api.zed` |
| R9-01a | lsp-scale | Unrelated-unit edit scaling benchmark (<= 9.0x at 8x repo size) and protocol conformance tests | lsp-features, agent-api | `zed/tooling/lsp_tests.zed` |
| R9-02a | wasm-emit | WasmGC and WASI Preview 2 lowering from ZIR with compact browser runtime and exhaustive TargetHooks | none | `zed/backend/wasm.zed` |
| R9-02a | wasm-simd | Wasm SIMD128 i8x16.swizzle LUT kernels for quantized i4/t1_58 and browser Zed0 compiler build | wasm-emit | `zed/backend/wasm_simd.zed` |
| R9-02a | mcu-fixed | FPU-less Cortex-M/RV32IM static-memory lowering with Fixed(m, n) auto-integerization, CORDIC math, and exhaustive TargetHooks | none | `zed/backend/mcu.zed` |
| R9-02a | hdl-synth | Static-shape --total bounded-queue hardware synthesis mapping Tier 1-3 TraceOrderCert wavefront hyperplanes and Delta(C) > 0 delay cycles to combinational DAGs and clocked Verilog/SystemVerilog pipelines (statically rejecting combinational loops) | mcu-fixed | `zed/backend/hdl.zed` |
| R9-02a | edge-oracle | Cross-target Wasm, MCU QEMU, and HDL simulation differential parity against zed-kernel | wasm-simd, hdl-synth | `zed/backend/edge_tests.zed` |
| R9-02b | mlir-llvm | MLIR/LLVM optimizing backend and GPU dialect lowering with exhaustive TargetHooks, hierarchical ZirLayout GPU shared-memory/MMA distribution, target-aware DeviceTypeEncoder + device DLPack handoff, and vendor-abstracted GPU PipelineBackend (mbarrier warp-suspend / ROCm atomic ring / Metal threadgroup) | none | `zed/backend/mlir_llvm.zed` |
| R9-02b | approx-quant | Opt-in quantization and integerization (i1/i2/i4/i8, fixed-point, fp4/fp6/fp8 incl. CDNA3 #fp8_*fnuz, fp16/bf*, microscaling), non-matmul fast approximations, and BilinearCert-verified Ozaki II l-limb GPU fp64 emulation (arXiv:2609.37693, IEEE-exact default) | mlir-llvm | `zed/backend/approx_quant.zed` |
| R9-02b | dist-exec | Distributed execution runtime and cross-device wave/GPU-barrier scheduling driven strictly by verified TraceOrderCert Naiad frontiers and hyperplane ranks | mlir-llvm | `zed/backend/dist_exec.zed` |
| R9-02b | gpu-verify | GPU/distributed differential parity, BilinearCert verification of all checked-in Ozaki II l-limb tables (INT8/FP8/FP6/FP4) prior to kernel emission, --debug-nan-origin numerical stage provenance vs zed-kernel, error-bound auditing for opt-in approx/quantized code, and scaling harness | approx-quant, dist-exec | `zed/backend/gpu_verify.zed` |
| R9-01b | repl-script | Incremental JIT REPL and single-file script runner sharing CompileDag query caching | none | `zed/tooling/repl.zed` |
| R9-01b | doc-cover | zedc doc generator (@docHidden, zedc doc --test), zedc test --only/--skip + seeded property shrinking, zedc cover branch coverage reporter, and mutation testing CLI | none | `zed/tooling/doc_cover.zed` |
| R9-01b | live-debug | Time-travel Replay/Continue live edit debugger and visual keypath provenance inspector (surfacing debug-only --debug-nan-origin numerical stage provenance) | repl-script | `zed/tooling/live_debug.zed` |
| R9-01b | sketch-ide | VS Code extension, visual DAG margin, live documents, and interactive sketchbook notebooks | live-debug | `zed/tooling/sketchbook.zed` |
| R9-01b | tooling-suite | End-to-end REPL, Replay/Continue edit-reuse, doc, and coverage regression tests | doc-cover, sketch-ide | `zed/tooling/tooling_tests.zed` |
| R9-01c | docs-curriculum | Design breadth-first-search (BFS) user documentation curriculum and collapsible topic/sub-topic treeview opening with a showcase of Zed's unique strengths and advantages over other languages, prioritizing rapid-productivity essentials first and placing the deepest esoteric internals last | none | `docs/site/toc.json`, `zed/tooling/docs_site.zed` |
| R9-01c | docs-live-runner | Build live real-time client-side browser execution harness over the R9-02a Wasm Zed0 compiler and R9-01b live evaluator so every code example is editable in-place with instant output updates, type/domain/unit inlays, closed repair menus, and reset controls | none | `docs/site/runtime/` |
| R9-01c | docs-visualizers | Build interactive visualizers including a hierarchical multi-level Map/family HTML table renderer using colspan to group items higher in the keypath plus graphical visualizers for DAGs, wavefronts, frame rings, DBSP waves, persistent trees, type/domain lattices, tensors, and units | docs-live-runner | `docs/site/visualizers/` |
| R9-01c | docs-content | Author thorough BFS user documentation covering all Zed features from showcase overview and quickstart fundamentals through advanced internals with editable live examples and explicit guided in-place experimentation prompts illustrating syntax, semantics, and interesting behavior | docs-curriculum, docs-visualizers | `docs/site/pages/` |
| R9-01c | docs-verify | Automated doc-site verification suite (zedc doc --test and Wasm-vs-kernel oracle parity) checking all interactive examples, colspan multi-level map tables, graphical visualizers, treeview/anchor integrity, and responsive real-time edit latency | docs-content | `docs/site/tests/` |
| R9-02c | pure-zed-be | Pure-Zed x86-64 and ARM64 instruction selection, register allocation, Patchable UnitImages, and ELF/Mach-O emission removing Cranelift | none | `zed/backend/native_x64.zed`, `zed/backend/native_arm64.zed` |
| R9-02c | ring2-crypto | Ring-2 standard libraries including @cryptosafe constant-time primitives, HTTP/TLS, JSON/Protobuf, and math | none | `zed/lib/crypto.zed`, `zed/lib/net.zed` |
| R9-02c | self-proofs | Machine-checked checker self-proofs (including self-hosted TraceOrderCert against Lean 4 --trust=0 sound_trace_order_cert), static single-binary release packaging, and LLVM differential oracle | pure-zed-be | `zed/verify/self_proofs.zed` |
| R9-02c | flagship-apps | Real-world benchmark ports, reactive browser layout engine, and Ring-3 flagship applications | ring2-crypto, self-proofs | `zed/apps/layout_engine.zed`, `zed/apps/benchmarks.zed` |
| R9-02c | ecosys-audit | Industry conformance suites, zero-shot zed-evals corpus regression, push-down audits, and pure-Zed vs LLVM parity/performance sign-off | flagship-apps | `zed/apps/conformance.zed` |

## Pipelined Cross-Review (Off-DAG)

Multi-reviewer cross-review runs **behind active code creation** (off-DAG) so auditing and back-patching never block forward DAG tasks. Every confirmed finding is verified on its own merits against source, `design/`, and `RUST_STANDARDS.md`, back-patched concurrently with downstream development, and verified across all downstream workspace tests, `>= 95%` R/F/L `llvm-cov`, 4-way differential parity, and `1x`-vs-`8x` hardware-PMU scaling benchmarks before landing. **Mandatory audit regression rule:** because any confirmed audit defect proves the originally merged tests or benchmarks missed it, every confirmed fix must add a dedicated, non-vacuous regression test (for functional, soundness, verifier, parity, or hygiene defects) and/or a dedicated `zed-benchkit` hardware-PMU `1x`-vs-`8x` scaling benchmark (for complexity, scaling, or allocation defects) reproducing the exact failure mode.

| Scope | Status | Back-Patch Waves & Notes |
|---|---|---|
| `R0–R3-02h` | Active (Round-7 `100%` sealed across `DRV`/`CHK`/`XTASK`/`ZIR`! Round-8 confirmatory convergence unlocked!) | R1–R6 100% sealed (`f8564edf3`..`de0f95fe6`); Round-7 4-reviewer convergence audit adjudicated (`META7.md`, `14` distinct blocking + `1` spec ruling `A08` + `11` non-blocking, `1` FP `A13` rejected) and **100% sealed**: **`R7-CONV-DRV`** (`338c9b231`, `9/9` prod files `97.18% R`, `15/15` PMU `<= 8.88x`), **`R7-CONV-CHK`** (`64a07ef9d`, `32/32` prod files `97.05% R / 99.83% F / 97.28% L`, `14/14` PMU `<= 7.91x`), **`R7-CONV-XTASK`** (`cfe37424a`, `3/3` prod files `97.63% R / 98.80% F / 98.10% L`), and **`R7-CONV-ZIR` sealed** (`10/10` prod files `96.87% R / 99.54% F / 98.22% L`, `5/5` PMU `<= 8.41x`, incl. `validate_ports_r7_mutual_scc_ring` `8.14x`); ready for Round-8 confirmatory sign-off. |
| `M-A1` (`R0-01` / `R3-02a` retroactive enhancement) | Sealed (off-DAG) | **A1:** GF(2)-linear bit-swizzle & two-level affine+XOR bijections (`CatalogEntry::BitSwizzleAffine = 10`, stack-only `O(W^2)` `[u64; 64]` solver in `zed-domains`, `outer_affine` preserved end-to-end, `ZirCatalogEntry::BitSwizzleAffine` + `is_affine()` guard in `zed-zir`/`zed-check`); **A4:** `zed_benchkit::black_box`/`keep` DCE barriers and zero-allocation `ThroughputUnit`/`ThroughputReport` in `zed-benchkit` (`RUST_STANDARDS.md` updated). Sealed at `97.50% R / 100.00% F / 98.77% L` across all 26 executable prod files (`452/452` fns), 4-way differential `.rekey` swizzle parity (`< 1 MB` stripped ELF, `live_objects() == 0`), and 6/6 hardware-PMU scaling suites PASS. |
| `M-A2` (`R0-03` / `R1-08b` / `R3-02h` retroactive enhancement) | Sealed (off-DAG) | **A2:** Optimization-dependent `Severity::Remark` diagnostic channel in `zed-diag` + opt-in `--remarks=<none\|all\|opt\|reuse\|tailcall>` & `--deny-warnings` in `zed-driver`/`zedc` (`0 -> 0` bytes `ExpectZero` when disabled, excluded from `--deny-warnings` per `P13(2)`); **A3:** read-only per-function lowered CLIF & native `vcode` inspection hook (`zed_codegen::inspect_function_codegen`, `zedc inspect --emit clif\|vcode`, zero runtime/AOT binary impact). Sealed at `96.69% R / 100.00% F / 98.98% L` across all 14 prod files, 4-way differential parity (`< 1 MB` stripped ELF, bit-identical bytes `--remarks=all` vs `--remarks=none`), and 7/7 hardware-PMU scaling suites PASS. |
| `R3-03a2` (TCB audit back-patch) | Sealed (off-DAG) | Independent `R3-03b2/law-replay` and `fuse-check` TCB audits surfaced 4 over-permissive law guards (`3c918b114`: Laws 19, 20, 23, 28 + permanent 28-law `law_replay_roundtrip.rs`) and 2 fusion guards (horizontal slot-0 stale `AliasClass::Unique` downgrade in `emit_horizontal.rs`, transitive outer-lambda `fuse_region_cannot_fail` across `guards.rs` & `analyze_high.rs`, sealed with `R3-03b2/mutation-audit` + permanent `pipeline_verify_audit.rs`). |
| `R3` | Active (off-DAG behind `R4`; Round-3 `100%` sealed across `T2`/`T1a`/`T3`/`XTASK`/`T1b`! Round-4 confirmatory convergence unlocked!) | Ring `R3` 100% sealed (`R3-01`..`R3-04` Done at `dba44a1a3`); Round-1 `5/5` sealed (`7c6836f70`..`80619561d`); Round-2 `3/3` + `R3R2-20` sealed (`3cf3a5238`, `d8e0ef4a3`, `087dc5d87`, `de0f95fe6`); Round-3 4-reviewer convergence audit adjudicated (`META3.md`, `13` confirmed blocking + `9` non-blocking, `1` FP rejected) and **100% sealed**: **`R3-R3-T2`** (`d75f68b9c`, `7/7` prod files `97.29% R`), **`R3-R3-T1a`** (`13/13` prod files `96.21% R / 99.71% F / 97.43% L`, `38/38` PMU `<= 8.42x`), **`R3-R3-T3`** (`706135e8f`, `8/8` exec prod files `97.45% R / 100.00% F / 98.04% L`, `8/8` PMU PASS), **`R7-CONV-XTASK`** (`cfe37424a`, `Astra NB-2`, `Claude Q3`), and **`R3-R3-T1b` sealed** (with `R7-CONV-ZIR`: `10/10` prod files `96.87% R / 99.54% F / 98.22% L`, `reuse_loop.rs` `96.08% R / 100% F / 99.32% L`, `5/5` PMU `<= 8.41x`); ready for Round-4 confirmatory sign-off. |
| `Audit-Backfill` (Retrospective `#1077`) | Sealed (`12/12` slices — 100% of all 121 historical `#1077` gaps closed!) | Retrospective audit of all 8 sealed historical ledgers (`478` validated fixes -> `121` actionable regression/benchmark gaps partitioned into `BF-1`..`BF-6`): **`BF-1` sealed** (`1e5789364`, 17/17); **`BF-3a` sealed** (`d8e0ef4a3`, 15/16); **`BF-5` sealed** (`89f75934a`, 15/15); **`BF-3b` sealed** (`90d3e08fa`, `zed-resolve` + workspace `Rc`/`Arc` ban); **`BF-6a` sealed** (`3dc2c6159`, `zed-opt` + `zed-verify`, `8/8` PMU `6.51x–8.29x`); **`BF-2` sealed** (`c5c53d4a5`, `zed-kernel`, `24/24` prod files `96.88% R`); **`BF-6b-CG-CLI` sealed** (`76f71d68a`, `zed-codegen` + `zedc`, `10/10` PMU `<= 8.02x`); **`BF-4-STAGE` sealed** (`c2528a446`, `zed-stage`, `16/16` PMU `<= 8.41x`); **`BF-4-ZIR-TY` sealed** (`5ddc1ddea`, `zed-zir`, `7/7` prod files `97.34% R`); **`BF-6b-DRV` sealed** (`f4e191369`, `zed-driver`, `oracle.rs` `95.17% R`, `8.18x` PMU); **`BF-4-CHK` sealed** (`8f58b87e2`, `zed-check` + `zed-kernel`: `S4-14`, `S4-20`, `S4-22` `78.29x -> 6.87x`, `R2-C04`, `10/10` prod files `96.71% R`); **`BF-4-A311` sealed** (`zed-types` + `zed-check`: strict open-record rejection in `is_valid_key_type`/`is_finite_collection`, `closed_record` display/ctor lowering, `is_valid_key_type_declared_fields`, `is_finite_iterable`, `6/6` prod files `97.38% R / 100.00% F / 98.00% L`, `35` PMU `<= 8.43x`). |
| `R4` | Active (Round-2 adjudicated `META2.md`; `R4-R2-T1` active, `T2`–`T4` queued!) | Ring `R4` 100% sealed (`R4-01a`..`R4-02b` Done); Round-1 `9/9` sealed (`8c6a26965`..`1f655ba2c`); Round-2 3-reviewer cross-review adjudicated (`META2.md`, `32` confirmed items across `29` blocking + `3` non-blocking, `0` false positives; `reuse_loop.rs` coverage already closed at `b445eefb7` `96.08% R`): partitioned into 4 strictly file-disjoint tracks **`R4-R2-T1`** (active: `zed-types` + `zed-rt` + `xtask`), **`R4-R2-T2`** (`zed-verify` termination + `zed-stage` wiring), **`R4-R2-T3`** (`RecFuse`/TRMC + `zed-codegen` `@fuel`/`loop_gen`/`FrameCallable` + `#27` convergence), and **`R4-R2-T4`** (`zed-check` `loop_check`/disjoint/WTO + `zed-zir` frames). |
| `R5` | Scheduled behind `R6` | Launches when `R5-02b` completes, running concurrently with `R6`. |
| `R6` | Scheduled behind `R7` | Launches when `R6-03` completes, running concurrently with `R7`. |
| `R7` | Scheduled behind `R8` | Launches when `R7-03b` completes, running concurrently with `R8`. |
| `R8` | Scheduled behind `R9` | Launches when `R8-02` completes, running concurrently with `R9`. |
| `R9` | Scheduled at release close | Final multi-reviewer convergence pass over Ring `R9` before release completion. |

## Completion log

### R0-01 — 2026-11-29T08:36:03Z

Refactored workspace (`a0f6e8d36`) into a strictly acyclic 5-layer crate DAG with LLD linking, strict workspace lints (`unsafe_code = "forbid"` default, zero interior-mutability exemptions), `zed-benchkit` (`3` tests), and `xtask` (`4` tests). Verified cold `cargo check` in `5.88s`, incremental check in `0.31s`, and `94.14%` baseline coverage; eliminated dylib build hacks and duplicate `object` dependencies.

### R0-02 — 2026-11-29T08:36:03Z

Published `RUST_STANDARDS.md`, updated `README.md`, established the authoritative `R0`–`R9` `docs/plan_dag.md`, and wired the live DAG visualizer (`a0f6e8d36`, later extracted to standalone `make-no-mistakes` at `1054e53ec`). All `162/162` initial viewer tests passed with `0` validation problems, unifying plan tracking into a single validated Markdown document.

### R0-03 — 2026-11-29T10:04:42Z

Implemented `zed-span` (`8` tests) and `zed-diag` (`7` tests) in Wave 1 (`bad0c5ef4`): `Copy` `FileId`/`Span` handles, `O(1)` block-indexed `LineIndex`, `SourceMap`, structured `DiagDoc` IR, verified `Repair` menus, and deterministic plain/ANSI/JSON renderers. Eliminated fragile Unicode-noncharacter sentinel formatting while keeping all scaling benchmarks `<= 8.15x` at `8x` input.

### R0-04 — 2026-11-29T10:04:42Z

Implemented `zed-intern` (`16` tests) and `zed-hash` (`14` tests) in Wave 1 (`bad0c5ef4`): contiguous UTF-8 arena `StringInterner` with `Copy SymId(u32)`, `O(L)` SymSpell `SpellingIndex`, dense `SymMap`/`SymSet`, domain-separated length-framed BLAKE3 `Digest`, and fixed-seed `DetHasher`/`SplitMix64`. Eliminated randomized hashing and heap-duplicated `Arc<str>` identifiers across compiler passes.

### R0-05 — 2026-11-29T10:04:42Z

Implemented `zed-num` (`15` tests, `99.62%` line coverage, `1x -> 8x` scaling `7.94x–8.01x`) in Wave 1 (`bad0c5ef4`): exact unbounded `Int` with inline `i64` fast path, canonical reduced `Rat` with exact cross-type ordering, IEEE `totalOrder` `CanonF64`/`CanonF32`/`CanonF16`/`CanonBf16`, double-double `float_pow_int`, and refusal-safe `gcd`/`lcm`/`crt`. Removed complex runtime prime-power towers in favor of exact, overflow-safe arithmetic.

### R0-06 — 2026-11-29T10:04:42Z

Implemented `zed-syntax` foundation (`97.82%` line coverage, `1x -> 8x` scaling `7.96x–8.15x`) in Wave 1 (`bad0c5ef4`): verified PEG grammar engine over `zed/grammar/*.peg`, 31-program corpus manifest/harness, lean ASCII+Bidi+NFC lexer, flat-arena `AstArena`, Pratt expression parser, and panic-free minimal-parentheses round-trip formatter with zero `zed-kernel` dependency.

### R0-07 — 2026-11-29T10:04:42Z

Implemented `zed-kernel` (`32` tests, `97.44%` lines / `100.00%` functions, `1x -> 8x` scaling `7.90x–8.00x`) in Wave 1 (`bad0c5ef4`): flat `TermArena`, demand-driven lazy 7-generator evaluator (`Fam`..`Port`), explicit-frame iterative stack, canonical balanced-tree and compensated float folds, commit-buffered `Fix`, and `G1`–`G10` finite-model law tests. Wave 1 landed with `293/293` combined tests passing in `12.27s`.

### R0-08 — 2026-11-29T16:23:21Z

Added shared Layer-0 `zed-ds` (`9` tests + `7` scaling benchmarks, `98.13%` line coverage, `1x -> 8x` scaling `7.70x–8.17x`, `0` external runtime deps) in Wave 2a (`1c52ef5a9`): `Arena`/`DenseMap`, `BitSet`, `UnionFind`, CSR `DiGraph`, Kahn `topo_sort`, iterative Tarjan SCC, Bourdoncle WTO, Cooper-Harvey-Kennedy dominators/frontiers, and stable LSD radix sort — completing Layer `R0` (`8/8`) and preventing cross-crate graph/DS duplication.

### R1-03a — 2026-11-29T16:23:21Z

Implemented standalone `zed-rt` native runtime core (`85 KB` `.rlib`, zero compiler/kernel deps, `1x -> 8x` Perceus reuse scaling `7.99x` work / `1.00x` heap bytes) in Wave 2a (`1c52ef5a9`): 16-byte `#[repr(C)]` `Word` ABI, explicit `RtContext`, single-allocation RC heap with iterative drop worklist, AVL UTF-8 ropes with proved `LEAF_COALESCE_BYTES = 512`, tuples/arrays/bigints/atoms/closures, `StackGuard`, and `extern "C" zed_rt_*` entrypoints.

### R1-01 — 2026-11-29T16:23:21Z

Completed `zed-syntax` R1 polish (`36` crate tests, `98.06%` line coverage, `1x -> 8x` scaling `7.78x–8.01x` work / `8.00x–8.15x` heap bytes) in Wave 2a (`1c52ef5a9`): bounded `O(1)` cycle-closing Squirrel left recursion in the PEG engine/verifier, single-pass `O(N)` non-cascading multi-error parser recovery, rich `SyntaxDiag` repair menus, and corpus round-trip regressions.

### R1-02a — 2026-11-29T17:54:54Z

Implemented `zed-domains` scalar abstract domains (`1054e53ec`): exact unbounded `IntInterval`, IEEE `totalOrder` `FloatInterval` (`f64`/`f32`/`f16`/`bf16`), modular `Congruence` with explicit `ModulusOverflow` refusal, canonical `FiniteSet`, Granger reduced product, and Bourdoncle WTO chaotic fixpoint solver reusing `zed-ds`. Verified zero wall-clock caps and deterministic convergence.

### R1-02b — 2026-11-29T17:54:54Z

Implemented `zed-domains` tractable `O(n log n)` relational core (`16` crate tests, `98.06%` line coverage, `1x -> 8x` scaling `7.87x–8.74x` work / `8.00x–8.01x` heap bytes) in Wave 2b (`1054e53ec`): sparse difference-constraint graphs, doubled-variable UTVPI closure, acyclic exact-`Rat` linear systems, backward preimage narrowing, and deterministic `DomainRefusal` outside the tractable fragment.

### R1-03b — 2026-11-29T17:54:54Z

Implemented `zed-rt` R1 capability ports, resource limits, and deterministic replay (`22` crate tests, `322 KB` total `.rlib`, `98.33%` line coverage, `1x -> 8x` scaling `7.99x–8.52x` work / `1.00x–8.23x` heap bytes) in Wave 2b (`1054e53ec`): zero-`unsafe` canonical OS symlink containment in `PortCaps`, checked `MainLimits` (`#invalidLimit`), `MemoryPortHost`/`StdPortHost`, and binary `ZEDRLOG1` `RecordingHost`/`ReplayHost`.

### R1-05 — 2026-11-29T17:54:54Z

Implemented `zed-resolve` (`29` crate tests, `97.49%` lines / `100.00%` functions, `1x -> 8x` scaling `<= 8.11x`) in Wave 2b (`1054e53ec`): lexical scopes, 4-tier declaration-order-invariant lookup, `O(L)` typo suggestions via `zed-intern`, conservative call-graph SCCs via `zed-ds`, selective imports, and visibility checks with zero `zed-kernel` dependency.

### R1-06a — 2026-11-29T17:54:54Z

Implemented Layer-1 RVSDG `zed-zir` (`99.29%` lines / `99.46%` functions, `1x -> 8x` scaling `7.98x–8.10x` work / `7.96x–8.00x` heap bytes) in Wave 2b (`1054e53ec`): flat `ZirModule` arena with 8-byte `Src` and `EdgeFact`s, iterative acyclicity/arity/dominance/orphan validator, `O(V+E)` alpha-invariant BLAKE3 content addressing with de Bruijn disambiguation, and lossless text+binary codecs hardened with cumulative `pending_slots` anti-OOM bounds.

### R1-04 — 2026-11-29T21:24:16Z

Implemented `zed-types` set-theoretic type engine (`43` crate tests, `21` prod files `<= 499` LOC, `97.42%` lines / `98.87%` functions, `1x -> 8x` scaling `7.07x–8.04x` work / `8.00x–8.02x` heap bytes) in Wave 3a (`5822a31be`): hash-consed flat `TypeArena`, wide `CarrierMask`, canonical sorted DNF normalizers, iterative `Vec<EmptyFrame>` semantic emptiness/subtyping with deterministic `TypeRefusal`, sound `without_atoms` pruning, and structured `TyDoc` printing. Caught and fixed unsound function-holding tuple difference simplification during review.

### R1-06b — 2026-11-29T22:19:59Z

Implemented `zed-zir` Perceus RC memory planner (`53` crate tests, `98.80%` lines / `99.61%` functions, `1x -> 8x` scaling `8.00x–8.05x` work / `7.98x–7.99x` heap bytes) in Wave 3b (`0a5e81320`): iterative `O(V+E)` backward liveness, borrowed-vs-owned inference, exact `Dup`/`Drop` insertion with `Gamma`/`ElseHandle` branch reconciliation, `Unique` alias refinement, `TryReuse` pairing, and static `verify_rc_balance` while keeping `zed-zir` strictly in Layer 1.

### R1-07a — 2026-11-29T22:19:59Z

Implemented `zed-check` bidirectional R1 type checker (`21` prod files `<= 493` LOC, `97.55%` lines / `99.22%` functions, `1x -> 8x` scaling `7.08x–8.57x` work / `7.56x–7.88x` heap bytes) in Wave 3b (`0a5e81320`): dual-trail undo `TrialTx`, occurrence and short-circuit `&&`/`||` narrowing, preimage refinement, UFCS/overload/arrow-intersection calls, failure-atom bubbling (`else #atom -> d`), `Float`/`Num` prelude aliases, and verified `TyDoc` repairs. Caught and closed an `Expr::Is` RHS validation gap during audit.

### R1-07b — 2026-11-29T23:36:48Z

Implemented `zed-check` typed AST-to-ZIR elaboration and kernel oracle bridge (`19` files `<= 496` LOC, `97.10%` lines / `100.00%` functions, `1x -> 8x` scaling `7.80x–7.85x` work / `7.92x–7.96x` heap bytes) in Wave 3c (`a3385d516`): iterative lowering emitting verified `EdgeFact`s, refusal of untypechecked inputs (`ElabError::UntypecheckedInput`), minimal free-variable closure conversion holding per-object refcounts, direct `zed-kernel` translation, and automatic `validate_module` + `plan_module_rc` + `verify_rc_balance` verification.

### R1-07c — 2026-11-30T02:03:16Z

Implemented interleaved Check/PE compilation DAG foundation across `zed-check/src/cone.rs` and `zed-stage` (`26` crate tests, `18` files `<= 499` LOC, `97.29%` lines / `99.62%` functions, `1x -> 8x` scaling `7.54x–8.44x` work / `7.76x–8.01x` heap bytes) in Wave 4a (`a4c728af0`): barrier-aware cone checking, zero-duplication `pe_dirty` barrier (`max_check_executions <= 1`), WTO iterable SCCs, shortest-cycle `Once` witnesses, deterministic `StageLimits(W, M)`, and `ResidualZir` folding preserving `PreSpecZir` BLAKE3 invariance.

### R1-08a — 2026-11-30T02:03:16Z

Implemented `zed-codegen` direct SSA Cranelift JIT backend + `proof-opts` (`a4c728af0`, JIT compile scaling `7.97x` work / `8.33x` heap bytes, execution `7.99x` / `0 B` heap): zero per-def stack spilling and zero interpreter fallback, `EdgeFact`-driven unboxed scalar promotion, proved trap elision, constant/singleton folding, pure DCE/LVN, Perceus `TryReuse` lowering, minimal refcounted closures, `zed_rt_stack_enter`/`leave` recursion guards on recursive functions and closures, and bit-identical `Cranelift JIT == zed-kernel` parity.

### R1-08b — 2026-11-30T02:03:16Z

Implemented `zed-codegen` AOT ELF/DWARF5 object emission and `ld.lld` linking (`37` crate tests across `33` files `<= 496` LOC, `98.93%` lines / `99.71%` functions, AOT emit `1x -> 8x` scaling `7.68x` work / `8.07x` heap bytes) in Wave 4a (`a4c728af0`): standalone stripped `425.9 KiB` native binaries (`< 500 KiB`), `COMPILER_SYMBOL_DENYLIST` asserting `0` compiler/kernel/Cranelift symbols, aligned `.rodata` atom tables, iterative `format_word_canonical`, and fail-closed `.rodata` blob validation.

### R1-09 — 2026-11-30T03:02:27Z

Sealed end-to-end Layer `R1` (`15/15` complete, `425/425` workspace tests, `30/30` scaling benchmarks `<= 9.0x`, `zed-driver` `30` tests + `zedc` `6` tests, `98.63%` lines / `100.00%` functions, driver scaling `7.28x–7.97x` work / `7.53x–7.97x` bytes) in Wave 4b (`76706b3cb`): DAG-driven `zedc run/build/check/fmt/test/replay/info` producing `424.9 KiB` stripped AOT ELFs, permanent `JIT Pre-PE == JIT Post-PE == AOT ELF == zed-kernel` differential oracle, and `max_check_executions == 1`. Caught and fixed quadratic repair-edit validation (`17.46x -> 7.53x` bytes) and unified Tarjan SCC emission in `KernelOracle`.

### R2-01 — 2026-11-30T05:31:05Z

Implemented structural `struct` records, width subtyping, `with` updates, UFCS methods, infix calls, and overload coherence (`7cfc4aee1`, `64` prod files `97.02%` regions / `99.65%` functions / `97.52%` lines, `21/21` scaling `5.74x–8.50x` work / `6.80x–8.02x` heap bytes): open/closed `{..}` record types, DAG-memoized `import` expansion, `Term::RecordWith` preserving open/union fields identically to ZIR `PrimOp::RecordWith`, tag-level constructor atom bubbling (`PrimOp::IsAnyAtom`), alpha-invariant field-sorted `ZirType::Record` hashing, and zero-threshold `OverloadBuckets`.

### R2-03 — 2026-11-30T05:31:05Z

Implemented multi-file units, acyclic import linking, transitive capability grants, and `@hash` pinning (`7cfc4aee1`, Wave 5a totals: `966` tests passing, `91/91` scaling benchmarks `<= 8.74x`): symlink-safe workspace discovery and linking across UFCS/infix/prelude/nested imports, `local`/`pub` visibility enforcement, reached-call-DAG capability grant auditing blocking diamond import bypasses, and collision-free BLAKE3 `@hash` + `O(N log N)` `zed.pins` verification (`zedc pin --check` rejecting corrupt hashes and pruning stale pins).

### R2-02 — 2026-11-30T09:03:08Z

Completed algebraic unions, exhaustive set-theoretic `match`, native sorted-field records, and `O(1)` dense `br_table` switch codegen across Parts 1 (`a43e17c7e`: `505` workspace tests, `96.81%` regions / `99.59%` functions / `97.56%` lines, `9` new scaling benchmarks `6.03x–8.19x` with zero `2^k` nested or-pattern blowup) and 2 (`edd843149`: `525` workspace tests passing, `96.30%` regions / `100.00%` functions / `97.80%` lines across `27` touched/new files, **`1.00x` `O(1)` `br_table` switch dispatch**, **`1.00x`-byte Perceus in-place record reuse**, all workspace scaling `<= 8.77x`, full 4-way `zed-kernel == JIT Pre-PE == JIT Post-PE == AOT ELF < 1 MB` differential parity). Caught and solved during independent audits: dependency-ordered `PatGuardPlan` runtime distinguishability (`E_UNDISCRIMINATED_PAT`), `0.0`/`-0.0`/`NaN` float pattern soundness, `zed-stage` `Decl::Struct`/UFCS wiring, 1-arm multi-key or-pattern UAF on unique heap scrutinees, first-match-wins duplicate-atom `ElseHandle` dispatch, COW self-cycle prevention in unique `record_with_or_reuse`, and iterative `CloseGuard` unwrapping.

### R2-04 — 2026-11-30T12:22:32Z

Completed Zed standard prelude (`zed/prelude/{core,math}.zed`), BLAKE3-hashed prelude loader & multi-unit UFCS linker, dominator tail-lambda contification, and zero-frame Cranelift tail-call lowering across Parts 1 (`b9a02666f`: `564` workspace tests across `202` suites; Track A `96.96% R / 100.00% F / 98.04% L`, `5.06x` prelude compile & `5.71x` multi-unit zero-arg UFCS scaling; Track B `contify-zir` `96.98% R / 100.00% F / 98.06% L`, `7.44x–7.98x` work / `7.79x–8.05x` bytes) and 2 (`d9e121f6b`: `1,148` workspace tests passing across `412` suites, `96.21% R / 100.00% F / 99.15% L` across `11` prod files, **`8.00x` work / `1.00x` bytes `160k`-step tail recursion under `stack_limit = 32`**, `7.79x` work / `8.71x` bytes contify+lower scaling, full Layer `R2` 4-way differential parity `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB` with alpha-invariant ZIR snapshots) — sealing **100% of Architectural Layer `R2` (`3/10` Rings, `27/59` Goals, `140/280` Tasks)**. Caught and solved `15` independent audit defects across Tracks A/B and Part 2, including quadratic multi-unit UFCS probing (`31.1x -> 5.71x`), nested `HostGroup` capture dominance & joint Fluet-Weeks dominator fixed-point iteration, loop-carried `I8` `owned_flag` RC accounting on borrowed tail parameters, boxed `PreparedModule::Owned`, and redundant `validate_module` elimination.

### R3-01 — 2026-11-30T15:33:27Z

Completed persistent vectors (`pvec` radix-32), canonical insertion-order-independent AVL `Map(K, V)` and `Set(T)` (`pmap-set`), zero-copy refcounted `Bytes` slices, exact `i128` `Range` iterators (`bytes-range`), first-class collection types + 27 collection ZIR `PrimOp`s + checker + `KernelOracle`, and native Cranelift JIT/AOT lowering (`coll-codegen`) across Parts 1 (`9e960bdb4`: `616` workspace tests passing; `zed-rt` `97.57% R / 100.00% F / 98.18% L`, `14/14` scaling `<= 8.81x`; `zed-{types,zir,kernel,check}` `97.18% R / 99.71% F / 98.32% L` across `61` prod files, all scaling `<= 8.95x`) and 2 (`31e2a1eef`: `1,254` workspace tests passing, `54/54` scaling benchmarks `<= 9.0x`, `97.10% R / 100.00% F / 98.47% L` across `16` prod files, **`1.00x` Perceus reuse bytes** on `pvec`/`pmap`/`bytes`/`range`, `1.00x` work & bytes on zero-copy `Bytes` slicing, full 4-way differential parity `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB` with `0` compiler symbols and `live_objects() == 0`). Caught and solved `12` independent audit defects across Tracks A/B and Part 2, including `BytesBuf` tag dispatch & atom comparator antisymmetry, zero-alloc LR/RL Perceus rotations (cutting heap bytes 31%), strong OOM-safe `pmap`/`pvec_pop` ownership, data-atom key/element preservation, 0-based ordinal `Range` indexing, `O(V+E)` memoized DAG finiteness & collection-type traversal (eliminating `O(2^D)` blowup), `AtomTable` OOM threading, and exact `BigInt` `mod_floor` strided open-range membership.

### R3-02a — 2026-11-30T19:57:13Z

Completed keypath provenance, the 9-entry algebraic injectivity witness catalog, remap conservation and keyed grouping, and layout-abstract ZIR lowering (`29/59` macro goals, `149/281` tasks) across Parts 1 (`2a3e9485d`: `1,364` workspace tests passing, max scaling `8.36x` work / `8.19x` bytes; `keypaths` `95.93% R / 99.28% F / 98.46% L` in `zed-kernel` + `zed-zir`; `witness-cat` `97.43% R / 100.00% F / 98.11% L` in `zed-domains` + `zed-check`) and 2 (`cc2762ee3`: `remap-check`, `group-check`, `remap-zir`, `96.94% R / 99.88% F / 98.69% L` across `59` prod files, `7.20x–8.45x` scaling): immutable `KeyPath`/`KeyStep`/`FactAddr` lineage maps with α-invariant BLAKE3 hashing and codecs, spec-versioned 9-entry injectivity witnesses with structural collision counterexamples, remap conservation and grouping (`as`/`into`, flat & nested tupled keys, `.inverse`, `discardTopDown`, explicit `ClassesMode`), layout-abstract RVSDG `reindex`/`group`/`discard` lowering with witness certificates and `KernelOracle` parity, and `design/` Logical KeyPath vs. Physical Layout updates. Sealed together with the companion benchmark and hot-path wave (`d531659bd`: `98.31% R / 100.00% F / 99.08% L`, all `11` hardened suites `<= 8.84x`): coupled work/time metrics and `BytesExpectation::{MustAllocate, ExpectZero}` in `zed-benchkit`, zero-alloc inline scalar comparisons in `zed-codegen/src/rt_cmp.rs` (`driver_jit_runtime_exec` `-22.8%` retired instructions, `2.56 MB -> 0` bytes `ExpectZero`), and iterative bottom-up balanced-tree `crt_many` in `zed-num/src/arith.rs` (`8.16x` work / `8.62x` bytes on `k = 64 -> 512`).

### R3-02b1 — 2026-11-30T21:11:37Z

Implemented standalone persistent `WB(3, 2)` weight-balanced augmented trees (`PamTree`) with monoid summary tags, `O(m log(n/m + 1))` bulk split/join/join3 (`9` `Join3Policy` forms), 34-limb exact IEEE nearest-even `ExactF64Acc`, bit-exact right-to-left `CanonicalF64Sum`, zero-alloc heavy-first iterative `Drop`, and Perceus `rc == 1` in-place reuse (`8e9127d0e`: `97.52% R / 100.00% F / 98.67% L` across `15` prod files, `0 -> 0 B` unique update reuse, `1.24x–1.28x` `O(log n)` query scaling, `11/11` `scaling_pam` checks PASS). Sealed alongside the Wave 7a cross-crate audit remediation commit (`3cba41de9`) closing confirmed correctness and performance findings across `zed-syntax`, `zed-domains`, `zed-resolve`, `zed-zir`, `zed-kernel`, and `design/` (`open-permission Fn` vs. bounded `Morphism` variance and Euclidean `div` / positive-modulus `mod`).

### R3-02h — 2026-12-01T03:34:34Z

Completed sealed-layer soundness fixes, Layer-0 hardening, Perceus+ RC restitution, and canonical-source agent diagnostics/CLI across 4 verified seal commits (`be8659249`, `d6d5d044d`, `a4ca2651f`, `494e4697c`): iterative Lengauer-Tarjan dominators, loop-nesting-forest WTO, terminal-safe diagnostic rendering, `NaN^0`/`crt` validation, and `zed-benchkit` `WorkExpectation` + PMU toggle (`be8659249`); `else`/match payload & `not_atom` soundness, float narrowing, Euclidean `div` / positive-modulus `mod`, fail-closed `StageLimits`, and `zed-types` congruence/contiguity fixes (`d6d5d044d`, `807/807` hardware-PMU tests PASS); S-Tier Outcome-Conditioned Argument Restitution (`ElseHandle`/`Gamma` untouched-parameter masks) and Dying-Aggregate Field Takes / Residual Shells (`a4ca2651f`: `96.36% R / 100.00% F / 98.00% L`, **`1.00x` `O(1)` loop heap bytes**); and A-Tier `RepairSafety` taxonomy, `active_constraints`, offline 78-rule `zedc explain`, `--fix-plan`, embedded doc-fence-verified `zedc skills`, canonical-source `zedc view`/`query`/`edit --expect-hash`/`dev`/`mem`/`size`/`targets` + `TargetBlocker` (`494e4697c`: `97.35%–97.81% R`), decoupling cross-review remediation/convergence into parallel `R3-02h-audit`.

### R3-03a1 — 2026-12-01T13:52:45Z

Implemented the canonical balanced-tree and compensated float fold planner and runtime in `crates/zed-opt` (`2d3c1e281`), verified inside the Wave 8a seal (`f8564edf3`..`75679f2a8`, `798` workspace suites / `2,368` passed / `0` failed / `0` ignored with `ZED_BENCH_REQUIRE_PMU=1`), unlocking both `R3-03a2` and parallel `R3-04` (`share-ana` -> `heartbeat` -> `par-fold`).

### R3-03b1 — 2026-12-01T13:52:45Z

Implemented the self-contained `zed-verify` certificate IR (`cert-schema`) and 3-opcode Farkas / Gomory-Chvatal linear contradiction verifier (`farkas-cert`, strictly zero `zed-domains` and zero `zed-opt` dependency) alongside a machine-checked Lean 4 soundness proof (`lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean` PASS) in `3f48e2f36`, verified in the Wave 8a workspace seal (`798` suites / `2,368` passed / `0` failed / `0` ignored with hardware PMU).

### R3-04 — 2026-12-01T21:06:00Z

Completed full multicore parallel foundation (`34/71` macro goals, `161/312` tasks; `824` workspace suites / `2,468` passed / `0` failed / `0` ignored with `ZED_BENCH_REQUIRE_PMU=1` + `lean --trust=0` PASS) across three sealed slices: static `O(V + E)` thread-escape share analysis with `O(L log L)` nested-lambda binary lifting and independent `verify_share_plan` (`share-ana`, `cd087ec1e`, `96.67% R / 100.00% F / 97.22% L`, 4/4 PMU); P0982R1-safe Chase–Lev work-stealing deque and `HeartbeatMode::{Timed, DeterministicTicks, Manual}` promotion scheduler (`heartbeat`, `3f3a3ce1b`, `98.89% R / 100.00% F / 98.87% L`, 5/5 PMU); and bit-identical canonical-tree parallel reduction & Blelloch scan runtime (`par-fold`, `97.85% R / 100.00% F / 98.76% L`, 6/6 PMU including `0 -> 0` `ExpectZero` allocations on canonical/compensated/exact `f64` and map reductions, strict left-most error/panic determinism across `1..=16` workers).

### R3-02b2 — 2026-12-02T03:15:00Z

Completed ordered sequences, prefix scans, 3-region/n-way relational joins, and native Cranelift JIT/AOT lowering (`35/63` macro goals, `164/287` tasks) across four verified slices (`seq-order` `55c49c181`/`75679f2a8`, `join-3reg` `4dfa88d4f`, `scan-comb` `44eac363b`, and `join-codegen`): persistent `WB(3, 2)` `PamSeq` with `O(log n)` slice/range summaries, `O(1)` shared-subtree structural `pmap_struct_diff` with zero-leak OOM/error sweeps, stable-key `Seq` order lattice & sort elision, prefix scan lowering / linear-recurrence tupling / tropical & FSM combiner synthesis, 3-region binary/n-way leapfrog triejoin & interval/range-algebra domains, full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`), consolidated 6-crate `97.21% R / 99.82% F / 98.23% L` coverage across all 68 executable production files, and `14/14` hardware-PMU `1x -> 8x` scaling benchmarks (`O(1)` `1.00x–1.20x`, `O(log n)` `1.00x–1.34x`, linear `7.59x–8.63x` instr / `7.76x–7.96x` bytes). Caught and closed 7 independent Round-1 audit defects before sealing, including `pmap_struct_diff` error-path RC release & `-0.0`/`+0.0`/`NaN` parity, `check_both_handler` & `rangeUnion` endpoint soundness checks, zero-clone `r3_plan_flags.rs`, named 2-arg `FilterOrder` parity, no-handler `Join3` OOM rollback, and `O((|L|+|R|) log |R| + K)` interval-join sweep — unlocking `R3-03a2`.

### R3-03a2 — 2026-12-02T10:56:13Z

Completed the 28-law RVSDG algebraic rewrite engine (`laws-28`, `122ff6e0b`) and Weld builder loop/map-filter-fold fusion engine (`weld-fuse`, `36/63` macro goals, `166/287` tasks): all 28 `AlgebraLawId` rewrites and all 5 Weld `BuilderKind`s (`Appender`, `Merger`, `DictMerger`, `GroupMerger`, `VecMerger`) with vertical/horizontal fusion, deforestation, Entry-10 non-affine XOR `is_affine` guard, strict IEEE `f64` `#canonicalTree` protection, `--debug` suppression, and contiguous BLAKE3 `VerifyCert` emission (`optimize_laws`, `fuse_module`, `optimize_module`). Verified with `41/41` executable production files in `crates/zed-opt/src/` at `96.50% R / 99.87% F (791/792) / 98.12% L`, real Cranelift JIT before-vs-after bit-identical parity (`live_objects() == 0` and strictly reduced heap allocations), and hardware-PMU `1x -> 8x` scaling (`laws` `7.96x` instr / `7.98x` bytes; vertical fusion `7.98x` / `8.02x`; horizontal fusion `O(V+E)` `RegionHorizIndex` `7.22x` / `7.57x`; quadratic negative controls rejected). Caught and closed 12 independent pre-seal audit defects on `weld-fuse` (structural `acc_param` verification, escaping `len`/`guard` deforest guard, loop-invariance, `FlatMap` over `Range`, separate `cur.idx`/`cur.key` & `key_valid` tracking, `VecMerger` `AliasClass::Unique` non-forgery, `#notFound`-verified `ElseHandle`, `PrefixScan` monoid/flag/output validation, `Reindex` order preservation, `Discard` `top_down: false` / `PMap`-only enforcement, bare `Theta` `len >= 1`, and per-builder horizontal `FusionCert` partitioning) — unlocking `R3-03b2`.

### R3-03b2 — 2026-12-02T19:18:53Z

Completed **Ring `R3` 100%** (`37/63` macro goals, `169/287` tasks Done) by sealing the independent tiny-TCB certificate replay and adversarial mutation audit suite in `crates/zed-verify` (strictly Layer 0/1 dependencies ONLY — zero `zed-opt`, `zed-domains`, `zed-check`, `zed-stage`, or `zed-codegen` dependency) across three verified slices: (1) `law-replay` (`7c191813b`/`803b7b739`, independent structural replay verifier for all 28 `AlgebraLawId`s, `27/27` files `>= 95%` R/F/L, PMU `7.65x`/`6.67x`); (2) `fuse-check` (`71e621eab`, independent Weld builder equivalence, Perceus RC balance, anti-forged `AliasClass::Unique`, Entry-10 XOR non-affine guard, and inline `O(|keypath|)` uninvolved-function isomorphism verifier, `50/50` files `>= 95%` R/F/L, PMU `8.00x`/`7.27x`/`6.70x`); and (3) `mutation-audit` (unified snapshot-free `verify_combined_cert`/`verify_combined_trace` dispatcher over mixed `Law + DomainFact + Fusion` chains, `320` seeded structural/node-ID/digest/flag/binary-codec mutations with `0` false accepts, permanent end-to-end `optimize_module -> encode/decode -> verify_combined_cert` suite, and TCB alignment of 2 `zed-opt/fuse` guards, `51/51` `zed-verify` files at `96.77% R / 99.90% F / 97.88% L` and `41/41` `zed-opt` files at `96.57% R / 99.88% F / 98.14% L`, PMU `7.99x` instr / `7.96x` bytes + quadratic negative control rejected) — unlocking Ring `R4` (`R4-01a` + `R4-02a`) and off-DAG Ring-`R3` multi-reviewer cross-review.

### R4-01a — 2026-12-03T05:42:00Z

Completed **Ring `R4` macro-goal `R4-01a` 100%** (`38/63` macro goals, `176/287` tasks Done) across three verified slices: (1) `gen-ast` (`f483117a2`, full generation/loop AST including `loop [t]`, `initial [with carryForward]`, `frames[-k]`, `while`/`until`/`break`, `*.`, and `with bound(n)` in `zed-syntax`); (2) `gen-check` (`449defba5`, acyclic generation index, 1D/multi-dimensional symbolic upper-bound boundary coverage, `U_1..U_k` break checkpoints, Presburger `ClosedFormLen::DomainLen`, and per-variable retention typing in `zed-check`, `24/24` prod files `97.72% R / 100.00% F [367/367] / 98.14% L`, PMU `<= 8.61x`); and (3) `gen-zir` (`22046a2a6`, RVSDG `Theta` region lowering with checkpoint slots, `FramesDemandMode` + `with bound(n)` sliding windows, lazy next-step `while` after `until`, unified iterative `GenTreeState` for branch-local `Block`/`If`/`Match` breaks across `loop`/`for`, multi-generator `Expr::For` 5-slot carried state, `24/24` executable prod files `97.56% R / 99.75% F [402/403] / 98.16% L`, single-loop `(G,L,K)=16->128` PMU `7.49x–7.79x`, quadratic negative controls rejected at `62.1x`, full 4-way differential parity `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) — unlocking **`R4-01b`** (`frame-ring`, `patch-splice`).

### R4-02a — 2026-12-03T07:06:00Z

Completed **Ring `R4` macro-goal `R4-02a` 100%** (`39/63` macro goals, `177/287` tasks Done) across five verified slices: (1) `mu-types` (`f483117a2`, contractive regular recursive `TypeNode::Mu`/`MuVar` + coinductive semantic subtyping/emptiness in `zed-types`); (2) `rec-scc` (`bf718ce16`, mutual-recursion SCC typing, field-wise SCC splitting, and WTO widening fixpoints in `zed-check`); (3) `fold-map-rec` (`453d2447f`, single/mutual recursive `.fold`/regular `.map` checker + constant-stack Euler-tour RVSDG `Theta` lowering, dense `AtomIs` tag indexing, Perceus RC balance, `16/16` exec prod files `98.27% R / 100.00% F [289/289] / 98.66% L`, PMU `7.39x–7.88x`); (4) `descent-table` (`ab272b14a`, closed 6-entry termination catalog + BKN07 lexicographic rank synthesis, complete iterative binder shadowing, per-callee mutual `@measure`, whole-SCC `@preallocated` `StaticBytes`, `FixDomainKind`-aware finite-height `Fix`, `16/16` prod files `96.92% R / 100.00% F [305/305] / 97.73% L`, PMU `7.61x–8.00x`); and (5) `term-verify` (independent tiny-TCB `TerminationCert` checker in `zed-verify` with per-slot `(src_param, dst_param)` `SlotNumericWitness`, unconditional `LexLevelSpec` + domain-matched `SwapSum` validation, `FuelBounded` indirect/negative-`Mu` `@preallocated` rejection + checked overflow, anti-OOM canonical binary codec, and single-pass `max_check_executions == 1` `CompileDag` `Effects` publication with fail-closed SCC binding in `zed-stage`; `14/14` exec prod files `97.48% R / 100.00% F [206/206] / 98.66% L`, `8/8` PMU suites `7.10x–8.00x`, quadratic negative controls rejected at `62.1x`) — unlocking **`R4-02b`** (`reuse-opt`, `iter-drop`).

### R4-01b — 2026-12-03T13:39:00Z

Completed **Ring `R4` macro-goal `R4-01b` 100%** (`40/63` macro goals, `183/287` tasks Done) across four verified slices: (1) `frame-ring` (`7bd771f48`, safe-Rust `0`-`unsafe` guarded `k`-frame `FrameRing`/`FrameBank` + ZIR `FrameWindowPlan` lowering/codec/parity VM, `10/10` prod files `98.80% R / 100.00% F [140/140] / 99.74% L`, `1.00x` `O(1)` `0 -> 0` B `ExpectZero`); (2) `patch-splice` (`294bf6f6a`, persistent augmented-tree `patch`/`splice` bulk updates with sticky failure-as-data preservation, faithful `O(E)` RVSDG lowering, and strictly iterative parity VM, `20/20` prod files `97.86% R / 99.64% F [277/278] / 99.26% L`, `O(log n)` `1.16x–1.24x` small patch & `1.19x` `0 -> 0` B origin lookup); (3) `par-seq-upd` (`6a7e7b5e3`, `0`-`unsafe` dependence-vector wavefront skewing, 3-region boundary-unswitched stencil tiling, and Cranelift JIT/AOT loop lowering with lossless `atom_id == 0..=u32::MAX` sentinel and uniform boundary/interior failure-atom precedence across `1/2/4/8` workers, `8/8` prod files `97.47% R / 100.00% F / 98.87% L`, `1.00x–8.00x` PMU with `0 -> 0` B steady ring); and (4) `gen-parity` (`8264ce536`, `crates/zed-driver/tests/r4_generations{,_convergence,_scaling}.rs`, verifying Corpus `#3` edit distance, `#26` 1D/2D heat-diffusion stencil, `#27` parent-chain convergence across 3 spellings, `gen-ast -> gen-check -> gen-zir` α-convergence, 4-way differential parity `< 1 MB` stripped AOT ELF / `0` compiler symbols / `live_objects() == 0`, adversarial controls, and `6/6` hardware-PMU `1x -> 8x` scaling benchmarks `1.24x–8.43x` with `0 -> 0` B steady `FrameRing` and quadratic negative control rejected at `61.08x`).

### R4-02b — 2026-12-03T16:45:00Z

Completed **Ring `R4` 100%** (`5/10` architectural rings `R0`–`R4`, `41/63` macro goals, `185/287` tasks Done) across four verified slices: (1) `iter-drop` (`2b86727d7`, zero-alloc intrusive `DropQueue` via dead `rc == 0` word, safe `RetireQueue` with `heap_id`, `ResourceFinalizerRegistry` `reserve(active + 1)`, `10/10` prod files `97.54% R / 100.00% F [174/174] / 99.52% L`, `1.00x` `O(1)` `0 -> 0` B `ExpectZero`); (2) `reuse-opt` (`294bf6f6a`, whole-loop/recursive Perceus reuse specialization, Value-Hole TRMC, and Frame Callables `REFCOUNT_FRAME`, `14/14` prod files `97.04% R / 100.00% F [252/252] / 98.07% L`, PMU `7.88x–8.17x`, `0 -> 0` B unique loop); (3) `rec-fuse` (`ef21a5dd9`, recursive deforestation, Value-Hole TRMC stage fusion, `Theta`-stream-to-fold, and reindexed map-fold fusion with independent tiny-TCB `RecFuseCert` verification in `zed-verify`, `28/28` prod files `97.52% R / 100.00% F [431/431] / 98.39% L`, PMU `5.79x–7.92x`, `0 -> 0` B deforest & unique TRMC); and (4) `r4-corpus` (augmented `workspace_loader.rs` `select_workspace_prelude` with built-in collections [`97.23% R / 100.00% F / 99.09% L`], verified cumulative `21/31` corpus + exact disk `.in`/`.out` 4-way differential parity across `#3, #8, #12, #13, #19, #24, #26, #27, #28, #31` [3-unit tiny typechecker self-hosting canary], 100,000-node constant-stack `.fold` + zero-alloc intrusive `DropQueue` on a strict `256 KiB` OS thread stack, all `R4` certificates + adversarial negatives, and `7/7` hardware-PMU `1x -> 8x` scaling suites `5.54x–8.30x` with `0 -> 0` B `ExpectZero` on 100k intrusive drop, 100k deforested fold, and `#8` fused UTF-8/percent decoding) — unlocking **Ring `R5` (`R5-01a`, `R5-02a`)** and off-DAG **Ring-`R4` multi-reviewer cross-review**.
