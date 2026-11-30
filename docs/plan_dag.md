# Zed Implementation Plan DAG

Authoritative plan for Zed's 10 strictly-nested Russian Dolls (`R0`–`R9`),
viewed live by [`zed-dev-dag`](https://github.com/zedlanguage/zed-dev-dag) on `http://localhost:4317/` and
verified for acyclicity, level monotonicity, status consistency, and
transitive reduction by `cargo run -p xtask -- check-dag`.

Current wave: Wave 5b (R2-02 Algebraic Unions, Exhaustive Match & Decision-Tree Codegen)

## Status

### Wave 5b — `R2-02` Part 1 Sealed, Ready for `switch-gen` (`25/59` Macro Nodes, `128/160` Module Sub-Nodes Done)

- **Wave 5a (`R2-01` & `R2-03`) sealed (`7cfc4aee1`):** structural records, `Term::RecordWith`, UFCS/infix & overload coherence, multi-file unit linking, transitive capability grants, and `@hash`/`zed.pins` — `966` tests passing, `91/91` scaling benchmarks `<= 8.74x`.
- **`R2-02` Part 1 (`union-narrow` + `exhaust`) sealed:** algebraic union narrowing, emptiness-based match exhaustiveness, `PatGuardPlan` runtime soundness, float `0.0`/`-0.0` & `NaN` pattern rules, and witness repairs — passed `@verifier` (`390` tests, `96.81% R / 99.59% F / 97.56% L`, `9/9` new scaling `6.03x–8.19x`).
- **Ready next inside `R2-02`:** `switch-gen` (native record objects, dense `br_table` decision-tree codegen, and full `AOT == JIT == kernel` parity), followed by `R2-04` prelude & contified tail calls to complete Layer `R2`.

## How to read it

- `Level` is the exact longest-path depth from a root (`0` for items with `none`).
- `Needs` lists only direct, irredundant prerequisites (the graph is its own transitive reduction).
- Item IDs carry their Russian-doll ring (`R0`–`R9`); every outer doll strictly nests all inner dolls without invalidating them.
- `## Module sub-DAGs` lists internal Rust module dependency sub-DAGs inside macro items (`Parent` must match an item ID above; intra-parent `Needs` use the same transitive-reduction and status rules).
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
| 12 | R2-02 | R2 algebraic unions, exhaustive match with set-theoretic narrowing, and redundancy diagnostics | M | yes | R2-01 | `crates/zed-types`, `crates/zed-check`, `crates/zed-codegen` |
| 13 | R2-04 | R2 prelude standard library written in Zed and contified tail-call lambdas | M | no | R2-02, R2-03 | `zed/prelude/`, `crates/zed-zir`, `crates/zed-codegen` |
| 14 | R3-01 | R3 flat persistent vectors, ropes, Map(K,V), Set(T), ranges, Utf8String, and Bytes | L | yes | R2-04 | `crates/zed-types`, `crates/zed-rt`, `crates/zed-codegen` |
| 15 | R3-02a | R3 keypath provenance, remap law, grouping, and witness catalog | L | yes | R3-01 | `crates/zed-kernel`, `crates/zed-check`, `crates/zed-zir` |
| 16 | R3-02b | R3 ordered sequences, prefix scans, balanced augmented trees, and 3-region relational joins | L | yes | R3-02a | `crates/zed-check`, `crates/zed-rt`, `crates/zed-codegen` |
| 17 | R3-03a | R3 canonical balanced-tree reductions, compensated float folds, and 28-law zed-opt + Weld builder fusion | L | yes | R3-02b | `crates/zed-opt`, `crates/zed-zir`, `crates/zed-codegen` |
| 18 | R3-03b | zed-verify independent certificate checker verifying algebraic rewrite and fusion soundness | L | yes | R3-03a | `crates/zed-verify` |
| 19 | R3-04 | zed-rt heartbeat work-stealing parallel scheduler, share-analyzed atomic/non-atomic RC, and bit-identical parallel float folds | L | yes | R3-03b | `crates/zed-rt`, `crates/zed-codegen` |
| 20 | R4-01a | R4 acyclic DAG generations and loops (initial w::frames[-1], for/while/until) with U_k break checkpoints | L | yes | R3-04 | `crates/zed-syntax`, `crates/zed-check`, `crates/zed-zir` |
| 20 | R4-02a | R4 recursive functions, mu-types, and structural termination admission and descent checks | L | yes | R3-04 | `crates/zed-types`, `crates/zed-check`, `crates/zed-verify` |
| 21 | R4-01b | R4 generation history windows, patch/splice, and parallel sequence updates | M | yes | R4-01a | `crates/zed-zir`, `crates/zed-rt`, `crates/zed-codegen` |
| 22 | R4-02b | R4 Perceus in-place reuse specialization and recursive container fusion | L | yes | R4-01b, R4-02a | `crates/zed-zir`, `crates/zed-opt`, `crates/zed-rt` |
| 23 | R5-01a | R5 capability-based Ports (stdio, fs, clock, process, net, structured logging) and deterministic test doubles | M | no | R4-02b | `crates/zed-rt`, `crates/zed-driver` |
| 24 | R5-01b | R5 lossless binary and text codecs with verified round-trip decoders | M | no | R5-01a | `zed/prelude/`, `crates/zed-rt` |
| 24 | R5-02a | R5 ordered streams, waves, push-pull fusion, and DBSP incremental delta operators | L | yes | R5-01a | `crates/zed-zir`, `crates/zed-opt`, `crates/zed-rt` |
| 25 | R5-02b | R5 @memoized fact-address cache, dirty-cone recomputation, and all 27 core corpus + 20 Power Gallery programs passing | L | yes | R5-01b, R5-02a | `crates/zed-rt`, `crates/zed-driver`, `zed/corpus/` |
| 26 | R6-01a | R6 physical units of measure with lossless rescaling, affine/log, and user facets | M | no | R5-02b | `crates/zed-domains`, `crates/zed-types`, `crates/zed-check` |
| 27 | R6-01b | R6 taint, capability, ordering, inexact-arithmetic safety facets, and opt-in precision-tradeoff, quantization, and integerization annotations (strict IEEE fp64 default) | M | yes | R6-01a | `crates/zed-types`, `crates/zed-check` |
| 27 | R6-02a | R6 number and linear algebra facets, tensor shapes, and structured matrices | M | yes | R6-01a | `crates/zed-domains`, `crates/zed-check`, `crates/zed-codegen` |
| 28 | R6-02b | R6 symbolic differentiation and reverse/forward-mode automatic differentiation | M | yes | R6-02a | `crates/zed-zir`, `crates/zed-opt`, `crates/zed-check` |
| 29 | R6-03 | R6 @ensure/@invariant discharge ladder, FPTaylor symbolic Taylor static error-bound proofs for @approx/Fixed, cost/plan assertions, and sealed zed-verify proof kernel | L | yes | R6-01b, R6-02b | `crates/zed-verify`, `crates/zed-check` |
| 30 | R7-00 | Cross-compiler optimization and lowering survey (LLVM, GCC, MLIR, Cranelift): map passes made trivial by Zed static proofs and design optimal phase-ordering and pure-Zed backend strategy | M | yes | R6-03 | `crates/zed-opt`, `crates/zed-codegen` |
| 30 | R7-01 | R7 zed-stage direct memoized partial evaluation (mix / Futamura projection with explicit W/M limits) | L | yes | R6-03 | `crates/zed-stage`, `crates/zed-driver` |
| 30 | R7-03a | R7 symmetric O(N) DAG-preserving C FFI and zero-copy interop | M | yes | R6-03 | `crates/zed-codegen`, `crates/zed-rt` |
| 31 | R7-02a | R7 zed-opt congruence-closure equality-saturation e-graph emitting zed-verify certificates | L | yes | R7-00 | `crates/zed-opt`, `crates/zed-verify` |
| 32 | R7-02b | R7 CPU SIMD vectorization, opt-in quantization and fast-approx lowering, and cost-driven multicore/GPU placement solver | L | yes | R7-01, R7-02a | `crates/zed-opt`, `crates/zed-codegen` |
| 33 | R7-03b | R7 embedded PEG user grammars, persistent stores, and algebraic theories (all 31 corpus programs passing) | L | yes | R7-02b, R7-03a | `crates/zed-syntax`, `crates/zed-stage`, `zed/corpus/` |
| 34 | R8-01 | R8 core modular compiler crates reimplemented in Zed (direct 1-to-1 port from Zed-esque Rust) | L | yes | R7-03b | `zed/` |
| 35 | R8-02 | R8 self-hosting bootstrap milestone: stage1 -> stage2 -> stage3 byte-identical Zed compiler binary | L | yes | R8-01 | `crates/zedc`, `zed/` |
| 36 | R9-01a | R9 incremental LSP server and structured LLM Agent JSON API with verified closed repair menus | M | no | R8-02 | `zed/` |
| 36 | R9-02a | R9 WebAssembly (WasmGC/WASI, SIMD128 i4/t1_58 LUTs) and FPU-less MCU/HDL Fixed(m, n) auto-integerization/CORDIC compilation backend | M | no | R8-02 | `zed/` |
| 36 | R9-02b | R9 MLIR/LLVM optimizing backend and GPU/distributed execution targets | L | yes | R8-02 | `zed/` |
| 37 | R9-01b | R9 interactive REPL/script runner, zedc doc, and live sketchbook/debugger | M | no | R9-01a | `zed/` |
| 38 | R9-02c | R9 Ring-2 ecosystem libraries, pure-Zed native lowering, and flagship real-world applications | L | yes | R9-01b, R9-02a, R9-02b | `zed/` |

## Module sub-DAGs

| Parent | Id | Title | Needs | Files |
|---|---|---|---|---|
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
| R2-02 | switch-gen | Decision-tree match lowering to dense jump tables | exhaust | `crates/zed-codegen/src/match_gen.rs` |
| R2-03 | unit-loader | Done: Multi-file unit discovery, visibility-checked imports, and acyclic import DAG | none | `crates/zed-resolve/src/cycles.rs`, `crates/zed-driver/src/workspace_loader.rs`, `crates/zed-driver/src/unit_link.rs` |
| R2-03 | cap-grants | Done: Explicit capability grant checking along the unit import DAG with repair diagnostics | unit-loader | `crates/zed-resolve/src/grants.rs`, `crates/zed-resolve/src/grants_graph.rs`, `crates/zed-resolve/src/manifest.rs`, `crates/zed-driver/src/workspace_diags.rs` |
| R2-03 | hash-pins | Done: Framed BLAKE3 @hash content addressing and canonical zed.pins lockfile verification | cap-grants | `crates/zed-resolve/src/pins.rs`, `crates/zed-resolve/src/export_hash.rs`, `crates/zed-driver/src/pin_ops.rs`, `crates/zedc/src/pkg_commands.rs` |
| R3-01 | pvec | Flat persistent radix-balanced vectors in zed-rt | none | `crates/zed-rt/src/pvec.rs` |
| R3-01 | pmap-set | Canonical HAMT and B-tree Map(K,V) and Set(T) | pvec | `crates/zed-rt/src/pmap.rs` |
| R3-01 | bytes-range | Zero-copy Bytes slices and exact Range iterators | none | `crates/zed-rt/src/bytes.rs` |
| R3-03a | fold-rt | Canonical balanced-tree and compensated float fold runtime | none | `crates/zed-opt/src/fold_plan.rs` |
| R3-03a | laws-28 | 28 algebraic rewrite laws over RVSDG with certificates | fold-rt | `crates/zed-opt/src/laws.rs` |
| R3-03a | weld-fuse | Builder-based loop and map-filter-fold fusion pass | laws-28 | `crates/zed-opt/src/fuse.rs` |
| R3-04 | share-ana | Static thread-escape share analysis for RC specialization | none | `crates/zed-zir/src/share.rs` |
| R3-04 | heartbeat | Heartbeat work-stealing deque and task promotion scheduler | share-ana | `crates/zed-rt/src/heartbeat.rs` |
| R3-04 | par-fold | Bit-identical parallel tree reduction runtime | heartbeat | `crates/zed-rt/src/par_fold.rs` |
| R4-01a | gen-ast | Generation frames[-1] and for/while/until syntax lowering | none | `crates/zed-syntax/src/ast/gen.rs` |
| R4-01a | gen-check | Acyclic generation index and U_k break-checkpoint typing | gen-ast | `crates/zed-check/src/gen.rs` |
| R4-01a | gen-zir | RVSDG theta-loop region lowering with checkpoint slots | gen-check | `crates/zed-zir/src/theta.rs` |
| R5-02a | zset | Signed integer-weight Z-set delta representation | none | `crates/zed-rt/src/zset.rs` |
| R5-02a | delay-op | Bounded DBSP Z^-1 delay state and wave epoch scheduler | zset | `crates/zed-rt/src/dbsp.rs` |
| R5-02a | stream-fuse | Push-pull stream fusion and shared indexed arrangements | delay-op | `crates/zed-opt/src/stream_fuse.rs` |
| R5-02b | fact-cache | BLAKE3 fact-address memo table with @memoizationArena lifetimes | none | `crates/zed-rt/src/memo.rs` |
| R5-02b | dirty-cone | Incremental dependency-cone invalidation and replay | fact-cache | `crates/zed-driver/src/dirty_cone.rs` |
| R5-02b | gallery-suite | 27 core corpus + 20 Power Gallery verification harness | dirty-cone | `zed/corpus/` |
| R7-00 | survey-llvm-gcc | Survey LLVM and GCC middle-end/codegen optimization passes and phase ordering | none | `crates/zed-opt/src/strategy.rs` |
| R7-00 | survey-mlir-clif | Survey MLIR dialect lowerings and Cranelift ISLE/egraph/regalloc passes | none | `crates/zed-codegen/src/strategy.rs` |
| R7-00 | zed-trivial-proofs | Classify optimizations trivialized or accelerated to O(n log n) by Zed static proofs | survey-llvm-gcc, survey-mlir-clif | `crates/zed-opt/src/proof_catalog.rs` |
| R7-00 | zed-opt-strategy | Design optimal per-phase lowering and optimization strategy for R7 e-graph and R9 pure-Zed backend | zed-trivial-proofs | `crates/zed-opt/src/strategy.rs`, `crates/zed-codegen/src/strategy.rs` |
| R7-01 | bta-graph | Multi-stage RVSDG binding-time reachability, T::shape triggers, and finite-domain specialization admission | none | `crates/zed-stage/src/bta.rs` |
| R7-01 | mix-eval | Direct memoized partial evaluator (mix) with content-addressed residual cache and deterministic W/M accounting | bta-graph | `crates/zed-stage/src/mix.rs`, `crates/zed-stage/src/memo.rs` |
| R7-01 | interleave-sched | Multi-layer Check <-> mix <-> Spec orchestration over CompileDag with zero-duplication barrier and f::residual | mix-eval | `crates/zed-stage/src/interleave.rs` |
| R7-01 | rt-compile | Runtime compile Futamura projection keyed by static-input content address with taint check and fallback | interleave-sched | `crates/zed-stage/src/rt_compile.rs` |
| R7-01 | stage-suite | Corpus #10 regex specialization, self-interpreter optimality, zero-duplication assertions, and 1x-vs-8x scaling | rt-compile | `crates/zed-stage/tests/staging.rs` |
| R9-02b | mlir-llvm | MLIR/LLVM optimizing backend and GPU dialect lowering | none | `zed/backend/mlir_llvm.zed` |
| R9-02b | approx-quant | Opt-in quantization and integerization (i1/i2/i4/i8, fixed-point, fp4/fp6/fp8/fp16/bf*, microscaling), non-matmul fast approximations, and arXiv:2609.37693 GPU fp64 approximation (IEEE-exact default) | mlir-llvm | `zed/backend/approx_quant.zed` |
| R9-02b | dist-exec | Distributed execution runtime and cross-device wave scheduling | mlir-llvm | `zed/backend/dist_exec.zed` |
| R9-02b | gpu-verify | GPU/distributed differential parity, error-bound auditing for opt-in approx/quantized code, and scaling harness | approx-quant, dist-exec | `zed/backend/gpu_verify.zed` |
