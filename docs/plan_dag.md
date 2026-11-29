# Zed Implementation Plan DAG

Authoritative plan for Zed's 10 strictly-nested Russian Dolls (`R0`–`R9`),
viewed live by `tools/dagview/server.ts` on `http://localhost:4317/` and
verified for acyclicity, level monotonicity, status consistency, and
transitive reduction by `cargo run -p xtask -- check-dag`.

Current wave: Wave 2 (R0-08 zed-ds + R1 Core: zed-rt, zed-domains, zed-syntax L1)

## How to read it

- `Level` is the exact longest-path depth from a root (`0` for items with `none`).
- `Needs` lists only direct, irredundant prerequisites (the graph is its own transitive reduction).
- Item IDs carry their Russian-doll ring (`R0`–`R9`); every outer doll strictly nests all inner dolls without invalidating them.
- Title prefixes indicate live status in this authoritative plan:
  - `Done:` — verified, committed, and pushed.
  - `Verifying [worker]:` — implementation complete and under verification (or verified awaiting wave commit).
  - `Active [worker]:` — currently being built.
  - `Blocked [reason]:` — held on an explicit blocker.
  - `Waiting:` / `Deferred:` — intentionally deferred.
  - *(no prefix)* — scheduled (`Ready` automatically once every prerequisite is `Done:`).
- Every milestone must pass `cargo run -p xtask -- check`, `>= 90–95%` coverage, and strict `1x` vs `8x` scaling (`<= 9.0x` goal, `< 10.5x` hard limit) via `zed-benchkit` before being marked `Done:`.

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
| 2 | R0-08 | zed-ds shared Layer-0 DRY arenas, bitsets, union-find, Tarjan SCC, Bourdoncle WTO, dominators, and radix sort | M | no | R0-02 | `crates/zed-ds` |
| 2 | R1-03a | zed-rt standalone <1 MB native runtime core: precise RC heap, rope strings, tuples, atoms, closures, and guarded stack | L | yes | R0-02 | `crates/zed-rt` |
| 3 | R1-01 | zed-syntax full R1 expression, pattern, type, and error-recovery syntax polish | S | no | R0-03, R0-04, R0-06 | `crates/zed-syntax` |
| 3 | R1-02a | zed-domains exact unbounded intervals (int and IEEE totalOrder floats), congruences, finite sets, and Bourdoncle WTO solver | L | yes | R0-05, R0-08 | `crates/zed-domains` |
| 3 | R1-02b | zed-domains tractable O(n log n) relational core: difference constraints, UTVPI, and acyclic linear systems with structural refusal | L | yes | R0-05, R0-08 | `crates/zed-domains` |
| 3 | R1-03b | zed-rt deterministic R1 capability ports (stdio, files, clocks), main resource limits, and replay log | M | yes | R1-03a | `crates/zed-rt` |
| 3 | R1-06a | zed-zir canonical RVSDG nodes/regions, alpha-invariant BLAKE3 content addressing, and structural validator | L | yes | R0-04, R0-07, R0-08 | `crates/zed-zir` |
| 4 | R1-04 | zed-types set-theoretic type arena, semantic subtyping, emptiness checking, and canonical type printing | L | yes | R0-03, R0-04, R1-02a, R1-02b | `crates/zed-types` |
| 4 | R1-05 | zed-resolve lexical scopes, shadowing, unit/import resolution, and acyclic dependency graph | M | no | R0-08, R1-01 | `crates/zed-resolve` |
| 4 | R1-06b | zed-zir Perceus borrow inference and exact RC insertion/drop memory planner | L | yes | R1-02a, R1-06a | `crates/zed-zir` |
| 5 | R1-07a | zed-check local bidirectional R1 type checker, occurrence narrowing, failure-atom bubbling (else #atom -> d), and verified repairs | L | yes | R1-04, R1-05 | `crates/zed-check` |
| 5 | R1-08a | zed-codegen SSA Cranelift JIT backend lowering ZIR functions and closures to native machine code | L | yes | R1-03b, R1-06b | `crates/zed-codegen` |
| 5 | R1-08b | zed-codegen AOT ELF/DWARF5 object emission and LLD standalone native executable linking | L | yes | R1-03b, R1-06b | `crates/zed-codegen` |
| 6 | R1-07b | zed-check R1 AST-to-ZIR elaboration and kernel oracle translation | M | yes | R1-06b, R1-07a | `crates/zed-check` |
| 7 | R1-09 | End-to-end R1 milestone: zedc run/build/fmt/test/replay with permanent differential oracle (JIT == AOT == kernel) and scaling checks | M | no | R1-07b, R1-08a, R1-08b | `crates/zed-driver`, `crates/zedc` |
| 8 | R2-01 | R2 structural structs, width subtyping, record updates (with), UFCS methods, infix calls, and overloads | L | yes | R1-09 | `crates/zed-syntax`, `crates/zed-types`, `crates/zed-check` |
| 8 | R2-02 | R2 algebraic unions, exhaustive match with set-theoretic narrowing, and redundancy diagnostics | M | yes | R1-09 | `crates/zed-types`, `crates/zed-check`, `crates/zed-codegen` |
| 8 | R2-03 | R2 units/modules, acyclic imports, capability grants, and @hash pinning (zed.pins) | M | no | R1-09 | `crates/zed-resolve`, `crates/zed-driver` |
| 9 | R2-04 | R2 prelude standard library written in Zed and contified tail-call lambdas | M | no | R2-01, R2-02, R2-03 | `zed/prelude/`, `crates/zed-zir`, `crates/zed-codegen` |
| 10 | R3-01 | R3 flat persistent vectors, ropes, Map(K,V), Set(T), ranges, Utf8String, and Bytes | L | yes | R2-04 | `crates/zed-types`, `crates/zed-rt`, `crates/zed-codegen` |
| 10 | R3-02a | R3 keypath provenance, remap law, grouping, and witness catalog | L | yes | R2-04 | `crates/zed-kernel`, `crates/zed-check`, `crates/zed-zir` |
| 11 | R3-02b | R3 ordered sequences, prefix scans, balanced augmented trees, and 3-region relational joins | L | yes | R3-01, R3-02a | `crates/zed-check`, `crates/zed-rt`, `crates/zed-codegen` |
| 11 | R3-03a | R3 canonical balanced-tree reductions, compensated float folds, and 28-law zed-opt + Weld builder fusion | L | yes | R3-01, R3-02a | `crates/zed-opt`, `crates/zed-zir`, `crates/zed-codegen` |
| 11 | R3-03b | zed-verify independent certificate checker verifying algebraic rewrite and fusion soundness | L | yes | R3-01, R3-02a | `crates/zed-verify` |
| 12 | R3-04 | zed-rt heartbeat work-stealing parallel scheduler, share-analyzed atomic/non-atomic RC, and bit-identical parallel float folds | L | yes | R3-02b, R3-03a, R3-03b | `crates/zed-rt`, `crates/zed-codegen` |
| 13 | R4-01a | R4 acyclic DAG generations and loops (initial w::frames[-1], for/while/until) with U_k break checkpoints | L | yes | R3-04 | `crates/zed-syntax`, `crates/zed-check`, `crates/zed-zir` |
| 13 | R4-01b | R4 generation history windows, patch/splice, and parallel sequence updates | M | yes | R3-04 | `crates/zed-zir`, `crates/zed-rt`, `crates/zed-codegen` |
| 13 | R4-02a | R4 recursive functions, mu-types, and structural termination admission and descent checks | L | yes | R3-04 | `crates/zed-types`, `crates/zed-check`, `crates/zed-verify` |
| 14 | R4-02b | R4 Perceus in-place reuse specialization and recursive container fusion | L | yes | R4-01a, R4-01b, R4-02a | `crates/zed-zir`, `crates/zed-opt`, `crates/zed-rt` |
| 15 | R5-01a | R5 capability-based Ports (stdio, fs, clock, process, net, structured logging) and deterministic test doubles | M | no | R4-02b | `crates/zed-rt`, `crates/zed-driver` |
| 15 | R5-01b | R5 lossless binary and text codecs with verified round-trip decoders | M | no | R4-02b | `zed/prelude/`, `crates/zed-rt` |
| 15 | R5-02a | R5 ordered streams, waves, push-pull fusion, and DBSP incremental delta operators | L | yes | R4-02b | `crates/zed-zir`, `crates/zed-opt`, `crates/zed-rt` |
| 16 | R5-02b | R5 @memoized fact-address cache, dirty-cone recomputation, and all 27 core corpus + 20 Power Gallery programs passing | L | yes | R5-01a, R5-01b, R5-02a | `crates/zed-rt`, `crates/zed-driver`, `zed/corpus/` |
| 17 | R6-01a | R6 physical units of measure with lossless rescaling, affine/log, and user facets | M | no | R5-02b | `crates/zed-domains`, `crates/zed-types`, `crates/zed-check` |
| 17 | R6-01b | R6 taint, capability, ordering, and inexact-arithmetic safety facets | M | yes | R5-02b | `crates/zed-types`, `crates/zed-check` |
| 17 | R6-02a | R6 number and linear algebra facets, tensor shapes, and structured matrices | M | yes | R5-02b | `crates/zed-domains`, `crates/zed-check`, `crates/zed-codegen` |
| 17 | R6-02b | R6 symbolic differentiation and reverse/forward-mode automatic differentiation | M | yes | R5-02b | `crates/zed-zir`, `crates/zed-opt`, `crates/zed-check` |
| 18 | R6-03 | R6 @ensure/@invariant discharge ladder, cost/plan assertions, and sealed zed-verify proof kernel | L | yes | R6-01a, R6-01b, R6-02a, R6-02b | `crates/zed-verify`, `crates/zed-check` |
| 19 | R7-01 | R7 zed-stage direct memoized partial evaluation (mix / Futamura projection with explicit W/M limits) | L | yes | R6-03 | `crates/zed-stage`, `crates/zed-driver` |
| 19 | R7-02a | R7 zed-opt congruence-closure equality-saturation e-graph emitting zed-verify certificates | L | yes | R6-03 | `crates/zed-opt`, `crates/zed-verify` |
| 19 | R7-03a | R7 symmetric O(N) DAG-preserving C FFI and zero-copy interop | M | yes | R6-03 | `crates/zed-codegen`, `crates/zed-rt` |
| 20 | R7-02b | R7 SIMD vectorization and cost-driven multicore/GPU placement solver | L | yes | R7-02a | `crates/zed-opt`, `crates/zed-codegen` |
| 20 | R7-03b | R7 embedded PEG user grammars, persistent stores, and algebraic theories (all 31 corpus programs passing) | L | yes | R7-01, R7-03a | `crates/zed-syntax`, `crates/zed-stage`, `zed/corpus/` |
| 21 | R8-01 | R8 core modular compiler crates reimplemented in Zed (direct 1-to-1 port from Zed-esque Rust) | L | yes | R7-02b, R7-03b | `zed/` |
| 22 | R8-02 | R8 self-hosting bootstrap milestone: stage1 -> stage2 -> stage3 byte-identical Zed compiler binary | L | yes | R8-01 | `crates/zedc`, `zed/` |
| 23 | R9-01a | R9 incremental LSP server and structured LLM Agent JSON API with verified closed repair menus | M | no | R8-02 | `zed/` |
| 23 | R9-01b | R9 interactive REPL/script runner, zedc doc, and live sketchbook/debugger | M | no | R8-02 | `zed/` |
| 23 | R9-02a | R9 WebAssembly (WasmGC/WASI) compilation backend | M | no | R8-02 | `zed/` |
| 23 | R9-02b | R9 MLIR/LLVM optimizing backend and GPU/distributed execution targets | L | yes | R8-02 | `zed/` |
| 24 | R9-02c | R9 Ring-2 ecosystem libraries, pure-Zed native lowering, and flagship real-world applications | L | yes | R9-01a, R9-01b, R9-02a, R9-02b | `zed/` |
