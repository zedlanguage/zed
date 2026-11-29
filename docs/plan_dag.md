# Zed Implementation Plan DAG

Authoritative plan for Zed's inside-out, Russian-doll implementation roadmap
(Phase 2 through Phase 6). Viewed live by `tools/dagview/server.ts` and verified
for acyclicity, level monotonicity, and transitive reduction by
`cargo run -p xtask -- check-dag`.

## How to read it

- `Level` is the exact longest-path depth from a root (`0` for items with `none`).
- `Needs` lists only direct, irredundant prerequisites (the graph is its own transitive reduction).
- Titles starting with `Done:` mark completed milestones.
- Every milestone must pass `cargo run -p xtask -- check` and strict `1x` vs `8x` scaling (`<= 9.0x` goal, `< 10.5x` hard limit) via `zed-benchkit` before being marked `Done:`.

## Items by level

| Level | Id | Title | Size | Hard | Needs | Files |
|---|---|---|---|---|---|---|
| 0 | P2-01 | Done: Clean 5-layer strictly acyclic 21-crate workspace DAG, LLD config, strict lints, zed-benchkit, and xtask | M | no | none | `Cargo.toml`, `.cargo/config.toml`, `clippy.toml`, `crates/` |
| 0 | P2-02 | Done: Public RUST_STANDARDS.md (with Zed-esque Rust Rule 7), accurate README.md, and clean authoritative docs/plan_dag.md | S | no | none | `RUST_STANDARDS.md`, `README.md`, `docs/plan_dag.md` |
| 0 | P2-03 | Done: Standalone tools/dagview reading docs/plan_dag.md with zero external worktree coupling | S | no | none | `tools/dagview/server.ts`, `tools/dagview/state.test.ts` |
| 1 | M0-01 | Layer 0 foundation hardening: complete zed-span, zed-intern, zed-hash, zed-num (exact Int/Rat/CanonF64/CanonF32), and zed-diag with O(n log n) scaling checks | M | no | P2-01 | `crates/zed-span`, `crates/zed-intern`, `crates/zed-hash`, `crates/zed-num`, `crates/zed-diag` |
| 1 | M0-02 | Complete 7-generator kernel evaluator in zed-kernel (fam, reindex, discard, fold, fix, gen, port) with iterative worklist and finite-model law checks | L | yes | P2-01 | `crates/zed-kernel` |
| 1 | M0-03 | Grammar verification against zed/grammar/*.peg and 31-program corpus fixture runner harness | M | no | P2-01 | `zed/grammar/`, `zed/corpus/`, `crates/zed-syntax` |
| 2 | L1-01 | Complete L1 lexer, PEG/Pratt parser, AST arena, and minimal-paren round-trip formatter in zed-syntax | L | no | M0-01, M0-03 | `crates/zed-syntax` |
| 2 | L1-02 | Exact unbounded refinement domains, Bourdoncle WTO solver, and clean linear Presburger core in zed-domains | L | yes | M0-01 | `crates/zed-domains` |
| 2 | L1-03 | Standalone zed-rt native runtime: precise RC heap, rope strings, tuples, atoms, closures, guarded stack, main limits, and L1 ports | L | yes | M0-01 | `crates/zed-rt` |
| 3 | L1-04 | Set-theoretic type arena, semantic subtyping, emptiness, and canonical type printing in zed-types | L | yes | L1-02 | `crates/zed-types` |
| 3 | L1-05 | Lexical name resolution and acyclic unit import graph in zed-resolve | M | no | L1-01 | `crates/zed-resolve` |
| 3 | L1-06 | Canonical RVSDG ZIR, alpha-invariant content addressing, and Perceus borrow/RC memory planner in zed-zir | L | yes | M0-02, L1-02 | `crates/zed-zir` |
| 4 | L1-07 | Local bidirectional L1 type checker, occurrence narrowing, failure-atom bubbling, verified repairs, and kernel elaboration in zed-check | L | yes | L1-04, L1-05 | `crates/zed-check` |
| 4 | L1-08 | SSA Cranelift JIT and AOT ELF/DWARF5 code generator plus LLD executable linking in zed-codegen | L | yes | L1-03, L1-06 | `crates/zed-codegen` |
| 5 | L1-09 | End-to-end L1 milestone: zedc run/build/fmt/test/replay with permanent differential oracle (JIT == AOT == kernel) and scaling checks | M | no | L1-07, L1-08 | `crates/zed-driver`, `crates/zedc` |
| 6 | L2-01 | L2 structs, structural width subtyping, record updates, UFCS methods, infix calls, and match exhaustiveness | L | yes | L1-09 | `crates/zed-syntax`, `crates/zed-types`, `crates/zed-check`, `crates/zed-codegen` |
| 6 | L2-02 | L2 units, @hash import pinning, zed.pins, prelude stdlib in Zed, and contified tail lambdas | M | no | L1-09 | `crates/zed-resolve`, `crates/zed-zir`, `zed/prelude/` |
| 7 | L3-01 | L3 families, ranges, map/where/fold, canonical balanced-tree and compensated float reductions | L | yes | L2-01, L2-02 | `crates/zed-kernel`, `crates/zed-check`, `crates/zed-zir`, `crates/zed-codegen` |
| 7 | L3-02 | L3 algebraic 28-law rewriter, Weld builder fusion in zed-opt, and independent certificate checking in zed-verify | L | yes | L2-01, L2-02 | `crates/zed-opt`, `crates/zed-verify` |
| 8 | L3-03 | L3 parallel runtime: heartbeat work-stealing scheduler, share-analyzed atomic/non-atomic RC, and bit-identical multicore float folds | L | yes | L3-01, L3-02 | `crates/zed-rt`, `crates/zed-codegen` |
| 8 | L4-01 | L4 keyspace: rekey, group, inverse/image, witness catalog, and deterministic parallel grouping (corpus 1-2) | M | no | L3-01 | `crates/zed-check`, `crates/zed-zir`, `crates/zed-rt` |
| 9 | L5-01 | L5 order, sequences, scans, 3-region joins, balanced augmented trees, and parallel splice (corpus 4-6, 11, 22-25) | L | yes | L3-03, L4-01 | `crates/zed-check`, `crates/zed-opt`, `crates/zed-rt`, `crates/zed-codegen` |
| 9 | L6-01 | L6 recursion, loops, generations, Perceus in-place reuse, and termination descent checks (corpus 3, 8, 12-13, 19, 26-28, 31) | L | yes | L4-01 | `crates/zed-syntax`, `crates/zed-check`, `crates/zed-zir`, `crates/zed-rt` |
| 10 | L7-01 | L7 streams, waves, ports, DBSP incremental deltas, fact-address memo cache, and dirty-cone recomputation (all 27 core corpus programs) | L | yes | L5-01, L6-01 | `crates/zed-zir`, `crates/zed-rt`, `crates/zed-driver` |
| 11 | L8-01 | L8-L11 optional syntax and typing: calculus register, unordered reductions, written refinements, and introspection | M | no | L7-01 | `crates/zed-syntax`, `crates/zed-types`, `crates/zed-check` |
| 11 | L12-01 | L12-L18 facets and verification: physical units, taint, linear algebra, sealed proof kernel, termination, and cost/plan assertions | L | yes | L7-01 | `crates/zed-domains`, `crates/zed-check`, `crates/zed-verify` |
| 11 | L19-01 | L19-L22 staging, grammars, persistent stores, and algebraic theories (mix Futamura projection, corpus 7, 10, 30) | L | yes | L7-01 | `crates/zed-stage`, `crates/zed-syntax`, `crates/zed-driver` |
| 11 | L23-01 | L23-L24 equality saturation e-graph with zed-verify certificates, SIMD vectorization, and multicore/GPU placement solver | L | yes | L7-01 | `crates/zed-opt`, `crates/zed-verify`, `crates/zed-codegen` |
| 12 | S-01 | Self-hosting bootstrap: stage2 == stage3 byte-identical Zed compiler over clean modular architecture | L | yes | L8-01, L12-01, L19-01, L23-01 | `crates/zedc`, `zed/` |
| 13 | L25-01 | L25-L28 post-bootstrap tooling and backends: incremental LSP, agent API, Wasm, MLIR/LLVM, and GPU/distributed targets | L | yes | S-01 | `zed/` |
| 14 | L29-01 | Post-bootstrap ecosystem: pure-Zed lowering, live editor/sketchbook, Ring-2 libraries, and real-world applications | L | yes | L25-01 | `zed/` |
