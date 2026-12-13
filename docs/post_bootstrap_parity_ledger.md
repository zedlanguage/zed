# Post-Bootstrap Rust-vs-Zed Parity Ledger (`R9-03/rust-vs-zed-inventory` & `R9-03/full-parallel-fixpoint`)

Authoritative, mechanically verified crate-by-crate, module-by-module, and symbol-level inventory comparing ALL Rust production source files across all 22 workspace crates (`crates/*/src/**/*.rs`) against ALL finalized pure-Zed selfhost modules in `zed/selfhost/` (2551 explicit `//! Mirrors:` headers across 4,307 modules), `zed/`, and `libzed/src/`, reconciled to zero unported gap at commit `c1652dc27` (`R8-01` 6/6 Sealed).

Every Rust source file in the workspace is accounted for in **Section 5** below and verified automatically by `crates/zed-driver/tests/r9_rust_zed_inventory.rs` (including real Rust public-symbol vs parsed Zed top-level declaration parity auditing) and `crates/zed-driver/tests/r9_full_parallel_bootstrap.rs` alongside `zed/bootstrap_full/inventory.zed` and `zed/bootstrap_full/fixpoint_full.zed`.

## 1. Executive Summary & 22-Crate Rollup

| Classification | Rust Files | Rust LOC | Meaning & Ownership |
| --- | ---: | ---: | --- |
| `PARITY_COMPLETE_R8_01` | 2836 | 1021018 | Ported 1-to-1 and post-audit delta-synced in `R8-01` (`zed/selfhost/` 4,308 modules, `libzed/src/`). |
| `POST_R8_SEALED_PORT_NOW` | 166 | 60613 | Post-`R8-01` sealed subsystems (formatter, reactive, hoist, live-eval/patch, codecs, VFS, taint, symbolic unit calculus, scope-graph resolver) mirrored 1-to-1 in `zed/selfhost/` & `zed/bootstrap_full/` (`unported_rust_gap = 0`). |
| `POST_R8_INFLIGHT_PORT_NEXT` | 0 | 0 | Zero remaining in-flight Rust files (`R8-01` 6/6 delta sync 100% complete). |
| `HOST_ONLY_INFRA` | 18 | 6791 | Strictly minimized Rust-only host tooling (`xtask`, `zed-benchkit`; even `zedc` is now 100% mirrored in `zed/selfhost/zedc/`). |
| **Total Rust Source** | **3020** | **1088422** | **22 / 22 workspace crates accounted for (0 omitted, 0 in-flight).** |

Pure-Zed codebase footprint at `c1652dc27`:
- Repository `zed/**/*.zed`: **4771 files** (**1413351 LOC**) across `zed/{selfhost,compiler,rt,bootstrap,bootstrap_full,tooling,backend,lib,verify,prelude,apps,corpus}/` (`0` files `> 500` LOC).
- External standard library `libzed/src/**/*.zed`: **118 files** (**28030 LOC**) across 8 domain subdirectories with `PortCaps = []`.

### 22-Crate Parity Rollup

| Crate | Files | LOC | Parity Complete | Sealed Port Now | Inflight Port Next | Host Only | Primary Pure-Zed Counterparts |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `xtask` | 12 | 4639 | 0 | 0 | 0 | 12 | Host-only Cargo DAG, hygiene, and coverage task runner |
| `zed-benchkit` | 6 | 2152 | 0 | 0 | 0 | 6 | Host-only Linux perf_event_open PMU scaling harness |
| `zed-check` | 777 | 291928 | 769 | 8 | 0 | 0 | `zed/selfhost/check/` (1,031 modules), `zed/bootstrap_full/compiler/{check_r6_backpatch,idempotent,theories_store}.zed` |
| `zed-codegen` | 271 | 94017 | 271 | 0 | 0 | 0 | `zed/selfhost/codegen/` (296 modules), `zed/backend/{x64_full,arm64_full,wasm_full,gpu_full}/` |
| `zed-diag` | 23 | 7646 | 23 | 0 | 0 | 0 | `zed/selfhost/diag/` (30 modules), `libzed/src/text/diag.zed` |
| `zed-domains` | 69 | 22096 | 69 | 0 | 0 | 0 | `zed/selfhost/domains/` (133 modules) |
| `zed-driver` | 232 | 90287 | 183 | 49 | 0 | 0 | `zed/selfhost/driver/` (263 modules), `zed/backend/{x64_full,arm64_full}/`, `zed/bootstrap_full/compiler/{live_eval,live_patch,rpc_split}.zed` |
| `zed-ds` | 10 | 2432 | 10 | 0 | 0 | 0 | `zed/selfhost/ds/` (18 modules), `libzed/src/core/ds.zed` |
| `zed-hash` | 7 | 1114 | 7 | 0 | 0 | 0 | `zed/selfhost/hash/` (12 modules), `libzed/src/core/hash.zed` |
| `zed-intern` | 12 | 3549 | 12 | 0 | 0 | 0 | `zed/selfhost/intern/` (15 modules), `libzed/src/core/intern.zed` |
| `zed-kernel` | 66 | 24004 | 66 | 0 | 0 | 0 | `zed/selfhost/kernel/` (121 modules) |
| `zed-num` | 13 | 3753 | 13 | 0 | 0 | 0 | `zed/selfhost/num/` (21 modules), `libzed/src/math/num.zed` |
| `zed-opt` | 192 | 66123 | 186 | 6 | 0 | 0 | `zed/selfhost/opt/` (351 modules), `zed/bootstrap_full/compiler/hoist.zed` |
| `zed-resolve` | 49 | 19333 | 44 | 5 | 0 | 0 | `zed/selfhost/resolve/` (113 modules) |
| `zed-rt` | 397 | 135931 | 341 | 56 | 0 | 0 | `zed/selfhost/rt/` (206 modules), `libzed/src/{sys,codec,vfs}/`, `zed/lib/net/tls13.zed` |
| `zed-span` | 4 | 1069 | 4 | 0 | 0 | 0 | `zed/selfhost/span/` (7 modules) |
| `zed-stage` | 149 | 58289 | 139 | 10 | 0 | 0 | `zed/selfhost/stage/` (202 modules), `zed/bootstrap_full/compiler/{reactive,stage_r7_ext}.zed` |
| `zed-syntax` | 113 | 40660 | 81 | 32 | 0 | 0 | `zed/selfhost/syntax/` (246 modules), `zed/bootstrap_full/compiler/{format,user_grammar}.zed` |
| `zed-types` | 67 | 24807 | 67 | 0 | 0 | 0 | `zed/selfhost/types/` (160 modules) |
| `zed-verify` | 211 | 74471 | 211 | 0 | 0 | 0 | `zed/selfhost/verify/` (420 modules), `zed/verify/self_proofs_full/` |
| `zed-zir` | 272 | 97650 | 272 | 0 | 0 | 0 | `zed/selfhost/zir/` (551 modules) |
| `zedc` | 68 | 22472 | 68 | 0 | 0 | 0 | `zed/selfhost/zedc/` (78 modules), `zed/selfhost/stage1_driver/` (52 modules) |

## 2. Post-`R8-01` Subsystems & Invariant Checklists for `R9-03` Porting

### 2.1 `POST_R8_SEALED_PORT_NOW` — Mirrored 1-to-1 in `zed/selfhost/` & `zed/bootstrap_full/`

1. **Canonical Wadler–Lindig Formatter, AST-Equality Verifier, L20 Grammar Blocks & Atomic Tree Driver:**
   - Fixed 110-column (`CANON_LINE_WIDTH = 110`), 2-space (`CANON_INDENT_WIDTH = 2`) non-configurable Wadler–Lindig `DocArena` layout (`zed/selfhost/syntax/format/`, `zed/selfhost/syntax/ast_eq/`, `zed/selfhost/driver/format_tree.zed`, `zed/bootstrap_full/compiler/format.zed`).
2. **Five-Tier `ChangeStratum` Reactive Staging Planner & Trap-Safe RVSDG Hoister:**
   - `zed/selfhost/stage/reactive/`, `zed/selfhost/opt/hoist/`, `zed/bootstrap_full/compiler/{reactive,hoist}.zed`.
3. **Adapton Early-Cutoff Reactive Wave Runtime & Cross-Port Retained-Mode Adapters:**
   - `zed/selfhost/rt/reactive_dag*`, `zed/selfhost/rt/retained_port*`, `zed/bootstrap_full/rt/{reactive_dag,retained_port}.zed`.
4. **Inverse-Futamura 4-Mode `live_eval`, Reactive `live_patch`, `@idempotentWrite`, & Universal `PerceusResource`:**
   - `zed/selfhost/driver/live_eval/`, `zed/selfhost/driver/live_patch/`, `zed/selfhost/check/effects/idempotent*`, `zed/selfhost/rt/{resource,port_policy}*`.
5. **3-Mode Postel TSV, Archive Codecs, & Container-Agnostic Perceus VFS:**
   - `zed/selfhost/rt/{codec_text,codec_archive,vfs}*`, `libzed/src/{codec,vfs}/`.

### 2.2 `HOST_ONLY_INFRA` Justification (Strictly Minimized — `2 / 22` Crates)

| Crate | Files | LOC | Why Strictly Host-Only |
| --- | ---: | ---: | --- |
| `xtask` | 12 | 4639 | Host Cargo workspace build-DAG checker (`check-dag`), Rust formatting/hygiene/coverage runner, and `docs/plan_dag.md` validator. |
| `zed-benchkit` | 6 | 2152 | Linux `perf_event_open` hardware-PMU instruction counter and global `CountingAllocator` scaling test harness crate. |

## 3. Pure-Zed Counterpart Catalog (`zed/` & `libzed/src/`)

| Subsystem Root | Pure-Zed Files | Total LOC | Role |
| --- | ---: | ---: | --- |
| `zed/selfhost/` | 4309 | 1267617 | Complete 1-to-1 self-hosted compiler & runtime across all 20 crates + `stage1_driver` (`R8-01` 6/6 Done) |
| `zed/compiler/` | 52 | 18110 | Post-extraction `libzed`-bound self-hosted compiler showcase (`R9-00/zedc-rebind`) |
| `zed/rt/` | 1 | 492 | Self-hosted runtime ABI & Perceus object layouts (`R8-01/zed-rt-port`) |
| `zed/bootstrap/` | 11 | 4139 | Hermetic `stage1 -> stage2 == stage3` fixpoint, Wheeler DDC, scaling, and `Zed0` release seal (`R8-02`) |
| `zed/bootstrap_full/` | 55 | 19079 | Post-`R8-01` & `R7-03b` parallel pure-Zed parity ports, inventory, and full-tree fixpoint verifier (`R9-03`) |
| `zed/tooling/` | 73 | 25776 | LSP core/handlers/tests, Agent API/MCP, REPL/Futamura, doc/cover, Sketchbook, live-debug, agent-review (`R9-00b`, `R9-01a/b/c`, `R9-04c`) |
| `zed/backend/` | 142 | 45906 | Round-8-audited pure-Zed x86-64/ARM64/Wasm32/GPU backends (`x64_full`, `arm64_full`, `wasm_full`, `gpu_full`) (`R9-02a/b/c`) |
| `zed/lib/` | 37 | 13811 | Ring-2 crypto, TLS 1.3/HTTP/Protobuf, codec wire, math, and columnar DataFrames (`R9-02c`) |
| `zed/verify/` | 12 | 4919 | Self-hosted checker proofs (`self_proofs_full`), `TraceOrderCert` self-check, and LLVM oracle (`R9-02c/self-proofs`) |
| `zed/prelude/` | 8 | 2033 | Embedded 8-unit `DotAssign` standard prelude (`core`, `math`, `text`, `codec*`, `linalg`, `algebras`) |
| `zed/apps/` | 33 | 10643 | Standalone flagship applications (`browser_layout`, `table_query`, `graph_engine`) & `conformance_real` (`R9-02c`) |
| `zed/corpus/` | 39 | 1176 | 39-file / 31-program falsification corpus (`01-word-count`..`31-typechecker`) |
| `libzed/src/` | 118 | 28030 | Zero-compiler-dep 8-domain standard library (`core`, `math`, `algo`, `text`, `sys`, `proto`, `codec`, `vfs`; `PortCaps = []`) |

## 4. Tracked `POST_R8_INFLIGHT_PORT_NEXT` Subtree Prefixes (Historical Audit Boundary — `0` Open Files)

All 7 post-`R8-01` parallel feature subtrees are now 100% mirrored in `zed/selfhost/` (0 in-flight files remaining); prefix boundary rules remain enforced by `r9_rust_zed_inventory`:

| Prefix | Historical Track | Status | Target `R9-03` Owner |
| --- | --- | --- | --- |
| `crates/zed-driver/src/live_eval` | `R9-00b/eval-splice-core` | `DELTA_SYNCED_IN_SELFHOST` | `R9-03/port-live-evolve-effects` |
| `crates/zed-driver/src/live_patch` | `R9-00b/reactive-live-patch` | `DELTA_SYNCED_IN_SELFHOST` | `R9-03/port-live-evolve-effects` |
| `crates/zed-check/src/effects` | `R9-02c/perceus-resources-idemp` | `DELTA_SYNCED_IN_SELFHOST` | `R9-03/port-live-evolve-effects` |
| `crates/zed-rt/src/resource` | `R9-02c/perceus-resources-idemp` | `DELTA_SYNCED_IN_SELFHOST` | `R9-03/port-live-evolve-effects` |
| `crates/zed-rt/src/codec_text/tsv` | `R9-02c/data-formats` | `DELTA_SYNCED_IN_SELFHOST` | `R9-03/port-codecs-vfs-parity` |
| `crates/zed-rt/src/codec_archive` | `R9-02c/archive-codecs` | `DELTA_SYNCED_IN_SELFHOST` | `R9-03/port-codecs-vfs-parity` |
| `crates/zed-rt/src/vfs` | `R9-02c/vfs-core` | `DELTA_SYNCED_IN_SELFHOST` | `R9-03/port-codecs-vfs-parity` |

## 5. Exhaustive Mechanical Rust Production File Manifest (`2981` Files / `22` Crates)

| Crate | Path | LOC | Classification | Pure-Zed Counterpart | Status |
| --- | --- | ---: | --- | --- | --- |
| `xtask` | `crates/xtask/src/cov.rs` | 467 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `xtask` | `crates/xtask/src/cov_json.rs` | 292 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `xtask` | `crates/xtask/src/cov_tests.rs` | 653 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `xtask` | `crates/xtask/src/hygiene.rs` | 446 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `xtask` | `crates/xtask/src/hygiene_docs.rs` | 84 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `xtask` | `crates/xtask/src/hygiene_prose.rs` | 497 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `xtask` | `crates/xtask/src/hygiene_prose_tests.rs` | 211 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `xtask` | `crates/xtask/src/main.rs` | 344 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `xtask` | `crates/xtask/src/main_tests.rs` | 891 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `xtask` | `crates/xtask/src/plan_dag.rs` | 295 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `xtask` | `crates/xtask/src/plan_dag_tests.rs` | 190 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `xtask` | `crates/xtask/src/plan_dag_validate.rs` | 269 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `zed-benchkit` | `crates/zed-benchkit/src/error.rs` | 162 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `zed-benchkit` | `crates/zed-benchkit/src/lib.rs` | 500 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `zed-benchkit` | `crates/zed-benchkit/src/measure.rs` | 323 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `zed-benchkit` | `crates/zed-benchkit/src/pmu.rs` | 252 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `zed-benchkit` | `crates/zed-benchkit/src/tests.rs` | 756 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `zed-benchkit` | `crates/zed-benchkit/src/throughput.rs` | 159 | `HOST_ONLY_INFRA` | host-only Cargo/PMU harness | `host-only` |
| `zed-check` | `crates/zed-check/src/ad.rs` | 236 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ad.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ad/check.rs` | 298 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ad/check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ad/surface.rs` | 390 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ad/surface.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ad/tangent.rs` | 392 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ad/tangent.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ad/units.rs` | 307 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ad/units.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ad/wire.rs` | 463 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ad/wire.zed`, `zed/selfhost/check/ad/wire_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ad/wire_post.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ad/wire_post.zed`, `zed/selfhost/check/ad/wire_post_linalg.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ad/wire_rules.rs` | 369 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ad/wire_kinks.zed`, `zed/selfhost/check/ad/wire_rules.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ad/wire_sym.rs` | 269 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/check/ad/wire_sym.zed` | `R9-04/symbolic-surface-and-unit-calculus` |
| `zed-check` | `crates/zed-check/src/member_res.rs` | 463 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/check/member_res.zed` | `R9-02c/scope-graph-resolver` |
| `zed-check` | `crates/zed-check/src/ad/wire_tests.rs` | 254 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ad/wire.zed`, `zed/selfhost/check/ad/wire_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras.rs` | 55 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras/ast_check.rs` | 442 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras/ast_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras/ast_check_calls.rs` | 461 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras/ast_check_calls.zed`, `zed/selfhost/check/algebras/ast_check_calls_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras/ast_check_expr.rs` | 451 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras/ast_check_expr.zed`, `zed/selfhost/check/algebras/ast_check_expr_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras/ast_check_ops.rs` | 242 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras/ast_check_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras/ast_check_walk.rs` | 324 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras/ast_check_walk.zed`, `zed/selfhost/check/algebras/ast_check_walk_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras/elem_ops.rs` | 423 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras/elem_ops.zed`, `zed/selfhost/check/algebras/elem_ops_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras/eval.rs` | 337 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras/eval.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras/eval_rat.rs` | 317 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras/eval_rat.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras/int_ops.rs` | 179 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras/int_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras/laws.rs` | 175 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras/laws.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras/model.rs` | 358 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras/model.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/algebras/ops.rs` | 391 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/algebras/ops.zed`, `zed/selfhost/check/algebras/ops_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/approx.rs` | 380 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/approx.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/approx/budget.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/approx/budget.zed`, `zed/selfhost/check/approx/budget_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/approx/check.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/approx/check.zed`, `zed/selfhost/check/approx/check_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/approx/check_site.rs` | 392 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/approx/check_site.zed`, `zed/selfhost/check/approx/check_site_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/approx/compat.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/approx/compat.zed`, `zed/selfhost/check/approx/compat_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/approx/oracle.rs` | 230 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/approx/oracle.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/approx/spec.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/approx/spec.zed`, `zed/selfhost/check/approx/spec_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/arrow_names.rs` | 442 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/arrow_names.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/arrow_names/builtin.rs` | 123 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/arrow_names/builtin.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/arrow_names/dispatch.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/arrow_names/dispatch.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/arrow_names/expr_shapes.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/arrow_names/expr_shapes.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/arrow_names/extract.rs` | 444 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/arrow_names/extract.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/arrow_names/sites.rs` | 470 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/arrow_names/sites.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/arrow_names/slots.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/arrow_names/slots.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/atom_bubble.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/atom_bubble.zed`, `zed/selfhost/check/s4_core/ast_walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/atom_fields.rs` | 459 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/atom_fields.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/atom_split_policy.rs` | 223 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/atom_split_policy.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check.zed`, `zed/selfhost/check/block_check/types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/analyze.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/analyze.zed`, `zed/selfhost/check/block_check/analyze_forms.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/branches.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/bare_step.zed`, `zed/selfhost/check/block_check/branches.zed`, `zed/selfhost/check/block_check/branches_loop.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/destruct.rs` | 217 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/destruct.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/diags.rs` | 411 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/diags.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/dot_assign.rs` | 294 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/dot_assign.zed`, `zed/selfhost/check/block_check/dot_assign_flow.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/dot_diags.rs` | 312 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/dot_diags.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/post.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/ast_kids.zed`, `zed/selfhost/check/block_check/post.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/post/indexed.rs` | 78 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/post/indexed.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/prepass.rs` | 473 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/ast_kids.zed`, `zed/selfhost/check/block_check/prepass.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/sinks.rs` | 129 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/sinks.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/unused_val.rs` | 254 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/unused_val.zed`, `zed/selfhost/check/block_check/unused_val/liveness.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/unused_val/collect.rs` | 301 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/unused_val/collect.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/unused_val/decls.rs` | 298 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/unused_val/decls.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/unused_val/diag.rs` | 321 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/unused_val/diag.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/unused_val/exprs.rs` | 362 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/unused_val/exprs.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/block_check/unused_val/stmts.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/unused_val/bind.zed`, `zed/selfhost/check/block_check/unused_val/stmts.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/call_bound.rs` | 255 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/call_bound.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/calls.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/calls.zed`, `zed/selfhost/check/s3_core/env.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/calls_builtin.rs` | 225 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/calls_builtin.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/calls_match.rs` | 400 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/calls_match.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/codec.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/codec.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/codec/compose.rs` | 274 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/codec/compose.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/codec/offset.rs` | 305 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/codec/offset.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/codec/surface.rs` | 207 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/codec/surface.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/codec/via.rs` | 382 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/codec/via.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/coll_corpus.rs` | 440 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/coll_corpus.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/coll_corpus/facets_peek.rs` | 240 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/coll_corpus/facets_peek.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/coll_methods.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/coll_methods.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/coll_ops.rs` | 434 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/coll_ops.zed`, `zed/selfhost/check/s4_core/check_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/coll_ops/ctors.rs` | 146 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/coll_ops/ctors.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/coll_ops/patch_splice.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/coll_ops/patch_splice.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/coll_ops/splice.rs` | 189 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/coll_ops/splice.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/coll_seq.rs` | 392 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/coll_seq.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/coll_str.rs` | 247 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/coll_str.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/compat.rs` | 133 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/compat.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cone.rs` | 433 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cone.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cone_walk.rs` | 299 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cone_walk.zed`, `zed/selfhost/check/s4_core/ast_walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/contracts.rs` | 151 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/contracts.zed`, `zed/selfhost/check/tests_s2/probe_contracts.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/contracts/members.rs` | 127 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/contracts/members.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/contracts/require.rs` | 153 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/contracts/require.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check.rs` | 456 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/annot.rs` | 406 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/annot.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/annot_expr.rs` | 285 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/annot_expr.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/derive.rs` | 411 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/derive.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/derive_call.rs` | 460 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/derive_call.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/derive_coll.rs` | 247 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/derive_coll.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/derive_finish.rs` | 370 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/derive_finish.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/derive_loop.rs` | 285 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/derive_loop.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/derive_rec.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/derive_rec.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/derive_size.rs` | 342 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/derive_size.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/diag.rs` | 325 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/diag.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/equiv.rs` | 465 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/equiv.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/expr.rs` | 409 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/expr.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/expr_dom.rs` | 220 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/expr_dom.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/expr_ops.rs` | 432 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/expr_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/scc.rs` | 365 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/scc.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/cost_check/units.rs` | 315 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/cost_check/units.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent.zed`, `zed/selfhost/check/descent/model.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/annots.rs` | 252 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/annots.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/bkn07.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/bkn07.zed`, `zed/selfhost/check/descent/bkn07_prune.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/catalog.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/catalog.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/catalog/diag.rs` | 189 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/catalog/diag.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/facts.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/facts.zed`, `zed/selfhost/check/descent/facts_step.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/facts_call.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/facts_call.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/facts_expr.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/facts_expr.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/facts_expr/alloc_ops.rs` | 314 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/facts_expr/alloc_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/facts_pat.rs` | 461 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/facts_pat.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/loops.rs` | 293 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/loops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/loops/fix_height.rs` | 238 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/loops/fix_height.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/loops/variant.rs` | 354 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/loops/variant.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/loops/variant_extract.rs` | 368 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/loops/variant_extract.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/loops/variant_fp.rs` | 177 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/loops/variant_fp.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/loops/variant_linear.rs` | 441 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/loops/variant_linear.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/numeric.rs` | 466 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/numeric.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/numeric_expr.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/numeric_expr.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/numeric_measure.rs` | 162 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/numeric_measure.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/descent/scopes.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/descent/scopes.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/diag.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/diag.zed`, `zed/selfhost/check/s3_core/diag_helpers.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/diag_constraints.rs` | 100 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/diag_constraints.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects.zed`, `zed/selfhost/check/effects/types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/annotate.rs` | 467 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/annotate.zed`, `zed/selfhost/check/effects/annotate_eval.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/collect.rs` | 402 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/collect.zed`, `zed/selfhost/check/effects/collect_edges.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/cryptosafe.rs` | 459 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/cryptosafe.zed`, `zed/selfhost/check/effects/cryptosafe_prop.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/cryptosafe_bind.rs` | 221 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/cryptosafe_bind.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/cryptosafe_leak.rs` | 166 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/cryptosafe_leak.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/cryptosafe_width.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/cryptosafe_width.zed`, `zed/selfhost/check/effects/cryptosafe_width_bounds.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/dead_branch.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/dead_branch.zed`, `zed/selfhost/check/effects/dead_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/demand_cone.rs` | 449 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/demand_cone.zed`, `zed/selfhost/check/effects/demand_cone_materialize.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/demand_cone_collect.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/demand_cone_collect.zed`, `zed/selfhost/check/effects/demand_cone_deps.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/demand_cone_eval.rs` | 446 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/demand_cone_eval.zed`, `zed/selfhost/check/effects/demand_cone_operands.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/demand_cone_keys.rs` | 173 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/demand_cone_keys.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/demand_cone_own.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/demand_cone_own.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/demand_cone_par.rs` | 241 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/demand_cone_par.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/demand_cone_state.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/demand_cone_state.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/direct.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/block_check/sinks.zed`, `zed/selfhost/check/effects/direct.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/facts.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/facts.zed`, `zed/selfhost/check/effects/facts_helpers.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/graph.rs` | 435 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/graph.zed`, `zed/selfhost/check/effects/graph_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/idempotent.rs` | 499 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/check/effects/idempotent.zed`, `zed/selfhost/check/effects/idempotent_compose.zed` | `R8-01+R9-03/sealed` |
| `zed-check` | `crates/zed-check/src/effects/idempotent_ast.rs` | 356 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/idempotent_ast.zed`, `zed/selfhost/check/effects/idempotent_ast/ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/idempotent_ast/walk.rs` | 319 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/idempotent_ast/walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/idempotent_ops.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/idempotent_eop.zed`, `zed/selfhost/check/effects/idempotent_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/idempotent_plan.rs` | 269 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/idempotent_plan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/idempotent_wire.rs` | 365 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/idempotent_wire.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/memoized.rs` | 256 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/memoized.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/par_bool_diag.rs` | 425 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/par_bool_diag.zed`, `zed/selfhost/check/effects/par_bool_type.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/params.rs` | 319 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/params.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/port_policy.rs` | 340 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/port_policy.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/pruned_writes.rs` | 177 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/pruned_writes.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/effects/walk.rs` | 360 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/effects/walk.zed`, `zed/selfhost/check/shared_s1/effects.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/block_elab.rs` | 460 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/block_elab/block_norm.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab/block_norm.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/block_elab/destruct.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab/destruct.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/block_elab/kfor.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab/kfor.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/block_elab/kfor_ops.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab/kfor_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/block_elab/kfor_wrap.rs` | 467 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab/kfor_wrap.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/block_elab/kloop.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab/kloop.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/block_elab/resolve_check.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab/resolve_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/block_elab/stdio_push.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab/stdio_push.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/block_elab/ty_cache.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab/ty_cache.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/block_elab/zloop.rs` | 465 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab/zloop.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/block_plan.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_plan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/call_reorder.rs` | 184 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/call_reorder.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/corpus_helpers.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/corpus_helpers.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/corpus_khelpers.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/corpus_khelpers.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_coll.rs` | 412 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_coll.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_coll/patch.rs` | 397 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_coll/patch.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_coll/patch_fn.rs` | 371 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_coll/patch_fn.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_coll/patch_splice.rs` | 367 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_coll/patch_splice.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_flow.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_flow.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_flow/gen_loop.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_flow/gen_loop.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_flow/gen_loop_facets.rs` | 397 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_flow/gen_loop_facets.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_flow/gen_loop_init.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_flow/gen_loop_init.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_flow/gen_loop_inline.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_flow/gen_loop_inline.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_flow/gen_loop_step.rs` | 467 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_flow/gen_loop_step.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_flow/gen_loop_step_ops.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_flow/gen_loop_step_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_flow/gen_loop_tree.rs` | 422 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_flow/gen_loop_tree.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_flow/rec_kernel.rs` | 454 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_flow/rec_kernel.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_flow/rec_kernel_enter.rs` | 153 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_flow/rec_kernel_enter.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_flow/rec_kernel_ops.rs` | 381 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_flow/rec_kernel_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_keypath.rs` | 210 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_keypath.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_ops.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_pat.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_pat.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_pat_cond.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_pat_cond.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_pat_ext.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_pat_ext.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_pat_or.rs` | 304 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_pat_or.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_r3.rs` | 424 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_r3.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_r3_ops.rs` | 318 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_r3_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_rec.rs` | 330 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_rec.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_rec/callees.rs` | 349 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_rec/callees.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_record.rs` | 442 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_record.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_reduce.rs` | 350 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_reduce.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_remap.rs` | 442 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_remap.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_remap_expr.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_remap_expr.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_step.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_step.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_bridge_with.rs` | 215 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_bridge_with.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_call_args.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_call_args.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_coll_corpus.rs` | 425 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_coll_corpus.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/kernel_unit_rw.rs` | 135 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/kernel_unit_rw.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_ad.rs` | 462 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_ad.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_ad_fin.rs` | 320 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_ad_fin.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_ad_fin_tests.rs` | 119 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_ad_fin.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_as_into.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_as_into.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_as_into_fold.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_as_into_fold.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_as_into_kernel.rs` | 271 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_as_into_kernel.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_call_args.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_call_args.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_cast.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_cast.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_closure.rs` | 435 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_closure.zed`, `zed/selfhost/check/s4_core/closure_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_closure_tests.rs` | 86 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_closure.zed`, `zed/selfhost/check/s4_core/closure_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_closure_walk.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_closure_walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_coll_corpus.rs` | 470 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_coll_corpus.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_discard.rs` | 424 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_discard.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_call.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_call.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_coll.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_coll.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_coll/patch.rs` | 318 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_coll/patch.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_coll/patch_fn.rs` | 273 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_coll/patch_fn.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_coll/patch_fuel.rs` | 422 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_coll/patch.zed` | `R9/f4-sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_coll/patch_fuel_tests.rs` | 129 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_coll/patch.zed` | `R9/f4-sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_coll/patch_splice.rs` | 74 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_coll/patch_splice.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_coll/patch_splice_fuel.rs` | 377 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_coll/patch_splice.zed` | `R9/f4-sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_ctrl.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_ctrl.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_decl.rs` | 403 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_decl.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_else.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_else.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_else/shared.rs` | 379 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_else/shared.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_enter.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_enter.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_keypath.rs` | 277 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_keypath.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_pat.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_pat.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_pat_bind.rs` | 426 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_pat_bind.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_pat_pred.rs` | 311 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_pat_pred.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_record.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_record.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_remap.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_remap.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_remap_key.rs` | 477 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_remap_key.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_step.rs` | 438 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_step.zed`, `zed/selfhost/check/s4_core/zir_step_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_expr_with.rs` | 312 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_with.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_ffi.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_ffi.zed`, `zed/selfhost/check/elab/lower_ffi_meta.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen.zed`, `zed/selfhost/check/elab/lower_gen/resume.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen/finish_ops.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen/finish_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen/for_theta.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen/for_theta.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen/frames_demand.rs` | 401 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen/frames_demand.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen/lookback.rs` | 462 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen/lookback.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen/lookback_inline.rs` | 363 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen/lookback_inline.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen/loop_guards.rs` | 465 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen/loop_guards.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen/rec_zir.rs` | 250 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen/rec_zir.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen/rec_zir_euler.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen/rec_zir_euler.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen/rec_zir_work.rs` | 359 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen/rec_zir_work.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen/rec_zir_work_enter.rs` | 432 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen/rec_zir_work_enter.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen/rec_zir_work_ops.rs` | 412 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen/rec_zir_work_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen/resume.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen/resume.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen_body.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen_body.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen_branch.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen_branch.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen_branch/deps.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen_branch/deps.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen_break.rs` | 462 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen_break.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen_finish.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen_finish.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen_for.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen_for.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen_for_ops.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen_for_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen_loop_ops.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen_loop_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen_parse.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen_parse.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen_plan.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen_plan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_gen_tree.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_gen_tree.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_interp.rs` | 467 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_interp.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_intrinsic.rs` | 157 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_intrinsic.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_is.rs` | 467 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_is.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_is_tests.rs` | 266 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_is.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_linalg.rs` | 223 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_linalg.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_local_decl.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_local_decl.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_local_decl/indexed.rs` | 337 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_local_decl/indexed.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_local_decl/indexed_kernel.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_local_decl/indexed_kernel.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_local_decl/indexed_sched.rs` | 233 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_local_decl/indexed_sched.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_local_decl/mutual_kernel.rs` | 200 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_local_decl/mutual_kernel.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_local_decl/mutual_zir.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_local_decl/mutual_zir.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_local_decl/order.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_local_decl/order.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_local_decl/order/def_refs.rs` | 366 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_local_decl/order/def_refs.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_local_decl/order/kernel_order.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_local_decl/order/kernel_order.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_mut_method/gen_wire.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_mut_method.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_mut_method/kernel.rs` | 336 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_mut_method.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_mut_method/mod.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_mut_method.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_mut_method/tests.rs` | 441 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_mut_method.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_overload_val.rs` | 329 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_overload_val.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_overload_val_tests.rs` | 91 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_overload_val.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_par_bool.rs` | 223 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_par_bool.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_ports.rs` | 432 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_ports.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_r3_finish.rs` | 396 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_r3_finish.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_r3_ops.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_r3_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_r7_wire.rs` | 301 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_r7_wire.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_r7_wire_kernel.rs` | 240 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_r7_wire_kernel.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_reduce.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_reduce.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_remap.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_remap.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_show_kernel.rs` | 392 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_show_kernel.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_show_plan.rs` | 249 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_show_plan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_show_zir.rs` | 388 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_show_zir.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_stream.rs` | 194 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_stream.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_stream_plan.rs` | 380 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_stream_plan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_ty.rs` | 315 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_ty.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/lower_unit_rw.rs` | 162 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_unit_rw.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/mod.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab.zed`, `zed/selfhost/check/shard4.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/pat_ty.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/pat_ty.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/r3_elab_tests.rs` | 371 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/r3_plan_flags.rs` | 402 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/r3_plan_flags.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/reach.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/reach.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/reach_walk.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/reach_walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/reduce_par_lower.rs` | 239 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/reduce_par_lower.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/reduce_plan.rs` | 389 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/reduce_plan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/reduce_plan_cov_tests.rs` | 380 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/block_elab.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/verify.rs` | 396 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/verify.zed`, `zed/selfhost/check/tests_s4/probe_all.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/zir_to_kernel.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/zir_to_kernel.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/elab/zir_to_kernel_ops.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/zir_to_kernel_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/env.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/env.zed`, `zed/selfhost/check/s3_core/env.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/env/tx_ops.rs` | 189 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/env/tx_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased.rs` | 124 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased.zed`, `zed/selfhost/check/shared_s1/struct_table.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/arrow.rs` | 450 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/arrow.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/check.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/index.rs` | 103 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/index.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/layout.rs` | 214 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/layout.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/model.rs` | 314 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/model.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/nested_decls.rs` | 431 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/nested_decls.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/purity.rs` | 449 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/purity.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/purity/run.rs` | 210 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/purity/run.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/purity/scan.rs` | 462 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/purity/scan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/recv.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/recv.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/recv_block.rs` | 422 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/recv_block.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/struct_coerce.rs` | 376 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/struct_coerce.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/type_scope.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/type_scope.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/walk.rs` | 461 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/walk/arguments.rs` | 75 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/walk/arguments.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/walk/block_origin.rs` | 424 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/walk/block_origin.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/walk/call_purity.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/walk/call_purity.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/walk/origin.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/walk/origin.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/erased/walk_step.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/erased/walk_step.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/error_bounds.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/error_bounds.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/error_bounds/annot.rs` | 247 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/error_bounds/annot.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/error_bounds/elem.rs` | 279 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/error_bounds/elem.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/error_bounds/eval.rs` | 457 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/error_bounds/eval.zed`, `zed/selfhost/check/error_bounds/eval_run.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/error_bounds/interval.rs` | 241 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/error_bounds/interval.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/error_bounds/lower.rs` | 385 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/error_bounds/lower.zed`, `zed/selfhost/check/error_bounds/lower_unit.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/error_bounds/lower_util.rs` | 288 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/error_bounds/lower_util.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/error_bounds/plan.rs` | 440 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/error_bounds/plan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet.rs` | 51 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet/attach.rs` | 271 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet/attach.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet/laws.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet/laws.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet/laws_sound.rs` | 214 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet/laws_sound.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet/reduce.rs` | 191 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet/reduce.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet/stage.rs` | 110 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet/stage.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire.rs` | 318 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/families.rs` | 126 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/families.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/shapes.rs` | 272 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/shapes.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/units_lower.rs` | 248 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/units_lower.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/units_lower/ad_units.rs` | 318 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/check/facet_wire/units_lower/ad_units.zed` | `R9-04/symbolic-surface-and-unit-calculus` |
| `zed-check` | `crates/zed-check/src/facet_wire/units_lower/ad_units/ad_sig.rs` | 218 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/check/facet_wire/units_lower/ad_units.zed` | `R9-04/symbolic-surface-and-unit-calculus` |
| `zed-check` | `crates/zed-check/src/facet_wire/units_lower/ho_fn.rs` | 390 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/check/facet_wire/units_lower/ho_fn.zed` | `R9-04/symbolic-surface-and-unit-calculus` |
| `zed-check` | `crates/zed-check/src/facet_wire/units_lower/ho_fn_sub.rs` | 219 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/check/facet_wire/units_lower/ho_fn.zed` | `R9-04/symbolic-surface-and-unit-calculus` |
| `zed-check` | `crates/zed-check/src/facet_wire/units_lower/plan.rs` | 282 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/units_lower/plan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/units_lower/rewrites.rs` | 152 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/units_lower/rewrites.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/units_lower/sigs.rs` | 444 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/units_lower/sigs.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/units_lower/walk.rs` | 454 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/units_lower/walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/units_lower/walk_build.rs` | 437 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/units_lower/walk_build.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/units_lower/walk_call.rs` | 336 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/units_lower/walk_call.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/user_eval.rs` | 334 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/user_eval.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/user_facets.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/user_facets.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/user_flow.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/user_flow.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/facet_wire/user_spec.rs` | 451 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/facet_wire/user_spec.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/failure.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/failure.zed`, `zed/selfhost/check/s3_core/diag_helpers.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/failure_else.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/failure_else.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi.rs` | 68 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/diag.rs` | 246 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/diag.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/handle_flow.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/handle_flow.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/handles.rs` | 172 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/handles.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/model.rs` | 276 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/model.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/represent.rs` | 452 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/represent.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/represent_agg.rs` | 152 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/represent_agg.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/sig.rs` | 415 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/sig.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/struct_layout.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/struct_layout.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/unit.rs` | 462 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/unit.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/unit_decls.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/unit_decls.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/unit_fields.rs` | 315 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/unit_fields.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/unit_helpers.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/unit_helpers.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/wire.rs` | 263 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/wire.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/wire_handles.rs` | 396 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/wire_handles.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/wire_handles_flow.rs` | 324 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/wire_handles_flow.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ffi/wire_handles_flow_tests.rs` | 292 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ffi/wire_handles_flow.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/fix_check.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/fix_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/fix_check/acc.rs` | 310 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/fix_check/acc.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/fix_check/guards.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/fix_check/guards.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/fix_check/monotone.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/fix_check/monotone.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/fix_check/orders.rs` | 262 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/fix_check/orders.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/fix_check/polarity.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/fix_check/polarity.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/fix_check/updates.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/fix_check/updates.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen.zed`, `zed/selfhost/check/gen/types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/boundary.rs` | 398 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/boundary.zed`, `zed/selfhost/check/gen/boundary_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/boundary_boxes.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/boundary_boxes.zed`, `zed/selfhost/check/gen/boundary_boxes_1d.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/boundary_expr.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/boundary_expr.zed`, `zed/selfhost/check/gen/boundary_walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/boundary_sym.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/boundary_sym.zed`, `zed/selfhost/check/gen/boundary_sym_parse.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/checkpoint.rs` | 421 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/checkpoint.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/disjoint.rs` | 434 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/disjoint.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/disjoint_ast.rs` | 310 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/disjoint_ast.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/disjoint_cross.rs` | 407 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/disjoint_cross.zed`, `zed/selfhost/check/gen/disjoint_cross_bridge.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/disjoint_horizon.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/disjoint_horizon.zed`, `zed/selfhost/check/gen/disjoint_tries.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/disjoint_md.rs` | 154 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/disjoint_md.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/disjoint_mod.rs` | 328 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/disjoint_crt.zed`, `zed/selfhost/check/gen/disjoint_mod.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/disjoint_mut.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/disjoint_mut.zed`, `zed/selfhost/check/gen/disjoint_mut_ast.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/dot_loop.rs` | 173 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/dot_loop.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/facet_check.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/facet_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/flow.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/flow.zed`, `zed/selfhost/check/gen/flow_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/flow_expr.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/flow_expr.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/for_check.rs` | 473 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/for_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/hyperplane.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/hyperplane.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/hyperplane_simplex.rs` | 114 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/hyperplane_simplex.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/indexed_bounds.rs` | 450 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/indexed_bounds.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/indexed_bounds_1d.rs` | 225 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/indexed_bounds_1d.zed`, `zed/selfhost/check/gen/indexed_bounds_env.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/indexed_bounds_md.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/indexed_bounds_md.zed`, `zed/selfhost/check/gen/indexed_bounds_md_scan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/indexed_check.rs` | 403 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/indexed_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/indexed_piecewise.rs` | 291 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/indexed_piecewise.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/indexed_top.rs` | 396 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/indexed_top.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/loop_check.rs` | 457 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/loop_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/loop_fixpoint.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/loop_fixpoint.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/loop_fixpoint_deps.rs` | 425 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/loop_fixpoint_deps.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/loop_init.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/loop_init.zed`, `zed/selfhost/check/gen/loop_init_bind.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/loop_plan.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/loop_plan.zed`, `zed/selfhost/check/gen/loop_plan_synth.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/must_assign.rs` | 340 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/must_assign.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/presburger.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/presburger.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/presburger_break.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/presburger_break.zed`, `zed/selfhost/check/gen/presburger_cmp.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/retention.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/retention.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/single_write.rs` | 383 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/single_write.zed`, `zed/selfhost/check/gen/single_write/state.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/single_write/control.rs` | 303 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/single_write/control.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/single_write/diag.rs` | 371 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/single_write/diag.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/single_write/env.rs` | 282 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/single_write/env.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/single_write/lattice.rs` | 293 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/single_write/lattice.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/single_write/nested.rs` | 291 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/single_write/nested.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/single_write/transfer.rs` | 331 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/single_write/transfer.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/single_write/trip.rs` | 144 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/single_write/trip.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/single_write/writes.rs` | 292 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/single_write/writes.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/state.rs` | 386 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/state.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/gen/widen.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/gen/widen.zed`, `zed/selfhost/check/gen/widen_update.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/group.rs` | 388 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/group.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/group_as_into.rs` | 432 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/group_as_into.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/group_parse.rs` | 276 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/group_parse.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/inexact.rs` | 397 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/inexact.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/inexact/ast_parse.rs` | 466 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/inexact/ast_parse.zed`, `zed/selfhost/check/inexact/ast_parse_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/inexact/diag.rs` | 209 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/inexact/diag.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/inexact/eval.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/inexact/eval.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/inexact/eval_expr.rs` | 410 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/inexact/eval_expr.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/inexact/eval_finish.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/inexact/eval_finish.zed`, `zed/selfhost/check/inexact/eval_finish_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/inexact/eval_stmt.rs` | 374 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/inexact/eval_stmt.zed`, `zed/selfhost/check/inexact/eval_stmt_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/inexact/flow.rs` | 435 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/inexact/flow.zed`, `zed/selfhost/check/inexact/flow_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/inexact/flow_edges.rs` | 395 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/inexact/flow_edges.zed`, `zed/selfhost/check/inexact/flow_edges_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/inexact/lattice.rs` | 448 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/inexact/lattice.zed`, `zed/selfhost/check/inexact/lattice_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/inexact/transfer.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/inexact/transfer.zed`, `zed/selfhost/check/inexact/transfer_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/inexact/transfer_call.rs` | 459 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/inexact/transfer_call.zed`, `zed/selfhost/check/inexact/transfer_call_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer.zed`, `zed/selfhost/check/s3_core/env.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_call.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_call.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_ctrl.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_ctrl.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_ctrl/wild.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_ctrl/wild.zed`, `zed/selfhost/check/s4_core/ast_walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_ctrl/wild_memo.rs` | 69 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_ctrl/wild_memo.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_decl.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_decl.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_decl/order.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_decl/order.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_decl/spec_decls.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_decl/spec_decls.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_else.rs` | 457 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_else.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_facet.rs` | 366 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_facet.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_lit.rs` | 265 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_lit.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_local_decl.rs` | 465 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_local_decl.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_local_decl/prepass.rs` | 230 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_local_decl/prepass.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_step.rs` | 413 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_step.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/infer_unit_to.rs` | 69 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/infer_unit_to.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/interp.rs` | 345 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/interp.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/interval_set.rs` | 426 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/interval_set.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/interval_set_elab.rs` | 219 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/interval_set_elab.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/intrinsics.rs` | 362 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/intrinsics.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/intrinsics/query_walk.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/intrinsics/query_walk.zed`, `zed/selfhost/check/intrinsics/query_walk_kids.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/introspect.rs` | 49 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/introspect.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/introspect/constraints.rs` | 404 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/introspect/constraints.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/introspect/generic.rs` | 196 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/introspect/generic.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/introspect/queries.rs` | 456 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/introspect/queries.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/introspect/shape.rs` | 397 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/introspect/shape.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/introspect/zir_view.rs` | 397 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/introspect/zir_view.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/introspect/zir_view_hash.rs` | 400 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/introspect/zir_view_hash.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/join.rs` | 44 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/join.zed`, `zed/selfhost/check/tests_s3/probe_join_scan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/join/check.rs` | 452 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/join/check.zed`, `zed/selfhost/check/join/check_custom.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/join/check_nway.rs` | 438 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/join/check_nway.zed`, `zed/selfhost/check/join/check_range.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/join/diag.rs` | 210 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/join/diag.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/join/domain.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/join/domain.zed`, `zed/selfhost/check/join/domain_plan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/join/helpers.rs` | 209 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/join/helpers.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/join/nway.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/join/diff.zed`, `zed/selfhost/check/join/nway.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/join/order.rs` | 260 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/join/order.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/join/policy.rs` | 406 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/join/policy.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/join/range.rs` | 371 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/join/range.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/keypath_check.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_expr_keypath.zed`, `zed/selfhost/check/keypath_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/layout.rs` | 42 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/layout.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/layout/ast_bridge.rs` | 244 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/layout/ast_bridge.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/layout/ast_parse.rs` | 296 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/layout/ast_parse.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/layout/ast_walk.rs` | 368 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/layout/ast_walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/layout/facet_check.rs` | 444 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/layout/facet_check.zed`, `zed/selfhost/check/layout/facet_check_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/lib.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/check_lib.zed`, `zed/selfhost/check/s5b_core/diag_helpers.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/linalg.rs` | 48 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/linalg.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/linalg/ast_check.rs` | 356 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/linalg/ast_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/linalg/ast_dispatch.rs` | 349 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/linalg/ast_dispatch.zed`, `zed/selfhost/check/linalg/ast_dispatch_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/linalg/ast_enter.rs` | 436 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/linalg/ast_enter.zed`, `zed/selfhost/check/linalg/ast_enter_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/linalg/ast_eval.rs` | 357 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/linalg/ast_eval.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/linalg/ast_unify.rs` | 330 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/linalg/ast_unify.zed`, `zed/selfhost/check/linalg/ast_unify_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/linalg/contraction.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/linalg/contraction.zed`, `zed/selfhost/check/linalg/contraction_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/linalg/dispatch.rs` | 433 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/linalg/dispatch.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/linalg/einsum.rs` | 289 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/linalg/einsum.zed`, `zed/selfhost/check/linalg/einsum_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/linalg/matrix_ops.rs` | 329 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/linalg/matrix_ops.zed`, `zed/selfhost/check/linalg/matrix_ops_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/linalg/structure.rs` | 358 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/linalg/structure.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/lit.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/lit.zed`, `zed/selfhost/check/s3_core/lit_eval.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/lit/range.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/lit/range.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/match_bind.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/match_bind.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/match_check.rs` | 402 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/match_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/match_or.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/match_or.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/match_pat.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/match_pat.zed`, `zed/selfhost/check/match_pat_aux.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/match_repairs.rs` | 166 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/match_repairs.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/match_sound.rs` | 422 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/match_sound.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/match_sound_rec.rs` | 298 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/match_sound_rec.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/narrow.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/narrow.zed`, `zed/selfhost/check/narrow_core.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/narrow_arith.rs` | 212 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/narrow_arith.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/narrow_float.rs` | 351 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/narrow_float.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/narrow_union.rs` | 323 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/narrow_union.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations.rs` | 49 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations.zed`, `zed/selfhost/check/shard2.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc_hash.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc_hash.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc_hash/defaults.rs` | 434 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc_hash/defaults.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc_hash/effect.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc_hash/effect.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc_hash/effect_scope.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc_hash/effect_scope.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc_hash/env.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc_hash/env.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc_hash/nested.rs` | 431 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc_hash/nested.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc_hash/scan.rs` | 451 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc_hash/scan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc_hash/scan_refs.rs` | 356 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc_hash/scan_refs.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc_hash/scan_step.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc_hash/scan_step.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc_hash_ast.rs` | 456 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc_hash_ast.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc_nested.rs` | 445 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc_nested.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/call_loc_walk.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/call_loc_walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/check.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/check.zed`, `zed/selfhost/check/obligations/check_dispatch.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/check/under_require.rs` | 50 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/check/under_require.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/check_diag.rs` | 283 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/check_diag.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/deprecated.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/deprecated.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/deprecated_repair.rs` | 287 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/deprecated_repair.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/model.rs` | 323 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/model.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/nested_walk.rs` | 225 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/nested_walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/surface_eval.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/surface_eval.zed`, `zed/selfhost/check/obligations/surface_eval_ast.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/surface_poly.rs` | 473 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/surface_poly.zed`, `zed/selfhost/check/obligations/surface_poly_cmp.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/surface_wf.rs` | 360 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/surface_wf.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/obligations/surface_wf_walk.rs` | 199 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/obligations/surface_wf_walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ops.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ops.zed`, `zed/selfhost/check/ops_arith.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ops_num.rs` | 162 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ops_num.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ops_reduce.rs` | 377 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ops_reduce.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ops_reduce_coll.rs` | 296 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ops_reduce_coll.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order.rs` | 252 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order.zed`, `zed/selfhost/check/s4_core/ast_walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/ast_walk.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/ast_walk.zed`, `zed/selfhost/check/order/ast_walk_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/check.rs` | 430 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/check.zed`, `zed/selfhost/check/order/check_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/check_helpers.rs` | 328 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/check_helpers.zed`, `zed/selfhost/check/s3_core/coll_shape.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/check_slice.rs` | 447 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/check_slice.zed`, `zed/selfhost/check/order/check_slice_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/chunk.rs` | 226 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/chunk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/discharge.rs` | 370 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/discharge.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/field_alg.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/field_alg.zed`, `zed/selfhost/check/order/field_alg_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/key_extract.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/key_extract.zed`, `zed/selfhost/check/order/key_extract_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/lattice.rs` | 430 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/lattice.zed`, `zed/selfhost/check/order/lattice_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/mono_alg.rs` | 131 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/mono_alg.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/monotone.rs` | 361 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/monotone.zed`, `zed/selfhost/check/order/monotone_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/propagate.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/propagate.zed`, `zed/selfhost/check/order/propagate_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order/slice_diag.rs` | 373 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order/slice_diag.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order_facet.rs` | 263 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order_facet.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order_facet/alias_resolve.rs` | 242 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order_facet/alias_resolve.zed`, `zed/selfhost/check/order_facet/alias_resolve_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order_facet/analyze.rs` | 431 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order_facet/analyze.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order_facet/capability.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order_facet/capability.zed`, `zed/selfhost/check/order_facet/capability_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order_facet/collect.rs` | 441 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order_facet/collect.zed`, `zed/selfhost/check/order_facet/collect_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order_facet/eval.rs` | 434 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order_facet/eval.zed`, `zed/selfhost/check/order_facet/eval_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order_facet/eval_ops.rs` | 236 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order_facet/eval_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order_facet/nonblocking.rs` | 386 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order_facet/nonblocking.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order_facet/order_rules.rs` | 409 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order_facet/order_rules.zed`, `zed/selfhost/check/order_facet/order_rules_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order_facet/scc.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order_facet/scc.zed`, `zed/selfhost/check/order_facet/scc_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/order_facet/scc_policy.rs` | 266 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/order_facet/scc_policy.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/persist_store_wire.rs` | 473 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/persist_store_wire.zed`, `zed/selfhost/check/persist_store_wire/call_sigs.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/persist_store_wire/linear.rs` | 430 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/persist_store_wire/linear.zed`, `zed/selfhost/check/persist_store_wire/linear_steps.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/persist_store_wire/linear_ctrl.rs` | 392 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/persist_store_wire/linear_ctrl.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/persist_store_wire/schema_check.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/persist_store_wire/schema_check.zed`, `zed/selfhost/check/persist_store_wire/schema_facets.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/persist_store_wire/spec_parse.rs` | 285 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/persist_store_wire/spec_parse.zed`, `zed/selfhost/check/persist_store_wire/spec_plan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/persist_store_wire/spec_parse_tests.rs` | 291 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/persist_store_wire/spec_parse.zed`, `zed/selfhost/check/persist_store_wire/spec_plan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ports.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ports.zed`, `zed/selfhost/check/s3_core/ports_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ports_consume.rs` | 369 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ports_consume.zed`, `zed/selfhost/check/s4_core/check_facets.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ports_consume/facets.rs` | 166 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ports_consume/facets.zed`, `zed/selfhost/check/s3_core/ports_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ports_consume/unit_check.rs` | 440 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ports_consume/unit_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ports_consume/unit_visit.rs` | 401 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ports_consume/unit_visit.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ports_consume/walk.rs` | 444 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ports_consume/walk.zed`, `zed/selfhost/check/ports_consume/walk_exprs.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/prelude_corpus.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/prelude_corpus.zed`, `zed/selfhost/check/prelude_corpus_parse.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/prelude_refine.rs` | 304 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/prelude_refine.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/prelude_seed.rs` | 380 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/prelude_seed.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/prelude_seed_ports.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/prelude_seed_ports.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant.rs` | 92 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant/ast_call.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant/ast_call.zed`, `zed/selfhost/check/quant/ast_call_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant/ast_check.rs` | 466 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant/ast_check.zed`, `zed/selfhost/check/quant/ast_check_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant/ast_walk.rs` | 410 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant/ast_walk.zed`, `zed/selfhost/check/quant/ast_walk_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant/ast_walk_sched.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant/ast_walk_sched.zed`, `zed/selfhost/check/quant/ast_walk_sched_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant/fixed_check.rs` | 411 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant/fixed_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant/fixed_lower.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant/fixed_lower.zed`, `zed/selfhost/check/quant/fixed_lower_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant/fixed_site.rs` | 178 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant/fixed_site.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant/fixed_witness.rs` | 254 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant/fixed_witness.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant/guard.rs` | 314 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant/guard.zed`, `zed/selfhost/check/quant/guard_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant/parse_expr_spec.rs` | 379 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant/parse_expr_spec.zed`, `zed/selfhost/check/quant/parse_expr_spec_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant/parse_scale.rs` | 335 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant/parse_scale.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/quant/parse_ty.rs` | 215 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/quant/parse_ty.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/r7_env.rs` | 126 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/r7_env.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec.rs` | 191 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec/calls.rs` | 389 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec/calls.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec/types.rs` | 462 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec/types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec/types_split.rs` | 383 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec/types_split.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec/widen.rs` | 245 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec/widen.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec/wto.rs` | 327 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec/wto.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec/wto_bridge.rs` | 141 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec/wto_bridge.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec/wto_tests.rs` | 148 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec/wto.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec_fold.rs` | 260 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec_fold.zed`, `zed/selfhost/check/rec_fold/types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec_fold/elab_shape.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec_fold/elab_shape.zed`, `zed/selfhost/check/rec_fold/elab_shape_map.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec_fold/elab_shape_ast.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec_fold/elab_shape_ast.zed`, `zed/selfhost/check/rec_fold/elab_shape_euler.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec_fold/fold.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec_fold/fold.zed`, `zed/selfhost/check/rec_fold/fold_match.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec_fold/index.rs` | 405 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec_fold/index.zed`, `zed/selfhost/check/rec_fold/index_build.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec_fold/layer.rs` | 105 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec_fold/layer.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec_fold/map.rs` | 449 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec_fold/map.zed`, `zed/selfhost/check/rec_fold/map_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rec_fold/value_pos.rs` | 342 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rec_fold/value_pos.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/record.rs` | 359 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/record.zed`, `zed/selfhost/check/s3_core/coll_shape.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/record_ctor.rs` | 351 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/record_ctor.zed`, `zed/selfhost/check/s4_core/check_facets.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/record_expr.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/record_expr.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/remap.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/remap.zed`, `zed/selfhost/check/s3_core/coll_shape.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/remap_expr.rs` | 377 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/remap_expr.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/remap_expr_law.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/remap_expr_law.zed`, `zed/selfhost/check/remap_expr_names.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/remap_filter.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/remap_filter.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/remap_lit.rs` | 444 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/remap_lit.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/remap_ops.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/remap_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/remap_topdown.rs` | 285 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/remap_topdown.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/repairs.rs` | 473 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/repairs.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/rt_compile_wire.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/rt_compile_wire.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/scan.rs` | 82 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/scan.zed`, `zed/selfhost/check/scan/types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/scan/affine.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/scan/affine.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/scan/ast_util.rs` | 296 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/scan/ast_util.zed`, `zed/selfhost/check/scan/ast_walk.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/scan/carrier.rs` | 308 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/scan/carrier.zed`, `zed/selfhost/check/scan/carrier_widen.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/scan/check.rs` | 424 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/scan/check.zed`, `zed/selfhost/check/scan/types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/scan/check_ty.rs` | 375 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/scan/check_peek.zed`, `zed/selfhost/check/scan/check_ty.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/scan/diag.rs` | 167 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/scan/diag.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/scan/matrix.rs` | 267 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/scan/matrix.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/scan/order_prop.rs` | 215 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/scan/order_prop.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/scan/synth.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/scan/synth.zed`, `zed/selfhost/check/scan/synth_helpers.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/scan/tupling.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/scan/tupling.zed`, `zed/selfhost/check/scan/tupling_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/store_schema.rs` | 49 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/store_schema.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/store_schema/ast_extract.rs` | 350 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/store_schema/ast_extract.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/store_schema/binding.rs` | 340 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/store_schema/binding.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/store_schema/migration.rs` | 358 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/store_schema/migration.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/store_schema/migration_checks.rs` | 340 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/store_schema/migration_checks.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/store_schema/migration_plan.rs` | 346 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/store_schema/migration_plan.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/store_schema/types.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/store_schema/types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/store_schema/validate.rs` | 338 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/store_schema/validate.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/stream_ops.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/stream_ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/stream_ops_types.rs` | 207 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/stream_ops_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/struct_import.rs` | 476 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/shared_s1/struct_table.zed`, `zed/selfhost/check/struct_import.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/struct_import/collect.rs` | 378 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/struct_import/collect.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/struct_import/raw.rs` | 365 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/struct_import/raw.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint.rs` | 423 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/analyze.rs` | 482 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/analyze.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/bind_helpers.rs` | 460 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/bind_helpers.zed`, `zed/selfhost/check/taint/bind_helpers_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/call_chains.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/call_chains.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/closure.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/closure.zed`, `zed/selfhost/check/taint/closure_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/closure_env.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/closure_env.zed`, `zed/selfhost/check/taint/closure_env_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/closure_env_map.rs` | 285 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/closure_env_map.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/closure_env_prop.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/closure_env_prop.zed`, `zed/selfhost/check/taint/closure_env_prop_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/closure_env_ret.rs` | 462 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/closure_env_ret.zed`, `zed/selfhost/check/taint/closure_env_ret_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/collect.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/collect.zed`, `zed/selfhost/check/taint/collect_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/defaults.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/defaults.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/dispatch_work.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/dispatch_work.zed`, `zed/selfhost/check/taint/dispatch_work_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/env_arena.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/env_arena.zed`, `zed/selfhost/check/taint/env_arena_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/eval.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/eval.zed`, `zed/selfhost/check/taint/eval_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/eval_call.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/eval_call.zed`, `zed/selfhost/check/taint/eval_call_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/field_flow.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/field_flow.zed`, `zed/selfhost/check/taint/field_flow_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/flow_dedup.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/flow_worklist.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/flow_pure_types.rs` | 355 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/flow_worklist.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/flow_relevance.rs` | 285 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/flow_worklist.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/flow_worklist.rs` | 473 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/flow_worklist.zed`, `zed/selfhost/check/taint/flow_worklist_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/hof.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/hof.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/hof_carry.rs` | 465 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/hof_carry.zed`, `zed/selfhost/check/taint/hof_carry_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/hof_dispatch.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/hof_dispatch.zed`, `zed/selfhost/check/taint/hof_dispatch_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/lattice.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/lattice.zed`, `zed/selfhost/check/taint/lattice_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/outer_calls.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/outer_calls.zed`, `zed/selfhost/check/taint/outer_calls_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/param_flow.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/param_flow.zed`, `zed/selfhost/check/taint/param_flow_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/param_mask.rs` | 374 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/param_mask.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/path_map.rs` | 436 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/path_map.zed`, `zed/selfhost/check/taint/path_map_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/path_map_ops.rs` | 461 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/path_map.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/sink_demand.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/sink_demand.zed`, `zed/selfhost/check/taint/sink_demand_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/sink_flow.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/sink_flow.zed`, `zed/selfhost/check/taint/sink_flow_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/sink_nested.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/sink_nested.zed`, `zed/selfhost/check/taint/sink_nested_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/sink_unresolved.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/sink_unresolved.zed`, `zed/selfhost/check/taint/sink_unresolved_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/sink_val.rs` | 479 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/check/taint/sink_val.zed` | `R8-01+R9-03/sealed` |
| `zed-check` | `crates/zed-check/src/taint/sinks.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/sinks.zed`, `zed/selfhost/check/taint/sinks_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/struct_defaults.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/struct_defaults.zed`, `zed/selfhost/check/taint/struct_defaults_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/taint/transfer.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/taint/transfer.zed`, `zed/selfhost/check/taint/transfer_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/tensor.rs` | 47 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/tensor.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/tensor/ast_bridge.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/tensor/ast_bridge.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/tensor/ast_domain.rs` | 197 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/tensor/ast_domain.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/tensor/lower.rs` | 353 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/tensor/lower.zed`, `zed/selfhost/check/tensor/lower_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/tensor/ops.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/tensor/ops.zed`, `zed/selfhost/check/tensor/ops_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/tensor/units.rs` | 366 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/tensor/units.zed`, `zed/selfhost/check/tensor/units_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/tensor/units_entry.rs` | 187 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/tensor/units_entry.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories.rs` | 92 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/tests_s2/probe_semantics.zed`, `zed/selfhost/check/theories.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/catalog.rs` | 477 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/catalog.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/chain.rs` | 291 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/chain.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/chain_step.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/chain_step.zed`, `zed/selfhost/check/theories/chain_step_law.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/conform.rs` | 368 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/conform.zed`, `zed/selfhost/check/theories/conform_topo.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/error.rs` | 244 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/error.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/expr.rs` | 305 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/expr.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/expr_rename.rs` | 418 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/expr_rename.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/expr_subst.rs` | 441 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/expr_rewrite.zed`, `zed/selfhost/check/theories/expr_subst.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/expr_traits.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/expr_traits.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/hash.rs` | 119 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/hash.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/law_shape.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/law_shape.zed`, `zed/selfhost/check/theories/law_shape_rel.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/model.rs` | 403 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/model.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/norm_sort.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/norm_sort.zed`, `zed/selfhost/check/theories/norm_sort_cmp.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/ops_morph.rs` | 465 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/ops_morph.zed`, `zed/selfhost/check/theories/ops_morph_checks.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/quality.rs` | 243 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/quality.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories/registry.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories/registry.zed`, `zed/selfhost/check/theories/registry_expand.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories_wire.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories_wire.zed`, `zed/selfhost/check/theories_wire/types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories_wire/chain_parse.rs` | 293 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories_wire/chain_parse.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories_wire/chain_steps.rs` | 390 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories_wire/chain_steps.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories_wire/cov_final_lower_tests.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories_wire/chain_parse.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories_wire/cov_final_tests.rs` | 165 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories_wire/chain_parse.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories_wire/lower.rs` | 450 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories_wire/lower.zed`, `zed/selfhost/check/theories_wire/lower_inline.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories_wire/models.rs` | 381 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories_wire/models.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories_wire/poly.rs` | 320 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories_wire/poly.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/theories_wire_tests.rs` | 600 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/theories_wire.zed`, `zed/selfhost/check/theories_wire/types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/tx.rs` | 375 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/tx.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ty_lower.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ty_lower.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/typed_holes.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/typed_holes.zed`, `zed/selfhost/check/typed_holes/candidates.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/typed_holes/repairs.rs` | 181 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/typed_holes/repairs.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/typed_holes/scan.rs` | 384 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/typed_holes/scan.zed`, `zed/selfhost/check/typed_holes/scan_roots.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ufcs.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ufcs.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ufcs_buckets.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ufcs_buckets.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ufcs_buckets/alias_call.rs` | 424 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ufcs_buckets/alias_call.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ufcs_buckets/overload_defaults.rs` | 178 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ufcs_buckets/overload_defaults.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ufcs_buckets/value_sel.rs` | 445 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ufcs_buckets/value_sel.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ufcs_coherence.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ufcs_coherence.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ufcs_coherence/multi_bucket.rs` | 430 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ufcs_coherence/multi_bucket.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/ufcs_coherence/partition.rs` | 431 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/ufcs_coherence/partition.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check.rs` | 225 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/ast_bridge.rs` | 345 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/ast_bridge.zed`, `zed/selfhost/check/unit_check/ast_bridge_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/ast_bridge_walk.rs` | 412 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/ast_bridge_walk.zed`, `zed/selfhost/check/unit_check/ast_bridge_walk_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/attach.rs` | 234 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/attach.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/bidir.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/bidir.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/bidir_eval.rs` | 405 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/bidir_eval.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/bidir_finish.rs` | 432 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/bidir_finish.zed`, `zed/selfhost/check/unit_check/bidir_finish_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/convert.rs` | 392 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/convert.zed`, `zed/selfhost/check/unit_check/convert_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/model.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/model.zed`, `zed/selfhost/check/unit_check/model_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/ops.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/ops.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/ops_bin.rs` | 406 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/ops_bin.zed`, `zed/selfhost/check/unit_check/ops_bin_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/poly.rs` | 262 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/poly.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/poly_call.rs` | 419 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/poly_call.zed`, `zed/selfhost/check/unit_check/poly_call_a.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_check/user_facet.rs` | 297 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/unit_check/user_facet.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/unit_rewrite.rs` | 175 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/s4_core/check_facets.zed`, `zed/selfhost/check/unit_rewrite.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/user_grammar_encode.rs` | 364 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/user_grammar_encode.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/user_grammar_wire.rs` | 358 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/elab/lower_r7_wire.zed`, `zed/selfhost/check/user_grammar_wire.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/user_grammar_wire/register.rs` | 446 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/user_grammar_wire/register.zed`, `zed/selfhost/check/user_grammar_wire/register_types.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/wave1b_cov_final_tests.rs` | 650 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/check_lib.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/wave1b_cov_tests.rs` | 222 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/check_lib.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/where_refine.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/where_refine.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/where_refine/contract.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/where_refine/contract.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/where_refine/normalize.rs` | 430 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/where_refine/normalize.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/where_refine/normalize_cmp.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/where_refine/normalize_cmp.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/where_refine/normalize_float.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/where_refine/normalize_float.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/where_refine/opaque.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/where_refine/opaque.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/where_refine/opaque_hash.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/where_refine/opaque_hash.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/where_refine/predicate.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/where_refine/predicate.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/where_refine/subtype.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/where_refine/subtype.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/witness.rs` | 470 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/s4_core/plan_types.zed`, `zed/selfhost/check/witness.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/witness/algebra.rs` | 247 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/witness/algebra.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/witness/body_verify.rs` | 278 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/witness/body_verify.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/witness/cert.rs` | 357 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/witness/cert.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/witness/diag.rs` | 218 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/witness/diag.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/witness/domain.rs` | 253 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/witness/domain.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/witness/extract.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/witness/extract.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/witness/extract_opaque.rs` | 314 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/witness/extract_opaque.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/witness/piecewise_ast.rs` | 145 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/witness/piecewise_ast.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/witness/swizzle.rs` | 224 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/witness/swizzle.zed` | `R8-01/sealed` |
| `zed-check` | `crates/zed-check/src/witness/swizzle_ops.rs` | 399 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/check/witness/swizzle_ops.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/abi_dual.rs` | 29 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/abi_dual.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/abi_dual/clif.rs` | 292 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/abi_dual/clif.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/abi_dual/codec.rs` | 327 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/abi_dual/codec.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/abi_dual/model.rs` | 426 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/abi_dual/model.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/abi_dual/niche.rs` | 178 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/abi_dual/niche.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/abi_dual/plan.rs` | 395 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/abi_dual/plan.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/abi_map.rs` | 422 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/abi_map.zed`, `zed/selfhost/codegen/s2_core/abi.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math.rs` | 45 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math/coeffs.rs` | 242 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math/coeffs.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math/emit.rs` | 362 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math/emit_cg.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math/exec.rs` | 197 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math/exec.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math/ir_bilinear.rs` | 319 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math/ir_bilinear.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math/ir_common.rs` | 383 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math/ir_common.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math/ir_pwl_newton.rs` | 336 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math/ir_pwl_newton.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math/ir_remez.rs` | 287 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math/ir_remez.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math/model.rs` | 206 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math/model.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math/plan.rs` | 359 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math/plan.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math/plan_pwl.rs` | 183 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math/plan_pwl.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math/reference.rs` | 159 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math/reference.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/approx_math/types.rs` | 373 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/approx_math/types.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/atom_table.rs` | 256 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/atom_table.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi.rs` | 50 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi/classify.rs` | 347 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi/classify.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi/classify_targets.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi/classify_sysv.zed`, `zed/selfhost/codegen/c_abi/classify_targets.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi/emit.rs` | 423 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi/emit_cg.zed`, `zed/selfhost/codegen/c_abi/emit_hash.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi/emit_decl.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi/emit_decl.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi/emit_declarator.rs` | 237 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi/emit_declarator.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi/error.rs` | 162 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi/error.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi/layout.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi/layout.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi/layout_struct.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi/layout_struct.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi/layout_union.rs` | 324 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi/layout_union.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi/prim.rs` | 155 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi/prim.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi/target.rs` | 392 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi/target.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/c_abi/types.rs` | 385 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/c_abi/types.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/closure_gen.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/closure_gen.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/closure_gen_entry.rs` | 134 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/closure_gen_entry.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/code_inspect.rs` | 237 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/code_inspect.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/coll_ops.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/coll_ops.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/dwarf5.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/dwarf5.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/dwarf5/frame.rs` | 253 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/dwarf5/frame.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/dwarf5_read.rs` | 129 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/dwarf5_read.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_call.rs` | 60 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_call.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_call/elf_note.rs` | 445 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_call/elf_note.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_call/error.rs` | 236 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_call/error.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_call/lower_ssa.rs` | 411 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_call/lower_ssa.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_call/native_lock.rs` | 423 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_call/native_lock.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_call/plan.rs` | 411 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_call/plan.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_call/plan_digest.rs` | 188 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_call/plan_digest.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_call/plan_types.rs` | 351 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_call/plan_types.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_call/seal.rs` | 422 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_call/seal.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_call/seal_paths.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_call/seal_paths.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_call/variants.rs` | 383 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_call/variants.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_export.rs` | 37 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_export.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_export/c_lib_bridge.rs` | 322 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_export/c_lib_bridge.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_export/c_lib_build.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_export/c_lib_build.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_export/c_lib_build_tests.rs` | 422 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_export/c_lib_build.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_export/emit_helpers.rs` | 122 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_export/emit_helpers.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_export/emit_wrapper.rs` | 395 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_export/emit_wrapper.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_export/header.rs` | 470 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_export/header.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_export/header_layout.rs` | 241 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_export/header_layout.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_export/plan.rs` | 450 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_export/plan.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_export/plan_wrapper.rs` | 329 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_export/plan_wrapper.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_export/spec.rs` | 264 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_export/spec.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ffi_export/spec_validate.rs` | 378 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ffi_export/spec_validate.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/gpu.rs` | 279 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/gpu.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/gpu/dlpack.rs` | 345 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/gpu/dlpack.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/gpu/dlpack_codec.rs` | 313 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/gpu/dlpack_codec.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/gpu/ozaki.rs` | 231 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/gpu/ozaki.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/gpu/quant.rs` | 303 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/gpu/quant.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/gpu/schedule.rs` | 316 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/gpu/schedule.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/gpu/tiled.rs` | 243 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/gpu/tiled.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/gpu/tiled_cuda.rs` | 316 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/gpu/tiled_cuda.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/gpu/tiled_plan.rs` | 290 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/gpu/tiled_plan.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/gpu/tiled_spirv.rs` | 268 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/gpu/tiled_spirv.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/gpu/vulkan_exec.rs` | 234 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/gpu/vulkan_exec.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/intrinsics.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/intrinsics.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/intrinsics_emit.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/intrinsics_emit.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/intrinsics_emit/dispatch.rs` | 459 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/intrinsics_emit/dispatch.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/jit.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/jit.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/join_ops.rs` | 449 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/join_ops.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/keypath_ops.rs` | 260 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/keypath_ops.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/lib.rs` | 407 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/codegen_lib.zed`, `zed/selfhost/codegen/s2_core/error.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/lib_tests.rs` | 881 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/codegen_lib.zed`, `zed/selfhost/codegen/s2_core/error.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg.rs` | 41 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/desc.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/desc_la.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/emit.rs` | 221 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/emit_la.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/ir_dense.rs` | 233 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/ir_dense.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/ir_dyn.rs` | 369 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/ir_dyn.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/ir_dyn_solve.rs` | 270 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/ir_dyn_solve.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/ir_structured.rs` | 170 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/ir_structured.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/ir_tiled.rs` | 90 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/ir_tiled.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/lower_bridge.rs` | 383 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/lower_bridge.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/plan.rs` | 432 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/plan.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/reference.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/reference.zed`, `zed/selfhost/codegen/linalg/reference_ext.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/rt_syms.rs` | 60 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/rt_syms.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/swizzle_ir.rs` | 277 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/swizzle_ir.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/linalg/tiling.rs` | 326 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/linalg/tiling.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/lld_link.rs` | 235 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/lld_link.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/loop_gen.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/loop_gen.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/loop_gen_body.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/loop_gen_body.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/loop_gen_body_extract.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/loop_gen_body_check.zed`, `zed/selfhost/codegen/loop_gen_body_extract.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/loop_gen_body_ssa.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/loop_gen_body_ssa.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/loop_gen_emit.rs` | 404 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/loop_gen_emit.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/loop_gen_emit_tests.rs` | 71 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/loop_gen_emit.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/loop_gen_exec.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/loop_gen_exec.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/loop_gen_exec_par.rs` | 230 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/loop_gen_exec_par.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/loop_gen_ir.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/loop_gen_ir.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/loop_gen_ref.rs` | 347 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/loop_gen_ref.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/match_gen.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/match_gen.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/match_gen/interval_set.rs` | 384 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/match_gen/interval_set.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/match_gen/lut.rs` | 398 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/match_gen/lut.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/match_gen/lut_emit.rs` | 211 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/match_gen/lut_emit.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/match_plan.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/match_plan.zed`, `zed/selfhost/codegen/match_plan/pred.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/match_plan/range.rs` | 321 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/match_plan/range.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/mlir.rs` | 135 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/mlir.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/mlir/control.rs` | 136 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/mlir/control.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/mlir/emit.rs` | 175 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/mlir/emit_mlir.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/mlir/graph.rs` | 312 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/mlir/graph.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/mlir/primitive.rs` | 174 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/mlir/primitive.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/mlir/runtime.rs` | 204 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/mlir/runtime.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/mlir/tools.rs` | 85 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/mlir/tools.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/obj_emit.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/obj_emit.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/obj_emit_main.rs` | 295 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/obj_emit_main.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/opt_summary.rs` | 130 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/opt_summary.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/par_fork.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/par_fork.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/par_fork/dag.rs` | 424 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/par_fork/dag.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/par_fork/dag_inline.rs` | 205 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/par_fork/dag_inline.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/par_fork/inline.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/par_fork/inline.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/par_fork/lower.rs` | 386 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/par_fork/lower.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/pmu_ops.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/pmu_ops.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/port_rt_symbols.rs` | 268 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/port_rt_symbols.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/proof_fold.rs` | 396 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/proof_fold.zed`, `zed/selfhost/codegen/proof_fold_cfg.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/proof_opts.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/proof_opts.zed`, `zed/selfhost/codegen/proof_opts_prim.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/proof_taint.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/proof_taint.zed`, `zed/selfhost/codegen/proof_taint_graph.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/proof_taint_refine.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/proof_taint_intrinsics.zed`, `zed/selfhost/codegen/proof_taint_refine.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd.rs` | 49 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd/emit.rs` | 293 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd/emit_qs.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd/exec.rs` | 303 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd/exec.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd/ir_bits_i8.rs` | 321 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd/ir_bits_i8.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd/ir_fixed.rs` | 334 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd/ir_fixed.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd/ir_i1.rs` | 165 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd/ir_i1.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd/ir_lut.rs` | 260 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd/ir_lut.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd/ir_lut_base3.rs` | 243 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd/ir_lut_base3.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd/ir_lut_matvec.rs` | 339 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd/ir_lut_matvec.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd/plan.rs` | 166 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd/plan.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd/reference.rs` | 310 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd/reference.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd/reference_pack.rs` | 237 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd/reference_pack.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/quant_simd/types.rs` | 403 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/quant_simd/types.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/root_i64.rs` | 111 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/root_i64.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_archive.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_archive.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_archive_abi.rs` | 61 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_archive_abi.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_archive_src.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_archive_src.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_arith.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_arith.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_atoms.rs` | 459 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_atoms.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_atoms_hole.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_atoms_hole.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_cast_str.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_cast_str.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_cli.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_cli.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_cli_grant_tests.rs` | 67 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_cli.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_cli_tests.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_cli.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_cmp.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_cmp.zed`, `zed/selfhost/codegen/rt_cmp_fmt.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_coll.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_coll.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_coll_map.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_coll_map.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_coll_seq.rs` | 354 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_coll_seq.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_coll_tests.rs` | 565 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_coll.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_discard.rs` | 389 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_discard.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_edge_tests.rs` | 736 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/codegen_lib.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_nway.rs` | 359 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_join_nway.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_oom_tests.rs` | 700 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/codegen_lib.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_ops.rs` | 418 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_join_ops.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_scan.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_join_scan.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_scan_par.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_join_scan_par.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_scan_par_tests.rs` | 878 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_join_scan_par.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_scan_par_tuple.rs` | 234 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_join_scan_par_tuple.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_scan_tests.rs` | 467 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_join_scan.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_seq.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_join_seq.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_seq_ops.rs` | 282 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_join_seq_ops.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_seq_slice.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_join_seq_slice.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_summary.rs` | 263 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_join_summary.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_join_tests.rs` | 788 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_join_nway.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_linalg.rs` | 437 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_linalg.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_linalg_buf.rs` | 317 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_linalg_buf.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_oom_tests.rs` | 575 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/codegen_lib.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_owned.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_owned.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_par_fold.rs` | 119 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_par_fold.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_par_fold_tests.rs` | 171 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_par_fold.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_record_tests.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/codegen_lib.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_remap.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_remap.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_remap_nested.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_remap_nested.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_remap_tests.rs` | 989 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_remap.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_restitute.rs` | 292 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_restitute.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_restitute_tests.rs` | 716 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_restitute.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_shims.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_shims.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_str.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_str.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_symbols.rs` | 476 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_symbols.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_type_test.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_type_test.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_type_test_ops.rs` | 350 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_type_test_ops.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_type_test_ops_tests.rs` | 89 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/rt_type_test_ops.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/rt_unit_tests.rs` | 673 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/codegen_lib.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/simd.rs` | 39 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/simd.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/simd/emit.rs` | 262 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/simd/emit_simd.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/simd/exec.rs` | 361 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/simd/exec.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/simd/ir_fastdiv_bounds.rs` | 210 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/simd/ir_fastdiv_bounds.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/simd/ir_reduce_evl.rs` | 445 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/simd/ir_reduce_evl.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/simd/ir_vec.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/simd/ir_vec.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/simd/plan.rs` | 222 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/simd/plan.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/simd/reference.rs` | 205 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/simd/reference.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/simd/types.rs` | 397 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/simd/types.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_coll.rs` | 354 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_coll.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_ctrl.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_ctrl.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_ctrl_branch.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_ctrl_branch.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_dbsp.rs` | 130 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_dbsp.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_entry.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_entry.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_gen.rs` | 377 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_gen.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_gen_rt.rs` | 177 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_gen_rt.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_gen_tests.rs` | 132 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_gen.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_lower.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_lower.zed`, `zed/selfhost/codegen/ssa_lower_node.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_lower_ext.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_lower_ext.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_lower_frame.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_lower_frame.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_lower_fuel.rs` | 456 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_lower_fuel.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_lower_fuel/cleanup.rs` | 298 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_lower_fuel/cleanup.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_lower_fuel/ledger.rs` | 296 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_lower_fuel/ledger.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_lower_fuel/scc.rs` | 165 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_lower_fuel/scc.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_lower_fuel/trampoline.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_lower_fuel/trampoline.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_lower_par_bool.rs` | 421 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_lower_par_bool.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_lower_par_bool_inline.rs` | 152 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_lower_par_bool_inline.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_memo.rs` | 357 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_memo.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_par_fold.rs` | 319 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_par_fold.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_par_fork.rs` | 482 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_par_fork.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_par_fork_tests.rs` | 184 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_par_fork.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_persist_store.rs` | 73 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_persist_store.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_ports.rs` | 175 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_ports.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_ports_ext.rs` | 140 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_ports_ext.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_ports_ext_tests.rs` | 162 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_ports_ext.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_prim.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_prim.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_reactive.rs` | 374 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_reactive.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_resource.rs` | 380 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_resource.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_restitute.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_restitute.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_restitute_ops.rs` | 273 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_restitute_ops.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_rpc_split.rs` | 364 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_rpc_split.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_rt_compile.rs` | 116 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_rt_compile.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_share.rs` | 296 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_share.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_type_test.rs` | 109 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_type_test.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_user_grammar.rs` | 112 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_user_grammar.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_vec_backends.rs` | 428 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_vec_backends.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_vec_backends/isa_gate.rs` | 250 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_vec_backends/isa_gate.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/ssa_vec_backends_tests.rs` | 318 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/ssa_vec_backends.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/str_ops.rs` | 401 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/str_ops.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/strategy.rs` | 43 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/strategy.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/strategy/catalog.rs` | 316 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/strategy/catalog.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/strategy/catalog_data.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/strategy/catalog_data.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/strategy/profiles.rs` | 394 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/strategy/profiles.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/strategy/pure_zed.rs` | 291 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/strategy/pure_zed.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/strategy/spec_policy.rs` | 191 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/strategy/spec_policy.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/strategy/targets.rs` | 470 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/strategy/targets.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/strategy/validate.rs` | 408 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/strategy/validate.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/tail_borrow.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/tail_borrow.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/tail_borrow_tests.rs` | 742 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/tail_borrow.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/tail_call.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/tail_call.zed`, `zed/selfhost/codegen/tail_call_scan.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/tail_lower.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/tail_lower.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/tail_return_call.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/tail_return_call.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/tail_return_indirect.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/tail_return_indirect.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/tree_shake_cg.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/tree_shake_cg.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/trmc_validate.rs` | 362 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/trmc_validate.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/trmc_validate/flow.rs` | 347 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/trmc_validate/flow.zed`, `zed/selfhost/codegen/trmc_validate/flow_loopback.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/wasm.rs` | 160 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/wasm.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/wasm/control.rs` | 425 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/wasm/control.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/wasm/lower.rs` | 340 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/wasm/lower.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/wasm/module.rs` | 226 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/wasm/module.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/wasm/prim.rs` | 339 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/wasm/prim.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/wasm/simd.rs` | 43 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/wasm/simd.zed` | `R8-01/sealed` |
| `zed-codegen` | `crates/zed-codegen/src/wave1b_cov_tests.rs` | 889 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/codegen_lib.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/diag_catalog.rs` | 347 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/diag_catalog.zed`, `zed/selfhost/diag/diag_catalog_index.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/diag_catalog_part1.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/diag_catalog_part1a.zed`, `zed/selfhost/diag/diag_catalog_part1b.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/diag_catalog_part2.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/diag_catalog_part2a.zed`, `zed/selfhost/diag/diag_catalog_part2b.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/diag_catalog_part3.rs` | 311 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/diag_catalog_part3.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/diag_catalog_part4.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/diag_catalog_part4.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/diag_catalog_part5.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/diag_catalog_part5.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/diag_catalog_part6.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/diag_catalog_part6.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/diag_catalog_part7.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/diag_catalog_part7.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/diag_catalog_part8.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/diag_catalog_part8.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/diag_catalog_part9.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/diag_catalog_part9.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/dot_assign_repairs.rs` | 185 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/dot_assign_repairs.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/fix_plan.rs` | 176 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/fix_plan.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/lib.rs` | 58 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/lib.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/model.rs` | 413 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/bag.zed`, `zed/selfhost/diag/model.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/render_events.rs` | 169 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/render_events.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/render_json.rs` | 176 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/render_json.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/render_sections.rs` | 190 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/render_sections.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/render_text.rs` | 407 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/render_text.zed`, `zed/selfhost/diag/render_text_lines.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/repair.rs` | 295 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/repair.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/sanitize.rs` | 208 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/sanitize.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/target_blocker.rs` | 164 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/target_blocker.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/tests.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/lib.zed` | `R8-01/sealed` |
| `zed-diag` | `crates/zed-diag/src/unicode_width.rs` | 189 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/diag/unicode_width.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/acyclic_lin.rs` | 305 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/acyclic_lin.zed`, `zed/selfhost/domains/shapes/ext_acyclic.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/acyclic_lin_tree.rs` | 399 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/acyclic_lin_sub.zed`, `zed/selfhost/domains/acyclic_lin_tree.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/bound.rs` | 128 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/bound.zed`, `zed/selfhost/domains/shapes/ext_dom.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/congruence.rs` | 251 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/congruence.zed`, `zed/selfhost/domains/injective/piecewise_cover.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/constraint.rs` | 258 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/constraint.zed`, `zed/selfhost/domains/shapes/ext_dom.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/diff_graph.rs` | 304 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/diff_graph.zed`, `zed/selfhost/domains/shapes/ext_utvpi.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/diff_scc.rs` | 293 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/diff_scc.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/diff_scc_bfct.rs` | 466 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/diff_scc_bfct.zed`, `zed/selfhost/domains/diff_scc_eq.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/finite_set.rs` | 222 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/finite_set.zed`, `zed/selfhost/domains/shapes/ext_dom_int.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/float_interval.rs` | 399 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/float_interval.zed`, `zed/selfhost/domains/float_interval/arith.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/float_interval/carrier.rs` | 256 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/float_interval/carrier.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/float_interval/ops.rs` | 255 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/float_interval/ops.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/injective.rs` | 450 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective.zed`, `zed/selfhost/domains/injective/eval_verify.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/injective/affine.rs` | 450 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective/affine.zed`, `zed/selfhost/domains/injective/affine_gain.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/injective/bit_swizzle.rs` | 190 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective/bit_swizzle.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/injective/bit_swizzle_check.rs` | 388 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective/bit_swizzle_check.zed`, `zed/selfhost/domains/injective/bit_swizzle_eval.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/injective/eval.rs` | 473 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective/eval.zed`, `zed/selfhost/domains/injective/eval_verify.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/injective/facet.rs` | 99 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective/facet.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/injective/packing.rs` | 358 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective/packing.zed`, `zed/selfhost/domains/injective/packing_stride.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/injective/piecewise.rs` | 407 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective/piecewise.zed`, `zed/selfhost/domains/injective/piecewise_sweep.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/injective/piecewise_cover.rs` | 151 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective/piecewise_cover.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/injective/power.rs` | 149 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective/power.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/injective/tuple.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective/tuple.zed`, `zed/selfhost/domains/injective/tuple_groups.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/injective/types.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective/types.zed`, `zed/selfhost/domains/injective/types_ops.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/interval.rs` | 482 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/interval.zed`, `zed/selfhost/domains/shapes/ext_dom.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/interval_ops.rs` | 119 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/interval_ops.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/lib.rs` | 113 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/lib.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/preimage.rs` | 451 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/preimage.zed`, `zed/selfhost/domains/preimage_int.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/preimage_float.rs` | 359 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/preimage_float.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/preimage_rel.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/preimage_rel.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/product.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/injective/piecewise_cover.zed`, `zed/selfhost/domains/product.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/product_ops.rs` | 90 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/product_ops.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/refusal.rs` | 103 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/refusal.zed`, `zed/selfhost/domains/shapes/ext_dom.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/shapes.rs` | 219 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/shapes.zed`, `zed/selfhost/domains/shapes/errors.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/shapes/expr.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/shapes/expr.zed`, `zed/selfhost/domains/shapes/size_expr.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/shapes/offset_uf.rs` | 99 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/shapes/offset_uf.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/shapes/ops.rs` | 343 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/shapes/ops.zed`, `zed/selfhost/domains/shapes/shape_type.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/shapes/unify.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/shapes/unify.zed`, `zed/selfhost/domains/shapes/unify_pass.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/shapes/unify_solve.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/shapes/unify_solve.zed`, `zed/selfhost/domains/shapes/unify_verify.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units.rs` | 327 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units.zed`, `zed/selfhost/domains/units/types.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units/def.rs` | 211 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/def.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units/expand.rs` | 434 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/expand.zed`, `zed/selfhost/domains/units/expand_dfs.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units/infer.rs` | 465 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/infer.zed`, `zed/selfhost/domains/units/infer_solve.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units/ops.rs` | 444 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/ops.zed`, `zed/selfhost/domains/units/ops_rules.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units/parse.rs` | 403 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/parse.zed`, `zed/selfhost/domains/units/parse_factors.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units/parse_num.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/parse_num.zed`, `zed/selfhost/domains/units/parse_num_alpha.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units/prefix.rs` | 143 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/prefix.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units/prelude.rs` | 376 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/prelude.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units/prelude_ext.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/prelude_ext.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units/registry.rs` | 297 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/registry.zed`, `zed/selfhost/domains/units/registry_register.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units/repairs.rs` | 262 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/base_exp.zed`, `zed/selfhost/domains/units/repairs.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units/vec.rs` | 205 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/vec.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units_affine.rs` | 276 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units_affine.zed`, `zed/selfhost/domains/units_affine/types.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units_affine/bigfloat.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units_affine/bigfloat.zed`, `zed/selfhost/domains/units_affine/bigfloat_trans.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units_affine/cmp.rs` | 434 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units_affine/cmp.zed`, `zed/selfhost/domains/units_affine/cmp_eval.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units_affine/convert.rs` | 430 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units_affine/convert.zed`, `zed/selfhost/domains/units_affine/convert_explicit.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units_affine/convert_log.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units_affine/convert_apply.zed`, `zed/selfhost/domains/units_affine/convert_log.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units_affine/float_exact.rs` | 257 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units_affine/float_core.zed`, `zed/selfhost/domains/units_affine/float_exact.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units_affine/log_ops.rs` | 237 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units_affine/log_ops.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units_affine/point_ops.rs` | 346 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units_affine/point_ops.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units_affine/print.rs` | 241 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units_affine/print.zed`, `zed/selfhost/domains/units_affine/print_core.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units_affine/shortest.rs` | 355 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units_affine/shortest.zed`, `zed/selfhost/domains/units_affine/shortest_types.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/units_affine/treap.rs` | 250 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units_affine/treap.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/utvpi.rs` | 280 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/shapes/ext_utvpi.zed`, `zed/selfhost/domains/utvpi.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/utvpi_model.rs` | 249 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/shapes/ext_utvpi.zed`, `zed/selfhost/domains/utvpi_model.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/utvpi_tight.rs` | 212 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/shapes/ext_utvpi.zed`, `zed/selfhost/domains/utvpi_tight.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/utvpi_tight_search.rs` | 88 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/utvpi_tight_search.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/wto_lattice.rs` | 213 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/wto_ctx.zed` | `R8-01/sealed` |
| `zed-domains` | `crates/zed-domains/src/wto_solver.rs` | 460 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/wto_ctx.zed`, `zed/selfhost/domains/wto_solver.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/ad_lower.rs` | 434 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/ad_lower.zed`, `zed/selfhost/driver/ad_lower_revolve.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/ad_lower_tests.rs` | 305 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/ad_lower.zed`, `zed/selfhost/driver/ad_lower_revolve.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_ast_walk.rs` | 357 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_ast_walk.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_dev.rs` | 365 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_dev.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_edit.rs` | 225 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_edit.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_edit_member.rs` | 379 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/agent_edit_member.zed` | `R9-02c/scope-graph-resolver` |
| `zed-driver` | `crates/zed-driver/src/agent_edit_ops.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_edit_ops.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_edit_param.rs` | 219 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_edit_param.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_edit_sel.rs` | 428 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_edit_sel.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_edit_sib.rs` | 454 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_edit_sib.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_edit_verify.rs` | 473 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_edit_verify.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_edit_ws.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_edit_ws.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_elf.rs` | 303 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_elf.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_explain.rs` | 133 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_explain.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_handles.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_handles.zed`, `zed/selfhost/driver/agent_handles_fmt.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_json.rs` | 186 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_json.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_mem.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_mem.zed`, `zed/selfhost/driver/agent_mem_render.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_query.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_query.zed`, `zed/selfhost/driver/agent_query_scan.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_query_ast_hash.rs` | 268 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_query_ast_hash.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_query_ast_hash_tests.rs` | 467 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_query_ast_hash.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_query_holes.rs` | 267 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_query_holes.zed`, `zed/selfhost/driver/agent_query_holes_render.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_query_render.rs` | 278 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_query_render.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_query_sem.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_query_sem.zed`, `zed/selfhost/driver/agent_query_sem_dup.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_query_sem_tests.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_query_sem.zed`, `zed/selfhost/driver/agent_query_sem_dup.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_query_ws.rs` | 451 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_query_ws.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_size.rs` | 405 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_size.zed`, `zed/selfhost/driver/agent_size_fmt.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_size_chains.rs` | 275 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_size_chains.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_targets.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_targets.zed`, `zed/selfhost/driver/agent_targets_data.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/agent_view.rs` | 324 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/agent_view.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/codec_eval.rs` | 68 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/codec_eval.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/coverage_ext_tests.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/driver_lib.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/coverage_final2_tests.rs` | 456 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/driver_lib.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/coverage_final3_tests.rs` | 813 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/driver_lib.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/coverage_final_tests.rs` | 465 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/driver_lib.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/coverage_unit_tests.rs` | 1036 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/driver_lib.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/dbsp_eval.rs` | 60 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/dbsp_eval.zed`, `zed/selfhost/driver/dbsp_eval_codec.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/dbsp_eval_tests.rs` | 159 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/dbsp_eval.zed`, `zed/selfhost/driver/dbsp_eval_codec.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/ddg_emit.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/ddg_emit.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/ddg_emit_rec.rs` | 405 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/ddg_emit_disjoint.zed`, `zed/selfhost/driver/ddg_emit_rec.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/ddg_emit_tier3.rs` | 424 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/ddg_emit_tier3.zed`, `zed/selfhost/driver/ddg_emit_tier3_scan.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/diag_bridge.rs` | 350 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/diag_bridge.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/dirty_cone.rs` | 262 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/dirty_cone.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/dirty_cone/engine.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/dirty_cone/engine.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/dirty_cone/selective.rs` | 318 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/dirty_cone/selective.zed` | `R9-02c/scope-graph-resolver` |
| `zed-driver` | `crates/zed-driver/src/dirty_cone/evict.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/dirty_cone/evict.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/dirty_cone/graph.rs` | 403 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/dirty_cone/graph.zed`, `zed/selfhost/driver/dirty_cone/graph_build.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/dirty_cone/replay.rs` | 477 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/dirty_cone/replay.zed`, `zed/selfhost/driver/dirty_cone/replay_hash.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/dirty_cone/stage.rs` | 146 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/dirty_cone/stage.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site.rs` | 188 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/assets.rs` | 168 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/assets.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/code_fmt.rs` | 123 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/code_fmt.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/discover.rs` | 205 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/discover.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/extract.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/extract.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/extract_sig.rs` | 284 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/extract_sig.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/latex.rs` | 467 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/latex.zed`, `zed/selfhost/driver/doc_site/latex_ops.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/latex_tables.rs` | 418 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/latex_tables.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/links.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/links.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/markdown.rs` | 477 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/markdown.zed`, `zed/selfhost/driver/doc_site/markdown_ops.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/md_inline.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/md_inline.zed`, `zed/selfhost/driver/doc_site/md_inline_scan.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/parse_doc.rs` | 354 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/parse_doc.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/render.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/render.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/render_html.rs` | 295 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/render_html.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/doc_site/verify.rs` | 449 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/doc_site/verify.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/format_tree.rs` | 331 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/format_tree.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/incremental_session.rs` | 476 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/incremental_session.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/incremental_session_graph.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/incremental_session_eval.zed`, `zed/selfhost/driver/incremental_session_graph.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/incremental_session_symbol.rs` | 437 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/incremental_session_symbol.zed` | `R9-02c/scope-graph-resolver` |
| `zed-driver` | `crates/zed-driver/src/incremental_session_tests.rs` | 186 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/incremental_session.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/interleave_rt.rs` | 316 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/interleave_rt.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/interleave_rt/dirty_bridge.rs` | 168 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/interleave_rt/dirty_bridge.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/intrinsics_driver.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/intrinsics_driver.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/intrinsics_driver_tests.rs` | 182 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/intrinsics_driver.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/kernel_port_bridge.rs` | 423 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/kernel_port_bridge.zed`, `zed/selfhost/driver/kernel_port_bridge_host.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/kernel_port_bridge_ext.rs` | 324 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/kernel_port_bridge_ext.zed`, `zed/selfhost/driver/kernel_port_bridge_ext_policy.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/kernel_port_bridge_ext_tests.rs` | 412 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/kernel_port_bridge_ext.zed`, `zed/selfhost/driver/kernel_port_bridge_ext_policy.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/kernel_port_bridge_tests.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/kernel_port_bridge.zed`, `zed/selfhost/driver/kernel_port_bridge_host.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/lib.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/driver_lib.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/lib_smoke_tests.rs` | 64 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/driver_lib.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_debug.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/live_debug.zed`, `zed/selfhost/driver/live_debug/checkpoints.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_debug/live_debug_cov_tests.rs` | 457 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/live_debug/checkpoints.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_debug/nan_ops.rs` | 138 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/live_debug/nan_ops.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_debug/nan_origin.rs` | 288 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/live_debug/nan_origin.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_debug/nan_trace.rs` | 477 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/live_debug/nan_trace.zed`, `zed/selfhost/driver/live_debug/nan_trace_frame.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_debug/nan_trace_tests.rs` | 303 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/live_debug/nan_trace.zed`, `zed/selfhost/driver/live_debug/nan_trace_frame.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval.rs` | 198 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/cap.rs` | 479 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/cap.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/interp.rs` | 451 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/interp.zed`, `zed/selfhost/driver/live_eval/interp_frame.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/interp_cast_str.rs` | 265 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/interp_cast_str.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/interp_ctrl.rs` | 377 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/interp_ctrl.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/interp_prim.rs` | 496 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/interp_prim.zed`, `zed/selfhost/driver/live_eval/interp_prim_coll.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/interp_tests.rs` | 990 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/interp.zed`, `zed/selfhost/driver/live_eval/interp_frame.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/interp_topo.rs` | 332 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/interp_topo.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/r2_regression_tests.rs` | 794 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/cap.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/sig_hash.rs` | 132 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/sig_hash.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/table.rs` | 465 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/table.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/table/promote.rs` | 359 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/table/promote.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/tests_a15.rs` | 942 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/types.rs` | 395 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/types.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/unit_tests.rs` | 781 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/cap.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/verify.rs` | 498 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/verify.zed`, `zed/selfhost/driver/live_eval/verify_norm.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_eval/wx_page.rs` | 358 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_eval/wx_page.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch.rs` | 58 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/code_table.rs` | 415 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/code_table.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/diff.rs` | 310 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/diff.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/digest.rs` | 202 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/digest.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/engine.rs` | 330 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/engine.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/live_exec.rs` | 333 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/live_exec.zed`, `zed/selfhost/driver/live_patch/live_exec_zir.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/live_resume.rs` | 470 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/live_resume.zed`, `zed/selfhost/driver/live_patch/live_resume_helpers.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/migrate.rs` | 165 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/migrate.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/reconcile.rs` | 441 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/reconcile.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/reconcile_handles.rs` | 184 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/reconcile_handles.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/recovery.rs` | 483 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/recovery.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/stack_osr.rs` | 243 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/stack_osr.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/tests.rs` | 998 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/tests_a15.rs` | 732 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/tests_a15_edges.rs` | 682 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/tests_r2.rs` | 912 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/tests_wx.rs` | 773 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/txn.rs` | 312 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/txn.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/types.rs` | 377 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/types.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/wx_bridge.rs` | 492 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/wx_bridge.zed`, `zed/selfhost/driver/live_patch/wx_bridge_ops.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/wx_cov_tests.rs` | 1044 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/code_table.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/wx_invoke.rs` | 187 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/wx_invoke.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/wx_page.rs` | 208 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/wx_page.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/zir_extract.rs` | 367 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/zir_extract.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/live_patch/zir_hash.rs` | 296 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/live_patch/zir_hash.zed` | `R8-01+R9-03/sealed` |
| `zed-driver` | `crates/zed-driver/src/llvm_oracle.rs` | 381 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/llvm_oracle.zed`, `zed/selfhost/driver/llvm_oracle/types.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/llvm_oracle/bundle.rs` | 229 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/llvm_oracle/bundle.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/llvm_oracle/cov_tests.rs` | 322 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/llvm_oracle/bundle.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/llvm_oracle/surface.rs` | 289 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/llvm_oracle/surface.zed`, `zed/selfhost/driver/llvm_oracle/surface_parse.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/lsp_session.rs` | 424 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/lsp_session.zed`, `zed/selfhost/driver/lsp_session/edit_ops.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/lsp_session/features.rs` | 436 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/lsp_session/features.zed`, `zed/selfhost/driver/lsp_session/features_sort.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/lsp_session/live_ops.rs` | 197 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/lsp_session/live_ops.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/lsp_session/span_lookup.rs` | 146 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/lsp_session/features.zed` | `R9/f4-sealed` |
| `zed-driver` | `crates/zed-driver/src/lsp_session/completion.rs` | 397 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/lsp_session/completion.zed` | `R9-02c/scope-graph-resolver` |
| `zed-driver` | `crates/zed-driver/src/lsp_session/completion_dot.rs` | 428 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/lsp_session/completion_dot.zed` | `R9-02c/scope-graph-resolver` |
| `zed-driver` | `crates/zed-driver/src/lsp_session/member_spans.rs` | 149 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/driver/lsp_session/member_spans.zed` | `R9-02c/scope-graph-resolver` |
| `zed-driver` | `crates/zed-driver/src/lsp_session/tokens.rs` | 143 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/lsp_session/tokens.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/lsp_session/types.rs` | 291 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/lsp_session/types.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/lsp_session/unit_image.rs` | 384 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/lsp_session/unit_image.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/lsp_session/watch.rs` | 317 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/lsp_session/watch.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/lsp_session/watch_tests.rs` | 318 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/lsp_session/watch.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/manifest_caps.rs` | 308 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/manifest_caps.zed`, `zed/selfhost/driver/manifest_caps_mock.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/manifest_caps_tests.rs` | 267 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/manifest_caps.zed`, `zed/selfhost/driver/manifest_caps_mock.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end.rs` | 452 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end.zed`, `zed/selfhost/driver/middle_end/runner.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/egraph_newton.rs` | 209 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/egraph_newton.zed`, `zed/selfhost/driver/middle_end/egraph_splice.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/egraph_pass.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/egraph_pass.zed`, `zed/selfhost/driver/middle_end/egraph_policy.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/egraph_strat_cov_tests.rs` | 396 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/egraph_newton.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/guard.rs` | 139 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/guard.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/reactive_pass.rs` | 460 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/reactive_hoist.zed`, `zed/selfhost/driver/middle_end/reactive_pass.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/reactive_pass_tests.rs` | 414 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/reactive_hoist.zed`, `zed/selfhost/driver/middle_end/reactive_pass.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/reactive_remarks.rs` | 73 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/reactive_remarks.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/reuse_fuse_pass.rs` | 281 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/reuse_fuse_pass.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/strategy_driver.rs` | 460 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/strategy_driver.zed`, `zed/selfhost/driver/middle_end/strategy_driver_tables.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/strategy_driver_tests.rs` | 214 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/strategy_driver.zed`, `zed/selfhost/driver/middle_end/strategy_driver_tables.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/stream_fuse_pass.rs` | 245 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/stream_fuse_pass.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/vector_par_helpers.rs` | 380 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/vector_par_forks.zed`, `zed/selfhost/driver/middle_end/vector_par_helpers.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/vector_par_helpers_tests.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/vector_par_forks.zed`, `zed/selfhost/driver/middle_end/vector_par_helpers.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/vector_par_pass.rs` | 329 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/vector_par_pass.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end/vector_par_pass_tests.rs` | 286 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end/vector_par_pass.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/middle_end_tests.rs` | 612 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/middle_end.zed`, `zed/selfhost/driver/middle_end/runner.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/oracle.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/oracle.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/oracle/errs_norm.rs` | 367 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/oracle/errs_norm.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/oracle/fuel_bridge.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/oracle/fuel_bridge.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/oracle/fuel_bridge_tests.rs` | 62 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/oracle/fuel_bridge.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/oracle/tree_shake_bridge.rs` | 313 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/oracle/tree_shake_bridge.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/oracle/wire_norm.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/oracle/wire_norm.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/oracle_cli.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/oracle_cli.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/oracle_cli_tests.rs` | 585 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/oracle_cli.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/oracle_opt.rs` | 364 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/oracle_opt.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/oracle_port.rs` | 221 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/oracle_port.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/pin_ops.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/pin_ops.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/pin_ops_diamond.rs` | 213 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/pin_ops_diamond.zed`, `zed/selfhost/driver/pin_ops_diamond_group.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/pin_ops_diamond_model.rs` | 376 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/pin_ops_diamond_model.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/pin_ops_diamond_tests.rs` | 256 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/pin_ops_diamond.zed`, `zed/selfhost/driver/pin_ops_diamond_group.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/pin_ops_tests.rs` | 118 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/pin_ops.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/pin_workflow.rs` | 278 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/pin_workflow.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/pipeline.rs` | 401 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/pipeline.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/pipeline_aot.rs` | 131 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/pipeline_aot.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/port_replay.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/port_replay.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/port_replay/exec.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/port_replay/exec.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/prelude.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/prelude.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/prelude_scan.rs` | 241 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/prelude_scan.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/proof_discharge.rs` | 430 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/proof_discharge.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/proof_discharge/callsites.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/proof_discharge/callsites.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/proof_discharge/linear_ast.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/proof_discharge/linear_ast.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/proof_discharge/solver.rs` | 415 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/proof_discharge/solver.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/pure_zed_be.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/backend/x64_full/suite_emit.zed`, `zed/backend/arm64_full/suite.zed` | `R9-02c/sealed` |
| `zed-driver` | `crates/zed-driver/src/pure_zed_be/arm64.rs` | 183 | `PARITY_COMPLETE_R8_01` | `zed/backend/arm64_full/suite.zed` | `R9-02c/sealed` |
| `zed-driver` | `crates/zed-driver/src/pure_zed_be/cache.rs` | 391 | `PARITY_COMPLETE_R8_01` | `zed/backend/x64_full/pipeline.zed` | `R9-02c/sealed` |
| `zed-driver` | `crates/zed-driver/src/pure_zed_be/link.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/backend/x64_full/elf64.zed`, `zed/backend/arm64_full/obj_emit.zed` | `R9-02c/sealed` |
| `zed-driver` | `crates/zed-driver/src/pure_zed_be/tests.rs` | 1059 | `PARITY_COMPLETE_R8_01` | `zed/backend/x64_full/suite_emit.zed`, `zed/backend/arm64_full/suite.zed` | `R9-02c/sealed` |
| `zed-driver` | `crates/zed-driver/src/r7_wire_eval.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/r7_wire_eval.zed`, `zed/selfhost/driver/r7_wire_eval_grammar_codec.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/remarks.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/remarks.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/replay_host.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/replay_host.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rpc_split.rs` | 42 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rpc_split.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rpc_split/bus.rs` | 413 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rpc_split/bus.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rpc_split/codegen.rs` | 356 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rpc_split/codegen.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rpc_split/corpus30.rs` | 316 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rpc_split/corpus30.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rpc_split/frame.rs` | 339 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rpc_split/frame.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rpc_split/plan.rs` | 310 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rpc_split/plan.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rpc_split/sanitize.rs` | 140 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rpc_split/sanitize.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rpc_split/types.rs` | 413 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rpc_split/types.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rpc_split/validate.rs` | 292 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rpc_split/validate.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rpc_split_wire.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rpc_split_wire.zed`, `zed/selfhost/driver/rpc_split_wire_audit.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rpc_split_wire_tests.rs` | 459 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rpc_split_wire.zed`, `zed/selfhost/driver/rpc_split_wire_audit.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rt_compile_jit.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rt_compile_jit.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rt_compile_jit/host_bridge.rs` | 316 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rt_compile_jit/host_bridge.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rt_compile_jit/host_bridge_tests.rs` | 248 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rt_compile_jit/host_bridge.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rt_compile_jit/invoke.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rt_compile_jit/invoke.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/rt_compile_jit/surface.rs` | 144 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/rt_compile_jit/surface.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/skills.rs` | 351 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/skills.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/test_runner.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/test_runner.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/unit_link.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/unit_link.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/unit_link/frontier.rs` | 105 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/unit_link/frontier.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/unit_link/interp.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/unit_link/interp.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/unit_link_map.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/unit_link_map.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/unit_link_shims.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/unit_link_shims.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/unit_link_tests.rs` | 558 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/unit_link.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/unit_link_ufcs.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/unit_link_ufcs.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/value_codec.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/value_codec.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/value_codec_typed.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/value_codec_typed.zed`, `zed/selfhost/driver/value_codec_typed_rt.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/watch_probe.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/watch_probe.zed`, `zed/selfhost/driver/watch_probe_eval.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/watch_probe_purity.rs` | 397 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/watch_probe_purity.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/watch_probe_purity_tests.rs` | 521 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/watch_probe_purity.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/watch_probe_tests.rs` | 282 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/watch_probe.zed`, `zed/selfhost/driver/watch_probe_eval.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/workspace_atomic.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/workspace_atomic.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/workspace_diags.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/workspace_diags.zed`, `zed/selfhost/driver/workspace_diags_bridge.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/workspace_ext.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/workspace_ext.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/workspace_ext_tests.rs` | 565 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/workspace_ext.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/workspace_fs.rs` | 426 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/workspace_fs.zed` | `R8-01/sealed` |
| `zed-driver` | `crates/zed-driver/src/workspace_loader.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/workspace_loader.zed` | `R8-01/sealed` |
| `zed-ds` | `crates/zed-ds/src/arena.rs` | 349 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/ds/arena.zed`, `zed/selfhost/ds/dense_map.zed` | `R8-01/sealed` |
| `zed-ds` | `crates/zed-ds/src/bitset.rs` | 190 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/ds/bitset.zed` | `R8-01/sealed` |
| `zed-ds` | `crates/zed-ds/src/dom.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/ds/dom.zed`, `zed/selfhost/ds/dom_frontier.zed` | `R8-01/sealed` |
| `zed-ds` | `crates/zed-ds/src/graph.rs` | 379 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/ds/graph.zed`, `zed/selfhost/ds/topo.zed` | `R8-01/sealed` |
| `zed-ds` | `crates/zed-ds/src/id.rs` | 67 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/ds/id.zed` | `R8-01/sealed` |
| `zed-ds` | `crates/zed-ds/src/lib.rs` | 63 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/ds/error.zed`, `zed/selfhost/ds/lib.zed` | `R8-01/sealed` |
| `zed-ds` | `crates/zed-ds/src/radix.rs` | 104 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/ds/radix.zed` | `R8-01/sealed` |
| `zed-ds` | `crates/zed-ds/src/scc.rs` | 120 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/ds/scc.zed`, `zed/selfhost/resolve/deps/ds.zed` | `R8-01/sealed` |
| `zed-ds` | `crates/zed-ds/src/union_find.rs` | 219 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/core_uf_heap.zed`, `zed/selfhost/ds/union_find.zed` | `R8-01/sealed` |
| `zed-ds` | `crates/zed-ds/src/wto.rs` | 466 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/core_wto.zed`, `zed/selfhost/domains/core_wto_dfs.zed` | `R8-01/sealed` |
| `zed-hash` | `crates/zed-hash/src/det.rs` | 328 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/hash/det.zed`, `zed/selfhost/hash/fast_map.zed` | `R8-01/sealed` |
| `zed-hash` | `crates/zed-hash/src/digest.rs` | 191 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/hash/digest.zed`, `zed/selfhost/hash/tests.zed` | `R8-01/sealed` |
| `zed-hash` | `crates/zed-hash/src/domain.rs` | 91 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/hash/domain.zed`, `zed/selfhost/hash/tests.zed` | `R8-01/sealed` |
| `zed-hash` | `crates/zed-hash/src/error.rs` | 40 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/hash/error.zed`, `zed/selfhost/hash/tests.zed` | `R8-01/sealed` |
| `zed-hash` | `crates/zed-hash/src/hasher.rs` | 355 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/hash/hasher.zed`, `zed/selfhost/hash/tests.zed` | `R8-01/sealed` |
| `zed-hash` | `crates/zed-hash/src/lib.rs` | 32 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/hash/lib.zed` | `R8-01/sealed` |
| `zed-hash` | `crates/zed-hash/src/util.rs` | 77 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/hash/tests.zed`, `zed/selfhost/hash/util.zed` | `R8-01/sealed` |
| `zed-intern` | `crates/zed-intern/src/error.rs` | 36 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/intern/error.zed` | `R8-01/sealed` |
| `zed-intern` | `crates/zed-intern/src/interner.rs` | 362 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/intern/interner.zed`, `zed/selfhost/resolve/deps/intern.zed` | `R8-01/sealed` |
| `zed-intern` | `crates/zed-intern/src/lib.rs` | 27 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/intern/lib.zed` | `R8-01/sealed` |
| `zed-intern` | `crates/zed-intern/src/rolling.rs` | 341 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/intern/rolling.zed` | `R8-01/sealed` |
| `zed-intern` | `crates/zed-intern/src/spelling/buckets.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/intern/spelling/avl.zed`, `zed/selfhost/intern/spelling/buckets.zed` | `R8-01/sealed` |
| `zed-intern` | `crates/zed-intern/src/spelling/mod.rs` | 301 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/intern/spelling.zed` | `R8-01/sealed` |
| `zed-intern` | `crates/zed-intern/src/spelling/query.rs` | 301 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/intern/spelling/query.zed`, `zed/selfhost/intern/spelling/query_scope.zed` | `R8-01/sealed` |
| `zed-intern` | `crates/zed-intern/src/spelling/rank.rs` | 285 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/intern/spelling/rank.zed` | `R8-01/sealed` |
| `zed-intern` | `crates/zed-intern/src/spelling/scope.rs` | 131 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/intern/spelling/scope.zed` | `R8-01/sealed` |
| `zed-intern` | `crates/zed-intern/src/spelling/tests.rs` | 463 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/intern/spelling.zed` | `R8-01/sealed` |
| `zed-intern` | `crates/zed-intern/src/sym_map.rs` | 422 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/intern/sym_map.zed` | `R8-01/sealed` |
| `zed-intern` | `crates/zed-intern/src/sym_set.rs` | 393 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/intern/sym_set.zed`, `zed/selfhost/resolve/deps/intern.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/analysis.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/analysis.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/analysis_ports.rs` | 172 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/analysis_ports.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/coll_prims.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/coll_map_prims.zed`, `zed/selfhost/kernel/coll_prims.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/coll_seq_prims.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/coll_bytes_prims.zed`, `zed/selfhost/kernel/coll_seq_prims.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/diff_eq.rs` | 452 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/diff_eq.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/error.rs` | 190 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/error.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/eval.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval.zed`, `zed/selfhost/kernel/eval_state.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/eval_dispatch.rs` | 385 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_dispatch.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/eval_fix_gen.rs` | 373 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_fix_gen.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/eval_fold_trampoline.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_fold_nested.zed`, `zed/selfhost/kernel/eval_fold_trampoline.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/eval_frames.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_frames.zed`, `zed/selfhost/kernel/eval_types.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/eval_fuel.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_fuel.zed`, `zed/selfhost/kernel/eval_fuel_gen.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/eval_gen.rs` | 409 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_gen.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/eval_memo.rs` | 360 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_memo.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/eval_memo_tests.rs` | 191 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_memo.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/eval_par_fork.rs` | 304 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_par_fork.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/eval_trampoline.rs` | 359 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_group_lattice.zed`, `zed/selfhost/kernel/eval_trampoline.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/family.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/coll_store.zed`, `zed/selfhost/kernel/family.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/family_demand.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/family_demand.zed`, `zed/selfhost/kernel/family_demand_finish.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/family_demand_ops.rs` | 442 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/family_demand_ops.zed`, `zed/selfhost/kernel/family_slice_cache.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/family_discard.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/family_discard.zed`, `zed/selfhost/kernel/family_range_slice.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/family_fold.rs` | 379 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/family_fold.zed`, `zed/selfhost/kernel/family_reindex.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/family_mat.rs` | 384 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/family_mat.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/family_ops.rs` | 188 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/family_ops.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/family_prims.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/family_prims.zed`, `zed/selfhost/kernel/family_prims_win.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/family_queries.rs` | 163 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/family_queries.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/family_stream.rs` | 310 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/family_stream.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/family_stream_step.rs` | 436 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/family_stream_step.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/fix.rs` | 445 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_types.zed`, `zed/selfhost/kernel/fix.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/fix_bounded.rs` | 273 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/fix_bounded.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/fix_tx.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_types.zed`, `zed/selfhost/kernel/fix_attempt.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/gen_eval.rs` | 210 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/gen_eval.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/interval_set.rs` | 354 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/interval_set.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/join_nway_prims.rs` | 376 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/join_nway_prims.zed`, `zed/selfhost/kernel/join_nway_sweep.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/join_prims.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/join_diff.zed`, `zed/selfhost/kernel/join_prims.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/keypath.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/keypath.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/keypath_hash.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/keypath_diag.zed`, `zed/selfhost/kernel/keypath_hash.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/keypath_prims.rs` | 294 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/keypath_prims.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/lib.rs` | 205 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_wire.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/lineage.rs` | 421 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/lineage.zed`, `zed/selfhost/kernel/lineage_trace.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/lineage_hooks.rs` | 363 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/eval_prov.zed`, `zed/selfhost/kernel/lineage_hooks.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/pmap.rs` | 334 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/pmap.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/port.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/port.zed`, `zed/selfhost/kernel/port_tx.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/port_policy.rs` | 152 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/port_policy.zed`, `zed/selfhost/kernel/value_types.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/prim.rs` | 389 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/prim.zed`, `zed/selfhost/kernel/prim_carrier.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/prim_cast.rs` | 258 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/prim_cast.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/prim_str.rs` | 405 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/prim_str.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/prim_str_ext.rs` | 214 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/prim_str_ext.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/pseq.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/pseq.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/reduce.rs` | 298 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/reduce.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/reduce_exact.rs` | 196 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/reduce.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/remap_prims.rs` | 278 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/remap_classes.zed`, `zed/selfhost/kernel/remap_prims.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/scan_prims.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/scan_prims.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/seq_prims.rs` | 456 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/seq_prims.zed`, `zed/selfhost/kernel/seq_sort_prims.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/term.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/term.zed`, `zed/selfhost/kernel/value_types.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/term_hash.rs` | 139 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/term_hash.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/term_hash_nodes.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/term_hash_nodes.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/term_prim.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/term_prim.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/type_test.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/type_test.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/type_test_dec.rs` | 384 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/type_test_dec.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/value.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/value.zed`, `zed/selfhost/kernel/value_types.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/value_debug.rs` | 380 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/value_debug.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/value_into.rs` | 112 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/value_traits.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/value_ord.rs` | 324 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/value_ord.zed`, `zed/selfhost/kernel/value_ord_sort.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/value_ord_traits.rs` | 322 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/value_ord_traits.zed` | `R8-01/sealed` |
| `zed-kernel` | `crates/zed-kernel/src/value_traits.rs` | 364 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/kernel/value_traits.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/arith.rs` | 282 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/ext_num.zed`, `zed/selfhost/num/arith.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/convert_cast.rs` | 304 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/num/convert_cast.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/convert_cast_tests.rs` | 179 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/num/convert_cast.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/float.rs` | 343 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/core_float_bits.zed`, `zed/selfhost/num/float.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/float/pow.rs` | 259 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/num/float/pow.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/float16.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/core_float_bits.zed`, `zed/selfhost/num/bfloat16.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/int.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/units/ext_num.zed`, `zed/selfhost/num/int.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/int/convert.rs` | 258 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/num/int/convert.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/lib.rs` | 73 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/num/error.zed`, `zed/selfhost/num/lib.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/radix.rs` | 93 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/num/radix.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/rat.rs` | 421 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/domains/core_rat.zed`, `zed/selfhost/domains/units/ext_rat.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/rat/float_conv.rs` | 440 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/num/rat/float_conv.zed`, `zed/selfhost/num/rat/round.zed` | `R8-01/sealed` |
| `zed-num` | `crates/zed-num/src/rat/sort.rs` | 157 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/num/rat/sort.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/ad_opt.rs` | 394 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/ad_opt.zed`, `zed/selfhost/opt/ad_opt/diff_types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/ad_opt/cleanup.rs` | 444 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/ad_opt/cleanup.zed`, `zed/selfhost/opt/ad_opt/cleanup_fold.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/ad_opt/rebuild.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/ad_opt/builder.zed`, `zed/selfhost/opt/ad_opt/rebuild.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/ad_opt/rebuild_par.rs` | 181 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/ad_opt/rebuild_par.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/ad_opt/revolve.rs` | 385 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/ad_opt/revolve.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/bilinear_lower.rs` | 38 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/bilinear_lower.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/bilinear_lower/lower.rs` | 351 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/bilinear_lower/lower.zed`, `zed/selfhost/opt/bilinear_lower/lower_helpers.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/bilinear_lower/strassen_rec.rs` | 208 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/bilinear_lower/strassen_rec.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/bilinear_lower/templates.rs` | 387 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/bilinear_lower/templates.zed`, `zed/selfhost/opt/bilinear_lower/templates_data.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/bilinear_lower/types.rs` | 341 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/bilinear_lower/num_ext.zed`, `zed/selfhost/opt/bilinear_lower/types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/converge.rs` | 145 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/converge.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/converge/analyze.rs` | 377 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/converge/analyze.zed`, `zed/selfhost/opt/converge/analyze_util.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/converge/analyze_indexed.rs` | 436 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/converge/analyze_indexed.zed`, `zed/selfhost/opt/converge/analyze_indexed_body.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/converge/analyze_lens.rs` | 249 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/converge/analyze_lens.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/converge/analyze_loop.rs` | 428 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/converge/analyze_loop.zed`, `zed/selfhost/opt/converge/analyze_loop_step.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/converge/analyze_loop_break.rs` | 255 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/converge/analyze_loop_break.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/converge/analyze_parent.rs` | 352 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/converge/analyze_parent.zed`, `zed/selfhost/opt/converge/analyze_parent_env.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/converge/analyze_safety.rs` | 351 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/converge/analyze_safety.zed`, `zed/selfhost/opt/converge/analyze_safety_node.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/converge/analyze_tail.rs` | 175 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/converge/analyze_tail.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/converge/cert.rs` | 326 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/converge/cert.zed`, `zed/selfhost/opt/converge/types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/converge/emit.rs` | 466 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/converge/compact.zed`, `zed/selfhost/opt/converge/emit_ir.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph.rs` | 81 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/acyclicity.rs` | 375 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/acyclicity.zed`, `zed/selfhost/opt/egraph/acyclicity_scc.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/analysis.rs` | 189 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/analysis.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/cert.rs` | 170 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/cert/convert.zed`, `zed/selfhost/opt/egraph/cert/policy.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/cert/convert.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/cert/convert.zed`, `zed/selfhost/opt/egraph/cert/convert_witness.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/cert/emit.rs` | 449 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/cert/emit_core.zed`, `zed/selfhost/opt/egraph/cert/emit_edges.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/cert/emit_extracted.rs` | 307 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/cert/emit_extracted.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/cert/emit_steps.rs` | 374 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/cert/emit_steps.zed`, `zed/selfhost/opt/egraph/cert/emit_steps_ac.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/cert/lca.rs` | 260 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/cert/lca.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/cert/witness.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/cert/witness.zed`, `zed/selfhost/opt/egraph/cert/witness_rule.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/cert/witness_ac.rs` | 394 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/cert/witness_ac.zed`, `zed/selfhost/opt/egraph/cert/witness_ac_flat.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/cert/witness_fold.rs` | 273 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/cert/witness_fold.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/core.rs` | 457 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/core.zed`, `zed/selfhost/opt/egraph/core_ac.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/ematch.rs` | 365 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/ematch.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/ematch_vm.rs` | 362 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/ematch_vm.zed`, `zed/selfhost/opt/egraph/ematch_vm_ops.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/extract.rs` | 29 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/extract.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/extract/dag.rs` | 276 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/extract/dag.zed`, `zed/selfhost/opt/egraph/extract/dag_ops.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/extract/knuth.rs` | 388 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/extract/heap.zed`, `zed/selfhost/opt/egraph/extract/knuth.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/extract/model.rs` | 422 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/extract/model.zed`, `zed/selfhost/opt/egraph/extract/model_dag.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/fold.rs` | 482 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/fold.zed`, `zed/selfhost/opt/egraph/fold_ac.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/hash.rs` | 409 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/hash.zed`, `zed/selfhost/opt/egraph/hash_ops.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/node.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/node.zed`, `zed/selfhost/opt/egraph/node_limits.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/pat.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/pat.zed`, `zed/selfhost/opt/egraph/pat_builder.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/proof.rs` | 202 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/proof_log.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/rebuild.rs` | 344 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/rebuild.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/rules.rs` | 172 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/rules.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/rules_catalog.rs` | 383 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/rules_catalog.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/scheduler.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/fold_ops.zed`, `zed/selfhost/opt/egraph/scheduler.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/zir_bridge.rs` | 198 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/zir_bridge.zed`, `zed/selfhost/opt/egraph/zir_bridge/types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/zir_bridge/emit.rs` | 423 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/zir_bridge/emitter.zed`, `zed/selfhost/opt/egraph/zir_bridge/emitter_ops.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/egraph/zir_bridge/lower.rs` | 430 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/zir_bridge/lower.zed`, `zed/selfhost/opt/egraph/zir_bridge/lower_prim.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fold_plan.rs` | 454 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fold_plan.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fold_plan_exact.rs` | 247 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fold_plan_exact.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fold_plan_exec.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fold_plan_exec.zed`, `zed/selfhost/opt/fold_plan_exec_neumaier.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fold_plan_f32.rs` | 183 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fold_plan_f32.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fold_plan_lower.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fold_plan_flags.zed`, `zed/selfhost/opt/fold_plan_lower.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fold_plan_lower_cov_tests.rs` | 515 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/egraph/fold.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fold_plan_zir.rs` | 306 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fold_plan_zir.zed`, `zed/selfhost/opt/fold_plan_zir_analysis.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fold_plan_zir_map.rs` | 181 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fold_plan_zir_map.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse.rs` | 365 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse.zed`, `zed/selfhost/opt/fuse/commit.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/analyze.rs` | 442 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/analyze.zed`, `zed/selfhost/opt/fuse/analyze_types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/analyze_high.rs` | 192 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/analyze_high.zed`, `zed/selfhost/opt/fuse/analyze_types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/analyze_loop.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/analyze_loop.zed`, `zed/selfhost/opt/fuse/analyze_loop_acc.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/analyze_roles.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/analyze_roles.zed`, `zed/selfhost/opt/fuse/analyze_roles_app.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/emit_common.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/emit_common.zed`, `zed/selfhost/opt/fuse/emit_source.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/emit_horizontal.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/emit_horizontal.zed`, `zed/selfhost/opt/fuse/emit_horizontal_group.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/emit_stages.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/emit_stages.zed`, `zed/selfhost/opt/fuse/emit_stages_types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/emit_stages_ext.rs` | 306 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/emit_stages_ext.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/emit_terminal.rs` | 291 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/emit_terminal.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/emit_vertical.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/emit_vertical.zed`, `zed/selfhost/opt/fuse/emit_vertical_chain.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/emit_vertical_high.rs` | 354 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/emit_vertical_high.zed`, `zed/selfhost/opt/fuse/emit_vertical_prepare.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/guards.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/guards.zed`, `zed/selfhost/opt/fuse/guards_region.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/prune.rs` | 278 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/prune.zed`, `zed/selfhost/opt/fuse/prune_uses.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/fuse/types.rs` | 232 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/fuse/types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/hoist.rs` | 24 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/opt/hoist.zed` | `R8-01+R9-03/sealed` |
| `zed-opt` | `crates/zed-opt/src/hoist/model.rs` | 143 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/opt/hoist/model.zed` | `R8-01+R9-03/sealed` |
| `zed-opt` | `crates/zed-opt/src/hoist/pass.rs` | 385 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/opt/hoist/checks.zed`, `zed/selfhost/opt/hoist/pass.zed` | `R8-01+R9-03/sealed` |
| `zed-opt` | `crates/zed-opt/src/hoist/region.rs` | 346 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/opt/hoist/region.zed` | `R8-01+R9-03/sealed` |
| `zed-opt` | `crates/zed-opt/src/intrinsic_vec.rs` | 187 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/intrinsic_vec.zed`, `zed/selfhost/opt/intrinsic_vec_caps.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws.rs` | 473 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws.zed`, `zed/selfhost/opt/laws/types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/clone.rs` | 463 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/clone.zed`, `zed/selfhost/opt/laws/clone_ctx.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/compact.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/compact.zed`, `zed/selfhost/opt/laws/compact_pass.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/compact_ddg.rs` | 221 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/compact_plans.zed` | `R9/f4-sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/compact_plans.rs` | 322 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/compact_plans.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/compact_plans_tests.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/compact_plans.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_a1.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_a1.zed`, `zed/selfhost/opt/laws/group_a1_fam.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_a2.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_a2.zed`, `zed/selfhost/opt/laws/group_a2_comm.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_a3.rs` | 198 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_a3.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_b1.rs` | 461 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_b1.zed`, `zed/selfhost/opt/laws/group_b1_union.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_b1_scan.rs` | 288 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_b1_scan.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_b2.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_b2.zed`, `zed/selfhost/opt/laws/group_b2_helpers.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_c1.rs` | 430 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_c1.zed`, `zed/selfhost/opt/laws/group_c1_fuse.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_c1b.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_c1b.zed`, `zed/selfhost/opt/laws/group_c1b_fold.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_c2.rs` | 473 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_c2.zed`, `zed/selfhost/opt/laws/group_c2_commute.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_d1.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_d1.zed`, `zed/selfhost/opt/laws/group_d1_fam.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_d1b.rs` | 213 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_d1b.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_d2.rs` | 284 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_d2.zed`, `zed/selfhost/opt/laws/group_d2_synth.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_d2_port.rs` | 287 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_d2_port.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_d3.rs` | 316 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_d3.zed`, `zed/selfhost/opt/laws/group_d3_map.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_d3_group.rs` | 296 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_d3_group.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_d4.rs` | 461 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_d4.zed`, `zed/selfhost/opt/laws/group_d4_rank.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/group_d4b.rs` | 141 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/group_d4b.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/guards.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/boundary_repr.zed`, `zed/selfhost/opt/laws/guards.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/index.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/index.zed`, `zed/selfhost/opt/laws/index_batch.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/linear.rs` | 402 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/linear.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/laws/purity_cache.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/laws/op_mask.zed`, `zed/selfhost/opt/laws/purity_cache.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/lib.rs` | 403 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/lib.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/newton_fix.rs` | 37 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/newton_fix.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/newton_fix/poly.rs` | 349 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/newton_fix/poly.zed`, `zed/selfhost/opt/newton_fix/poly_ops.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/newton_fix/semiring.rs` | 384 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/newton_fix/semiring.zed`, `zed/selfhost/opt/newton_fix/semiring_ext.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/newton_fix/solver.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/newton_fix/solver.zed`, `zed/selfhost/opt/newton_fix/solver_heap.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/newton_fix/tropical_exact.rs` | 175 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/newton_fix/semiring_ext.zed`, `zed/selfhost/opt/newton_fix/solver_ops.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/par_fork_plan.rs` | 411 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/par_fork_plan.zed`, `zed/selfhost/opt/par_fork_plan/types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/par_fork_plan/dag_coarsen.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/par_fork_plan/dag_coarsen.zed`, `zed/selfhost/opt/par_fork_plan/dag_coarsen_types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/par_fork_plan/quantum.rs` | 425 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/par_fork_plan/quantum.zed`, `zed/selfhost/opt/par_fork_plan/quantum_order.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/par_fork_plan/spec_admit.rs` | 381 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/par_fork_plan/spec_admit.zed`, `zed/selfhost/opt/par_fork_plan/spec_prims.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/placement.rs` | 24 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/placement.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/placement/metrics.rs` | 237 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/placement/metrics.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/placement/model.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/placement/hash.zed`, `zed/selfhost/opt/placement/model.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/placement/solver.rs` | 411 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/placement/input.zed`, `zed/selfhost/opt/placement/sched.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/placement/taint.rs` | 397 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/placement/taint.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/placement/verify.rs` | 284 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/placement/verify.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/proof_catalog.rs` | 30 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/proof_catalog.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/proof_catalog/catalog.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/proof_catalog/catalog.zed`, `zed/selfhost/opt/proof_catalog/catalog_data.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/proof_catalog/ddg_unlock.rs` | 476 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/proof_catalog/ddg_unlock.zed`, `zed/selfhost/opt/proof_catalog/ddg_unlock_dag.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/proof_catalog/ddg_unlock_types.rs` | 211 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/proof_catalog/ddg_unlock_types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/proof_catalog/niche.rs` | 132 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/proof_catalog/niche.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/proof_catalog/types.rs` | 182 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/proof_catalog/types.zed`, `zed/selfhost/opt/strategy/proof_unlocks_types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/r3_cov_opt2_tests.rs` | 470 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/r3_cov_opt2_tests.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/r3_cov_opt3_tests.rs` | 364 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/r3_cov_opt3_tests.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/r3_cov_opt4_tests.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/r3_cov_opt4_tests.zed`, `zed/selfhost/opt/r3_cov_opt4_tests_b.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/r3_cov_opt5_tests.rs` | 373 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/r3_cov_opt5_tests.zed`, `zed/selfhost/opt/r3_cov_opt5_tests_b.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/r3_cov_opt_tests.rs` | 406 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/r3_cov_opt_tests.zed`, `zed/selfhost/opt/r3_cov_opt_tests_helpers.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse.rs` | 432 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse.zed`, `zed/selfhost/opt/rec_fuse/types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_analyze.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse/analyze_core.zed`, `zed/selfhost/opt/rec_fuse/analyze_helpers.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_analyze_effects.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse/effects_prim.zed`, `zed/selfhost/opt/rec_fuse_analyze_effects.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_analyze_rec.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse/rec_trmc.zed`, `zed/selfhost/opt/rec_fuse_analyze_rec.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_analyze_reindex.rs` | 212 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse_analyze_reindex.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_analyze_stream.rs` | 415 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse/stream_fold.zed`, `zed/selfhost/opt/rec_fuse_analyze_stream.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_batch.rs` | 393 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse/order.zed`, `zed/selfhost/opt/rec_fuse_batch.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_builder.rs` | 282 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse/builder_ext.zed`, `zed/selfhost/opt/rec_fuse_builder.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_eval.rs` | 434 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse/eval_core.zed`, `zed/selfhost/opt/rec_fuse_eval.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_lower.rs` | 384 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse/lower_meta.zed`, `zed/selfhost/opt/rec_fuse_lower.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_lower_dispatch.rs` | 223 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse_lower_dispatch.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_lower_emit.rs` | 212 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse_lower_emit.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_lower_stream.rs` | 199 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse_lower_stream.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rec_fuse_lower_trmc.rs` | 375 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rec_fuse_lower_trmc.zed`, `zed/selfhost/opt/rec_fuse_lower_trmc_phase2.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/reuse.rs` | 323 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/reuse.zed`, `zed/selfhost/opt/reuse_types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/reuse_parity.rs` | 219 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/reuse_parity.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rpc_cut.rs` | 22 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rpc_cut.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rpc_cut/model.rs` | 356 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rpc_cut/model.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rpc_cut/solver.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rpc_cut/dinic.zed`, `zed/selfhost/opt/rpc_cut/solver.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/rpc_cut/zir_bridge.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/rpc_cut/zir_bridge.zed`, `zed/selfhost/opt/rpc_cut/zir_bridge_ctrl.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/strategy.rs` | 44 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/strategy.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/strategy/catalog.rs` | 329 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/strategy/catalog.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/strategy/catalog_core.rs` | 326 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/strategy/catalog_core.zed`, `zed/selfhost/opt/strategy/catalog_core_inline.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/strategy/catalog_loop.rs` | 331 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/strategy/catalog_loop.zed`, `zed/selfhost/opt/strategy/catalog_loop_mem.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/strategy/complexity_floor.rs` | 317 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/strategy/complexity_floor.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/strategy/opt_plan.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/strategy/opt_plan.zed`, `zed/selfhost/opt/strategy/opt_plan_types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/strategy/opt_plan_data.rs` | 357 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/strategy/opt_plan_data.zed`, `zed/selfhost/opt/strategy/opt_plan_data_ext.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/strategy/policy.rs` | 232 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/strategy/policy.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/strategy/types.rs` | 369 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/strategy/types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/strategy/validate.rs` | 322 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/strategy/validate.zed`, `zed/selfhost/opt/strategy/validate_dag.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/stream_fuse.rs` | 168 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/stream_fuse.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/stream_fuse_cert.rs` | 52 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/stream_fuse_cert.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/stream_fuse_cse.rs` | 184 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/stream_fuse_cse.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/stream_fuse_eval.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/stream_fuse_eval.zed`, `zed/selfhost/opt/stream_fuse_eval_ops.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/stream_fuse_eval_ops.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/stream_fuse_eval_join.zed`, `zed/selfhost/opt/stream_fuse_eval_ops.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/stream_fuse_lower.rs` | 449 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/stream_fuse_lower.zed`, `zed/selfhost/opt/stream_fuse_lower_fuse.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic.rs` | 399 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic.zed`, `zed/selfhost/opt/symbolic/types.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/arena.rs` | 412 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/arena.zed`, `zed/selfhost/opt/symbolic/arena_node.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/arena_ops.rs` | 225 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/arena_ops.zed`, `zed/selfhost/opt/symbolic/arena_pred.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/assumptions.rs` | 201 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/assumptions.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/bool_anf.rs` | 316 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/bool_anf.zed`, `zed/selfhost/opt/symbolic/bool_anf_map.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/bool_nf.rs` | 395 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/bool_clause.zed`, `zed/selfhost/opt/symbolic/bool_nf.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/bool_nnf.rs` | 160 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/bool_nnf.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/deriv.rs` | 415 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/deriv.zed`, `zed/selfhost/opt/symbolic/deriv_ops.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/integral.rs` | 321 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/opt/symbolic/integral.zed` | `R9-04/symbolic-surface-and-unit-calculus` |
| `zed-opt` | `crates/zed-opt/src/symbolic/integral_elem.rs` | 492 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/opt/symbolic/integral_elem.zed` | `R9-04/symbolic-surface-and-unit-calculus` |
| `zed-opt` | `crates/zed-opt/src/symbolic/poly.rs` | 423 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/poly.zed`, `zed/selfhost/opt/symbolic/poly_map.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/poly_expand.rs` | 396 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/poly_expand.zed`, `zed/selfhost/opt/symbolic/poly_expand_eval.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/poly_mono.rs` | 161 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/poly_mono.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/simplify.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/simplify.zed`, `zed/selfhost/opt/symbolic/simplify_exact.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/simplify_rules.rs` | 399 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/simplify_fold.zed`, `zed/selfhost/opt/symbolic/simplify_rules.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/zir.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/zir.zed`, `zed/selfhost/opt/symbolic/zir_lift_ops.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/symbolic/zir_lower.rs` | 436 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/symbolic/zir_lower.zed`, `zed/selfhost/opt/symbolic/zir_lower_ext.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/vectorize.rs` | 29 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/vectorize.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/vectorize/loop_plan.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/vectorize/loop_plan.zed`, `zed/selfhost/opt/vectorize/loop_plan_core.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/vectorize/slp_plan.rs` | 435 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/vectorize/slp_plan.zed`, `zed/selfhost/opt/vectorize/slp_plan_core.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/vectorize/transforms.rs` | 383 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/vectorize/transforms.zed`, `zed/selfhost/opt/vectorize/transforms_fastdiv.zed` | `R8-01/sealed` |
| `zed-opt` | `crates/zed-opt/src/vectorize/types.rs` | 414 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/opt/vectorize/types.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/cycles.rs` | 231 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/cycles.zed`, `zed/selfhost/resolve/cycles_sort.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/export_hash.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/export_hash.zed`, `zed/selfhost/resolve/export_hash_core.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/export_hash_queries.rs` | 497 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/resolve/export_hash_queries.zed` | `R9-02c/scope-graph-resolver` |
| `zed-resolve` | `crates/zed-resolve/src/export_hash_symbol.rs` | 431 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/resolve/export_hash_symbol.zed` | `R9-02c/scope-graph-resolver` |
| `zed-resolve` | `crates/zed-resolve/src/export_hash_expr.rs` | 465 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/export_hash_common.zed`, `zed/selfhost/resolve/export_hash_expr.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/export_hash_expr/data.rs` | 365 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/export_hash_expr_data.zed`, `zed/selfhost/resolve/export_hash_refs_gen.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/export_hash_gen.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/export_hash_gen.zed`, `zed/selfhost/resolve/export_hash_refs_gen.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/export_hash_local.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/export_hash_common.zed`, `zed/selfhost/resolve/export_hash_local.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/export_hash_refs.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/export_hash_core.zed`, `zed/selfhost/resolve/export_hash_refs.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/export_hash_ty.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/export_hash_common.zed`, `zed/selfhost/resolve/export_hash_core.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/grants.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/grants.zed`, `zed/selfhost/resolve/grants_check.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/grants_caps.rs` | 312 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/grants_caps.zed`, `zed/selfhost/resolve/grants_caps_base.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/grants_dp.rs` | 477 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/grants_dp.zed`, `zed/selfhost/resolve/grants_dp_core.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/grants_graph.rs` | 433 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/grants_graph.zed`, `zed/selfhost/resolve/grants_model.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/grants_scan.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/grants_scan.zed`, `zed/selfhost/resolve/grants_scan_expr.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/imports.rs` | 411 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/imports.zed`, `zed/selfhost/resolve/imports_top.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/imports_walk.rs` | 410 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/imports_walk.zed`, `zed/selfhost/resolve/imports_walk_expr.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/lib.rs` | 136 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/cycles.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/lookup.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/imports_ws.zed`, `zed/selfhost/resolve/lookup.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/manifest.rs` | 441 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/manifest.zed`, `zed/selfhost/resolve/manifest_model.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/manifest_parse.rs` | 250 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/manifest_parse.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/model.rs` | 426 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/model.zed`, `zed/selfhost/resolve/model_err.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/overload.rs` | 382 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/overload.zed`, `zed/selfhost/resolve/overload_arena.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/overload/slice.rs` | 389 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/overload_slice.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/pins.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/pins.zed`, `zed/selfhost/resolve/pins_hash.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/prelude.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/prelude.zed`, `zed/selfhost/resolve/prelude_names.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/prelude_interface.rs` | 444 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/prelude_interface.zed`, `zed/selfhost/resolve/prelude_interface_types.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/prelude_interface_codec.rs` | 379 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/prelude_interface_codec.zed`, `zed/selfhost/resolve/prelude_interface_enc.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/prelude_interface_cov_tests.rs` | 156 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/prelude.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/prelude_interface_verify.rs` | 280 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/prelude_interface_verify.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/prelude_load.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/prelude_load.zed`, `zed/selfhost/resolve/prelude_load_core.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/prelude_scan.rs` | 133 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/prelude_scan.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/prelude_tables.rs` | 425 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/prelude_tables.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/scope_graph.rs` | 432 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/resolve/scope_graph.zed` | `R9-02c/scope-graph-resolver` |
| `zed-resolve` | `crates/zed-resolve/src/scope_graph_build.rs` | 473 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/resolve/scope_graph_build.zed` | `R9-02c/scope-graph-resolver` |
| `zed-resolve` | `crates/zed-resolve/src/scope_graph_capture.rs` | 443 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/resolve/scope_graph_capture.zed` | `R9-02c/scope-graph-resolver` |
| `zed-resolve` | `crates/zed-resolve/src/scope_stack.rs` | 63 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/cycles.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/scopes.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/scopes.zed`, `zed/selfhost/resolve/scopes_core.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/suggest.rs` | 446 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/scopes_types.zed`, `zed/selfhost/resolve/suggest.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/units.rs` | 441 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/unit_exports.zed`, `zed/selfhost/resolve/units.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/walk.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/walk.zed`, `zed/selfhost/resolve/walk_ctx.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/walk_aux.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/walk_aux.zed`, `zed/selfhost/resolve/walk_push.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/walk_dot.rs` | 274 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/walk_dot.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/walk_expr.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/walk_expr.zed`, `zed/selfhost/resolve/walk_push.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/walk_gen.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/walk_gen.zed`, `zed/selfhost/resolve/walk_push_gen.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/walk_r7.rs` | 57 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/walk_r7.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/walk_remap.rs` | 119 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/walk_remap.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/walk_spec.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/export_hash_gen.zed`, `zed/selfhost/resolve/export_hash_refs_gen.zed` | `R8-01/sealed` |
| `zed-resolve` | `crates/zed-resolve/src/walk_unused.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/walk_ctx.zed`, `zed/selfhost/resolve/walk_unused.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_codecs.rs` | 173 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_collections.rs` | 447 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_dbsp.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_dbsp_fix.rs` | 201 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_dbsp_ops.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_dbsp_state.rs` | 319 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_dbsp_wave.rs` | 327 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_dbsp_word.rs` | 454 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_fuel.rs` | 83 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/fuel.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_gen.rs` | 390 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_gen_patch.rs` | 412 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_gen_patch_map.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_gen_wave.rs` | 390 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_keypath.rs` | 234 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_maps.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_memo.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_memo_par.rs` | 408 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_objects.rs` | 402 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heap.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_par_fold.rs` | 268 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_persist_store.rs` | 220 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_ports.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_ports_ext.rs` | 242 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_ports_net.rs` | 311 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_ports_resilience.rs` | 389 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_ports_store.rs` | 292 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_reactive.rs` | 331 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/reactive_dag.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_reactive_port.rs` | 383 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/reactive_dag.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_resource.rs` | 376 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/resource.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_resource_table.rs` | 191 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/resource.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_rpc_split.rs` | 404 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/rpc_split.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_rpc_transport.rs` | 411 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_rt_compile.rs` | 342 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_str.rs` | 392 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_tls.rs` | 376 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_tls_cov_tests.rs` | 140 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/abi_user_grammar.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/bytes.rs` | 261 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/bytes.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/cancel_group.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/cancel_group.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/cancel_group/eop_ops.rs` | 350 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/cancel_group.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/cancel_group/eop_race.rs` | 328 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/cancel_group.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/cancel_group/sync_ref.rs` | 431 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/sync_ref.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/cancel_group/sync_ref_handle.rs` | 269 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/cancel_group.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/cancel_group/test_aspect_rt.rs` | 334 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/test_aspect.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/cancel_group/test_clock_rt.rs` | 336 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/test_clock.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/cancel_group_abi.rs` | 406 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/cancel_group.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/cancel_group_clone.rs` | 386 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/cancel_group.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/cancel_group_clone_mat.rs` | 215 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/cancel_group.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/cancel_group_par.rs` | 300 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/cancel_group.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive.rs` | 188 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/bzip2.rs` | 485 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/bzip2_enc.rs` | 302 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/crc.rs` | 245 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/deflate.rs` | 372 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/deflate_enc.rs` | 155 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/gzip.rs` | 150 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/limits.rs` | 282 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/lzma.rs` | 487 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/lzma_enc.rs` | 312 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/rar.rs` | 477 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/rar5_lzss.rs` | 361 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/rar5_lzss/enc.rs` | 164 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/tar.rs` | 417 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/tests_container.rs` | 641 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/tests_security.rs` | 412 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/tests_stream.rs` | 463 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/wrap.rs` | 298 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/xz.rs` | 450 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_archive/zip.rs` | 442 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_archive.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_bin.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/codec_bin_core.zed`, `zed/selfhost/rt/rt_core_io_ports_rvc_owned.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_bin/frame.rs` | 385 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/rt_core_io_ports_rvc_bin_frame.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_bin/frame_stream.rs` | 389 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/frame_stream.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_bin/scalar.rs` | 251 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/rt_core_io_ports_rvc_bin.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_bin/text_enc.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/codec_base64.zed`, `zed/selfhost/rt/codec_hex.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_bin/varint.rs` | 201 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/rt_core_io_ports_rvc_bin_varint.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_text.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/codec_text.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_text/csv.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/codec_text.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_text/escape.rs` | 323 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/codec_text.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_text/lines.rs` | 258 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/codec_text.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_text/lines_stream.rs` | 266 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/codec_text.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_text/tsv.rs` | 464 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_text.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_text/tsv/encode.rs` | 115 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/codec_text.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_text/unicode.rs` | 203 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/codec_text.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_text/unicode_stream.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/codec_text.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_value.rs` | 260 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_value_archive.rs` | 167 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/codec_archive.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_value_offset.rs` | 111 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/codec_value_text.rs` | 156 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/codec_text.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/cpu_features.rs` | 421 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/cpu_features.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dag_exec.rs` | 192 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dag_exec/par_fork.rs` | 444 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dag_exec/schedule.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dag_exec_abi.rs` | 425 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dag_exec_abi_dag.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dag_exec_clone.rs` | 209 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dbsp.rs` | 76 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dbsp_delay.rs` | 315 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dbsp_fix.rs` | 459 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dbsp_sched.rs` | 341 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dbsp_wave.rs` | 386 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dbsp_wave/frontier.rs` | 152 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dbsp_wave/scoped.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dbsp_wave/scoped_cycles.rs` | 172 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_wave.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/dbsp_window.rs` | 451 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/dbsp_window.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_arena.rs` | 44 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_arena/codec.rs` | 451 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_arena/decode.rs` | 438 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_arena/decode_keyed.rs` | 176 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_arena/decode_keyed_tests.rs` | 360 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_arena/dlpack.rs` | 343 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_arena/dlpack_registry.rs` | 378 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_arena/encode.rs` | 347 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_arena/encode_payload.rs` | 256 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_arena/holder_map.rs` | 190 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_arena/validate.rs` | 139 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_handle.rs` | 34 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_handle/consume.rs` | 256 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_handle/error.rs` | 124 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_handle/registry.rs` | 467 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_handle/stop.rs` | 325 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_handle/stop_tests.rs` | 63 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_handle/types.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate.rs` | 71 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/config.rs` | 418 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/error.rs` | 113 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/ipc.rs` | 399 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/loss.rs` | 345 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/sandbox.rs` | 302 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/sandbox_wire.rs` | 235 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/seccomp.rs` | 377 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/server.rs` | 145 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/sys_fd_hygiene.rs` | 206 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/sys_fd_hygiene_tests.rs` | 159 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/sys_linux.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/sys_sandbox.rs` | 477 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/whitebox_tests.rs` | 519 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/worker.rs` | 448 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_isolate/worker_launch.rs` | 229 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_runtime.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_runtime_desc.rs` | 150 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ffi_runtime_dl.rs` | 461 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/frame_ring.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/frame_ring/release.rs` | 252 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/frame_ring_ops.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/fuel.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/fuel.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heap.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heap.zed`, `zed/selfhost/rt/heap_tags.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heap_api.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heap.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heap_api_coll.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heap.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heap_atomic.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heap_atomic.zed`, `zed/selfhost/rt/heap_shared_view.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heap_coll.rs` | 477 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heap_coll.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heap_pam_diff.rs` | 321 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heap.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heap_pam_seq.rs` | 450 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heap_pam_seq.zed`, `zed/selfhost/rt/heap_pam_seq_core.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heap_pam_seq_bal.rs` | 384 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heap.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heap_raw.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heap_raw.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heartbeat.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heartbeat_clock.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat_clock.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heartbeat_ctx.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heartbeat_deque.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat_deque.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heartbeat_job.rs` | 206 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/heartbeat_pool.rs` | 438 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat_pool.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/interval_set.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/interval_set.zed`, `zed/selfhost/rt/interval_set_ops.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/iter_drop.rs` | 477 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/iter_drop.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/iter_drop_exit.rs` | 254 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/iter_drop.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/iter_drop_raw.rs` | 375 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/iter_drop_raw.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/iter_drop_resources.rs` | 404 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/iter_drop.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/iter_drop_retire.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/iter_drop.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/iter_drop_retire/heap_wiring.rs` | 123 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/iter_drop.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/join.rs` | 31 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/join/binary.rs` | 391 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/join/diff.rs` | 342 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/join/interval.rs` | 400 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/join/interval/sweep.rs` | 196 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/join/leapfrog.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/join/policy.rs` | 248 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/join/trie.rs` | 406 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/keypath_fmt.rs` | 246 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/keypath_fmt.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/keypath_shard.rs` | 388 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/keypath_hash.zed`, `zed/selfhost/rt/keypath_shard.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/keypath_shard_tests.rs` | 34 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/keypath_hash.zed`, `zed/selfhost/rt/keypath_shard.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/lib.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/limits.rs` | 318 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/limits_parse.zed`, `zed/selfhost/rt/text_ws.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/memo.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/memo.zed`, `zed/selfhost/rt/memo/error_promoted.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/memo/arena.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/memo/arena.zed`, `zed/selfhost/rt/memo/arena_core.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/memo/arena_ops.rs` | 229 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/memo/arena_ops.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/memo/concurrent.rs` | 459 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/memo.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/memo/concurrent_grow.rs` | 193 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/memo.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/memo/concurrent_table.rs` | 311 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/memo.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/memo/concurrent_tests.rs` | 646 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/memo.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/memo/hasher.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/memo/framing.zed`, `zed/selfhost/rt/memo/hasher.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/memo/scope.rs` | 184 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/memo/scope.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/memo/word_hash.rs` | 368 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/memo.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/objects.rs` | 303 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/owned.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/owned.zed`, `zed/selfhost/rt/owned_core.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/owned_inspect.rs` | 365 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/owned_inspect.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam.zed`, `zed/selfhost/rt/pam_by_api.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_balance.rs` | 185 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam_balance.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_bulk.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_f64.rs` | 286 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam_f64.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_iter.rs` | 107 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_join.rs` | 400 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_join3.rs` | 444 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_monoid.rs` | 402 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam_monoid.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_mutate.rs` | 415 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam_mutate.zed`, `zed/selfhost/rt/pam_mutate_path.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_node.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam_node.zed`, `zed/selfhost/rt/pam_node_budget.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_node_tests.rs` | 187 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam_node.zed`, `zed/selfhost/rt/pam_node_budget.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_ops.rs` | 440 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_scan.rs` | 344 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_split.rs` | 442 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pam_types.rs` | 405 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pam_types.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/par_fold.rs` | 425 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/par_fold.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/par_fold_f64.rs` | 406 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/par_fold.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/par_fold_rt.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/par_fold_rt_ops.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/par_fold_scan.rs` | 348 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/par_fold_seq.rs` | 376 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heartbeat.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/patch.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/patch/heap_fold.rs` | 182 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/patch_fn.rs` | 462 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/patch_map.rs` | 306 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/patch_pmap.rs` | 287 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/patch_seq.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/patch_seq/order_key.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/patch_seq_apply.rs` | 382 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/patch_seq_plan.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/patch_vec.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store.rs` | 448 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/accessors.rs` | 64 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/backend.rs` | 379 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/error.rs` | 133 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/format.rs` | 305 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/format_codec.rs` | 342 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/format_tests.rs` | 998 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/format_wal.rs` | 308 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/migrate.rs` | 233 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/migrate_checks.rs` | 403 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/poison.rs` | 44 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/recover.rs` | 170 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/schema.rs` | 236 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/table.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/table/gc.rs` | 105 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/txn.rs` | 393 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store/unique_index.rs` | 243 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store_host.rs` | 423 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/persist_store_host/parse.rs` | 399 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pmap.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pmap.zed`, `zed/selfhost/rt/pmap_node.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pmap_balance.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pmap_balance.zed`, `zed/selfhost/rt/pmap_join.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pmap_ops.rs` | 473 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pmap_ops.zed`, `zed/selfhost/rt/pmap_split.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pmap_remove.rs` | 178 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pmap_remove.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pmu_abi.rs` | 177 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pmu_abi.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pmu_port.rs` | 423 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pmu_port.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_cap.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/s2_core/port_caps.zed`, `zed/selfhost/rt/port_cap.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_cap/grants.rs` | 416 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_cap/narrow.rs` | 272 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_fs.rs` | 342 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_fs/types.rs` | 249 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_fs/unix_at.rs` | 398 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_fs/unix_dir.rs` | 296 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_host_ext.rs` | 369 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_io_reason.rs` | 358 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/port_io_reason.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_log.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_log/threefish.rs` | 334 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_mock.rs` | 404 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_mock/codec_v3.rs` | 342 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_mock/codec_v3_io.rs` | 267 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_mock/fault.rs` | 335 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_mock/fs_double.rs` | 477 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_mock/host_impl.rs` | 196 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_mock/net_proc_double.rs` | 373 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_mock/replay_v3.rs` | 454 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_mock/wire.rs` | 354 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_net.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_net/error.rs` | 202 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_net/registry.rs` | 182 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_net_mock.rs` | 406 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_policy.rs` | 477 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/port_policy.zed`, `zed/selfhost/rt/port_policy_breaker.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_policy_retry.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/port_policy_hedge.zed`, `zed/selfhost/rt/port_policy_retry.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_policy_ring.rs` | 335 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/port_policy_ring.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_policy_route.rs` | 171 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/port_policy.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_proc.rs` | 301 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_proc/registry.rs` | 97 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_proc/types.rs` | 395 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_proc/unix_pipes.rs` | 290 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_proc/unix_proc.rs` | 269 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_std.rs` | 446 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/port_types.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/port_types.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/ports.rs` | 442 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/abi_ports.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pset.rs` | 208 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pset.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pvec.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pvec.zed`, `zed/selfhost/rt/pvec_node.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pvec/chunk_inplace.rs` | 255 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pvec/chunk_inplace.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pvec/chunk_ops.rs` | 457 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pvec/chunk_ops.zed`, `zed/selfhost/rt/pvec/chunk_ops_ext.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pvec/chunk_split.rs` | 388 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pvec/chunk_split.zed`, `zed/selfhost/rt/pvec/chunk_split_payload.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pvec/chunk_tree.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pvec/chunk_join.zed`, `zed/selfhost/rt/pvec/chunk_tree.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pvec_pop.rs` | 392 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pvec_pop.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/pvec_push.rs` | 441 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/pvec_pack.zed`, `zed/selfhost/rt/pvec_push.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/range.rs` | 301 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/range.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/reactive_dag.rs` | 27 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/reactive_dag.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/reactive_dag/engine.rs` | 490 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/reactive_dag.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/reactive_dag/memo.rs` | 314 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/reactive_dag.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/reactive_dag/model.rs` | 330 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/reactive_dag.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/reactive_dag/ops.rs` | 317 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/reactive_dag_eval.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/reactive_dag/tests_slots.rs` | 78 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/reactive_dag.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/reactive_dag/validate.rs` | 224 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/reactive_dag_validate.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/record.rs` | 272 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/heap.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/replay.rs` | 367 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/replay_merkle.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/replay/merkle.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/replay_merkle.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/replay_codec.rs` | 476 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/replay_err.rs` | 154 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/replay_ext.rs` | 387 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/replay_ext_rec.rs` | 234 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/replay_record.rs` | 412 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/resource.rs` | 434 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/resource.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/resource/drop_queue.rs` | 257 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/resource.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/resource/tracker.rs` | 279 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/resource.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/retained_port.rs` | 36 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/retained_port.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/retained_port/dom.rs` | 313 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/retained_port.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/retained_port/gpu.rs` | 307 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/retained_port.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/retained_port/handle_table.rs` | 135 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/retained_port.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/retained_port/planner.rs` | 388 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/retained_port.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/retained_port/pool.rs` | 329 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/retained_port.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/retained_port/pool_lru.rs` | 319 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/retained_port.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/retained_port/sql.rs` | 284 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/retained_port.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/retained_port/types.rs` | 384 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/retained_port_types.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/rope.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/rope.zed`, `zed/selfhost/rt/rope_split.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/rope_balance.rs` | 421 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/rope_balance.zed`, `zed/selfhost/rt/rope_carry.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/rope_ops.rs` | 141 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/rope_ops.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/rope_text.rs` | 158 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/rope_case.zed`, `zed/selfhost/rt/rope_case_tables.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/rt_compile_hook.rs` | 56 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/rt_state_ext.rs` | 414 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/driver/kernel_port_bridge_tables.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/seq.rs` | 359 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/seq_bounds.rs` | 322 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/seq_chunk.rs` | 305 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/seq_iter.rs` | 139 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/seq_ops.rs` | 230 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/seq_order.rs` | 361 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/seq_range.rs` | 317 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/seq_rev.rs` | 307 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/seq_slice.rs` | 418 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/seq_sort.rs` | 422 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/stack.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/stack_guard.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/store.rs` | 440 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/store/slots.rs` | 186 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/store/snap.rs` | 303 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/store_handshake.rs` | 264 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/store_schema.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/store_txn.rs` | 249 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/persist_store.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_chain.rs` | 434 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/tls_chain.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_chain/builder.rs` | 193 | `PARITY_COMPLETE_R8_01` | `zed/lib/net/tls13.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_chain/cov_tests.rs` | 903 | `PARITY_COMPLETE_R8_01` | `zed/lib/net/tls13.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_chain/cov_tests_ext.rs` | 173 | `PARITY_COMPLETE_R8_01` | `zed/lib/net/tls13.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_chain/der.rs` | 394 | `PARITY_COMPLETE_R8_01` | `zed/lib/net/tls13.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_chain/ext.rs` | 332 | `PARITY_COMPLETE_R8_01` | `zed/lib/net/tls13.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_chain/hostname.rs` | 127 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/tls_chain.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_chain/parse.rs` | 188 | `PARITY_COMPLETE_R8_01` | `zed/lib/net/tls13.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_chain/sig.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/lib/net/tls13.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_tcp.rs` | 340 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/tls_tcp.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_tcp/cov_tests.rs` | 749 | `PARITY_COMPLETE_R8_01` | `zed/lib/net/tls13.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_tcp/crypto.rs` | 368 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/tls_tcp.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_tcp/handshake.rs` | 311 | `PARITY_COMPLETE_R8_01` | `zed/lib/net/tls13.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_tcp/record.rs` | 241 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/tls_record.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_tcp/wire.rs` | 336 | `PARITY_COMPLETE_R8_01` | `zed/lib/net/tls13.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/tls_tcp/x25519.rs` | 233 | `PARITY_COMPLETE_R8_01` | `zed/lib/net/tls13.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/user_grammar_rt.rs` | 311 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/user_grammar_rt/binary.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/user_grammar_rt/bitfield.rs` | 207 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/user_grammar_rt/decode.rs` | 411 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/user_grammar_rt/parse.rs` | 332 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/user_grammar_rt/parse_step.rs` | 463 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/user_grammar_rt/print.rs` | 346 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs.rs` | 45 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/archive_bridge.rs` | 314 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/budget.rs` | 498 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/cache.rs` | 249 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/container.rs` | 413 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/deflate.rs` | 456 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/dir_view.rs` | 167 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/error.rs` | 177 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/fd_pool.rs` | 433 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/path.rs` | 106 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/slice.rs` | 285 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/tar_view.rs` | 380 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/zip_parse.rs` | 298 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/vfs/zip_view.rs` | 400 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/rt/vfs.zed` | `R8-01+R9-03/sealed` |
| `zed-rt` | `crates/zed-rt/src/wave2_cov_tests.rs` | 35 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/wavefront.rs` | 447 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/codegen/s2_core/wavefront.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/wavefront/hyperplane.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/wavefront/hyperplane_sort.rs` | 160 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/wavefront_grid.rs` | 454 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/wavefront_grid/geom.rs` | 388 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/wavefront_stencil.rs` | 258 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/objects.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/word.rs` | 447 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/word.zed`, `zed/selfhost/rt/word_atoms.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/word_cmp.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/word_cmp.zed`, `zed/selfhost/rt/word_cmp_leaf.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/word_cmp_key.rs` | 312 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/word_cmp_key.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/zset.rs` | 313 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/zset.zed`, `zed/selfhost/rt/zset_order.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/zset_altneu.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/zset.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/zset_float.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/zset.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/zset_float_forest.rs` | 245 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/zset.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/zset_ops.rs` | 288 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/zset_ops.zed` | `R8-01/sealed` |
| `zed-rt` | `crates/zed-rt/src/zset_trace.rs` | 413 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/rt/zset.zed` | `R8-01/sealed` |
| `zed-span` | `crates/zed-span/src/lib.rs` | 179 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/span/lib.zed`, `zed/selfhost/span/types.zed` | `R8-01/sealed` |
| `zed-span` | `crates/zed-span/src/line_index.rs` | 339 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/span/line_index.zed`, `zed/selfhost/span/utf8.zed` | `R8-01/sealed` |
| `zed-span` | `crates/zed-span/src/source.rs` | 224 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/span/source.zed`, `zed/selfhost/span/source_file.zed` | `R8-01/sealed` |
| `zed-span` | `crates/zed-span/src/tests.rs` | 327 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/span/tests.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/ast_walk.rs` | 347 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/ast_walk.zed`, `zed/selfhost/stage/p2_core/ast_util.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/bta.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/bta.zed`, `zed/selfhost/stage/bta/types.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/bta/digest.rs` | 326 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/bta/digest.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/bta/hints.rs` | 265 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/bta/hints.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/bta/reach.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/bta/reach.zed`, `zed/selfhost/stage/bta/reach_summary.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/bta/reach_par.rs` | 99 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/bta/reach_par.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/bta/reach_wire.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/bta/reach_wire.zed`, `zed/selfhost/stage/bta/reach_wire_ctrl.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/bta/shape.rs` | 295 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/bta/shape.zed`, `zed/selfhost/stage/bta/types.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/bta/staged.rs` | 255 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/bta/staged.zed`, `zed/selfhost/stage/tests/probe_bta.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/bta/subterm.rs` | 298 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/bta/subterm.zed`, `zed/selfhost/stage/tests/probe_bta.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/bta/trick.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/bta/trick.zed`, `zed/selfhost/stage/bta/types.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/bta/trick_domain.rs` | 205 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/bta/trick_domain.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/dag.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/core_arr.zed`, `zed/selfhost/stage/dag.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/dag_build.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/dag_build.zed`, `zed/selfhost/stage/dag_build_wire.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/dag_build_if.rs` | 347 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/dag_build_if.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/dag_cycle.rs` | 293 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/dag_cycle.zed`, `zed/selfhost/stage/tests_p2/probe_aot_p2.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/decides.rs` | 146 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/decides.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/decides/bridge.rs` | 449 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/decides/bridge.zed`, `zed/selfhost/stage/decides/bridge_lower.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/decides/kernel_exec.rs` | 319 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/decides/kernel_exec.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/decides/norm_chain.rs` | 344 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/decides/norm_chain.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/decides/norm_sort.rs` | 296 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/decides/norm_sort.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/decides/phase.rs` | 287 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/decides/phase.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/decides/registry.rs` | 446 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/decides/registry.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/decides/runner.rs` | 350 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/decides/runner.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/decides_wire.rs` | 310 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/decides_wire.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/decides_wire/register.rs` | 325 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/decides_wire/register.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/decides_wire_tests.rs` | 275 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/decides_wire.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/eval_cache.rs` | 330 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/eval_cache.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/eval_memo.rs` | 253 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/eval_memo.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/eval_ops.rs` | 462 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/eval_ops.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/eval_r1.rs` | 452 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/eval_r1.zed`, `zed/selfhost/stage/eval_r1_table.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/eval_r1_call.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/eval_r1_call.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/eval_r1_kernel.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/eval_r1_kernel.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/fact_wave.rs` | 457 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/fact_wave.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/fact_wave/cutoff.rs` | 462 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/fact_wave/cutoff.zed`, `zed/selfhost/stage/fact_wave/cutoff_cone.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/fact_wave/dag_wave.rs` | 403 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/fact_wave/dag_wave.zed`, `zed/selfhost/stage/fact_wave/dag_wave_guards.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/fact_wave/scc_linear.rs` | 219 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/fact_wave/scc_linear.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/fact_wave/solve.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/fact_wave/solve.zed`, `zed/selfhost/stage/fact_wave/solve_norm.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/grammar_mix.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/grammar_mix.zed`, `zed/selfhost/stage/grammar_mix/scc_heads.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/grammar_mix/digest.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/grammar_mix/digest.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/grammar_mix/lower.rs` | 421 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/grammar_mix/lower.zed`, `zed/selfhost/stage/grammar_mix/lower_lr.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/grammar_mix/lower_emit.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/grammar_mix/lower_emit.zed`, `zed/selfhost/stage/grammar_mix/types.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/grammar_mix/lower_scan.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/grammar_mix/lower_scan.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/grammar_mix/lower_scan_bin.rs` | 489 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/grammar_mix/lower_scan_bin.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/grammar_mix/lower_scan_leaf.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/grammar_mix/lower_scan_leaf.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/grammar_mix/lower_scan_loop.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/grammar_mix/lower_scan_loop.zed`, `zed/selfhost/stage/grammar_mix/lower_scan_lr.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/interleave.rs` | 170 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/interleave.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/interleave/cone_batch.rs` | 413 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/interleave/cone_batch.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/interleave/driver.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/interleave/driver.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/interleave/residual_query.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/interleave/residual_query.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/interleave/waiter.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/interleave/waiter.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/interleave/waiter_ops.rs` | 456 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/interleave/waiter_ops.zed`, `zed/selfhost/stage/interleave/waiter_ops_core.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/interval_set_pe.rs` | 467 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/core_const.zed`, `zed/selfhost/stage/interval_set_pe.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/interval_set_pe_rewrite.rs` | 172 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/interval_set_pe_rewrite.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/intrinsics_stage.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/intrinsics_stage.zed`, `zed/selfhost/stage/intrinsics_stage/scan.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/intrinsics_stage/clone_fn.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/intrinsics_stage/clone_fn.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/intrinsics_stage/clone_kind.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/intrinsics_stage/clone_kind.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/lib.rs` | 449 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/lib.zed`, `zed/selfhost/stage/p2_core/arr.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/memo.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/core_const.zed`, `zed/selfhost/stage/core_types.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/core_types.zed`, `zed/selfhost/stage/mix.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/dce.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/dce.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/dce_live.rs` | 381 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/dce_live.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/dce_par.rs` | 221 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/dce_par.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/engine.rs` | 403 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/engine.zed`, `zed/selfhost/stage/mix/types.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/env.rs` | 467 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/core_topo.zed`, `zed/selfhost/stage/core_topo_kahn.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/equiv.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/equiv.zed`, `zed/selfhost/stage/tests/probe_mix.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/equiv_domain.rs` | 382 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/equiv_domain.zed`, `zed/selfhost/stage/mix/equiv_sig.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/eval_cast_const.rs` | 267 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/eval_cast_const.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/eval_kernel.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/eval_kernel.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/eval_zir.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/eval_zir.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/local_hash.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/local_hash.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/prim_fold.rs` | 426 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/prim_fold.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/rewrite.rs` | 358 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/rewrite.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/rewrite_match.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/rewrite_match.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/spec_call.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/spec_call.zed`, `zed/selfhost/stage/mix/spec_call_emit.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/structured.rs` | 437 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/core_topo.zed`, `zed/selfhost/stage/mix/structured.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/structured_par.rs` | 450 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/structured_par.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/theta_unroll.rs` | 373 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/theta_unroll.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/mix/trick_emit.rs` | 476 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/mix/trick_emit.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/pe_barrier.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/pe_barrier.zed`, `zed/selfhost/stage/pe_barrier_ops.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/pipeline.rs` | 476 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/pipeline.zed`, `zed/selfhost/stage/tests_p2/probe_all.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/pipeline/queries.rs` | 331 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/pipeline/queries.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/pipeline/settle.rs` | 361 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/pipeline/settle.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/pipeline_pe.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/pipeline_pe.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/purity.rs` | 207 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/purity.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/reactive.rs` | 33 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/stage/reactive.zed`, `zed/selfhost/stage/tests/probe_reactive.zed` | `R8-01+R9-03/sealed` |
| `zed-stage` | `crates/zed-stage/src/reactive/cost.rs` | 466 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/stage/reactive/cost.zed` | `R8-01+R9-03/sealed` |
| `zed-stage` | `crates/zed-stage/src/reactive/effects.rs` | 104 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/stage/reactive/effects.zed` | `R8-01+R9-03/sealed` |
| `zed-stage` | `crates/zed-stage/src/reactive/hash.rs` | 123 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/stage/reactive/hash.zed` | `R8-01+R9-03/sealed` |
| `zed-stage` | `crates/zed-stage/src/reactive/lattice.rs` | 460 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/stage/reactive/lattice.zed`, `zed/selfhost/stage/reactive/lattice_ctrl.zed` | `R8-01+R9-03/sealed` |
| `zed-stage` | `crates/zed-stage/src/reactive/memo_plan.rs` | 223 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/stage/reactive/memo_plan.zed` | `R8-01+R9-03/sealed` |
| `zed-stage` | `crates/zed-stage/src/reactive/model.rs` | 455 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/stage/reactive/model.zed` | `R8-01+R9-03/sealed` |
| `zed-stage` | `crates/zed-stage/src/reactive/planner.rs` | 467 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/stage/reactive/planner.zed`, `zed/selfhost/stage/tests/probe_reactive.zed` | `R8-01+R9-03/sealed` |
| `zed-stage` | `crates/zed-stage/src/reactive/seed.rs` | 314 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/stage/reactive/seed.zed` | `R8-01+R9-03/sealed` |
| `zed-stage` | `crates/zed-stage/src/reactive/tests_effects.rs` | 43 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/stage/reactive/tests_effects.zed` | `R8-01+R9-03/sealed` |
| `zed-stage` | `crates/zed-stage/src/rec_effects.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rec_effects.zed`, `zed/selfhost/stage/tests_p2/probe_rec_intr_decides.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rec_effects_affine.rs` | 225 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rec_effects_affine.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rec_effects_ast.rs` | 422 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rec_effects_ast.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rec_effects_ast_scan.rs` | 440 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rec_effects_ast_scan.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rec_effects_cert.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rec_effects_cert.zed`, `zed/selfhost/stage/rec_effects_cert_sccs.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rec_effects_guards.rs` | 428 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rec_effects_guards.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rec_effects_proof.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rec_effects_proof.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rec_effects_pub.rs` | 449 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rec_effects_pub.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rec_effects_pub/zir_reverify.rs` | 149 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rec_effects_pub/zir_reverify.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rec_effects_witness.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rec_effects_witness.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/residual.rs` | 266 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/residual.zed`, `zed/selfhost/stage/tests_p2/probe_eval_residual_spec.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/residual_fold.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/residual_fold.zed`, `zed/selfhost/stage/residual_fold_eval.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/residual_nodes.rs` | 413 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/residual_nodes.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/residual_regions.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/residual_regions.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/residual_rewrite.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/residual_meta.zed`, `zed/selfhost/stage/residual_rewrite.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/residual_topo.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/residual_topo.zed`, `zed/selfhost/stage/residual_topo_kahn.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rt_compile.rs` | 35 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rt_compile.zed`, `zed/selfhost/stage/tests/probe_rt_compile.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rt_compile/admit.rs` | 382 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rt_compile/admit.zed`, `zed/selfhost/stage/rt_compile/admit_hash.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rt_compile/admit_facts.rs` | 202 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rt_compile/admit_facts.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rt_compile/cache.rs` | 466 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rt_compile/cache.zed`, `zed/selfhost/stage/rt_compile/cache_buckets.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rt_compile/futamura.rs` | 293 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rt_compile/futamura.zed`, `zed/selfhost/stage/tests/probe_rt_compile.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rt_compile/policy.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rt_compile/policy.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/rt_compile/project.rs` | 415 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/rt_compile/project.zed`, `zed/selfhost/stage/tests/probe_rt_compile.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec/const_eval.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec/const_eval.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec/crypto.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec/crypto.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec/engine.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec/engine.zed`, `zed/selfhost/stage/spec/engine_types.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec/eval.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec/eval.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec/eval_call.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec/eval_call.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec/eval_ctrl.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec/eval_ctrl.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec/eval_facts.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec/eval_facts.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec/mask.rs` | 452 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec/mask.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec/mask_flow.rs` | 171 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec/mask_flow.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec/solve.rs` | 394 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec/solve.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/emit.rs` | 440 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/emit_res.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/emit_copy.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/emit_copy.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/emit_tests.rs` | 409 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/emit_res.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/fold.rs` | 407 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/fold.zed`, `zed/selfhost/stage/spec_dedup/fold_regions_ops.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/fold_driver.rs` | 359 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/fold_driver.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/fold_else.rs` | 262 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/fold_else.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/fold_ops.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/fold_ops.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/fold_regions.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/fold_regions.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/hash.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/hash.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/hash_plan.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/hash_plan.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/meta.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/meta.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/rec_cert.rs` | 425 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/rec_cert.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/rec_cert_proj.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/rec_cert_proj.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/spec_dedup/rec_cert_tests.rs` | 80 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/spec_dedup/rec_cert.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/stage_guard.rs` | 473 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/stage_guard.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/tree_shake.rs` | 389 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/core_types.zed`, `zed/selfhost/stage/spec_dedup/shake.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/unit_env.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/unit_env.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/unit_env_prune.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/unit_env_prune.zed`, `zed/selfhost/stage/unit_env_prune_ast.zed` | `R8-01/sealed` |
| `zed-stage` | `crates/zed-stage/src/wave2_cov_tests.rs` | 165 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/stage/lib.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast/decl.rs` | 356 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/deps/ast_decl.zed`, `zed/selfhost/resolve/deps/ast_ops.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast/dot_assign.rs` | 361 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/deps/ast_decl.zed`, `zed/selfhost/syntax/ast/dot_assign.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast/expr.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/deps/ast_expr.zed`, `zed/selfhost/resolve/deps/ast_ops.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast/gen.rs` | 352 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/deps/ast_stmt.zed`, `zed/selfhost/resolve/deps/str_decode.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast/gen_dot.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/ast/gen_dot.zed`, `zed/selfhost/syntax/ast/gen_dot_expr.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast/gen_walk.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/ast/gen_walk.zed`, `zed/selfhost/syntax/ast/gen_walk_record.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast/gen_walk_expr.rs` | 226 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/ast/gen_walk_expr.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast/mod.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/ast.zed`, `zed/selfhost/syntax/ast/ids.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast/remap.rs` | 79 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/ast/remap.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast/spec_meta.rs` | 204 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/deps/ast_decl.zed`, `zed/selfhost/syntax/ast/spec_meta.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast/ty_pat.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/deps/ast_ops.zed`, `zed/selfhost/resolve/deps/ast_stmt.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast_eq.rs` | 289 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/ast_eq.zed`, `zed/selfhost/syntax/ast_eq/ctx.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast_eq/decl.rs` | 427 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/ast_eq/decl.zed`, `zed/selfhost/syntax/ast_eq/decl_push.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast_eq/decl_spec.rs` | 224 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/ast_eq/decl_spec.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast_eq/expr.rs` | 339 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/ast_eq/expr.zed`, `zed/selfhost/syntax/ast_eq/expr_push.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast_eq/expr_ctrl.rs` | 191 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/ast_eq/expr_ctrl.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast_eq/stmt.rs` | 216 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/ast_eq/stmt.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/ast_eq/ty_pat.rs` | 394 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/ast_eq/ty_pat.zed`, `zed/selfhost/syntax/ast_eq/ty_pat_side.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/compat.rs` | 151 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/compat.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/corpus.rs` | 414 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/corpus.zed`, `zed/selfhost/syntax/tests/four_way_corpus.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/diag.rs` | 286 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/diag.zed`, `zed/selfhost/syntax/tests/four_way_diag.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/diag_convert.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/diag_convert.zed`, `zed/selfhost/syntax/diag_convert_lex.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/diag_dot_assign.rs` | 322 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/diag_dot_assign.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/error.rs` | 423 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/error.zed`, `zed/selfhost/syntax/error_payload.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/canon.rs` | 475 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/canon.zed`, `zed/selfhost/syntax/format/canon_core.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/canon_decl.rs` | 457 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/canon_decl.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/canon_dot_assign.rs` | 408 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/canon_dot_assign.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/canon_error.rs` | 70 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/canon_error.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/canon_expr.rs` | 471 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/canon_expr.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/canon_expr_ext.rs` | 458 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/canon_expr_ext.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/canon_items.rs` | 441 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/canon_items.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/canon_pat.rs` | 204 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/canon_pat.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/canon_trivia.rs` | 352 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/canon_anchors.zed`, `zed/selfhost/syntax/format/canon_trivia.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/canon_ty_pat.rs` | 478 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/canon_ty_pat.zed`, `zed/selfhost/syntax/format/ty_helpers.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/comment_reflow.rs` | 480 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/comment_reflow.zed`, `zed/selfhost/syntax/format/comment_reflow_cursor.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/comment_reflow_parse.rs` | 461 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/comment_reflow_parse.zed`, `zed/selfhost/syntax/format/comment_reflow_pred.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/comment_reflow_wrap.rs` | 481 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/comment_reflow_spans.zed`, `zed/selfhost/syntax/format/comment_reflow_wrap.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/decl.rs` | 384 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/decl.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/decl_spec.rs` | 412 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/canon_decl_spec.zed`, `zed/selfhost/syntax/format/decl_spec.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/doc.rs` | 496 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/doc.zed`, `zed/selfhost/syntax/format/doc_render.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/dot_assign.rs` | 423 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/dot_assign.zed`, `zed/selfhost/syntax/format/options.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/expr.rs` | 492 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/expr.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/gen.rs` | 147 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/gen.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/mod.rs` | 422 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format.zed`, `zed/selfhost/syntax/format/fmt_core.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/prec.rs` | 438 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/prec.zed`, `zed/selfhost/syntax/format/prec_lead.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/remap.rs` | 135 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/remap.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/trivia.rs` | 305 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/trivia.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/format/ty_pat.rs` | 483 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/format/ty_pat.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/lexer/literal.rs` | 477 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/lexer/literal.zed`, `zed/selfhost/syntax/lexer/literal_string.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/lexer/mod.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/lexer.zed`, `zed/selfhost/syntax/lexer/scan.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/lexer/nfc.rs` | 284 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/lexer/nfc.zed`, `zed/selfhost/syntax/lexer/nfc_lookup.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/lexer/nfc_tables.rs` | 364 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/lexer/nfc_tables.zed`, `zed/selfhost/syntax/lexer/nfc_tables_comp.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/lexer/string_decode.rs` | 337 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/resolve/deps/str_decode.zed`, `zed/selfhost/syntax/lexer/string_decode.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/lexer/string_rules.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/lexer/string_holes.zed`, `zed/selfhost/syntax/lexer/string_holes_bytes.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/lib.rs` | 65 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/tests/bench.zed`, `zed/selfhost/syntax/tests/checksum.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/decl.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/decl.zed`, `zed/selfhost/syntax/parser/decl_items.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/decl_spec.rs` | 278 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/decl_spec.zed`, `zed/selfhost/syntax/parser/decl_spec_interface.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/display.rs` | 377 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/display.zed`, `zed/selfhost/syntax/parser/display_items.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/display_lookahead.rs` | 194 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/display_lookahead.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/dot_bind.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/dot_bind.zed`, `zed/selfhost/syntax/parser/dot_bind_look.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/dot_destruct.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/dot_destruct.zed`, `zed/selfhost/syntax/parser/dot_destruct_init.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/expr.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/core_ops.zed`, `zed/selfhost/syntax/parser/expr.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/expr_postfix.rs` | 363 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/expr_postfix.zed`, `zed/selfhost/syntax/parser/expr_postfix_bool.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/expr_primary.rs` | 412 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/expr_primary.zed`, `zed/selfhost/syntax/parser/expr_primary_ctl.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/gen.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/gen.zed`, `zed/selfhost/syntax/parser/gen_index.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/grammar_block.rs` | 240 | `POST_R8_SEALED_PORT_NOW` | `zed/selfhost/syntax/parser/grammar_block.zed` | `R8-01+R9-03/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/if_expr.rs` | 228 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/if_expr.zed`, `zed/selfhost/syntax/parser/if_expr_block.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/mod.rs` | 461 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser.zed`, `zed/selfhost/syntax/parser/core.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/param_arg.rs` | 270 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/param_arg.zed`, `zed/selfhost/syntax/parser/param_arg_call.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/pat.rs` | 325 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/pat.zed`, `zed/selfhost/syntax/parser/pat_items.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/recover.rs` | 175 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/recover.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/remap.rs` | 391 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/remap.zed`, `zed/selfhost/syntax/parser/remap_out.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/stmt.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/stmt.zed`, `zed/selfhost/syntax/parser/stmt_annot.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/ty.rs` | 460 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/ty.zed`, `zed/selfhost/syntax/parser/ty_arrow.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/ty_ext.rs` | 174 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/ty_ext.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/parser/ty_range.rs` | 284 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/parser/ty_range.zed`, `zed/selfhost/syntax/parser/ty_range_bounds.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/peg/compile.rs` | 408 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/peg/compile.zed`, `zed/selfhost/syntax/peg/compile_escape.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/peg/engine.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/peg/engine.zed`, `zed/selfhost/syntax/peg/engine_state.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/peg/memo.rs` | 173 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/peg/memo.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/peg/mod.rs` | 207 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/peg.zed`, `zed/selfhost/syntax/peg/types.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/peg/parse.rs` | 384 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/peg/parse.zed`, `zed/selfhost/syntax/peg/parse_cursor.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/peg/tree.rs` | 159 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/peg/tree.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/peg/verify.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/peg/rule_index.zed`, `zed/selfhost/syntax/peg/verify.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/peg/verify_expr.rs` | 252 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/peg/verify_expr.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/token.rs` | 393 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/token.zed`, `zed/selfhost/syntax/token_eq.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar.rs` | 152 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/tests/bench_user_grammar.zed`, `zed/selfhost/syntax/tests/four_way_user_grammar.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/binary.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/tests/four_way_ug_binary.zed`, `zed/selfhost/syntax/user_grammar/binary.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/binary_bits.rs` | 311 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/binary_bits.zed`, `zed/selfhost/syntax/user_grammar/binary_scalar.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/binary_encode.rs` | 403 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/binary_encode.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/binary_validate.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/binary_validate.zed`, `zed/selfhost/syntax/user_grammar/binary_validate_fast.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/charset.rs` | 197 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/charset.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/compile.rs` | 349 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/compile.zed`, `zed/selfhost/syntax/user_grammar/compile_types.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/compile_binary.rs` | 332 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/compile_binary.zed`, `zed/selfhost/syntax/user_grammar/compile_binary_pure.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/compile_lower.rs` | 305 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/compile_lower.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/engine.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/tests/four_way_ug_text.zed`, `zed/selfhost/syntax/user_grammar/engine.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/engine_leaf.rs` | 287 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/engine_doc.zed`, `zed/selfhost/syntax/user_grammar/engine_leaf.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/engine_memo.rs` | 191 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/engine_memo.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/engine_recover.rs` | 109 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/engine_recover.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/engine_resume.rs` | 385 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/engine_resume.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/error.rs` | 277 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/tests/user_grammar_probe_fmt.zed`, `zed/selfhost/syntax/user_grammar/error.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/ir.rs` | 398 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/ir.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/memo.rs` | 249 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/memo.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/parse_facets.rs` | 277 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/parse_cursor.zed`, `zed/selfhost/syntax/user_grammar/parse_facets.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/parse_spec.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/tests/four_way_ug_parse.zed`, `zed/selfhost/syntax/user_grammar/parse_spec.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/print.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/tests/four_way_ug_print.zed`, `zed/selfhost/syntax/user_grammar/float_fmt.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/value.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/float_ieee.zed`, `zed/selfhost/syntax/user_grammar/value.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/verify.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/verify.zed`, `zed/selfhost/syntax/user_grammar/verify_mode.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/verify_binary.rs` | 461 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/verify_binary.zed`, `zed/selfhost/syntax/user_grammar/verify_binary_facets.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/verify_binary_width.rs` | 384 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/verify_binary_width.zed`, `zed/selfhost/syntax/user_grammar/verify_invert.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/verify_disjoint.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/verify_disjoint.zed`, `zed/selfhost/syntax/user_grammar/verify_disjoint_ctx.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/verify_disjoint_lr.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/verify_disjoint_lr.zed`, `zed/selfhost/syntax/user_grammar/verify_disjoint_lr_ext.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/verify_lr.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/verify_lr.zed`, `zed/selfhost/syntax/user_grammar/verify_lr_ext.zed` | `R8-01/sealed` |
| `zed-syntax` | `crates/zed-syntax/src/user_grammar/verify_sets.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/syntax/user_grammar/verify_continue.zed`, `zed/selfhost/syntax/user_grammar/verify_first.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/arena.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/arena.zed`, `zed/selfhost/types/arena_ctors.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/arena_ops.rs` | 466 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/arena_inter_acc.zed`, `zed/selfhost/types/arena_ops.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/arena_repr.rs` | 376 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/arena_ctors.zed`, `zed/selfhost/types/arena_ops.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/atoms.rs` | 260 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/atoms.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/carrier.rs` | 437 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/carrier.zed`, `zed/selfhost/types/carrier_iter.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/coll_lookup.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/coll/lookup_helpers.zed`, `zed/selfhost/types/coll_lookup.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/coll_rules.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/arena_finite.zed`, `zed/selfhost/types/arena_mu_hooks.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/dnf.rs` | 244 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/dnf.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/dnf_atom.rs` | 408 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/dnf/payload_expr.zed`, `zed/selfhost/types/dnf_atom.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/dnf_compound.rs` | 280 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/dnf_compound.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/dnf_eval.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/dnf/eval_leaf.zed`, `zed/selfhost/types/dnf_eval.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/dnf_scalar.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/dnf/domain_parts.zed`, `zed/selfhost/types/dnf/scalar_float.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/empty.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/empty.zed`, `zed/selfhost/types/empty/dnf_step.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/empty_coll.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/empty/coll_len.zed`, `zed/selfhost/types/empty/coll_len_ge2.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/empty_fast.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/empty/fast_classify.zed`, `zed/selfhost/types/empty/fast_cover.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/empty_fn.rs` | 442 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/empty/fn_goals.zed`, `zed/selfhost/types/empty/states.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/empty_fn_fast.rs` | 220 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/empty_fn_fast.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/empty_fn_multi.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/empty/fn_goals.zed`, `zed/selfhost/types/empty/states.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/empty_map.rs` | 370 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/empty_map.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/empty_mu.rs` | 335 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/empty/coind.zed`, `zed/selfhost/types/empty/coind_key.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/empty_mu_steps.rs` | 452 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/empty/hyp_index.zed`, `zed/selfhost/types/empty_mu_steps.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/empty_record.rs` | 248 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/empty_record.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/empty_set.rs` | 400 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/empty/range_clause.zed`, `zed/selfhost/types/empty_set.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/empty_tuple.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/empty/states.zed`, `zed/selfhost/types/empty/tuple_helpers.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/error.rs` | 175 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/error.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/facet.rs` | 400 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/facet.zed`, `zed/selfhost/types/facet/arg.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/facet/defs.rs` | 256 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/facet/defs.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/facet/error.rs` | 126 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/facet/error.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/facet/lattice.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/facet/error.zed`, `zed/selfhost/types/facet/lattice.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/facet/prelude.rs` | 323 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/facet/prelude.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/facet/prelude_facts.rs` | 316 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/facet/prelude_facts.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/facet/registry.rs` | 410 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/facet/facet_set.zed`, `zed/selfhost/types/facet/facet_set_types.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/float_domain.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/core_rt/flt2dec.zed`, `zed/selfhost/types/float_domain.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/int_set.rs` | 239 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/int_set.zed`, `zed/selfhost/types/int_set_diff.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/int_set_cong.rs` | 465 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/int_set_cong.zed`, `zed/selfhost/types/int_set_cong_parts.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/int_set_cover.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/int_set_cover.zed`, `zed/selfhost/types/int_set_cover_sweep.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/int_set_index.rs` | 423 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/int_set_cover_sweep.zed`, `zed/selfhost/types/int_set_index.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/interval_set.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/interval_set.zed`, `zed/selfhost/types/interval_set_arena.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/lib.rs` | 132 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/lib.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/mu.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/arena_mu_hooks.zed`, `zed/selfhost/types/arena_mu_unfold.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/mu_analysis.rs` | 426 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/mu/analysis_polarity.zed`, `zed/selfhost/types/mu/analysis_scc.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/mu_check.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/arena_mu_hooks.zed`, `zed/selfhost/types/mu/check_graph.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/mu_group.rs` | 330 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/mu/group_graph.zed`, `zed/selfhost/types/mu/group_scc.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/mu_subst.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/arena_mu_unfold.zed`, `zed/selfhost/types/mu/subst_steps.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/print.rs` | 438 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/print.zed`, `zed/selfhost/types/print/build.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/print_doc.rs` | 316 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/print/domain_fmt.zed`, `zed/selfhost/types/print_doc.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/print_mu.rs` | 170 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/print_mu.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/print_sort.rs` | 250 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/print/doc_cmp.zed`, `zed/selfhost/types/print_sort.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/print_tydoc.rs` | 269 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/print/tydoc_ops.zed`, `zed/selfhost/types/print/tydoc_pool.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/quant.rs` | 102 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/quant.zed`, `zed/selfhost/types/quant/error.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/quant/elem.rs` | 355 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/quant/elem.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/quant/fixed.rs` | 368 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/quant/fixed.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/quant/scale.rs` | 242 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/quant/scale.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/quant/spec.rs` | 340 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/quant/spec.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/record.rs` | 231 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/arena_node.zed`, `zed/selfhost/types/arena_ops_inter.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/record_ops.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/record_ops.zed`, `zed/selfhost/types/record_ops_fields.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/subtype.rs` | 270 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/subtype.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/union.rs` | 482 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/tests/solver_probe.zed`, `zed/selfhost/types/union.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/union_project.rs` | 264 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/union_project.zed`, `zed/selfhost/types/value_stack.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/union_tracker.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/union/tracker_lit_or.zed`, `zed/selfhost/types/union/tracker_state.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/union_tracker_cover.rs` | 340 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/union/cover_find.zed`, `zed/selfhost/types/union_tracker_cover.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/union_tracker_fast.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/union/fast_atoms.zed`, `zed/selfhost/types/union/fast_float.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/union_tracker_spans.rs` | 437 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/union/spans_int.zed`, `zed/selfhost/types/union_tracker_spans.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/union_witness.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/union/witness_data.zed`, `zed/selfhost/types/union_witness.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/union_witness_compound.rs` | 380 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/union/witness_cands.zed`, `zed/selfhost/types/union_witness_compound.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/union_witness_scalar.rs` | 291 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/union_witness_scalar.zed` | `R8-01/sealed` |
| `zed-types` | `crates/zed-types/src/union_witness_synth.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/types/union/witness_synth_types.zed`, `zed/selfhost/types/union_witness_synth.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/bilinear.rs` | 452 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/bilinear.zed`, `zed/selfhost/verify/bilinear/accum.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/bilinear/codec.rs` | 137 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/bilinear/codec.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cert.rs` | 301 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cert.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cert_codec.rs` | 245 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cert_codec.zed`, `zed/selfhost/verify/cert_codec_enc.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cert_decode.rs` | 206 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cert_decode.zed`, `zed/selfhost/verify/cert_decode_linear.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cert_error.rs` | 127 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cert_error.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cert_replay.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cert_replay.zed`, `zed/selfhost/verify/cert_replay_trace.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cert_replay_err.rs` | 99 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cert_replay_error.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cert_validate.rs` | 107 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cert.zed`, `zed/selfhost/verify/cert_validate.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/codec.rs` | 194 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/codec.zed`, `zed/selfhost/verify/codec_int.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cost_cert.rs` | 202 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cost_cert.zed`, `zed/selfhost/verify/cost_cert/types.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cost_cert/algebra.rs` | 229 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cost_cert/algebra.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cost_cert/codec.rs` | 385 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cost_cert/codec.zed`, `zed/selfhost/verify/cost_cert/codec_dec_expr.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cost_cert/dominance.rs` | 460 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cost_cert/dominance.zed`, `zed/selfhost/verify/cost_cert/dominance_mono.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cost_cert/expr.rs` | 391 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cost_cert/expr.zed`, `zed/selfhost/verify/cost_cert/expr_mono.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/cost_cert/verify.rs` | 179 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/cost_cert/verify.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge.rs` | 41 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/engine.rs` | 265 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/engine.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/eval.rs` | 222 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/eval.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/expr_util.rs` | 404 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/expr_domain.zed`, `zed/selfhost/verify/discharge/expr_eq.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/lattice.rs` | 318 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/lattice.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/rung1.rs` | 253 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/expr_mat.zed`, `zed/selfhost/verify/discharge/rung1.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/rung2.rs` | 421 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/rung2.zed`, `zed/selfhost/verify/discharge/rung2_decide.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/rung2_norm.rs` | 438 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/rung2_norm.zed`, `zed/selfhost/verify/discharge/rung2_norm_decide.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/rung2_poly.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/poly_core.zed`, `zed/selfhost/verify/discharge/poly_norm.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/rung3.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/rung3.zed`, `zed/selfhost/verify/discharge/rung3_ac.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/rung4_5.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/rung4_5.zed`, `zed/selfhost/verify/discharge/rung4_subgoals.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/rung5.rs` | 349 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/rung5.zed`, `zed/selfhost/verify/discharge/rung5_dl.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/rung6_9.rs` | 308 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/rung6_9.zed`, `zed/selfhost/verify/discharge/rung7_sampling.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/rung7_shrink.rs` | 329 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/rung7_shrink.zed`, `zed/selfhost/verify/discharge/rung7_shrink_col.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/stirling.rs` | 265 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/stirling.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/types.rs` | 450 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/types.zed`, `zed/selfhost/verify/discharge/types_ops.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/discharge/verdict.rs` | 161 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/verdict.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/domain_fact.rs` | 400 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/domain_fact.zed`, `zed/selfhost/verify/domain_fact_checks.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/domain_fact_problems.rs` | 326 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/domain_fact_bounds.zed`, `zed/selfhost/verify/domain_fact_problems.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify.rs` | 68 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify.zed`, `zed/selfhost/verify/egraph_verify/term.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/analysis.rs` | 399 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/analysis.zed`, `zed/selfhost/verify/egraph_verify/analysis_sorts.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/codec.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/codec.zed`, `zed/selfhost/verify/egraph_verify/trace_bind_facts.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/custom_rules.rs` | 275 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/custom_rules.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/decode.rs` | 370 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/decode.zed`, `zed/selfhost/verify/egraph_verify/decode_node.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/error.rs` | 294 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/error.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/eval.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/eval.zed`, `zed/selfhost/verify/egraph_verify/eval_ac.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/policy.rs` | 158 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/policy.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/replay.rs` | 344 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/replay.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/rules.rs` | 482 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/rules.zed`, `zed/selfhost/verify/egraph_verify/rules_match.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/term.rs` | 357 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/term.zed`, `zed/selfhost/verify/egraph_verify/term_ops.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/trace_bind.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/trace_bind.zed`, `zed/selfhost/verify/egraph_verify/trace_bind_lower.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/trace_preserve.rs` | 278 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/flat_ac.zed`, `zed/selfhost/verify/egraph_verify/trace_preserve.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/types.rs` | 278 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/cert_build.zed`, `zed/selfhost/verify/egraph_verify/types.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/egraph_verify/uf.rs` | 371 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/egraph_verify/sort_uf.zed`, `zed/selfhost/verify/egraph_verify/uf.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/farkas.rs` | 326 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/farkas.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fptaylor.rs` | 447 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fptaylor.zed`, `zed/selfhost/verify/fptaylor/format.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fptaylor/cert.rs` | 450 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fptaylor/cert.zed`, `zed/selfhost/verify/fptaylor/cert_dec.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fptaylor/dyadic.rs` | 352 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fptaylor/dyadic.zed`, `zed/selfhost/verify/fptaylor/dyadic_base.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fptaylor/dyadic_iv.rs` | 300 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fptaylor/dyadic_iv.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fptaylor/elem.rs` | 371 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fptaylor/elem.zed`, `zed/selfhost/verify/fptaylor/elem_trig.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fptaylor/fixed.rs` | 350 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fptaylor/fixed.zed`, `zed/selfhost/verify/fptaylor/fixed_base.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fptaylor/interval.rs` | 324 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fptaylor/interval.zed`, `zed/selfhost/verify/fptaylor/interval_base.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fptaylor/taylor.rs` | 389 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fptaylor/taylor.zed`, `zed/selfhost/verify/fptaylor/taylor_check.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fptaylor/taylor_ops.rs` | 230 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fptaylor/taylor_ops.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check.zed`, `zed/selfhost/verify/fuse_check/error.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/analyze.rs` | 459 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/analyze.zed`, `zed/selfhost/verify/fuse_check/analyze_types.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/analyze_high.rs` | 214 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/analyze_high.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/analyze_loop.rs` | 340 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/analyze_loop.zed`, `zed/selfhost/verify/fuse_check/analyze_loop_uses.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/audit.rs` | 432 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/audit.zed`, `zed/selfhost/verify/fuse_check/audit_alias.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/audit_hash.rs` | 307 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/audit_hash.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/audit_iso.rs` | 384 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/audit_iso.zed`, `zed/selfhost/verify/fuse_check/audit_iso_base.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/compact.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/compact.zed`, `zed/selfhost/verify/fuse_check/compact_emit.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/emit.rs` | 373 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/emit_core.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/emit_stages.rs` | 395 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/emit_stages.zed`, `zed/selfhost/verify/fuse_check/emit_stages_base.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/emit_stages_ext.rs` | 296 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/emit_stages_ext.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/emit_terminal.rs` | 259 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/emit_terminal.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/error.rs` | 203 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/error.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/guards.rs` | 318 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/guards.zed`, `zed/selfhost/verify/fuse_check/guards_base.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/guards_algebra.rs` | 322 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/guards_algebra.zed`, `zed/selfhost/verify/fuse_check/guards_monoid.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/index.rs` | 390 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/index.zed`, `zed/selfhost/verify/fuse_check/index_base.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/inliner.rs` | 394 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/inliner.zed`, `zed/selfhost/verify/fuse_check/inliner_clone.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/prune.rs` | 250 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/prune.zed`, `zed/selfhost/verify/fuse_check/prune_uses.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/purity_cache.rs` | 363 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/purity_cache.zed`, `zed/selfhost/verify/fuse_check/purity_prim.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/replay.rs` | 214 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/replay.zed`, `zed/selfhost/verify/fuse_check/replay_base.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/replay_high.rs` | 391 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/replay_high.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/replay_horiz.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/replay_horiz.zed`, `zed/selfhost/verify/fuse_check/replay_horiz_emit.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/replay_vert.rs` | 415 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/replay_vert.zed`, `zed/selfhost/verify/fuse_check/replay_vert_chain.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/roles.rs` | 402 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/roles.zed`, `zed/selfhost/verify/fuse_check/roles_appender.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/roles_ext.rs` | 244 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/roles_ext.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/fuse_check/unique_alias.rs` | 451 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/fuse_check/unique_alias.zed`, `zed/selfhost/verify/fuse_check/unique_alias_check.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay.rs` | 440 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay.zed`, `zed/selfhost/verify/law_replay/dispatch.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/btree_seq.rs` | 400 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/btree_seq.zed`, `zed/selfhost/verify/law_replay/btree_seq_ops.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/clone.rs` | 413 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/clone.zed`, `zed/selfhost/verify/law_replay/clone_ctx.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/compact.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/compact.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/error.rs` | 230 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/error.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_a1.rs` | 405 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_a1.zed`, `zed/selfhost/verify/law_replay/group_a1_fam.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_a2.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_a2.zed`, `zed/selfhost/verify/law_replay/group_a2_ext.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_b1.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_b1.zed`, `zed/selfhost/verify/law_replay/group_b1_fold.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_b1_scan.rs` | 195 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_b1_scan.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_b2.rs` | 211 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_b2.zed`, `zed/selfhost/verify/law_replay/group_b2_prune.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_c1.rs` | 368 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_c1.zed`, `zed/selfhost/verify/law_replay/group_c1_fusion.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_c2.rs` | 298 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_c2.zed`, `zed/selfhost/verify/law_replay/group_c2_peel.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_c3.rs` | 373 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_c3.zed`, `zed/selfhost/verify/law_replay/group_c3_commute.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_d1.rs` | 425 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_d1.zed`, `zed/selfhost/verify/law_replay/group_d1_discard.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_d1b.rs` | 172 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_d1b.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_d2.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_d2.zed`, `zed/selfhost/verify/law_replay/group_d2_port.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_d3.rs` | 482 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_d3.zed`, `zed/selfhost/verify/law_replay/group_d3_group.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/group_d4.rs` | 418 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/group_d4.zed`, `zed/selfhost/verify/law_replay/group_d4_ext.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/guards.rs` | 407 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/guards.zed`, `zed/selfhost/verify/law_replay/guards_bounds.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/incremental.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/incremental.zed`, `zed/selfhost/verify/law_replay/incremental_state.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/incremental_commit.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/incremental_commit.zed`, `zed/selfhost/verify/law_replay/incremental_commit_eligible.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/incremental_edits.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/incremental_edits.zed`, `zed/selfhost/verify/law_replay/incremental_edits_ops.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/incremental_extract.rs` | 400 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/incremental_extract.zed`, `zed/selfhost/verify/law_replay/incremental_extract_keypaths.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/incremental_hash.rs` | 313 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/incremental_hash.zed`, `zed/selfhost/verify/law_replay/incremental_hash_region.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/incremental_validate.rs` | 319 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/incremental_validate.zed`, `zed/selfhost/verify/law_replay/incremental_validate_ops.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/index.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/index.zed`, `zed/selfhost/verify/law_replay/index_batch.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/monoid.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/monoid.zed`, `zed/selfhost/verify/law_replay/monoid_port.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/purity_cache.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/purity_cache.zed`, `zed/selfhost/verify/law_replay/purity_classify.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/r3_cov_domain_tests.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/r3_cov_domain_tests.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/r3_cov_inc2_tests.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/r3_cov_inc2_tests.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/r3_cov_inc3_tests.rs` | 470 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/r3_cov_inc3_tests.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/r3_cov_inc4_tests.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/r3_cov_inc4_tests.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/r3_cov_inc_tests.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/r3_cov_inc_helpers.zed`, `zed/selfhost/verify/law_replay/r3_cov_inc_remap.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/r3_cov_laws2_tests.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/r3_cov_laws2_tests.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/r3_cov_laws3_tests.rs` | 457 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/r3_cov_laws3_tests.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/r3_cov_laws4_tests.rs` | 466 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/r3_cov_laws4_tests.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/r3_cov_laws5_tests.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/r3_cov_laws5_tests.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/r3_cov_laws6_tests.rs` | 347 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/r3_cov_laws6_tests.zed`, `zed/selfhost/verify/law_replay/r3_cov_laws_helpers.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/r3_cov_laws7_tests.rs` | 322 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/r3_cov_laws7_tests.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/law_replay/r3_cov_laws_tests.rs` | 416 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/law_replay/r3_cov_laws_tests.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/lib.rs` | 313 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/grade.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/linear.rs` | 238 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/linear.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/par_fork_verify.rs` | 375 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/par_fork_verify.zed`, `zed/selfhost/verify/par_fork_verify/types.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/par_fork_verify/crypto.rs` | 381 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/par_fork_verify/crypto.zed`, `zed/selfhost/verify/par_fork_verify/crypto_taint.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/par_fork_verify/spec.rs` | 408 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/par_fork_verify/spec.zed`, `zed/selfhost/verify/par_fork_verify/spec_primitives.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel.rs` | 54 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel.zed`, `zed/selfhost/verify/proof_kernel/context.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/check.rs` | 390 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/check.zed`, `zed/selfhost/verify/proof_kernel/check_state.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/check_rules.rs` | 283 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/check_rules.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/codec.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/codec.zed`, `zed/selfhost/verify/proof_kernel/codec_write.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/context.rs` | 295 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/context.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/decode.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/decode.zed`, `zed/selfhost/verify/proof_kernel/decode_leaves.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/decode_expr.rs` | 284 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/decode_domains.zed`, `zed/selfhost/verify/proof_kernel/decode_expr.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/error.rs` | 183 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/discharge/rung8_err.zed`, `zed/selfhost/verify/proof_kernel/error.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/eval.rs` | 442 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/eval.zed`, `zed/selfhost/verify/proof_kernel/eval_exhaustive.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/expr.rs` | 200 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/expr.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/expr_ops.rs` | 443 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/expr_clone.zed`, `zed/selfhost/verify/proof_kernel/expr_ops.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/hash.rs` | 195 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/hash.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/linear_bind.rs` | 477 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/linear_affine.zed`, `zed/selfhost/verify/proof_kernel/linear_bind.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/reflect.rs` | 251 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/reflect.zed`, `zed/selfhost/verify/proof_kernel/reflect_poly.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/rewrite.rs` | 251 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/rewrite.zed`, `zed/selfhost/verify/proof_kernel/rewrite_path.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/term.rs` | 212 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/term.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_kernel/term_ops.rs` | 418 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_kernel/term_clone.zed`, `zed/selfhost/verify/proof_kernel/term_ops.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_replay.rs` | 55 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_replay.zed`, `zed/selfhost/verify/proof_replay/types.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_replay/codec.rs` | 194 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_replay/codec.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_replay/dispatch.rs` | 293 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_replay/dispatch.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_replay/text_codec.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_replay/pin.zed`, `zed/selfhost/verify/proof_replay/text_codec.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_replay/types.rs` | 463 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_replay/cache_key.zed`, `zed/selfhost/verify/proof_replay/types.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/proof_replay/verify.rs` | 470 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/proof_replay/context.zed`, `zed/selfhost/verify/proof_replay/verify.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check.zed`, `zed/selfhost/verify/rec_fuse_check_types.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_builder.rs` | 257 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_builder.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_codec.rs` | 318 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_codec.zed`, `zed/selfhost/verify/rec_fuse_check_codec_dec.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_emit.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_emit.zed`, `zed/selfhost/verify/rec_fuse_check_emit_meta.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_emit_deforest.rs` | 274 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_emit_deforest.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_emit_rec.rs` | 463 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_emit_rec.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_emit_stream.rs` | 199 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_emit_stream.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_hash.rs` | 304 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_hash.zed`, `zed/selfhost/verify/rec_fuse_check_hash_heap.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_hash_region.rs` | 420 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_hash_region.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_precond.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_precond.zed`, `zed/selfhost/verify/rec_fuse_check_precond_prim.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_precond_rec.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_precond_pair.zed`, `zed/selfhost/verify/rec_fuse_check_precond_rec.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_precond_reindex.rs` | 373 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_precond_reindex.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_precond_stream.rs` | 470 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_precond_fold.zed`, `zed/selfhost/verify/rec_fuse_check_precond_stream.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_precond_trmc.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_precond_trmc.zed`, `zed/selfhost/verify/rec_fuse_check_precond_trmc_match.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_reindex_bind.rs` | 424 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_reindex_bind.zed`, `zed/selfhost/verify/rec_fuse_check_reindex_swizzle.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_reindex_int.rs` | 273 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_reindex_int.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_replay.rs` | 488 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_replay.zed`, `zed/selfhost/verify/rec_fuse_check_replay_sites.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/rec_fuse_check_splice.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/rec_fuse_check_splice.zed`, `zed/selfhost/verify/rec_fuse_check_splice_append.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/reuse_check.rs` | 276 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/reuse_check.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/stream_fuse_check.rs` | 208 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/stream_fuse_check.zed`, `zed/selfhost/verify/stream_fuse_check_types.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/stream_fuse_check_codec.rs` | 418 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/stream_fuse_check_codec.zed`, `zed/selfhost/verify/stream_fuse_check_codec_dec.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/stream_fuse_check_fuse.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/stream_fuse_check_chain.zed`, `zed/selfhost/verify/stream_fuse_check_distinct.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/stream_fuse_check_replay.rs` | 472 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/stream_fuse_check_onesided.zed`, `zed/selfhost/verify/stream_fuse_check_replay.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/tactics.rs` | 35 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/tactics.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/tactics/bilinear_catalog.rs` | 449 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/tactics/bilinear_catalog.zed`, `zed/selfhost/verify/tactics/bilinear_catalog_data.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/tactics/kernel_bridge.rs` | 289 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/tactics/kernel_bridge.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/tactics/omega.rs` | 454 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/tactics/omega.zed`, `zed/selfhost/verify/tactics/omega_elim.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/tactics/omega_witness.rs` | 206 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/tactics/omega.zed`, `zed/selfhost/verify/tactics/omega_witness.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/tactics/types.rs` | 220 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/tactics/kernel_bridge.zed`, `zed/selfhost/verify/tactics/types.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination.rs` | 434 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination.zed`, `zed/selfhost/verify/termination_check.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_builders.rs` | 311 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_builders.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_check.rs` | 462 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_check.zed`, `zed/selfhost/verify/termination_check_descent.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_codec.rs` | 373 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_codec.zed`, `zed/selfhost/verify/termination_codec_low.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_decode.rs` | 380 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_decode.zed`, `zed/selfhost/verify/termination_decode_edges.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_error.rs` | 324 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_error.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_lex.rs` | 398 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_lex.zed`, `zed/selfhost/verify/termination_lex_evidence.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_linear.rs` | 396 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_linear.zed`, `zed/selfhost/verify/termination_linear_goals.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_zir.rs` | 22 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_zir_arith.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_arith.zed`, `zed/selfhost/verify/termination_zir_arith_ops.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_zir_bounds.rs` | 482 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_bounds.zed`, `zed/selfhost/verify/termination_zir_bounds_eval.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_zir_bounds_ext.rs` | 493 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_bounds_ext.zed`, `zed/selfhost/verify/termination_zir_bounds_uncert.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_zir_ctx.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_callees.zed`, `zed/selfhost/verify/termination_zir_ctx.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_zir_edges.rs` | 193 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_edges.zed`, `zed/selfhost/verify/termination_zir_site_index.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_zir_euler.rs` | 469 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_euler.zed`, `zed/selfhost/verify/termination_zir_euler_enter.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_zir_ineq.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_ineq.zed`, `zed/selfhost/verify/termination_zir_ineq_eval.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_zir_theta.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_theta.zed`, `zed/selfhost/verify/termination_zir_theta_branches.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_zir_theta_check.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_theta_check.zed`, `zed/selfhost/verify/termination_zir_theta_leaf.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/termination_zir_walk.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_walk.zed`, `zed/selfhost/verify/termination_zir_walk_ext.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/trace_order.rs` | 229 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/trace_order.zed`, `zed/selfhost/verify/trace_order_types.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/trace_order_codec.rs` | 261 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/trace_order_codec.zed`, `zed/selfhost/verify/trace_order_decode_witnesses.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/trace_order_disjoint.rs` | 178 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/trace_order_disjoint.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/trace_order_error.rs` | 304 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/trace_order_error.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/trace_order_scc.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/trace_order_lambda_walk.zed`, `zed/selfhost/verify/trace_order_scc.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/trace_order_stream.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/trace_order_stream.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/trace_order_stream_peel.rs` | 212 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/trace_order_stream_peel.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/trace_order_tier3.rs` | 369 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/trace_order_theta_outputs.zed`, `zed/selfhost/verify/trace_order_tier3.zed` | `R8-01/sealed` |
| `zed-verify` | `crates/zed-verify/src/trace_order_verify.rs` | 401 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/trace_order_verify.zed`, `zed/selfhost/verify/trace_order_verify_ranks.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp.rs` | 422 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp.zed`, `zed/selfhost/zir/ad_jvp/shared.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/abs_pow.rs` | 209 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/abs_pow.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/analyze.rs` | 457 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/analyze.zed`, `zed/selfhost/zir/ad_jvp/analyze_kink.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/arith.rs` | 276 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/arith.zed`, `zed/selfhost/zir/ad_jvp/arith_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/array_ops.rs` | 300 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/array_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/carrier.rs` | 315 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/carrier.zed`, `zed/selfhost/zir/ad_jvp/carrier_num.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/carrier_kink.rs` | 318 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/carrier_dual.zed`, `zed/selfhost/zir/ad_jvp/carrier_kink.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/clone_math.rs` | 325 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/clone_math.zed`, `zed/selfhost/zir/ad_jvp/clone_math_need.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/ctrl.rs` | 402 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/ctrl.zed`, `zed/selfhost/zir/ad_jvp/ctrl_predeclare.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/ctrl_lambda.rs` | 245 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/ctrl_lambda.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/ctrl_nodes.rs` | 410 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/ctrl_apply.zed`, `zed/selfhost/zir/ad_jvp/ctrl_nodes.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/ctrl_regions.rs` | 348 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/ctrl_regions.zed`, `zed/selfhost/zir/ad_jvp/ctrl_regions_util.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/ctrl_results.rs` | 178 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/ctrl_results.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/emit.rs` | 257 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/jvp_emit.zed`, `zed/selfhost/zir/ad_jvp/jvp_emit_ctrl.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/math.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/math.zed`, `zed/selfhost/zir/ad_jvp/math_wrap.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/minmax.rs` | 216 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/minmax.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/pow.rs` | 319 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/carrier_num.zed`, `zed/selfhost/zir/ad_jvp/pow.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/struct_ops.rs` | 404 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/record_ops.zed`, `zed/selfhost/zir/ad_jvp/struct_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_jvp/zero.rs` | 158 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/zero.zed`, `zed/selfhost/zir/ad_vjp/zero_emit.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_splice.rs` | 419 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_splice.zed`, `zed/selfhost/zir/ad_splice_alloc.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_splice_kind.rs` | 146 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_splice_kind.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp.rs` | 375 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp.zed`, `zed/selfhost/zir/ad_vjp/types.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/arith.rs` | 315 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/arith.zed`, `zed/selfhost/zir/ad_vjp/op_ctx.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/arith_pow.rs` | 247 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/arith_pow.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/array_ops.rs` | 311 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/array_ops.zed`, `zed/selfhost/zir/ad_vjp/zero_emit.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/array_ops_seq.rs` | 371 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/array_ops_seq.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/cotan.rs` | 431 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/cotan.zed`, `zed/selfhost/zir/ad_vjp/cotan_norm.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/cotan_add.rs` | 378 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/cotan_add.zed`, `zed/selfhost/zir/ad_vjp/cotan_add_arr.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/ctrl.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/ctrl.zed`, `zed/selfhost/zir/ad_vjp/maps.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/ctrl_apply.rs` | 412 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/ctrl_apply.zed`, `zed/selfhost/zir/ad_vjp/ctrl_apply_escape.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/ctrl_clone.rs` | 375 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/ctrl_clone.zed`, `zed/selfhost/zir/ad_vjp/ctrl_clone_scan.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/ctrl_flow.rs` | 287 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/ctrl_flow.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/ctrl_pb.rs` | 207 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/ctrl_pb.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/ctrl_predecl.rs` | 217 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/ctrl_predecl.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/ctrl_region.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/ctrl_region.zed`, `zed/selfhost/zir/ad_vjp/ctrl_sweep.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/kink.rs` | 444 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/kink.zed`, `zed/selfhost/zir/ad_vjp/kink_minmax.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/lift_outer.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/lift_outer.zed`, `zed/selfhost/zir/ad_vjp/lift_outer_ctrl.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/math.rs` | 428 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/math.zed`, `zed/selfhost/zir/ad_vjp/math_wrap.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/record_ops.rs` | 182 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/record_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/struct_ops.rs` | 232 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/op_ctx.zed`, `zed/selfhost/zir/ad_vjp/struct_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/theta.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/theta.zed`, `zed/selfhost/zir/ad_vjp/theta_linear.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/theta_ckpt.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/theta_ckpt.zed`, `zed/selfhost/zir/ad_vjp/theta_ckpt_branch.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/theta_ckpt_online.rs` | 338 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/theta_ckpt_online.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/theta_ckpt_rev.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/theta_ckpt_rev.zed`, `zed/selfhost/zir/ad_vjp/theta_ckpt_rev_adv.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/theta_revolve.rs` | 369 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/theta_revolve.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ad_vjp/theta_step.rs` | 189 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_vjp/theta_step.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/attached_plans.rs` | 193 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/attached_plans.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/builder.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/builder.zed`, `zed/selfhost/zir/builder_emit.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/codec_bin.rs` | 467 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/bytes.zed`, `zed/selfhost/zir/codec_bin.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/codec_bin_dec.rs` | 351 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/codec_bin_dec.zed`, `zed/selfhost/zir/codec_bin_dec_facts.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/codec_bin_dec_nodes.rs` | 237 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/codec_bin_dec_nodes.zed`, `zed/selfhost/zir/codec_bin_dec_regions.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/codec_bin_dec_reader.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/bytes.zed`, `zed/selfhost/zir/codec_bin_dec_reader.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/codec_bin_nodes.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/codec_bin_nodes.zed`, `zed/selfhost/zir/codec_bin_wire.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/codec_text.rs` | 306 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/codec_text.zed`, `zed/selfhost/zir/codec_text_lit.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/codec_text_lex.rs` | 363 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/codec_text_float_parse.zed`, `zed/selfhost/zir/codec_text_lex.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/codec_text_ops.rs` | 421 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/codec_text_float.zed`, `zed/selfhost/zir/codec_text_lit.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/codec_text_parse.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/codec_text_parse.zed`, `zed/selfhost/zir/codec_text_parse/facts_parse.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/codec_text_parse/frames.rs` | 34 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/codec_text_parse/frames.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/codec_text_parse_nodes.rs` | 347 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/codec_text_parse/else_handle.zed`, `zed/selfhost/zir/codec_text_parse/regions_funcs.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/contify.rs` | 482 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/contify.zed`, `zed/selfhost/zir/contify_state_check.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/contify_ctrl.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/contify_ctrl.zed`, `zed/selfhost/zir/contify_ctrl_finish.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/contify_dispatch.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/contify_dispatch.zed`, `zed/selfhost/zir/contify_dispatch_loop.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/contify_dom.rs` | 454 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/contify_dom.zed`, `zed/selfhost/zir/contify_dom_checks.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/contify_flow.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/contify_flow.zed`, `zed/selfhost/zir/contify_flow_prop.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/contify_hierarchy.rs` | 440 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/contify_hierarchy.zed`, `zed/selfhost/zir/contify_hierarchy_tail.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/contify_lower.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/contify_lower.zed`, `zed/selfhost/zir/contify_lower_emit.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/contify_meta.rs` | 340 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/contify_meta.zed`, `zed/selfhost/zir/contify_meta_rw.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/contify_plan.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/contify_plan.zed`, `zed/selfhost/zir/contify_plan_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/contify_region_ops.rs` | 470 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/contify_ctrl_finish.zed`, `zed/selfhost/zir/contify_region_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/contify_rewrite.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/contify_rewrite.zed`, `zed/selfhost/zir/contify_rewrite_types.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ddg_codec.rs` | 204 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ddg_codec.zed`, `zed/selfhost/zir/stream_ir_codec.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ddg_hash.rs` | 146 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ddg_hash.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ddg_rank.rs` | 156 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ddg_rank.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ddg_text.rs` | 246 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ddg_text.zed`, `zed/selfhost/zir/ddg_text_plans.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ddg_validate.rs` | 416 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ddg_validate.zed`, `zed/selfhost/zir/ddg_validate_operands.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/error.rs` | 447 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/error.zed`, `zed/selfhost/zir/error_show.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/facts.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ad_jvp/shared_ty.zed`, `zed/selfhost/zir/facts.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ffi_meta.rs` | 337 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ffi_meta.zed`, `zed/selfhost/zir/ffi_meta_mod.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/frames.rs` | 360 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/frames.zed`, `zed/selfhost/zir/frames_plan.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/frames_codec.rs` | 244 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/frames_codec.zed`, `zed/selfhost/zir/frames_codec_spec.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/frames_eval.rs` | 354 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/frames_eval.zed`, `zed/selfhost/zir/frames_eval_lowered.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/frames_eval_vm.rs` | 333 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/frames_eval_vm.zed`, `zed/selfhost/zir/frames_eval_vm_step.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/frames_hash.rs` | 111 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/frames_hash.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/frames_lower.rs` | 341 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/frames_lower.zed`, `zed/selfhost/zir/frames_lower_step.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/frames_lower_access.rs` | 346 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/frames_lower_access.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/frames_validate.rs` | 448 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/frames_validate.zed`, `zed/selfhost/zir/frames_validate_err.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/hash.rs` | 466 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/hash.zed`, `zed/selfhost/zir/hash/sort_util.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/hash/captures.rs` | 368 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/hash/captures.zed`, `zed/selfhost/zir/hash/captures_topo.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/hash/merkle.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/hash/merkle.zed`, `zed/selfhost/zir/hash/merkle_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/hash/scc.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/hash/scc.zed`, `zed/selfhost/zir/hash/scc_dead_scan.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/hash/scc/dead.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/hash/scc_dead.zed`, `zed/selfhost/zir/hash/scc_dead_final.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/hash/scc/dead_tests.rs` | 174 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/hash/scc_dead_tests.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/hash/scc_canon.rs` | 442 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/arr.zed`, `zed/selfhost/zir/hash/scc_canon.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/hash/scc_fast.rs` | 379 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/hash/scc_fast.zed`, `zed/selfhost/zir/hash/scc_fast_pure.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/hash/scc_part.rs` | 434 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/hash/scc_part.zed`, `zed/selfhost/zir/hash/scc_part_core.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/hash_facts.rs` | 494 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/hash/sort_util.zed`, `zed/selfhost/zir/hash_facts.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/hash_region.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/hash_region.zed`, `zed/selfhost/zir/hash_region_finalize.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/interval_set.rs` | 476 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/interval_set.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/interval_set_ops.rs` | 123 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/interval_set_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/intrinsics.rs` | 436 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/intrinsics.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/intrinsics_tiers.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/intrinsics_tiers.zed`, `zed/selfhost/zir/intrinsics_tiers_mask.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ir.rs` | 487 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ir.zed`, `zed/selfhost/zir/ir_ids.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ir_const.rs` | 164 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ir_const.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/ir_ops.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ir_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/keypath.rs` | 476 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/keypath.zed`, `zed/selfhost/zir/keypath_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/keypath_codec.rs` | 199 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/keypath_codec.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/keypath_hash.rs` | 252 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/keypath_hash.zed`, `zed/selfhost/zir/keypath_hash_diag.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/keypath_lineage.rs` | 338 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/keypath_fact_index.zed`, `zed/selfhost/zir/keypath_lineage.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/keypath_text.rs` | 236 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/keypath_text.zed`, `zed/selfhost/zir/keypath_text_write.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/layout.rs` | 362 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/layout/core.zed`, `zed/selfhost/zir/layout/core_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/layout/combinators.rs` | 375 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/layout/combinators.zed`, `zed/selfhost/zir/layout/combinators_compose.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/layout/dim.rs` | 353 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/layout/dim.zed`, `zed/selfhost/zir/layout/dim_arith.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/layout/eval.rs` | 192 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/layout/eval.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/layout/mode.rs` | 170 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/layout/mode.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/layout/product.rs` | 189 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/layout/cosize.zed`, `zed/selfhost/zir/layout/mode.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/layout/swizzle.rs` | 372 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/layout/swizzle.zed`, `zed/selfhost/zir/layout/swizzle_gf2.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/layout/witness.rs` | 272 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/layout/witness.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/lib.rs` | 408 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ir.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/linalg_ad_meta.rs` | 452 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/linalg_ad_meta.zed`, `zed/selfhost/zir/linalg_ad_meta_mod.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/niche.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/niche.zed`, `zed/selfhost/zir/niche_flatten.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/par_bool.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/par_bool.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/par_fold_flags.rs` | 135 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/par_fold_flags.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/par_fork.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/par_fork.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/par_fork_codec.rs` | 456 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/par_fork_codec.zed`, `zed/selfhost/zir/par_fork_codec_bin.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/par_fork_hash.rs` | 233 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/par_fork_hash.zed`, `zed/selfhost/zir/par_fork_hash_plans.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/par_fork_io.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/par_fork_io.zed`, `zed/selfhost/zir/par_fork_io_dag.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/par_fork_validate.rs` | 466 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/par_fork_validate.zed`, `zed/selfhost/zir/par_fork_validate_plans.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_codec.rs` | 289 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_codec.zed`, `zed/selfhost/zir/patch_codec_edits.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_dynamic.rs` | 339 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch.zed`, `zed/selfhost/zir/patch_dynamic.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_dynamic_eval.rs` | 235 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_dynamic_eval.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_dynamic_lower.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_dynamic_lower.zed`, `zed/selfhost/zir/patch_lower/dyn_ctx.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_dynamic_lower_rank.rs` | 272 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_dynamic_lower_rank.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_dynamic_lower_seq.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_dynamic_lower_seq.zed`, `zed/selfhost/zir/patch_lower/dyn_seq_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_eval.rs` | 458 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_eval.zed`, `zed/selfhost/zir/patch_eval/ordered.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_eval/fn_overlay.rs` | 86 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_eval/fn_overlay.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_hash.rs` | 123 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_hash.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_interp.rs` | 411 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_interp.zed`, `zed/selfhost/zir/patch_interp/types.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_interp/fn_vm.rs` | 344 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_interp/fn_vm.zed`, `zed/selfhost/zir/patch_interp/types.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_interp/prims.rs` | 116 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_interp/prims.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_lower.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_lower.zed`, `zed/selfhost/zir/patch_lower/slot_folds.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_lower/fn_emit.rs` | 228 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_lower/fn_emit.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_lower/fn_folds.rs` | 290 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_lower/fn_folds.zed`, `zed/selfhost/zir/patch_lower/fn_folds_seq.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_lower/fn_overlay.rs` | 398 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_lower/fn_overlay.zed`, `zed/selfhost/zir/patch_lower/fn_overlay_tree.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_lower_map.rs` | 359 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_lower_map.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_lower_rank.rs` | 440 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_lower/rank_splice.zed`, `zed/selfhost/zir/patch_lower_rank.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_lower_seq.rs` | 475 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_lower/seq_splice.zed`, `zed/selfhost/zir/patch_lower_seq.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_lower_seq_loops.rs` | 438 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_lower/seq_splice_loop.zed`, `zed/selfhost/zir/patch_lower_seq_loops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_validate.rs` | 355 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/ddg_validate_plans_show.zed`, `zed/selfhost/zir/patch_validate.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/patch_validate/sim.rs` | 215 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/patch_validate/sim.zed`, `zed/selfhost/zir/patch_validate/sim_step.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/port_ops.rs` | 192 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/port_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/port_ops_tests.rs` | 182 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/port_ops_tests.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/pretty.rs` | 50 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/pretty.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/prim_meta.rs` | 391 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/prim_meta.zed`, `zed/selfhost/zir/prim_meta_reuse.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/prim_meta_ext.rs` | 268 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/prim_meta_ext.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_alias.rs` | 257 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_alias.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_borrow.rs` | 498 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_borrow.zed`, `zed/selfhost/zir/rc_borrow_ctx.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_dismantle.rs` | 474 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_dismantle.zed`, `zed/selfhost/zir/rc_dismantle_scan.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_dismantle_else.rs` | 454 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_dismantle_else.zed`, `zed/selfhost/zir/rc_dismantle_else_scan.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_dismantle_layout.rs` | 396 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_dismantle_layout.zed`, `zed/selfhost/zir/rc_dismantle_layout_rw.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_insert.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_insert.zed`, `zed/selfhost/zir/rc_insert/node.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_insert/scratch.rs` | 64 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_insert/scratch.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_liveness.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/arr.zed`, `zed/selfhost/zir/rc_liveness.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_liveness/tree.rs` | 325 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_liveness/tree.zed`, `zed/selfhost/zir/rc_liveness/tree_build.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_model.rs` | 407 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_model.zed`, `zed/selfhost/zir/rc_model_show.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_outcomes.rs` | 388 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_outcomes.zed`, `zed/selfhost/zir/rc_outcomes_scc.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_outcomes_atoms.rs` | 456 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_outcomes_atoms.zed`, `zed/selfhost/zir/rc_outcomes_sets.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_outcomes_join.rs` | 371 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_outcomes_join.zed`, `zed/selfhost/zir/rc_outcomes_join_else.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_outcomes_map.rs` | 452 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_outcomes_map.zed`, `zed/selfhost/zir/rc_outcomes_map_record.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_outcomes_row.rs` | 451 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_outcomes_row.zed`, `zed/selfhost/zir/rc_outcomes_row_steps.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_plan.rs` | 344 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_plan.zed`, `zed/selfhost/zir/rc_plan_lower.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_restitute_else.rs` | 426 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_restitute_else.zed`, `zed/selfhost/zir/rc_restitute_else/site.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_restitute_gamma.rs` | 359 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_restitute_gamma.zed`, `zed/selfhost/zir/rc_restitute_gamma_idx.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_restitute_plan.rs` | 448 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_restitute_plan.zed`, `zed/selfhost/zir/rc_restitute_plan/core.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_restitute_plan/demand.rs` | 218 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_restitute_plan/demand.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_reuse.rs` | 407 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_reuse.zed`, `zed/selfhost/zir/rc_reuse/layout.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_reuse_pool.rs` | 151 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_reuse/pool.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_reuse_tests.rs` | 54 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_reuse_tests.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_verify.rs` | 497 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_verify.zed`, `zed/selfhost/zir/rc_verify/ctx.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_verify/calls.rs` | 447 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_verify/calls.zed`, `zed/selfhost/zir/rc_verify/calls_else.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_verify/indep_layout.rs` | 284 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_verify/indep_alloc.zed`, `zed/selfhost/zir/rc_verify/indep_layout.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_verify/indep_liveness.rs` | 446 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_verify/indep_check.zed`, `zed/selfhost/zir/rc_verify/indep_liveness.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_verify/state.rs` | 77 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_verify/state.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_verify/tables.rs` | 132 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_verify/tables.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_verify_dismantle.rs` | 486 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_verify/base.zed`, `zed/selfhost/zir/rc_verify_dismantle.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_verify_ext.rs` | 415 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_verify/base.zed`, `zed/selfhost/zir/rc_verify/query.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_verify_modes.rs` | 414 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_verify/base.zed`, `zed/selfhost/zir/rc_verify_modes.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_verify_ops.rs` | 436 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_verify/base.zed`, `zed/selfhost/zir/rc_verify/query.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rc_verify_restitute.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rc_verify_restitute.zed`, `zed/selfhost/zir/rc_verify_restitute/handler.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rec.rs` | 478 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rec.zed`, `zed/selfhost/zir/rec/types.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rec/emit.rs` | 482 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_euler.zed`, `zed/selfhost/verify/termination_zir_euler_enter.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rec/eval.rs` | 405 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rec/eval.zed`, `zed/selfhost/zir/rec/eval_arena.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rec/exit.rs` | 403 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_euler.zed`, `zed/selfhost/verify/termination_zir_euler_enter.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rec/hash.rs` | 152 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/rec/hash.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/rec/lower.rs` | 296 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/verify/termination_zir_euler.zed`, `zed/selfhost/verify/termination_zir_euler_enter.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/remap.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/remap.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/remap_codec.rs` | 479 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/remap_codec.zed`, `zed/selfhost/zir/remap_codec_dec.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/remap_codec_tags.rs` | 196 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/remap_codec_tags.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/remap_emit.rs` | 427 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/remap_emit.zed`, `zed/selfhost/zir/remap_validate.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/remap_emit/sign.rs` | 234 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/remap_emit/sign.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/remap_emit/sign_tests.rs` | 275 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/remap_emit/sign_tests.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/remap_hash.rs` | 272 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/remap_hash.zed`, `zed/selfhost/zir/remap_hash_cert.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/remap_text.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/remap_text.zed`, `zed/selfhost/zir/remap_text_detail.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop.rs` | 459 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_plan.zed`, `zed/selfhost/zir/reuse_loop_types.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop_clone.rs` | 299 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_clone.zed`, `zed/selfhost/zir/reuse_loop_clone_compound.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop_codec.rs` | 439 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_codec.zed`, `zed/selfhost/zir/reuse_loop_codec_decode.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop_emit.rs` | 274 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_emit.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop_error.rs` | 82 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_error.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop_escape.rs` | 481 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_escape.zed`, `zed/selfhost/zir/reuse_loop_escape_summary.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop_eval.rs` | 324 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_eval.zed`, `zed/selfhost/zir/reuse_loop_eval_types.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop_pair.rs` | 306 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_pair.zed`, `zed/selfhost/zir/reuse_loop_pair_seed.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop_pair_wire.rs` | 436 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_pair_wire.zed`, `zed/selfhost/zir/reuse_loop_pair_wire_regions.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop_trmc.rs` | 413 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_trmc.zed`, `zed/selfhost/zir/reuse_loop_trmc_scan.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop_trmc_emit.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_trmc_emit.zed`, `zed/selfhost/zir/reuse_loop_trmc_emit_ctx.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop_trmc_purity.rs` | 337 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_trmc_purity.zed`, `zed/selfhost/zir/reuse_loop_trmc_purity_prim.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/reuse_loop_verify.rs` | 453 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/reuse_loop_verify.zed`, `zed/selfhost/zir/reuse_loop_verify_closures.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/scan.rs` | 389 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/scan.zed`, `zed/selfhost/zir/scan_plan.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/scan_eval.rs` | 431 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/scan_eval.zed`, `zed/selfhost/zir/scan_eval_matrix.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/scan_hash.rs` | 161 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/scan_hash.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/scan_lower.rs` | 312 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/scan_lower.zed`, `zed/selfhost/zir/scan_types.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/scan_lower_driver.rs` | 319 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/scan_lower_driver.zed`, `zed/selfhost/zir/scan_lower_emitter.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/scan_lower_ext.rs` | 429 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/scan_lower_ext.zed`, `zed/selfhost/zir/scan_lower_ext_identity.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/scan_lower_ops.rs` | 455 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/scan_lower_ext.zed`, `zed/selfhost/zir/scan_lower_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/scan_validate.rs` | 438 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/scan_validate.zed`, `zed/selfhost/zir/scan_validate_atomic.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/share.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/share.zed`, `zed/selfhost/zir/share_digest.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/share_analyze.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/share_analyze.zed`, `zed/selfhost/zir/share_analyze_wire.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/share_error.rs` | 138 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/share_error.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/share_graph.rs` | 457 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/share_graph.zed`, `zed/selfhost/zir/share_graph_walk.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/share_lift.rs` | 20 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/share_lift.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/share_prim.rs` | 239 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/share_prim.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/share_promote.rs` | 299 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/share_promote.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/share_verify.rs` | 332 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/share_verify.zed`, `zed/selfhost/zir/share_verify_ctx.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/share_verify_nodes.rs` | 434 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/share_verify_ctrl.zed`, `zed/selfhost/zir/share_verify_nodes.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/stream_ir.rs` | 464 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/stream_ir.zed`, `zed/selfhost/zir/stream_ir_codec_kind.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/stream_ir_codec.rs` | 405 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/stream_ir_codec.zed`, `zed/selfhost/zir/stream_ir_codec_kind.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/stream_ir_codec_ops.rs` | 351 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/stream_ir_codec_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/stream_ir_cycles.rs` | 240 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/stream_ir_cycles.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/stream_ir_hash.rs` | 412 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/stream_ir_hash.zed`, `zed/selfhost/zir/stream_ir_hash_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/stream_ir_hash_scc.rs` | 418 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/stream_ir_hash_part.zed`, `zed/selfhost/zir/stream_ir_hash_scc.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/stream_ir_ops.rs` | 224 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/stream_ir_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/stream_ir_validate.rs` | 323 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/stream_ir_validate.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/theta.rs` | 396 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/theta.zed`, `zed/selfhost/zir/theta_hash.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/theta_codec.rs` | 315 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/theta_codec.zed`, `zed/selfhost/zir/theta_codec_dec.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/theta_codec_ty.rs` | 491 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/theta_codec_ty.zed`, `zed/selfhost/zir/theta_codec_ty_zir.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/theta_eval.rs` | 395 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/theta_eval.zed`, `zed/selfhost/zir/theta_eval_frame.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/theta_hash.rs` | 150 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/theta_hash.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/theta_interp.rs` | 374 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/theta_interp.zed`, `zed/selfhost/zir/theta_interp_node.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/theta_interp_ops.rs` | 468 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/theta_interp_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/theta_lower.rs` | 492 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/theta_lower.zed`, `zed/selfhost/zir/theta_lower_ir.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/theta_lower_body.rs` | 295 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/theta_lower_body.zed`, `zed/selfhost/zir/theta_lower_body_facts.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/theta_lower_ops.rs` | 296 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/theta_lower_ops.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/theta_validate.rs` | 398 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/theta_validate.zed`, `zed/selfhost/zir/theta_validate_show.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/tree_shake.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/tree_shake.zed`, `zed/selfhost/zir/tree_shake/reach.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/tree_shake/meta.rs` | 335 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/tree_shake/meta.zed`, `zed/selfhost/zir/tree_shake/meta_plans.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/tree_shake/rebuild.rs` | 355 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/tree_shake/rebuild.zed`, `zed/selfhost/zir/tree_shake/rebuild_nodes.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/tree_shake/tables.rs` | 161 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/tree_shake/tables.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/type_test.rs` | 456 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/type_test.zed`, `zed/selfhost/zir/type_test_types.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate.rs` | 496 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate.zed`, `zed/selfhost/zir/validate_arena.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate/repr.rs` | 462 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate/repr.zed`, `zed/selfhost/zir/validate/repr_par.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_arity.rs` | 490 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_arity.zed`, `zed/selfhost/zir/validate_arity_nodes.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_ports.rs` | 413 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_ports.zed`, `zed/selfhost/zir/validate_ports/poly.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_ports/consume.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_ports/consume.zed`, `zed/selfhost/zir/validate_ports/consume_types.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_ports/consume_ctrl.rs` | 484 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_ports/consume_checks.zed`, `zed/selfhost/zir/validate_ports/consume_ctrl.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_ports/consume_graph.rs` | 482 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_ports/consume_checks.zed`, `zed/selfhost/zir/validate_ports/consume_graph.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_ports/linearity.rs` | 500 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_ports/lin_state.zed`, `zed/selfhost/zir/validate_ports/linearity.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_ports/par_fork.rs` | 310 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_ports/par_fork.zed`, `zed/selfhost/zir/validate_ports/par_fork_dag.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_ports/par_fork_consume.rs` | 466 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_ports/consume_graph.zed`, `zed/selfhost/zir/validate_ports/consume_hubs.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_ports/state_graph.rs` | 456 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_ports/state_graph.zed`, `zed/selfhost/zir/validate_ports/state_graph_dfs.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_ports/summary.rs` | 495 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_ports/solve.zed`, `zed/selfhost/zir/validate_ports/solver.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_ports/summary_check.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_ports/summary_check.zed`, `zed/selfhost/zir/validate_ports/summary_check_apply.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_ports/type_check.rs` | 313 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_ports/type_check.zed`, `zed/selfhost/zir/validate_ports/type_check_ext.zed` | `R8-01/sealed` |
| `zed-zir` | `crates/zed-zir/src/validate_scope.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zir/validate_scope.zed`, `zed/selfhost/zir/validate_scope_deps.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/a9_commands_tests.rs` | 987 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/zedc_lib.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/a9_edge_tests.rs` | 1441 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/zedc_lib.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/abi_and_proof.rs` | 314 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/abi_and_proof.zed`, `zed/selfhost/zedc/abi_and_proof/c_export.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/abi_and_proof/artifact.rs` | 197 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/abi_and_proof/artifact.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/abi_and_proof/bundle.rs` | 169 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/abi_and_proof/bundle.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/abi_and_proof/c_spec.rs` | 271 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/abi_and_proof/c_spec.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/abi_and_proof/c_spec_types.rs` | 471 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/abi_and_proof/c_spec_structs.zed`, `zed/selfhost/zedc/abi_and_proof/c_spec_types.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/abi_and_proof/c_spec_types_tests.rs` | 64 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/abi_and_proof/c_spec_types.zed` | `R9/f4-sealed` |
| `zedc` | `crates/zedc/src/abi_and_proof/cost.rs` | 95 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/abi_and_proof/cost.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/abi_and_proof/egraph_cert.rs` | 348 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/abi_and_proof/egraph_cert.zed`, `zed/selfhost/zedc/abi_and_proof/egraph_cert_codec.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/abi_and_proof/egraph_cert_tests.rs` | 204 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/abi_and_proof/egraph_cert.zed`, `zed/selfhost/zedc/abi_and_proof/egraph_cert_codec.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/abi_and_proof/goals.rs` | 480 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/abi_and_proof/goals.zed`, `zed/selfhost/zedc/abi_and_proof/goals_translate.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/abi_and_proof/numeric.rs` | 73 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/abi_and_proof/numeric.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/agent_commands.rs` | 274 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/agent_commands.zed`, `zed/selfhost/zedc/agent_commands_holes.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/agent_commands_tests.rs` | 632 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/agent_commands.zed`, `zed/selfhost/zedc/agent_commands_holes.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/agent_review_cmd.rs` | 374 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/agent_review_cmd.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/agent_review_extract.rs` | 442 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/agent_review_extract.zed`, `zed/selfhost/zedc/agent_review_extract_types.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/agent_review_pack.rs` | 315 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/agent_review_extract_types.zed`, `zed/selfhost/zedc/agent_review_pack.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/bench_cmd.rs` | 408 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/bench_cmd.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/bench_cmd_tests.rs` | 527 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/bench_cmd.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/bench_eval.rs` | 406 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/bench_eval.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/commands.rs` | 436 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/commands.zed`, `zed/selfhost/zedc/core/json_writer.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/commands_fmt_tests.rs` | 224 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/commands.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/commands_tests.rs` | 926 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/commands.zed`, `zed/selfhost/zedc/core/json_writer.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/cover_and_ports.rs` | 270 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/cover_and_ports.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/cover_and_ports/probes.rs` | 185 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/cover_and_ports/probes.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/cover_and_ports/probes_tests.rs` | 75 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/cover_and_ports/probes.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/cover_and_ports/runtime.rs` | 222 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/cover_and_ports/runtime.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/diff_commands.rs` | 483 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/diff_authority.zed`, `zed/selfhost/zedc/diff_authority_scan.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/doc_commands.rs` | 268 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/doc_commands.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/gpu_commands.rs` | 303 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/gpu_commands.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/incremental_cmd.rs` | 63 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/incremental_cmd.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/incremental_cmd_tests.rs` | 106 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/incremental_cmd.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/info_and_test.rs` | 283 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/info_and_test.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/info_and_test/hardening.rs` | 417 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/info_and_test/hardening.zed`, `zed/selfhost/zedc/info_and_test/hardening_probe.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/info_and_test/hardening_faults.rs` | 245 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/info_and_test/hardening.zed` | `R9/f4-sealed` |
| `zedc` | `crates/zedc/src/info_and_test/hardening_render.rs` | 124 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/info_and_test/hardening_render.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/info_and_test/hardening_tests.rs` | 760 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/info_and_test/hardening.zed`, `zed/selfhost/zedc/info_and_test/hardening_probe.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/info_and_test/harness.rs` | 205 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/info_and_test/harness.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/info_and_test/property.rs` | 208 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/info_and_test/property.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/info_and_test/runner.rs` | 389 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/info_and_test/runner.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/info_and_test/runner_tests.rs` | 342 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/info_and_test/runner.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/info_and_test/verdict.rs` | 263 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/info_and_test/verdict.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/inspect_commands.rs` | 143 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/inspect_commands.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/lib.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/tests/probe_zedc.zed`, `zed/selfhost/zedc/zedc_entry.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/live_debug_commands.rs` | 146 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/live_debug_commands.zed`, `zed/selfhost/zedc/live_debug_report.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/lsp_commands.rs` | 485 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/lsp_commands.zed`, `zed/selfhost/zedc/lsp_reflow.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/lsp_json.rs` | 499 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/lsp_json.zed`, `zed/selfhost/zedc/lsp_json_lex.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/lsp_session_rpc.rs` | 448 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/lsp_session_rpc.zed`, `zed/selfhost/zedc/lsp_session_rpc_fmt.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/main.rs` | 14 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/zedc_main.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/mcp_patch_rpc.rs` | 388 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/mcp_patch_rpc.zed`, `zed/selfhost/zedc/mcp_patch_rpc_types.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/merge_driver.rs` | 208 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/merge_driver.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/pkg_commands.rs` | 454 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/pkg_commands.zed`, `zed/selfhost/zedc/pkg_commands_ext.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/port_cli.rs` | 282 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/port_cli.zed`, `zed/selfhost/zedc/port_cli_log.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/port_cli_tests.rs` | 103 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/port_cli.zed`, `zed/selfhost/zedc/port_cli_log.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/protocol_commands.rs` | 401 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/protocol_commands.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/pure_zed_cmd.rs` | 265 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/zedc_lib.zed` | `R9-02c/sealed` |
| `zedc` | `crates/zedc/src/repl.rs` | 106 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/repl.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/repl/cli.rs` | 79 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/repl/cli.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/repl/native.rs` | 134 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/repl/native.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/repl/session.rs` | 383 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/repl/session.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/repl/tests.rs` | 129 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/repl.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/repl_cmd.rs` | 351 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/repl_cmd.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/repl_cmd_tests.rs` | 278 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/repl_cmd.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/repl_multiline.rs` | 387 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/repl_multiline.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/rewrite_commands.rs` | 253 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/rewrite_commands.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/rewrite_commands_tests.rs` | 170 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/rewrite_commands.zed` | `R8-01/sealed` |
| `zedc` | `crates/zedc/src/wave1b_cov_tests.rs` | 578 | `PARITY_COMPLETE_R8_01` | `zed/selfhost/zedc/zedc_lib.zed` | `R8-01/sealed` |
