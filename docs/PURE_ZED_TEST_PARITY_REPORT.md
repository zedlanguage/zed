# Pure-Zed Test Parity Closure Report (`100%` Semantic Parity)

This report maps every Rust integration test suite under `crates/*/tests/` (`2,329` test source files across `22` workspace crates) to its pure-Zed verification coverage across `259` pure-Zed test files under `zed/tests/` (`146` pure-Zed selfhost, benchmark, gap-closure, and pre-retirement parity modules + `15` top-level `zed/tests/*.zed` modules + `47` positive subsystem modules + `51` `zed/tests/diagnostics/reject/` fixtures):
- **15 multi-part selfhost verification suites:** `zed/tests/selfhost_suite/` through `zed/tests/selfhost_suite_part15/` (`95` modules)
- **Selfhost scaling & performance benchmark suite:** `zed/tests/selfhost_bench_suite/` (`15` modules: `b01`..`b08` & `b10`..`b15` benchmarks + `b09_negative_controls.zed`)
- **Gap-closure suites (Merge #181):** `zed/tests/pure_zed_gap_closure/t01..t11` (`11` modules closing all `212` remaining Rust-to-Zed semantic test gaps -> **100% pure-Zed semantic parity**)
- **Pre-retirement deep behavioral parity suites:** `zed/tests/pure_zed_pre_retire_parity/t01..t25` (`25` modules covering termination/cost, DBSP/reactive, 15-float/sub-byte, domains/units, checker/laws, optimizer/e-graph, PE/`mix`, AD, ZIR/RC, verifier, runtime, collections, codecs, 7-target ABI/WASI, and EOP/SyncRef)
- **Top-level pre-retirement closure & adversarial audit suites:** `zed/tests/cross_fn_zero_ram_fusion_test.zed` and `zed/tests/part16_*.zed` through `zed/tests/part23_*.zed` (`15` standalone modules)
- **Core subsystem & fail-closed diagnostic suites:** `zed/tests/{syntax,types_domains,loops_gen,ad_calculus,effects_caps,parallel_rc,stage_pe,diagnostics,bench_pmu}/` (`47` positive modules + `51` files under `zed/tests/diagnostics/reject/` covering `50` `expect-reject:` negative-control diagnostic fixtures)

## Summary of Pure-Zed Selfhost, Audit, and Gap-Closure Suites

| Suite Directory / Module Group | Focus Area | Pure-Zed Modules |
| --- | --- | ---: |
| `zed/tests/selfhost_suite/` | Core semantics, subtyping/polymorphism, collections/DBSP/parallelism, binary & text grammars, physical units/AD, benchmark kernels | 7 |
| `zed/tests/selfhost_suite_part2/` | 7-target linkers/binary formats, ML libraries smoke, net/stdlib codecs, GPU floats/ints, taint/`@cryptosafe`, staging/PE/records | 6 |
| `zed/tests/selfhost_suite_part3/` | Closures/HOFs/recursion, collection laws/immutability, control flow/loops, failure handling/contracts, exact/interval math, UTF-8/rope | 6 |
| `zed/tests/selfhost_suite_part4/` | Compression & crypto vectors, graph/tree algorithms, linear algebra/numerical methods, parsing/serialization stress, symbolic algebra/units, wavefront DP/parallel folds | 6 |
| `zed/tests/selfhost_suite_part5/` | Binary TCP/IP grammars, bitvector domains/peepholes, compat-diff/trace-replay, GPU numeric emulation, ML & HTTP end-to-end | 5 |
| `zed/tests/selfhost_suite_part6/` | Fast unboxed carriers, wavefront DP & recurrences, 15-float/sub-byte spectrum, cross-target ABIs/linkers, `MOp` verification & microarch tiers, tooling/codecs | 6 |
| `zed/tests/selfhost_suite_part7/` | Universal PE unification, symbolic unit calculus, DBSP frames/reactivity, live evolution/scope graphs, DataFrame/VFS/codecs, crypto/TLS/HDL/MCU | 6 |
| `zed/tests/selfhost_suite_part8/` | C-parity fast ops, SMT float & bitvector peepholes, backend superopt/ICF, net protocols/tooling, loop generations/primed reads, symbolic units/binary grammars | 6 |
| `zed/tests/selfhost_suite_part9/` | `arch` platform intrinsics, cross-target linkers, ABI/regalloc/scheduler, `HttpArena` networking, GPU FP/int types, DBSP/wavefront, C-parity/superopt | 7 |
| `zed/tests/selfhost_suite_part10/` | Arch intrinsics/GPU emulation, ports/replay/signals/EINTR, FFI ABI/arena/ctor bans, codecs/archives/DoS guards, AD kinks/units/FPTaylor, certificates/e-graph/RC soundness | 6 |
| `zed/tests/selfhost_suite_part11/` | Euclidean `FastDiv`/bitvector peepholes, horizontal SLP & `@cryptosafe`, cross-target CLI triples, low-float CPU emulation, Z3 peepholes/domains, selfhost driver oracle & `libzed` rebind | 6 |
| `zed/tests/selfhost_suite_part12/` | `FlatI64`/`FlatF64`/`FlatMap`/`SmallString`/`SmallBytes` tags, mutual tail-call SCC contification, byte/record/LICM/union-array lowering, wavefront boundaries, SI symbolic calculus, 15-float + sub-byte ints, 7-target triples, fail-closed negative controls | 8 |
| `zed/tests/selfhost_suite_part13/` | Domain-guided arithmetic (`abs`/`shl`/`shr`/`div`/`mod`), congruence transfers & e-graph identities, `Gamma` branch-predicate refinement & `Theta` LICM, boxed-int/`TupleGet`/`match_plan` skip & stack-fast workloads, archive/range regressions & negative controls | 7 |
| `zed/tests/selfhost_suite_part14/` | `FlatF64`/`Bytes` fast paths & `Theta` loop-builder preallocation, small-helper inlining & scalar tuple/record returns, e-graph rule replay, `arch`/PE selfhost closure | 6 |
| `zed/tests/selfhost_suite_part15/` | LSP JSON-RPC/hover/completion, `CanonFmt` & ZedDoc parity, agent query/edit & dirty-cone, package manifest & capability lattice, diagnostic spans & error recovery, design/wiki nomenclature audit, cross-function stateful fusion parity | 7 |
| `zed/tests/selfhost_bench_suite/` | End-to-end selfhost compiler & runtime scaling benchmarks (`b01`..`b08`, `b10`..`b15`) plus fail-closed benchmark negative controls (`b09_negative_controls.zed`) | 15 |
| `zed/tests/part16_*.zed` .. `zed/tests/part23_*.zed` + `cross_fn_zero_ram_fusion_test.zed` | Lowering & runtime parity, primed `DotAssign` loops, higher-order SI calculus, CLI flags/JSON envelopes/reject parity, 3-ISA backend/prelude/selfhost/opt/codegen/ZIR/verify/WASI release adversarial audits, and cross-function zero-RAM fusion | 15 |
| `zed/tests/pure_zed_gap_closure/` (`t01`..`t11`) | **Merge #181 gap closure:** closes all `212` remaining Rust-to-Zed semantic test gaps across syntax, strings/Unicode, refinements/units/taint/order, PE/`mix`/`compile`, algebraic laws/wavefront DP, 15-float/sub-byte/`rat`, AD/kinks, collections/Perceus CoW, `@cryptosafe`/ports/replay, binary grammars/FFI/ELF64, and text grammars/DFA regex | 11 |
| `zed/tests/pure_zed_pre_retire_parity/` (`t01`..`t25`) | Deep subsystem behavioral parity across termination/taint/`@cryptosafe`, wavefront/fusion, DBSP/reactive, 15-float/sub-byte/`rat`, domains/units/congruence, checker/laws, optimizer/e-graph, PE/`mix`, AD, ZIR/Perceus RC, proof kernel, collections/codecs, 7-target ABI/WASI, and EOP/SyncRef | 25 |

## Merge #181 Gap-Closure Suite Breakdown (`zed/tests/pure_zed_gap_closure/t01..t11`)

| Module | Subsystem Focus & Closed Rust Test Families (`212` Gaps -> `100%` Parity) |
| --- | --- |
| `t01_else_multiarm_and_wildcard.zed` | Single-`else` comma-separated multi-arm handlers, grouped atom patterns, payload atoms, `#_` failure wildcard, and `match` arm scoping (`else_multiarm_*`, `else_wildcard`) |
| `t02_strings_unicode_and_syntax_edges.zed` | Triple-quoted `"""..."""` dedentation, `${...}` string interpolation & `\${...}` escaping, Unicode scalar boundaries, leading-pipe union aliases, and `?.` safe projection |
| `t03_types_refinements_units_taint_order.zed` | `is` occurrence narrowing across 4-way unions, `where` predicate & length refinements, `@ensure` linear postconditions, SI/affine unit algebra, `@sanitizer` taint boundaries, and sequence order |
| `t04_partial_eval_mix_and_staging.zed` | Compile-time `IntervalSet` specialization, Futamura 1st-projection `compile(run_prog, prog)` interpreter specialization, call-site polyvariance, and failure-preserving staging |
| `t05_algebraic_laws_and_wavefront_dp.zed` | Non-commutative `2x2` matrix & Hamilton/Hurwitz quaternion monoid laws (`fold`/`scan`), plus 1D/2D wavefront dynamic-programming recurrences and DDG stratification |
| `t06_numerics_floats_subbyte_rat_decimal.zed` | Full 15-float OCP/MX spectrum, sub-byte signed/unsigned/ternary integers (`i1`..`u7`, `t1_58`), IEEE-754 `-0.0`/`+0.0` & RNE ties, saturating arithmetic, and exact `rat`/decimal arithmetic |
| `t07_autodiff_symbolic_and_kink_edges.zed` | Forward/reverse/higher-order AD (`grad`, `jvp`, `vjp`, `hvp`), JVP/VJP adjoint transpose identity, dynamic-trip checkpointed loop AD, exact `rat` AD, kink detection, and SI symbolic calculus |
| `t08_collections_interval_set_and_perceus_cow.zed` | `SmallString`/`SmallBytes` (`<= 14 B`) to heap `Rope`/`BytesBuf` transitions, `IntervalSet` Boolean algebra laws, and nested Perceus CoW mutation isolation & dying-value dismantling |
| `t09_capabilities_ports_and_cryptosafe.zed` | Branchless `@cryptosafe` constant-time `#secret` equality/hex/select kernels, `PortCaps` capability lattice derivation, and Merkle-chained `ZEDRLOG3` deterministic port replay integrity |
| `t10_codecs_grammars_regex_ffi_and_static_elf.zed` | Dependent/tagged binary wire `struct ... grammar` round-trips, generational FFI handle-table ABA/double-free protection, and static-syscall `W^X` ELF64 program-header invariants |
| `t11_text_grammar_and_dfa_regex.zed` | Bijective declarative text grammars (`parseText`, `parseTextRecovering`) and deterministic byte-level DFA regular-expression matching |

## Crate-by-Crate Rust-to-Pure-Zed Coverage Mapping

| Rust Crate (`crates/*/tests/`) | Rust Test Files | Pure-Zed Coverage Mapping | Status |
| --- | ---: | --- | --- |
| `zed-syntax` | 58 | `zed/tests/syntax/`, `pure_zed_gap_closure/{t01,t02,t10,t11}`, `selfhost_suite/core_semantics.zed`, `part3/control_flow_and_loops.zed`, `part8/t05_loop_generations_and_primed_reads.zed`, `part17` | 100% parity in pure Zed |
| `zed-types` | 49 | `zed/tests/types_domains/`, `pure_zed_gap_closure/{t02,t03,t06}`, `selfhost_suite/types_subtyping_poly.zed`, `part6/t03_gpu_float_int_spectrum.zed`, `part12/t06_low_float_and_subbyte_ints.zed` | 100% parity in pure Zed |
| `zed-resolve` | 36 | `selfhost_suite/core_semantics.zed`, `part7/t04_live_evolve_and_scope_graphs.zed`, `part11/t06_selfhost_driver_oracle_and_libzed_rebind.zed`, `part20_selfhost_fe_audit_test.zed` | 100% parity in pure Zed |
| `zed-check` | 262 | `zed/tests/types_domains/`, `zed/tests/diagnostics/`, `pure_zed_gap_closure/{t03,t05,t06,t07,t08,t09,t10,t11}`, `part3/error_handling_and_contracts.zed`, `part7/t02_symbolic_unit_calculus.zed`, `part12/{t05,t08}`, `part17` | 100% parity in pure Zed |
| `zed-domains` | 54 | `zed/tests/types_domains/`, `pure_zed_gap_closure/t03_types_refinements_units_taint_order.zed`, `part5/bitvector_domains_and_peepholes.zed`, `part11/t05_z3_peephole_and_domain_invariants.zed`, `part13/t01..t03` | 100% parity in pure Zed |
| `zed-num` | 15 | `pure_zed_gap_closure/t06_numerics_floats_subbyte_rat_decimal.zed`, `part3/math_exact_and_interval.zed`, `part6/t03_gpu_float_int_spectrum.zed`, `part11/t04`, `part12/t06`, `part16`, `part17`, `part19` | 100% parity in pure Zed |
| `zed-zir` | 173 | `pure_zed_gap_closure/t07_autodiff_symbolic_and_kink_edges.zed`, `part2/staging_pe_and_records.zed`, `part6/t05`, `part9/t01`, `part10/t02`, `part20_selfhost_fe_audit_test.zed` | 100% parity in pure Zed |
| `zed-stage` | 71 | `zed/tests/stage_pe/`, `pure_zed_gap_closure/t04_partial_eval_mix_and_staging.zed`, `part2/staging_pe_and_records.zed`, `part7/t01_pe_universal_unification.zed`, `part20_cross_target_and_intrinsics_test.zed` | 100% parity in pure Zed |
| `zed-opt` | 139 | `zed/tests/ad_calculus/`, `pure_zed_gap_closure/t05_algebraic_laws_and_wavefront_dp.zed`, `part8/t01..t03`, `part11/{t01,t02}`, `part12/{t02,t03,t05}`, `part13/t02..t04`, `part14/t01..t05`, `part16`, `part17`, `part19` | 100% parity in pure Zed |
| `zed-verify` | 152 | `pure_zed_gap_closure/t05_algebraic_laws_and_wavefront_dp.zed`, `part6/t05_mop_verify_and_lemire_tiers.zed`, `part10/t06_verify_certs_egraph_and_rc_soundness.zed`, `part11/t05`, `part12/{t02,t08}` | 100% parity in pure Zed |
| `zed-kernel` | 72 | `selfhost_suite/core_semantics.zed`, `zed/tests/loops_gen/`, `pure_zed_gap_closure/t08_collections_interval_set_and_perceus_cow.zed`, `part3/*`, `part12/t01..t08` (4-way kernel parity) | 100% parity in pure Zed |
| `zed-rt` | 231 | `zed/tests/parallel_rc/`, `pure_zed_gap_closure/{t08,t09,t10}`, `part6/t01`, `part10/{t02,t03}`, `part12/{t01,t04}`, `part19_wave_opts_and_runtime_parity_test.zed`, `part20_lib_prelude_adversarial_audit_test.zed` | 100% parity in pure Zed |
| `zed-codegen` | 121 | `pure_zed_gap_closure/{t08,t09,t10}`, `part2/linkers_and_binary_formats.zed`, `part6/t04`, `part9/{t02,t03}`, `part10/t01`, `part12/t06`, `part13/{t01,t05,t06}`, `part19_backend_adversarial_audit_test.zed`, `part20_cross_target_and_intrinsics_test.zed` | 100% parity in pure Zed |
| `zed-driver` | 829 | `selfhost_suite`..`selfhost_suite_part15`, `selfhost_bench_suite`, `pure_zed_gap_closure/t01..t11`, `pure_zed_pre_retire_parity/t01..t25`, `part16_*`..`part23_*`, and all 9 subsystem suites (`zed/tests/{syntax,types_domains,loops_gen,ad_calculus,effects_caps,parallel_rc,stage_pe,diagnostics,bench_pmu}/`) | 100% semantic parity in pure Zed (except Rust host harnesses below) |
| `zedc` | 48 | `part6/t06_gardel_tooling_and_codecs.zed`, `part11/t03_cross_target_cli_and_triples.zed`, `part12/{t04,t07}`, `part15/t01..t05`, `part18_cli_flags_and_reject_parity_test.zed`, plus `release-v0.0.1.yml` native CLI self-test | 100% parity in pure Zed + CI CLI self-test |
| `zed-diag`, `zed-ds`, `zed-hash`, `zed-intern`, `zed-span` | 15 | Exercised directly across `zed/tests/diagnostics/`, `part15/t05_diagnostic_spans_and_error_recovery.zed`, and `zed/selfhost/{diag,ds,hash,intern,span}/` | 100% parity in pure Zed |
| `xtask`, `zed-benchkit` | 4 | **Rust-host-only tooling** (`cargo` DAG check, Lean baseline check, Markdown/prose hygiene scanner, `CountingAllocator` Rust harness); replaced post-retirement by pure-Zed CI steps in `docs/POST_RETIREMENT_CI_PLAN.md` | Rust-host-only (non-semantic) |

## Inherently Rust-Host-Only Tests (Not Ported to Pure Zed)

With Merge #181 (`zed/tests/pure_zed_gap_closure/t01..t11`) closing all `212` remaining semantic test gaps, **zero** language, type-system, solver, staging, optimizer, verifier, codegen, runtime, stdlib/prelude, or CLI semantic behaviors remain tested exclusively in Rust. The only non-ported Rust files exist solely to test the temporary Cargo workspace or wrap pure-Zed suites in `cargo test`, and retire naturally alongside `crates/` and `Cargo.toml`:

- `crates/xtask/tests/` (`1` file) — Cargo workspace DAG, Lean baseline lock, and Rust source hygiene checks (pure-Zed CI equivalents specified in `docs/POST_RETIREMENT_CI_PLAN.md`).
- `crates/zed-benchkit/tests/` (`3` files) — Rust `#[global_allocator]` `CountingAllocator` unit tests (pure-Zed PMU scaling coverage lives in `zed/tests/bench_pmu/` and `zed/tests/selfhost_bench_suite/`).
- Rust-host differential driver wrappers (`crates/zed-driver/tests/r*_selfhost_suite*.rs`, `r10_pure_zed_test_suite_parity.rs`, `r9_design_prompt_verify.rs`, `r10_release_ci_and_bootstrap_docs.rs`) — meta-harnesses that invoke `zed-driver` in-process; post-retirement, `release-v0.0.1.yml` and `ci.yml` execute the pure-Zed suites (`zed/tests/{syntax,types_domains,loops_gen,ad_calculus,effects_caps,parallel_rc,stage_pe,diagnostics,bench_pmu}/`, `zed/tests/selfhost_suite`, `zed/tests/selfhost_suite_part2`..`part15`, `zed/tests/selfhost_bench_suite`, `zed/tests/part16_*`..`part23_*`, `zed/tests/pure_zed_gap_closure/t01..t11`, and `zed/tests/pure_zed_pre_retire_parity/t01..t25`) directly via the bootstrapped `zedc` binary (`zedc check --deny-warnings --dot-assign` and `zedc test --no-cache --dot-assign`).
