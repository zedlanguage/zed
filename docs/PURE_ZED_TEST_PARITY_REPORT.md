# Pure-Zed Test Parity Closure Report (`selfhost_suite` + `part2`..`part15`)

This report maps every Rust integration test suite under `crates/*/tests/` (2,040 test source files across 22 workspace crates) to its pure-Zed verification coverage across `zed/tests/selfhost_suite/` through `zed/tests/selfhost_suite_part15/` and the standalone pure-Zed suites (`zed/tests/{syntax,types_domains,loops_gen,parallel_rc,stage_pe,ad_calculus,diagnostics,selfhost_bench_suite}/`).

## Summary of Pure-Zed Selfhost Suites

| Suite Directory | Focus Area | Pure-Zed Modules |
| --- | --- | ---: |
| `zed/tests/selfhost_suite/` | Core semantics, subtyping/poly, collections/DBSP/parallel, binary & text grammars, units/AD, kernels | 7 |
| `zed/tests/selfhost_suite_part2/` | Linkers/binary formats, ML libs smoke, net/stdlib codecs, GPU floats/ints, taint/`@cryptosafe`, PE/records | 6 |
| `zed/tests/selfhost_suite_part3/` | Closures/HOF/recursion, collection laws/immutability, control flow/loops, error handling/contracts, exact/interval math, UTF-8/rope | 6 |
| `zed/tests/selfhost_suite_part4/` | Compression & crypto vectors, graph/tree algorithms, linalg/numerical methods, parsing/serialization stress, symbolic algebra/units, wavefront DP/parallel folds | 6 |
| `zed/tests/selfhost_suite_part5/` | Binary grammars TCP/IP, bitvector domains/peepholes, compat-diff/trace-replay, GPU numeric emulation, ML & HTTP end-to-end | 5 |
| `zed/tests/selfhost_suite_part6/` | W4/W8 fast carriers, wavefront DP & recurrences, GPU float/int spectrum, cross-target ABI/linkers, MOP verify & Lemire tiers, Gardel tooling/codecs | 6 |
| `zed/tests/selfhost_suite_part7/` | PE universal unification, symbolic unit calculus, DBSP frames/reactive, live-evolve/scope graphs, DataFrame/VFS/codecs, crypto/TLS/HDL/MCU | 6 |
| `zed/tests/selfhost_suite_part8/` | W9 C-parity/fast ops, SMT float & BV peepholes, backend superopt/ICF, net protocols/tooling, loop generations/primed reads, symbolic units/binary grammars | 6 |
| `zed/tests/selfhost_suite_part9/` | Arch/platform intrinsics, cross-target linkers, ABI/regalloc/sched, HttpArena net, GPU FP/int types, Gardel/DBSP/wavefront, W8/W9 C-parity/superopt | 7 |
| `zed/tests/selfhost_suite_part10/` | Arch intrinsics/GPU emulation, ports/replay/signals/EINTR, FFI ABI/arena/ctor ban, codecs/archives/DoS guards, AD kinks/units/FPTaylor, verify certs/e-graph/RC soundness | 6 |
| `zed/tests/selfhost_suite_part11/` | Wave O1-A fastdiv/BV peepholes, Wave O4-A horizontal SLP & `@cryptosafe`, Step 10C CLI triples, Step 9A/9B low-float CPU emulation, Z3 peepholes/domains, selfhost driver oracle & `libzed` rebind | 6 |
| `zed/tests/selfhost_suite_part12/` | Final parity closure: W4/W8 tag completeness (`FlatI64`/`FlatF64`/`FlatMap`/`SmallString`/`SmallBytes`), Wave O2-A mutual tail-call SCC contification, Wave O6/O7 byte/record/LICM/union-array, Step 6 Gardel & W7/W8 wavefront boundaries, native surface symbolic calculus with SI units & Boolean normal forms, Step 9A 15-float + sub-byte ints, Step 10C 7-target triples, fail-closed negative controls | 8 |
| `zed/tests/selfhost_suite_part13/` | Z3 Pass 2 domain-guided arithmetic (`abs`/`shl`/`shr`/`div`/`mod`), congruence transfers & e-graph Pass 2 identities, Wave O8 `Gamma` branch-predicate refinement & pure `Theta` general LICM, Wave O11 boxed-int/`TupleGet`/`match_plan` skip & stack-fast workloads (`mergesort`, `primes_sieve`, `word_freq_hash`), Batch 2 archive/range regressions & fail-closed negative controls | 7 |
| `zed/tests/selfhost_suite_part14/` | Wave O10 `FlatF64`/`Bytes` fast paths & `Theta` loop-builder preallocation, Wave O12 small-helper inlining & scalar tuple/record returns, e-graph rules 20..=30 replay, arch/PE selfhost closure | 6 |
| `zed/tests/selfhost_suite_part15/` | LSP JSON-RPC/hover/completion, `CanonFmt` & ZedDoc parity, agent query/edit & dirty-cone, package manifest & capability lattice, diagnostic spans & error recovery, design/wiki nomenclature audit | 6 |

## Crate-by-Crate Rust-to-Pure-Zed Coverage Mapping

| Rust Crate (`crates/*/tests/`) | Rust Test Files | Pure-Zed Coverage Mapping | Status |
| --- | ---: | --- | --- |
| `zed-syntax` | 50 | `zed/tests/syntax/`, `selfhost_suite/core_semantics.zed`, `part3/control_flow_and_loops.zed`, `part8/t05_loop_generations_and_primed_reads.zed` | Covered in pure Zed |
| `zed-types` | 44 | `zed/tests/types_domains/`, `selfhost_suite/types_subtyping_poly.zed`, `part6/t03_gpu_float_int_spectrum.zed`, `part12/t06_low_float_and_subbyte_ints.zed` | Covered in pure Zed |
| `zed-resolve` | 32 | `selfhost_suite/core_semantics.zed`, `part7/t04_live_evolve_and_scope_graphs.zed`, `part11/t06_selfhost_driver_oracle_and_libzed_rebind.zed` | Covered in pure Zed |
| `zed-check` | 240 | `zed/tests/types_domains/`, `zed/tests/diagnostics/`, `selfhost_suite_part3/error_handling_and_contracts.zed`, `part7/t02_symbolic_unit_calculus.zed`, `part12/t05_symbolic_unit_calculus.zed`, `part12/t08_negative_controls_and_invariants.zed` | Covered in pure Zed |
| `zed-domains` | 46 | `zed/tests/types_domains/`, `part5/bitvector_domains_and_peepholes.zed`, `part11/t05_z3_peephole_and_domain_invariants.zed` | Covered in pure Zed |
| `zed-num` | 12 | `part3/math_exact_and_interval.zed`, `part6/t03_gpu_float_int_spectrum.zed`, `part11/t04_low_float_cpu_emulation_edge_cases.zed`, `part12/t06_low_float_and_subbyte_ints.zed` | Covered in pure Zed |
| `zed-zir` | 157 | `part2/staging_pe_and_records.zed`, `part6/t05_mop_verify_and_lemire_tiers.zed`, `part9/t01_arch_platform_intrinsics.zed`, `part10/t02_ports_replay_signals_and_eintr.zed` | Covered in pure Zed |
| `zed-stage` | 62 | `zed/tests/stage_pe/`, `part2/staging_pe_and_records.zed`, `part7/t01_pe_universal_unification.zed` | Covered in pure Zed |
| `zed-opt` | 115 | `zed/tests/ad_calculus/`, `part8/t01..t03`, `part11/t01_fastdiv_bv_peephole.zed`, `part11/t02_slp_horizontal_vec_and_cryptosafe.zed`, `part12/t02_wave_o2_contify_scc.zed`, `part12/t03_wave_o6_o7_byte_and_licm.zed`, `part12/t05_symbolic_unit_calculus.zed`, `part13/t02_congruence_and_egraph_pass2.zed`, `part13/t03_wave_o8_gamma_refine.zed`, `part13/t04_wave_o8_theta_licm.zed` | Covered in pure Zed |
| `zed-verify` | 135 | `part6/t05_mop_verify_and_lemire_tiers.zed`, `part10/t06_verify_certs_egraph_and_rc_soundness.zed`, `part11/t05_z3_peephole_and_domain_invariants.zed`, `part12/t02_wave_o2_contify_scc.zed`, `part12/t08_negative_controls_and_invariants.zed` | Covered in pure Zed |
| `zed-kernel` | 67 | `selfhost_suite/core_semantics.zed`, `zed/tests/loops_gen/`, `part3/*`, `part12/t01..t08` (4-way kernel parity) | Covered in pure Zed |
| `zed-rt` | 205 | `zed/tests/parallel_rc/`, `part6/t01_w4_w8_fast_carriers.zed`, `part10/t02_ports_replay_signals_and_eintr.zed`, `part10/t03_ffi_abi_arena_and_ctor_ban.zed`, `part12/t01_w4_w8_tag_completeness.zed`, `part12/t04_gardel_and_wavefront_edges.zed` | Covered in pure Zed |
| `zed-codegen` | 104 | `part2/linkers_and_binary_formats.zed`, `part6/t04_cross_target_abi_and_linkers.zed`, `part9/t02_cross_target_linkers.zed`, `part9/t03_abi_regalloc_sched.zed`, `part10/t01_arch_intrinsics_and_gpu_emulation.zed`, `part12/t06_low_float_and_subbyte_ints.zed`, `part13/t01_z3_pass2_domain_arith.zed`, `part13/t05_wave_o11_boxed_int_and_match_skip.zed`, `part13/t06_wave_o11_stack_fast_algos.zed` | Covered in pure Zed |
| `zed-driver` | 710 | `selfhost_suite`..`selfhost_suite_part15` + `selfhost_bench_suite` (end-to-end semantic, crypto/TLS, HttpArena, Gardel, wavefront, symbolic units, 7-target, and negative-control parity) | Covered in pure Zed (except Rust host harnesses below) |
| `zedc` | 42 | `part6/t06_gardel_tooling_and_codecs.zed`, `part11/t03_cross_target_cli_and_triples.zed`, `part12/t04_gardel_and_wavefront_edges.zed`, `part12/t07_cross_target_7plat_triples.zed`, plus `release-v0.0.1.yml` native CLI self-test | Covered in pure Zed + CI CLI gate |
| `zed-diag`, `zed-ds`, `zed-hash`, `zed-intern`, `zed-span` | 15 | Exercised transitively by all pure-Zed selfhost suites and `zed/selfhost/{diag,ds,hash,intern,span}/` | Covered in pure Zed |
| `xtask`, `zed-benchkit` | 4 | **Rust-host-only tooling** (`cargo` DAG check, Lean gate, MathJax doc check, `CountingAllocator` Rust harness); replaced post-retirement by pure-Zed CI gates in `docs/POST_RETIREMENT_CI_PLAN.md` | Rust-host-only (non-semantic) |

## Inherently Rust-Host-Only Tests (Not Ported to Pure Zed)

The following Rust test categories exist solely to validate the temporary Rust host compiler, Cargo workspace structure, or Rust-side FFI/allocator harnesses and retire naturally alongside `crates/` and `Cargo.toml`:

- `crates/xtask/tests/` — Cargo workspace DAG, Lean baseline gate, and doc hygiene checks (pure-Zed CI equivalents specified in `docs/POST_RETIREMENT_CI_PLAN.md`).
- `crates/zed-benchkit/tests/` — Rust `#[global_allocator]` `CountingAllocator` unit tests.
- Rust-host differential driver wrappers (`crates/zed-driver/tests/r*_selfhost_suite_part*.rs`, `r9_design_prompt_verify.rs`, `r10_release_ci_and_bootstrap_docs.rs`) — meta-harnesses that invoke `zed-driver` in-process; post-retirement, `release-v0.0.1.yml` executes the same `zed/tests/selfhost_suite_part1..13/*.zed` files directly via the bootstrapped `zedc` binary (`zedc check --deny-warnings --dot-assign` and `zedc test --no-cache --dot-assign`).
