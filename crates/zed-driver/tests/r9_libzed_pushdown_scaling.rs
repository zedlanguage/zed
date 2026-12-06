#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling verification suite and negative
//! controls for `R9-00/libzed-pushdown` (`libzed/tests/pushdown_bench.zed`):
//! 1. `bench_inc_plan_linear` (`O(V + E)` incremental DAG build + strata + batch, `MustAllocate`, `<= 9.0x`).
//! 2. `bench_egraph_linear` (`O(N)` e-graph saturation + acyclic extraction, `MustAllocate`, `<= 9.0x`).
//! 3. `bench_fixpoint_wto_linear` (`O(V + E)` Bourdoncle WTO chaotic fixpoint, `MustAllocate`, `<= 9.0x`).
//! 4. `bench_diff_patch_linear` (`O(V + E + |patch|)` diff + impact + atomic patch, `MustAllocate`, `<= 9.0x`).
//! 5. `bench_peg_ad_rpc_linear` (`O(N)` Packrat PEG + VJP AD + JSON-RPC + LRU/RC cache, `MustAllocate`, `<= 9.0x`).
//! 6. `bench_inc_early_cutoff_o1` (sublinear `O(1)` Adapton early-cutoff wave on `8x` larger DAG, `<= 1.5x`).
//! 7. `bench_cache_get_o1_expect_zero` (`O(1)` `FlatCache` lookup on `8x` larger cache, `0 -> 0 B` `ExpectZero`, `<= 1.5x`).
//! 8. `bench_o1_policies_expect_zero` (`O(1)` pushdown scalar policies, `0 -> 0 B` `ExpectZero`, `<= 1.5x`).
//! 9. Negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).

use std::error::Error;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, PackageConfig, compile_source, link_workspace_to_source,
    load_workspace_from_file,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct BenchJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl BenchJit {
    fn build() -> Result<Self, Box<dyn Error>> {
        let libzed = discover_libzed_root()?;
        let ws = load_workspace_from_file(
            &libzed.join("tests/pushdown_bench.zed"),
            &PackageConfig::default(),
        )?;
        assert!(!ws.has_errors(), "workspace errors: {:?}", ws.diagnostics);
        let mut src = link_workspace_to_source(&ws);
        src.push_str("\nmain() -> int = bench_o1_policies_expect_zero(1);\n");
        let unit = compile_source("pushdown_bench.zed", &src, CompileConfig::default())?;
        assert!(
            !unit.has_errors() && unit.diagnostics.is_empty(),
            "compile diagnostics:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: unit.atoms,
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing benchmark symbol `{name}`").into())
    }
}

fn discover_libzed_root() -> Result<PathBuf, Box<dyn Error>> {
    if let Some(raw) = std::env::var_os("ZED_LIBZED_DIR") {
        let candidate = PathBuf::from(raw);
        if candidate.join("zed.manifest").is_file() {
            return Ok(candidate);
        }
        return Err(format!(
            "ZED_LIBZED_DIR `{}` does not contain `zed.manifest`",
            candidate.display()
        )
        .into());
    }
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    for rel in ["../../../libzed", "../../libzed"] {
        let candidate = manifest_dir.join(rel);
        if candidate.join("zed.manifest").is_file() {
            return Ok(candidate);
        }
    }
    Err("libzed root not found: set ZED_LIBZED_DIR or place `libzed/` beside workspace".into())
}

fn log_rep(rep: &ScalingReport) {
    println!(
        "[r9_libzed_pushdown_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_preferred_linear(rep: &ScalingReport) -> TestRes {
    log_rep(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            rep.work_ratio
        );
        if let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
                rep.name,
                br
            );
        }
    }
    Ok(())
}

fn run_linear_n(bj: &BenchJit, name: &str, entry: &str, small_n: usize) -> TestRes {
    let sym = bj.sym(entry)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        name,
        small_n,
        5,
        |n| OwnedWord::from_scalar(Word::int(i64::try_from(n).unwrap_or(0))),
        |arg_res| -> Result<i64, String> {
            let Ok(arg) = arg_res else {
                return Err("arg failed".to_owned());
            };
            let out = bj
                .jit
                .call_by_name_owned(sym, &mut rt, &[arg])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected int".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "{name} returned non-positive sentinel {val}");
            Ok(black_box(val))
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0, "{name} leaked objects");
    assert_preferred_linear(&rep)
}

#[test]
fn r9_pushdown_linear_pmu_scaling_suite() -> TestRes {
    let bj = BenchJit::build()?;
    run_linear_n(
        &bj,
        "r9_pd_inc_plan_128_to_1024",
        "bench_inc_plan_linear",
        128,
    )?;
    run_linear_n(&bj, "r9_pd_egraph_64_to_512", "bench_egraph_linear", 64)?;
    run_linear_n(
        &bj,
        "r9_pd_fixpoint_wto_64_to_512",
        "bench_fixpoint_wto_linear",
        64,
    )?;
    run_linear_n(
        &bj,
        "r9_pd_diff_patch_128_to_1024",
        "bench_diff_patch_linear",
        128,
    )?;
    run_linear_n(
        &bj,
        "r9_pd_peg_ad_rpc_64_to_512",
        "bench_peg_ad_rpc_linear",
        64,
    )?;
    Ok(())
}

#[test]
fn r9_pushdown_early_cutoff_and_o1_cache_pmu_scaling() -> TestRes {
    let bj = BenchJit::build()?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Sublinear O(1) Adapton early-cutoff wave on 8x larger pre-built IncDag (`128 -> 1,024`).
    let sym_inc_build = bj.sym("bench_inc_build_fixture")?;
    let sym_inc_cut = bj.sym("bench_inc_early_cutoff_o1")?;
    let n_sm = OwnedWord::from_scalar(Word::int(128))?;
    let n_lg = OwnedWord::from_scalar(Word::int(1024))?;
    let dag_sm = bj
        .jit
        .call_by_name_owned(sym_inc_build, &mut rt, &[&n_sm])?;
    let dag_lg = bj
        .jit
        .call_by_name_owned(sym_inc_build, &mut rt, &[&n_lg])?;
    let cut_rep = check_scaling(
        "r9_pd_inc_early_cutoff_o1_128_to_1024",
        128,
        7,
        |n| if n == 128 { &dag_sm } else { &dag_lg },
        |dag| -> Result<i64, String> {
            let out = bj
                .jit
                .call_by_name_owned(sym_inc_cut, &mut rt, &[dag])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected int".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "early cutoff sentinel {val}");
            Ok(black_box(val))
        },
    )?;
    for w in [dag_sm, dag_lg, n_sm, n_lg] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "early cutoff leaked objects");
    log_rep(&cut_rep);
    cut_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    cut_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 2. Strictly O(1) zero-allocation FlatCache warm lookup on 8x larger cache (`256 -> 2,048`).
    let sym_c_build = bj.sym("bench_cache_build_fixture")?;
    let sym_c_get = bj.sym("bench_cache_get_o1_expect_zero")?;
    let c_sm_n = OwnedWord::from_scalar(Word::int(256))?;
    let c_lg_n = OwnedWord::from_scalar(Word::int(2048))?;
    let cache_sm = bj
        .jit
        .call_by_name_owned(sym_c_build, &mut rt, &[&c_sm_n])?;
    let cache_lg = bj
        .jit
        .call_by_name_owned(sym_c_build, &mut rt, &[&c_lg_n])?;
    let probe = OwnedWord::from_scalar(Word::int(42))?;
    let cache_rep = check_scaling(
        "r9_pd_flat_cache_o1_256_to_2048",
        256,
        7,
        |n| if n == 256 { &cache_sm } else { &cache_lg },
        |c| -> Result<i64, String> {
            let out = bj
                .jit
                .call_by_name_owned(sym_c_get, &mut rt, &[c, &probe])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected int".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "flat cache lookup sentinel {val}");
            Ok(black_box(val))
        },
    )?;
    for w in [cache_sm, cache_lg, c_sm_n, c_lg_n, probe] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "flat cache leaked objects");
    log_rep(&cache_rep);
    cache_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    cache_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 3. Strictly O(1) zero-allocation scalar policies (`100 -> 800`, `ExpectZero`).
    let sym_pol = bj.sym("bench_o1_policies_expect_zero")?;
    let pol_rep = check_scaling(
        "r9_pd_o1_policies_100_to_800",
        100,
        7,
        |n| OwnedWord::from_scalar(Word::int(i64::try_from(n).unwrap_or(0))),
        |arg_res| -> Result<i64, String> {
            let Ok(arg) = arg_res else {
                return Err("arg failed".to_owned());
            };
            let out = bj
                .jit
                .call_by_name_owned(sym_pol, &mut rt, &[arg])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected int".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "policy sentinel {val}");
            Ok(black_box(val))
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0, "policy leaked objects");
    log_rep(&pol_rep);
    pol_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    pol_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn r9_pushdown_negative_controls() -> TestRes {
    let quad_res = check_scaling(
        "r9_pd_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let alloc_rep = check_scaling(
        "r9_pd_neg_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r9_pd_neg_sublinear",
        1024,
        3,
        |n| {
            (0..n as u64)
                .map(|i| i.wrapping_mul(31) ^ 0x9e37_79b9)
                .collect::<Vec<u64>>()
        },
        |xs| {
            let mut acc: u64 = 1;
            for &x in xs {
                acc = acc.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(x);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
