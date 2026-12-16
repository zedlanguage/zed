#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling verification suite and negative
//! controls for the pure-Zed `libzed::vfs` VFS & `PerceusResource` suite
//! (`libzed/tests/vfs_bench.zed`):
//! 1. `bench_vfs_walk_and_teardown_linear` (`O(N)` iterative VFS walk + Perceus
//!    DAG resource teardown, `MustAllocate`, `<= 9.0x`).
//! 2. `bench_vfs_o1_slice_close_policy` (`O(1)` nested zero-copy `VfsSlice`
//!    subslice/read + idempotent `close()` + `idempotentWrite` check,
//!    `0 -> 0 B` `ExpectZero`, `<= 1.5x`).
//! 3. `bench_vfs_ologk_lru_evict_and_touch` (`O(log K)` binary min-heap LRU
//!    eviction & touch over `K = 64 -> 512`, `MustAllocate`, `<= 2.0x`).
//! 4. Negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`,
//!    `SublinearLimitExceeded`).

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

struct VfsBenchJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl VfsBenchJit {
    fn build() -> Result<Self, Box<dyn Error>> {
        let libzed = discover_libzed_root()?;
        let ws = load_workspace_from_file(
            &libzed.join("tests/vfs_bench.zed"),
            &PackageConfig::default(),
        )?;
        assert!(!ws.has_errors(), "workspace errors: {:?}", ws.diagnostics);
        let mut src = link_workspace_to_source(&ws);
        src.push_str("\nmain() -> int = bench_vfs_build_raw_fixture(64).len;\n");
        let unit = compile_source("vfs_bench.zed", &src, CompileConfig::default())?;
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
        "[r9_libzed_vfs_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

#[test]
fn r9_vfs_walk_and_teardown_linear_pmu_scaling() -> TestRes {
    let bj = VfsBenchJit::build()?;
    let sym_wfix = bj.sym("bench_vfs_build_walk_fixture")?;
    let sym_pfix = bj.sym("bench_vfs_build_res_pool_fixture")?;
    let sym_run = bj.sym("bench_vfs_walk_and_teardown_linear")?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);

    // Pre-build 1x and 8x VFS & resource fixtures strictly outside the PMU measurement window.
    let n_sm = OwnedWord::from_scalar(Word::int(16))?;
    let n_lg = OwnedWord::from_scalar(Word::int(128))?;
    let wf_sm = bj.jit.call_by_name_owned(sym_wfix, &mut rt, &[&n_sm])?;
    let wf_lg = bj.jit.call_by_name_owned(sym_wfix, &mut rt, &[&n_lg])?;
    let pf_sm = bj.jit.call_by_name_owned(sym_pfix, &mut rt, &[&n_sm])?;
    let pf_lg = bj.jit.call_by_name_owned(sym_pfix, &mut rt, &[&n_lg])?;

    let rep = check_scaling(
        "r9_vfs_walk_and_res_teardown_16_to_128",
        16,
        5,
        |n| {
            if n == 16 {
                (&wf_sm, &pf_sm)
            } else {
                (&wf_lg, &pf_lg)
            }
        },
        |&(wf, pf)| -> Result<i64, String> {
            let out = bj
                .jit
                .call_by_name_owned(sym_run, &mut rt, &[wf, pf])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected int".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "walk+teardown sentinel {val}");
            Ok(black_box(val))
        },
    )?;

    for w in [wf_sm, wf_lg, pf_sm, pf_lg, n_sm, n_lg] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "walk+teardown leaked objects");
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "walk+teardown work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
        if let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "walk+teardown bytes {:.2}x > {PREFERRED_RATIO:.2}x",
                br
            );
        }
    }
    Ok(())
}

#[test]
fn r9_vfs_o1_nested_slice_close_policy_expect_zero_pmu_scaling() -> TestRes {
    let bj = VfsBenchJit::build()?;
    let sym_sfix = bj.sym("bench_vfs_build_o1_slice_fixture")?;
    let sym_pfix = bj.sym("bench_vfs_build_o1_closed_pool")?;
    let sym_pol = bj.sym("bench_vfs_build_o1_policy_fixture")?;
    let sym_run = bj.sym("bench_vfs_o1_slice_close_policy")?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);

    // Pre-build 1x and 8x nested slices, closed pools & policy strictly outside PMU.
    let n_sm = OwnedWord::from_scalar(Word::int(64))?;
    let n_lg = OwnedWord::from_scalar(Word::int(512))?;
    let sf_sm = bj.jit.call_by_name_owned(sym_sfix, &mut rt, &[&n_sm])?;
    let sf_lg = bj.jit.call_by_name_owned(sym_sfix, &mut rt, &[&n_lg])?;
    let cp_sm = bj.jit.call_by_name_owned(sym_pfix, &mut rt, &[&n_sm])?;
    let cp_lg = bj.jit.call_by_name_owned(sym_pfix, &mut rt, &[&n_lg])?;
    let pol_fix = bj.jit.call_by_name_owned(sym_pol, &mut rt, &[])?;

    let rep = check_scaling(
        "r9_vfs_o1_slice_close_policy_64_to_512",
        64,
        7,
        |n| {
            if n == 64 {
                (&sf_sm, &cp_sm)
            } else {
                (&sf_lg, &cp_lg)
            }
        },
        |&(sf, cp)| -> Result<i64, String> {
            let out = bj
                .jit
                .call_by_name_owned(sym_run, &mut rt, &[sf, cp, &pol_fix])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected int".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "o1 slice+close+policy sentinel {val}");
            Ok(black_box(val))
        },
    )?;

    for w in [sf_sm, sf_lg, cp_sm, cp_lg, pol_fix, n_sm, n_lg] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "o1 slice+close leaked objects");
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn r9_vfs_ologk_lru_evict_pmu_scaling() -> TestRes {
    let bj = VfsBenchJit::build()?;
    let sym_lfix = bj.sym("bench_vfs_build_lru_fixture")?;
    let sym_run = bj.sym("bench_vfs_ologk_lru_evict_and_touch")?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);

    // Pre-build full 64-entry and 512-entry LRU fixtures strictly outside PMU.
    let k_sm = OwnedWord::from_scalar(Word::int(64))?;
    let k_lg = OwnedWord::from_scalar(Word::int(512))?;
    let lf_sm = bj.jit.call_by_name_owned(sym_lfix, &mut rt, &[&k_sm])?;
    let lf_lg = bj.jit.call_by_name_owned(sym_lfix, &mut rt, &[&k_lg])?;

    let rep = check_scaling(
        "r9_vfs_ologk_lru_evict_64_to_512",
        64,
        5,
        |k| if k == 64 { &lf_sm } else { &lf_lg },
        |lf| -> Result<i64, String> {
            let out = bj
                .jit
                .call_by_name_owned(sym_run, &mut rt, &[lf])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected int".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "ologk lru sentinel {val}");
            Ok(black_box(val))
        },
    )?;

    for w in [lf_sm, lf_lg, k_sm, k_lg] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "ologk lru leaked objects");
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    Ok(())
}

#[test]
fn r9_vfs_pmu_negative_controls() -> TestRes {
    let bj = VfsBenchJit::build()?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Quadratic blowup caught by WorkLimitExceeded.
    let quad_res = check_scaling(
        "r9_vfs_neg_quadratic",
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
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_res:?}"
    );

    // 2. Hidden heap allocation caught by UnexpectedAllocation under ExpectZero.
    let alloc_rep = check_scaling(
        "r9_vfs_neg_alloc",
        32,
        3,
        |n| n,
        |&n| {
            // Fixed-size pure baseline (>= ~50k instructions, identical at 1x and 8x) keeps
            // RetiredInstructions ratio ~1.0x so ExpectZero deterministically trips
            // UnexpectedAllocation instead of VM PMU noise tripping WorkLimitExceeded.
            let mut acc: u64 = 0;
            for i in 0u64..16_384 {
                acc = acc.wrapping_add(i.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (i >> 3));
            }
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(acc.wrapping_add(v.len() as u64))
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );

    // 3. Genuine pure-Zed O(N) scan caught by SublinearLimitExceeded under O(1) bound.
    verify_sublinear_neg_control(&bj, &mut rt)
}

fn verify_sublinear_neg_control(bj: &VfsBenchJit, rt: &mut RtContext) -> TestRes {
    let sym_raw_fix = bj.sym("bench_vfs_build_raw_fixture")?;
    let sym_scan = bj.sym("bench_vfs_linear_scan_neg")?;
    let n_sm = OwnedWord::from_scalar(Word::int(1024))?;
    let n_lg = OwnedWord::from_scalar(Word::int(8192))?;
    let buf_sm = bj.jit.call_by_name_owned(sym_raw_fix, rt, &[&n_sm])?;
    let buf_lg = bj.jit.call_by_name_owned(sym_raw_fix, rt, &[&n_lg])?;
    let lin_rep = check_scaling(
        "r9_vfs_neg_sublinear_scan",
        1024,
        3,
        |n| if n == 1024 { &buf_sm } else { &buf_lg },
        |buf| -> Result<i64, String> {
            let out = bj
                .jit
                .call_by_name_owned(sym_scan, rt, &[buf])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected int".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "linear scan neg sentinel {val}");
            Ok(black_box(val))
        },
    )?;
    for w in [buf_sm, buf_lg, n_sm, n_lg] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "linear scan neg leaked objects");
    assert!(
        matches!(
            lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded, got work={:.2}x",
        lin_rep.work_ratio
    );
    Ok(())
}
