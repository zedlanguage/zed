//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks + negative controls for
//! `R7-01/rt-compile` (`zed-stage::rt_compile`), proving:
//! 1. Key computation + bounded `RtCompileCache` insertion scales `O(N)` (`<= 9.0x`).
//! 2. End-to-end runtime Futamura projection scales `O(N)` (`<= 9.0x`).
//! 3. `RtCompileCache::lookup` is strictly `O(1)` (`<= 1.5x`) with `0 -> 0 B` (`ExpectZero`).
//! 4. `RtCompileCache::touch_and_get` (LRU recency promotion) is strictly `O(1)` (`<= 1.5x`)
//!    with `0 -> 0 B` (`ExpectZero`).
//! 5. Explicit negative controls prove every expectation fails when violated.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;
use std::sync::atomic::{AtomicBool, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType,
    plan_module_rc,
};

use zed_stage::bta::BtaSeeds;
use zed_stage::mix::MixStats;
use zed_stage::residual::{ResidualZir, StageSideTable};
use zed_stage::rt_compile::{
    CachedProjection, CompileCapabilityGrant, EvictionPolicy, InputTaint, RtCompileCache,
    RtCompileConfig, RtCompileKey, RtCompileOutcome, RtCompileRequest, StaticInput,
    compute_rt_compile_key, project_rt_compile,
};
use zed_stage::{MixResidualCache, SpecArg, StageLimits};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report
        .bytes_ratio
        .ok_or("expected measurable bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

fn assert_o1_zero_alloc(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes=({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn build_linear_chain_module(
    n_ops: usize,
    interner: &mut Interner,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("chain");
    let (fid, rid, _) = b.begin_function(
        fname,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, mut acc) = b.emit_load_param(rid, 0, int_f.clone(), sp)?;
    let (_, dyn_x) = b.emit_load_param(rid, 1, int_f.clone(), sp)?;
    let (_, one) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    for _ in 0..n_ops {
        let (_, next) = b.emit_prim(rid, PrimOp::Add, &[acc, one], int_f.clone(), sp)?;
        acc = next;
    }
    let (_, final_v) = b.emit_prim(rid, PrimOp::Add, &[acc, dyn_x], int_f, sp)?;
    b.set_region_results(rid, &[final_v])?;
    b.emit_return(rid, &[final_v], sp)?;
    b.set_entry(fid);
    Ok((b.finish(), fid))
}

fn make_stub_residual(interner: &mut Interner) -> Result<ResidualZir, Box<dyn Error>> {
    let (m, _) = build_linear_chain_module(1, interner)?;
    let rc = plan_module_rc(&m)?;
    let tree_shake_stats = zed_stage::identity_tree_shake_stats(&m);
    Ok(ResidualZir {
        pre_spec_hash: Digest::ZERO,
        residual_module: m,
        residual_rc_plan: rc,
        side_table: StageSideTable::default(),
        folded_values: 0,
        pruned_branches: 0,
        tree_shake_stats,
    })
}

fn make_key(
    i: usize,
    seeds: &BtaSeeds,
    cfg: &RtCompileConfig,
    interner: &Interner,
) -> RtCompileKey {
    let mut bytes = [0u8; 32];
    bytes[..8].copy_from_slice(&(i as u64).to_le_bytes());
    compute_rt_compile_key(
        Digest::from_bytes(bytes),
        Some(FuncId(0)),
        &[SpecArg::Const(ConstVal::Int(Int::from(i as i64)))],
        seeds,
        cfg,
        interner,
    )
}

#[test]
fn rt_compile_pmu_scaling_and_negative_controls() -> TestRes {
    let mut stub_interner = Interner::new();
    let shared_stub = make_stub_residual(&mut stub_interner)?;
    let bench_err = AtomicBool::new(false);

    // 1. Key computation + bounded RtCompileCache insertion: 64 -> 512 (O(N), <= 9.0x).
    let r_ins = check_scaling(
        "rt_compile_key_and_cache_insert_64_to_512",
        64,
        5,
        |n| {
            (
                n,
                Interner::new(),
                BtaSeeds::default(),
                RtCompileConfig::default(),
                shared_stub.clone(),
            )
        },
        |(n, interner, seeds, cfg, stub)| {
            let Ok(mut cache) = RtCompileCache::new(*n + 8, 1 << 24, EvictionPolicy::Lru) else {
                bench_err.store(true, Ordering::Relaxed);
                return black_box((0usize, RtCompileCache::default()));
            };
            let mut acc = 0usize;
            for i in 0..*n {
                let key = make_key(i, seeds, cfg, interner);
                let ok = cache.insert(CachedProjection {
                    key,
                    residual: stub.clone(),
                    pre_spec_hash: Digest::ZERO,
                    residual_hash: Digest::ZERO,
                    target_func: Some(FuncId(0)),
                    surviving_params: Vec::new(),
                    stats: MixStats::default(),
                    equiv_cert: None,
                    estimated_bytes: 256,
                    hit_count: 0,
                });
                acc += usize::from(ok);
            }
            black_box((acc, cache))
        },
    )?;
    assert!(!bench_err.load(Ordering::Relaxed));
    assert_linear_report(&r_ins)?;

    // 2. End-to-end runtime Futamura projection: 32 -> 256 static chain ops (O(N), <= 9.0x).
    let r_proj = check_scaling(
        "rt_compile_futamura_project_32_to_256",
        32,
        5,
        |n| {
            let mut interner = Interner::new();
            let (module, fid) = match build_linear_chain_module(n, &mut interner) {
                Ok(pair) => pair,
                Err(_) => {
                    bench_err.store(true, Ordering::Relaxed);
                    (ZirModule::default(), FuncId(0))
                }
            };
            let cap = CompileCapabilityGrant::new(1, "bench", StageLimits::default());
            let seeds = BtaSeeds::default();
            let cfg = RtCompileConfig::default();
            let inputs = [
                StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(5)))),
                StaticInput::dynamic(),
            ];
            (RefCell::new(interner), module, fid, cap, seeds, cfg, inputs)
        },
        |(interner_cell, module, fid, cap, seeds, cfg, inputs)| {
            let mut cache = RtCompileCache::default();
            let mut mix_cache = MixResidualCache::default();
            let mut interner = interner_cell.borrow_mut();
            let req = RtCompileRequest {
                pre_spec: module,
                target: Some(*fid),
                static_inputs: inputs,
                source_taint: InputTaint::Clean,
                seeds,
                capability: Some(cap),
                config: cfg.clone(),
            };
            let out = project_rt_compile(&req, &mut cache, &mut mix_cache, &mut interner);
            if !matches!(out, Ok(RtCompileOutcome::Compiled { .. })) {
                bench_err.store(true, Ordering::Relaxed);
            }
            black_box((out, cache, mix_cache))
        },
    )?;
    assert!(!bench_err.load(Ordering::Relaxed));
    assert_linear_report(&r_proj)?;

    // 3. O(1) zero-allocation cache lookup across 256 -> 2048 resident entries (`ExpectZero`, <= 1.5x).
    let r_lookup = check_scaling(
        "rt_compile_cache_lookup_o1_256_to_2048",
        256,
        7,
        |n| {
            let interner = Interner::new();
            let seeds = BtaSeeds::default();
            let cfg = RtCompileConfig::default();
            let mut cache = RtCompileCache::new(n + 8, 1 << 24, EvictionPolicy::Lru)
                .unwrap_or_else(|_| {
                    bench_err.store(true, Ordering::Relaxed);
                    RtCompileCache::default()
                });
            let mut probes = Vec::with_capacity(64);
            for i in 0..n {
                let key = make_key(i, &seeds, &cfg, &interner);
                let _ = cache.insert(CachedProjection {
                    key,
                    residual: shared_stub.clone(),
                    pre_spec_hash: Digest::ZERO,
                    residual_hash: Digest::ZERO,
                    target_func: Some(FuncId(0)),
                    surviving_params: Vec::new(),
                    stats: MixStats::default(),
                    equiv_cert: None,
                    estimated_bytes: 256,
                    hit_count: 0,
                });
                if i < 64 {
                    probes.push(key);
                }
            }
            (cache, probes)
        },
        |(cache, probes)| {
            let mut hits = 0usize;
            for _ in 0..256 {
                for key in probes {
                    if cache.lookup(black_box(key)).is_some() {
                        hits += 1;
                    }
                }
            }
            black_box(hits)
        },
    )?;
    assert!(!bench_err.load(Ordering::Relaxed));
    assert_o1_zero_alloc(&r_lookup)?;

    // 4. O(1) zero-allocation LRU recency promotion (`touch_and_get`) across 256 -> 2048 entries!
    let r_lru = check_scaling(
        "rt_compile_lru_touch_o1_256_to_2048",
        256,
        7,
        |n| {
            let interner = Interner::new();
            let seeds = BtaSeeds::default();
            let cfg = RtCompileConfig::default();
            let mut cache = RtCompileCache::new(n + 8, 1 << 24, EvictionPolicy::Lru)
                .unwrap_or_else(|_| {
                    bench_err.store(true, Ordering::Relaxed);
                    RtCompileCache::default()
                });
            let mut oldest = Vec::with_capacity(32);
            for i in 0..n {
                let key = make_key(i, &seeds, &cfg, &interner);
                let _ = cache.insert(CachedProjection {
                    key,
                    residual: shared_stub.clone(),
                    pre_spec_hash: Digest::ZERO,
                    residual_hash: Digest::ZERO,
                    target_func: Some(FuncId(0)),
                    surviving_params: Vec::new(),
                    stats: MixStats::default(),
                    equiv_cert: None,
                    estimated_bytes: 256,
                    hit_count: 0,
                });
                if i < 32 {
                    oldest.push(key);
                }
            }
            (RefCell::new(cache), oldest)
        },
        |(cache_cell, oldest)| {
            let mut cache = cache_cell.borrow_mut();
            let mut hits = 0u64;
            for _ in 0..256 {
                for key in oldest {
                    if let Some(entry) = cache.touch_and_get(black_box(key)) {
                        hits += entry.hit_count;
                    }
                }
            }
            black_box(hits)
        },
    )?;
    assert!(!bench_err.load(Ordering::Relaxed));
    assert_o1_zero_alloc(&r_lru)?;

    // 5. Negative controls proving work-cap, ExpectZero, MustAllocate, and Sublinear all fail!
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_rt_compile",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_err,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(matches!(
        r_ins.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(
        r_lookup
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    assert!(
        r_ins
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}
