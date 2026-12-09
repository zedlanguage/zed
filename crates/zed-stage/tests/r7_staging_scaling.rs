//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R7-01/stage-suite`, proving:
//! 1. Corpus `#10` regex specialization pipeline scales `O(N)` (`16 -> 128` states).
//! 2. Interleaved multi-cone scheduling scales `O(N)` (`64 -> 512` cones,
//!    strictly enforcing `max_check_executions <= 1`).
//! 3. `RtCompileCache::lookup` is strictly `O(1)` (`<= 1.5x`) with `0 -> 0 B`
//!    (`BytesExpectation::ExpectZero`).
//! 4. Explicit negative controls prove work-cap (`WorkLimitExceeded`),
//!    `ExpectZero` (`UnexpectedAllocation`), `MustAllocate`, and `Sublinear`
//!    checks all fail when violated.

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
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType,
    plan_module_rc,
};

use zed_stage::bta::BtaSeeds;
use zed_stage::interleave::{
    DagSettleHooks, InterleaveDagScheduler, InterleaveOutcome, ParallelDagExecutor, ReadyConeItem,
    SerialConeRunner,
};
use zed_stage::mix::MixStats;
use zed_stage::residual::{ResidualZir, StageSideTable};
use zed_stage::rt_compile::{
    CachedProjection, CompileCapabilityGrant, EvictionPolicy, InputTaint, RtCompileCache,
    RtCompileConfig, RtCompileKey, RtCompileOutcome, RtCompileRequest, StaticInput,
    compute_rt_compile_key, project_rt_compile,
};
use zed_stage::{CompileDag, CompileNodeKind, EdgeKind, MixResidualCache, SpecArg, StageLimits};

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

/// Builds an `n_states`-state static regex pattern matcher module `match_states(pat_seed, ch)`
/// where each state tests a byte range derived statically from `pat_seed` and combines results
/// onto the dynamic `ch` edge (scaling strictly `O(n_states)` through BTA + `mix` + RC verify).
fn build_regex_states_module(
    n_states: usize,
    interner: &mut Interner,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("match_states");
    let (fid, rid, _) = b.begin_function(
        fname,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, pat_seed) = b.emit_load_param(rid, 0, int_f.clone(), sp)?;
    let (_, ch) = b.emit_load_param(rid, 1, int_f.clone(), sp)?;
    let (_, one) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, mut state_bound) =
        b.emit_prim(rid, PrimOp::Add, &[pat_seed, one], int_f.clone(), sp)?;
    let (_, mut ok) = b.emit_const(rid, ConstVal::Bool(true), bool_f.clone(), sp)?;
    for _ in 0..n_states {
        let (_, next_bound) =
            b.emit_prim(rid, PrimOp::Add, &[state_bound, one], int_f.clone(), sp)?;
        let (_, cmp) = b.emit_prim(rid, PrimOp::Ge, &[ch, next_bound], bool_f.clone(), sp)?;
        let (_, next_ok) = b.emit_prim(rid, PrimOp::And, &[ok, cmp], bool_f.clone(), sp)?;
        state_bound = next_bound;
        ok = next_ok;
    }
    b.set_region_results(rid, &[ok])?;
    b.emit_return(rid, &[ok], sp)?;
    b.set_entry(fid);
    Ok((b.finish(), fid))
}

fn build_multi_cone_dag(n_cones: usize) -> (CompileDag, Vec<u32>) {
    let sp = Span::synthetic();
    let mut dag = CompileDag::new();
    let mut unit_ids = Vec::with_capacity(n_cones * 3);
    for i in 0..n_cones {
        let k = i as u32;
        let pe = dag.add_node(
            CompileNodeKind::EvalPe {
                expr: ExprId(k * 3),
                def: Some(DefId(k * 3)),
                key_hash: Digest::ZERO,
            },
            format!("pe_{k}"),
            sp,
        );
        unit_ids.push(k % 8);
        let chk = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(k * 3),
                def: Some(DefId(k * 3 + 1)),
            },
            format!("chk_{k}"),
            sp,
        );
        unit_ids.push(k % 8);
        let spec = dag.add_node(
            CompileNodeKind::PeSpecialize {
                def: DefId(k * 3 + 1),
                spec_key: Digest::ZERO,
            },
            format!("spec_{k}"),
            sp,
        );
        unit_ids.push(k % 8);
        dag.add_edge(pe, chk, EdgeKind::PeOutcome);
        dag.add_edge(chk, spec, EdgeKind::HardDep);
    }
    (dag, unit_ids)
}

struct ConeBenchExec;

impl DagSettleHooks for ConeBenchExec {}

impl ParallelDagExecutor for ConeBenchExec {
    fn eval_once(&self, _dag: &CompileDag, item: ReadyConeItem) -> InterleaveOutcome {
        if item.is_pe {
            InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(i64::from(item.node_id().0))))
        } else {
            InterleaveOutcome::SettledDynamic
        }
    }
}

fn make_stub_residual(interner: &mut Interner) -> Result<ResidualZir, Box<dyn Error>> {
    let (m, _) = build_regex_states_module(1, interner)?;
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
fn stage_suite_pmu_scaling_and_negative_controls() -> TestRes {
    let mut stub_interner = Interner::new();
    let shared_stub = make_stub_residual(&mut stub_interner)?;
    let bench_err = AtomicBool::new(false);

    // 1. Corpus #10 regex specialization pipeline (`16 -> 128` pattern states, O(N), <= 9.0x).
    let r_regex = check_scaling(
        "r7_stage_suite_regex_spec_16_to_128",
        16,
        5,
        |n| {
            let mut interner = Interner::new();
            let (module, fid) = match build_regex_states_module(n, &mut interner) {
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
                StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(48)))),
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
    assert_linear_report(&r_regex)?;

    // 2. Interleaved multi-cone scheduling (`64 -> 512` cones, O(N), <= 9.0x, zero duplication).
    let r_cones = check_scaling(
        "r7_stage_suite_interleave_cones_64_to_512",
        64,
        5,
        |n| {
            let (dag, unit_ids) = build_multi_cone_dag(n);
            (RefCell::new(dag), unit_ids)
        },
        |(dag_cell, unit_ids)| {
            let mut dag = dag_cell.borrow_mut();
            let mut sched =
                InterleaveDagScheduler::new(&dag, Some(unit_ids), StageLimits::default());
            let mut exec = ConeBenchExec;
            let res = sched.run(&mut dag, &mut exec, &SerialConeRunner);
            match &res {
                Ok(m) if m.base.max_check_executions <= 1 => {}
                _ => bench_err.store(true, Ordering::Relaxed),
            }
            black_box((res, sched))
        },
    )?;
    assert!(!bench_err.load(Ordering::Relaxed));
    assert_linear_report(&r_cones)?;

    // 3. `RtCompileCache` hit lookup (`256 -> 2048` resident entries, O(1), 0 -> 0 B ExpectZero).
    let r_lookup = check_scaling(
        "r7_stage_suite_rt_cache_lookup_o1_256_to_2048",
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

    // 4. Negative controls proving WorkLimitExceeded, ExpectZero, MustAllocate, and Sublinear fail!
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_stage_suite",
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
        r_regex.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(
        r_lookup
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    assert!(
        r_cones
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert!(
        r_lookup
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    Ok(())
}

#[test]
fn production_staging_scales_with_independent_functions() -> TestRes {
    use std::fmt::Write;
    let report = zed_benchkit::check_scaling_fresh(
        "r7_production_staging_functions",
        16,
        5,
        |n| {
            let mut source = String::new();
            for i in 0..n {
                writeln!(source, "f{i}(x: int) -> int = (x + 0) * 1;").unwrap();
            }
            (source, Interner::new())
        },
        |(source, mut interner)| {
            let unit = zed_stage::compile_unit_interleaved(
                zed_span::FileId(0),
                black_box(&source),
                &mut interner,
                StageLimits::default(),
            )
            .unwrap();
            assert!(
                unit.staging.bta_analyzed > 0
                    && unit.staging.mix_nodes_eliminated > 0
                    && unit.metrics.max_check_executions <= 1
                    && unit.residual.is_some()
            );
            black_box((source, interner, unit))
        },
    )?;
    assert_linear_report(&report)
}
