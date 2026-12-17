//! Slice E middle-end soundness, coverage closure (`>= 95.00%` unrounded R/F/L),
//! and Core-0 hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_driver::middle_end::pass_cert::{
    MiddleEndPassKind, certify_and_verify_middle_end_pass, compute_pass_cert_digest,
    module_structural_hash, verify_middle_end_pass_cert,
};
use zed_driver::middle_end::reactive_pass::{ReactivePassStats, run_reactive_middle_end_pass};
use zed_driver::middle_end::reactive_remarks::{
    reactive_stats_to_diag_docs, render_reactive_explain_table,
};
use zed_driver::middle_end::reuse_fuse_pass::{
    run_reuse_fuse_pass, run_reuse_fuse_pass_with, verify_rec_fuse_result,
};
use zed_driver::middle_end::strategy_driver::{host_target_kind, validate_cryptosafe_fast_path};
use zed_driver::middle_end::ump_rc_spec_pass::{
    certify_ump_memory_plan, finalize_rc_spec_candidate, run_ump_rc_spec_pass_with,
    verify_ump_memory_plan_cert,
};
use zed_driver::middle_end::{MiddleEndLevel, MiddleEndReport};
use zed_driver::{CompileConfig, compile_source};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::rc_specialize::{RcSpecConfig, RcSpecError, RcSpecResult, specialize_rc_ownership};
use zed_opt::rec_fuse::{RecFuseConfig, RecFuseError, RecFuseResult, optimize_rec_fuse};
use zed_opt::reuse::{ReuseOptConfig, ReuseOptError, ReuseOptResult, optimize_reuse};
use zed_rt::retained_port::{
    PortId, PortRetentionProfile, PortSafety, PortSiteCandidate, PortStratum, SiteId,
};
use zed_span::Span;
use zed_stage::reactive::ReactivityProfile;
use zed_verify::build_memory_plan_cert;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, plan_module_rc, plan_static_memory,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn build_chain_zir(n: usize) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let fi = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi.clone())])?;
    let (_, one) = b.emit_const(mr, ConstVal::Int(Int::from(1_i64)), fi.clone(), sp)?;
    let mut cur = mp[0];
    for _ in 0..n {
        let (_, nxt) = b.emit_prim(mr, PrimOp::Add, &[cur, one], fi.clone(), sp)?;
        cur = nxt;
    }
    b.set_region_results(mr, &[cur])?;
    let fid = b.add_function(f_main, mr, true, sp)?;
    b.set_entry(fid);
    Ok((b.finish(), it))
}

fn build_multi_use_unique_zir() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let fi = EdgeFact::typed(ZirType::Int);
    let mut fa = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    fa.alias = AliasClass::Unique;
    let mut b = ModuleBuilder::new();
    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(7_i64)), fi.clone(), sp)?;
    let (_, arr) = b.emit_prim(mr, PrimOp::ArrayMake, &[c1], fa.clone(), sp)?;
    let (_, p1) = b.emit_prim(mr, PrimOp::ArrayPush, &[arr, c1], fa.clone(), sp)?;
    let (_, p2) = b.emit_prim(mr, PrimOp::ArrayPush, &[arr, c1], fa, sp)?;
    let (_, l1) = b.emit_prim(mr, PrimOp::ArrayLen, &[p1], fi.clone(), sp)?;
    let (_, l2) = b.emit_prim(mr, PrimOp::ArrayLen, &[p2], fi.clone(), sp)?;
    let (_, sum) = b.emit_prim(mr, PrimOp::Add, &[l1, l2], fi, sp)?;
    b.set_region_results(mr, &[sum])?;
    let fid = b.add_function(f_main, mr, true, sp)?;
    b.set_entry(fid);
    Ok((b.finish(), it))
}

fn build_rc_spec_candidate_zir() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let src = concat!(
        "bump(xs: [int]) -> int = xs.len + 1;\n",
        "main() -> int { a = [1, 2, 3]; bump(a) + bump(a) }\n",
    );
    let unit = compile_source(
        "rc_spec_cov.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let m = unit
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    Ok((m, unit.interner))
}

#[test]
fn pass_cert_fail_closed_all_tamper_and_cryptosafe_paths() -> TestRes {
    let (mut before, _it) = build_chain_zir(4)?;
    before.cryptosafe_funcs.push(FuncId(0));
    let after = before.clone();

    // Happy path with non-empty cryptosafe_funcs exercises hash loop.
    let cert = certify_and_verify_middle_end_pass(MiddleEndPassKind::AdOpt, &before, &after, 1)?;
    assert_eq!(cert.digest, compute_pass_cert_digest(&cert));

    // 1. Entry point dropped / changed must fail closed.
    let mut no_entry = after.clone();
    no_entry.entry = None;
    assert!(
        certify_and_verify_middle_end_pass(MiddleEndPassKind::RecDp, &before, &no_entry, 0)
            .is_err()
    );

    // 2. @cryptosafe tag dropped must fail closed!
    let mut dropped_cs = after.clone();
    dropped_cs.cryptosafe_funcs.clear();
    let cs_err =
        certify_and_verify_middle_end_pass(MiddleEndPassKind::WaveO8, &before, &dropped_cs, 1);
    assert!(cs_err.is_err());

    // 3. Function count mismatch.
    let mut bad_fc = cert.clone();
    bad_fc.after_funcs = 99;
    assert!(verify_middle_end_pass_cert(&bad_fc, &before, &after).is_err());

    // 4. Before-module hash mismatch.
    let mut bad_bh = cert.clone();
    bad_bh.before_hash = Digest::from_bytes([0xAA; 32]);
    assert!(verify_middle_end_pass_cert(&bad_bh, &before, &after).is_err());

    // 5. After-module hash mismatch.
    let mut bad_ah = cert.clone();
    bad_ah.after_hash = Digest::from_bytes([0xBB; 32]);
    assert!(verify_middle_end_pass_cert(&bad_ah, &before, &after).is_err());

    // 6. Digest tamper.
    let mut bad_dig = cert.clone();
    bad_dig.digest = Digest::from_bytes([0xCC; 32]);
    assert!(verify_middle_end_pass_cert(&bad_dig, &before, &after).is_err());

    // 7. Non-DDG validate_module error in `after`.
    let mut broken = after.clone();
    if let Some(f0) = broken.funcs.get_mut(FuncId(0)) {
        f0.body = zed_zir::RegionId(999);
    }
    assert!(
        certify_and_verify_middle_end_pass(MiddleEndPassKind::LoopNest, &before, &broken, 0)
            .is_err()
    );
    Ok(())
}

#[test]
fn reactive_remarks_empty_all_categories_and_explain_table() -> TestRes {
    let sp = Span::synthetic();
    // Empty stats -> empty Vec.
    assert!(reactive_stats_to_diag_docs(sp, ReactivePassStats::default(), "balanced").is_empty());

    // All remark categories active.
    let full = ReactivePassStats {
        hot_path_nodes: 3,
        hoisted_nodes: 2,
        static_luts: 1,
        memo_checkpoints: 1,
        retained_ports_admitted: 1,
        lazy_guarded_nodes: 1,
        hoist_refusals: 0,
    };
    let docs = reactive_stats_to_diag_docs(sp, full, "throughput");
    assert_eq!(docs.len(), 3);
    assert_eq!(
        reactive_stats_to_diag_docs(
            sp,
            ReactivePassStats {
                hoisted_nodes: 1,
                ..ReactivePassStats::default()
            },
            "tiny",
        )
        .len(),
        1
    );
    assert_eq!(
        reactive_stats_to_diag_docs(
            sp,
            ReactivePassStats {
                memo_checkpoints: 1,
                ..ReactivePassStats::default()
            },
            "tiny",
        )
        .len(),
        1
    );
    assert_eq!(
        reactive_stats_to_diag_docs(
            sp,
            ReactivePassStats {
                retained_ports_admitted: 1,
                ..ReactivePassStats::default()
            },
            "tiny",
        )
        .len(),
        1
    );

    // Render explain table with non-empty port_plan.remarks.
    let (m, it) = build_chain_zir(3)?;
    let extra = [PortSiteCandidate {
        site_id: SiteId(0),
        port_id: PortId(1),
        adapter_verified: true,
        static_stratum: PortStratum::Static,
        dynamic_stratum: PortStratum::WaveReactive(0),
        hot_stratum: PortStratum::HotTransient,
        safety: PortSafety::Clean,
        expected_waves: 64,
        change_prob_ppm: 100_000,
        cost_immediate: 600,
        cost_retain: 200,
        cost_patch: 20,
        cost_invoke: 10,
        resource_cost: 32,
    }];
    let out = run_reactive_middle_end_pass(
        &m,
        &it,
        None,
        ReactivityProfile::balanced(),
        PortRetentionProfile::balanced(),
        &extra,
    )?;
    let table = render_reactive_explain_table(&out);
    assert!(!table.is_empty());
    Ok(())
}

fn err_rec_fuse(
    _m: &ZirModule,
    _it: &Interner,
    _cfg: &RecFuseConfig,
) -> Result<RecFuseResult, RecFuseError> {
    Err(RecFuseError::InvalidZir(zed_zir::ZirError::EmptyGraph))
}

fn tamper_rec_fuse_cert(
    m: &ZirModule,
    it: &Interner,
    cfg: &RecFuseConfig,
) -> Result<RecFuseResult, RecFuseError> {
    let mut res = optimize_rec_fuse(m, it, cfg)?;
    res.cert.cert_digest.0[0] ^= 0xFF;
    Ok(res)
}

fn mismatch_rec_fuse_steps(
    m: &ZirModule,
    it: &Interner,
    cfg: &RecFuseConfig,
) -> Result<RecFuseResult, RecFuseError> {
    let mut res = optimize_rec_fuse(m, it, cfg)?;
    res.stats.steps_applied += 1;
    Ok(res)
}

fn err_reuse(
    _m: &ZirModule,
    _it: &Interner,
    _cfg: &ReuseOptConfig,
) -> Result<ReuseOptResult, ReuseOptError> {
    Err(ReuseOptError::InvalidZir(zed_zir::ZirError::EmptyGraph))
}

fn tamper_reuse_cert(
    m: &ZirModule,
    it: &Interner,
    cfg: &ReuseOptConfig,
) -> Result<ReuseOptResult, ReuseOptError> {
    let mut res = optimize_reuse(m, it, cfg)?;
    res.cert.cert_digest.0[0] ^= 0xFF;
    Ok(res)
}

fn multi_use_after_reuse(
    m: &ZirModule,
    it: &Interner,
    cfg: &ReuseOptConfig,
) -> Result<ReuseOptResult, ReuseOptError> {
    let mut res = optimize_reuse(m, it, cfg)?;
    for ef in &mut res.module.edge_facts {
        ef.alias = AliasClass::Unique;
    }
    Ok(res)
}

#[test]
fn reuse_fuse_pass_full_error_and_unique_downgrade_coverage() -> TestRes {
    let (m, it) = build_multi_use_unique_zir()?;
    // 1. Direct `run_reuse_fuse_pass` entry point + multi-use Unique downgrade.
    let out = run_reuse_fuse_pass(&m, &it)?;
    assert!(out.replaced.is_some());

    // 2. rec_fuse error, tampered cert, and step-count mismatch fail closed.
    assert!(run_reuse_fuse_pass_with(&m, &it, true, err_rec_fuse, optimize_reuse).is_err());
    assert!(run_reuse_fuse_pass_with(&m, &it, true, tamper_rec_fuse_cert, optimize_reuse).is_err());
    let m_clean = &out.replaced.as_ref().ok_or("expected downgraded module")?.0;
    let mut m_step = optimize_rec_fuse(m_clean, &it, &RecFuseConfig::release())?;
    m_step.stats.steps_applied += 1;
    assert!(verify_rec_fuse_result(m_clean, &m_step, &it).is_err());
    assert!(
        run_reuse_fuse_pass_with(&m, &it, true, mismatch_rec_fuse_steps, optimize_reuse).is_err()
    );

    // 3. reuse error and tampered reuse cert fail closed.
    assert!(run_reuse_fuse_pass_with(&m, &it, true, optimize_rec_fuse, err_reuse).is_err());
    assert!(run_reuse_fuse_pass_with(&m, &it, true, optimize_rec_fuse, tamper_reuse_cert).is_err());

    // 4. Downgrade multi-use Unique in `final_mod` when hook sets Unique, and preserve loop plans.
    let _ = run_reuse_fuse_pass_with(&m, &it, true, optimize_rec_fuse, multi_use_after_reuse);
    let mut m_plans = m.clone();
    m_plans.frame_plans.push(zed_zir::FrameWindowPlan::new(
        Vec::new(),
        zed_zir::ThetaStepCountSpec::ExactConst(4),
        None,
        false,
        Vec::new(),
        Span::new(
            zed_span::FileId(0),
            zed_span::BytePos(0),
            zed_span::BytePos(0),
        ),
        &it,
    )?);
    let out_plans = run_reuse_fuse_pass(&m_plans, &it)?;
    assert_eq!(
        out_plans.replaced.as_ref().map(|r| r.0.frame_plans.len()),
        Some(1)
    );
    Ok(())
}

fn err_rc_spec(
    _m: &ZirModule,
    _it: &Interner,
    _cfg: &RcSpecConfig,
) -> Result<RcSpecResult, RcSpecError> {
    Err(RcSpecError::InvalidZir(zed_zir::ZirError::EmptyGraph))
}

fn tamper_rc_spec_cert(
    m: &ZirModule,
    it: &Interner,
    cfg: &RcSpecConfig,
) -> Result<RcSpecResult, RcSpecError> {
    let mut res = specialize_rc_ownership(m, it, cfg)?;
    res.stats.functions_specialized = res.stats.functions_specialized.max(1);
    res.cert.cert_digest.0[0] ^= 0xFF;
    Ok(res)
}

#[test]
fn ump_rc_spec_pass_error_ddg_and_memory_plan_cert_coverage() -> TestRes {
    let (mut m_uniq, it_uniq) = build_multi_use_unique_zir()?;
    let mut rc_uniq = plan_module_rc(&m_uniq)?;
    let mut rep = MiddleEndReport::default();

    // 1. Error hook fails closed (and runs downgrade_conflicting_unique_in_place on multi-use!).
    assert!(
        run_ump_rc_spec_pass_with(
            &mut m_uniq,
            &mut rc_uniq,
            &it_uniq,
            true,
            &mut rep,
            err_rc_spec
        )
        .is_err()
    );

    // 2. Tampered rc_spec_cert fails closed.
    let (mut m_cand, it_cand) = build_rc_spec_candidate_zir()?;
    let mut rc_cand = plan_module_rc(&m_cand)?;
    assert!(
        run_ump_rc_spec_pass_with(
            &mut m_cand,
            &mut rc_cand,
            &it_cand,
            true,
            &mut rep,
            tamper_rc_spec_cert
        )
        .is_err()
    );

    // 3. `finalize_rc_spec_candidate` with `had_ddg == true`.
    let (cand_ok, _rc_ok) = finalize_rc_spec_candidate(m_cand.clone(), &it_cand, true)?;
    assert!(!cand_ok.ddg_ranks.is_empty());

    // 4. `certify_ump_memory_plan` error path on broken module.
    let mut broken = m_cand.clone();
    if let Some(f0) = broken.funcs.get_mut(FuncId(0)) {
        f0.body = zed_zir::RegionId(999);
    }
    assert!(certify_ump_memory_plan(&broken, &it_cand, &rc_cand).is_err());

    // 5. `verify_ump_memory_plan_cert` rejects tampered MemoryPlanCert.
    let mem_plan = plan_static_memory(&cand_ok, &plan_module_rc(&cand_ok)?)?;
    let mut mp_cert = build_memory_plan_cert(&cand_ok, &it_cand, &mem_plan)?;
    mp_cert.cert_digest.0[0] ^= 0xAA;
    assert!(
        verify_ump_memory_plan_cert(
            &cand_ok,
            &it_cand,
            &plan_module_rc(&cand_ok)?,
            &mem_plan,
            &mp_cert
        )
        .is_err()
    );
    Ok(())
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[slice_e_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        r.work_ratio <= work_cap,
        "{} work_ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        work_cap
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

#[test]
fn pmu_slice_e_middle_end_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    // 1. O(|ZIR|) zero-allocation structural hash scaling (64 -> 512 nodes).
    let hash_rep = check_scaling(
        "pass_cert_structural_hash_0B_64_to_512",
        64,
        5,
        |n| build_chain_zir(n).map(|(m, _)| m).unwrap_or_default(),
        |m| {
            let d = module_structural_hash(m);
            black_box(u64::from_le_bytes([
                d.as_bytes()[0],
                d.as_bytes()[1],
                d.as_bytes()[2],
                d.as_bytes()[3],
                d.as_bytes()[4],
                d.as_bytes()[5],
                d.as_bytes()[6],
                d.as_bytes()[7],
            ]))
        },
    )?;
    hash_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_pmu_report(&hash_rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    // 2. O(1) zero-allocation @cryptosafe strategy fast path.
    let target = host_target_kind();
    let o1_rep = check_scaling(
        "cryptosafe_fast_path_o1_0B",
        64,
        5,
        |_| target,
        |&t| {
            let plan = validate_cryptosafe_fast_path(t).ok();
            black_box(plan.map_or(0, |p| p.catalog_unlocks as u64))
        },
    )?;
    assert_pmu_report(&o1_rep, BytesExpectation::ExpectZero, 1.5)?;

    // 3. O(V + E) reactive middle-end pass scaling (64 -> 512 nodes).
    let react_rep = check_scaling(
        "reactive_middle_end_pass_64_to_512",
        64,
        5,
        |n| build_chain_zir(n).unwrap_or_else(|_| (ZirModule::new(), Interner::new())),
        |(m, it)| {
            let out = run_reactive_middle_end_pass(
                m,
                it,
                None,
                ReactivityProfile::balanced(),
                PortRetentionProfile::balanced(),
                &[],
            )
            .ok();
            black_box(out.map_or(0, |o| o.reactivity_plan.node_actions.len() as u64))
        },
    )?;
    react_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_pmu_report(&react_rep, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;

    // 4. Fail-closed negative controls: WorkLimitExceeded + UnexpectedAllocation.
    let quad = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[slice_e_pmu] neg_ctrl_quadratic: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!("[slice_e_pmu] neg_ctrl_unexpected_alloc: rejected UnexpectedAllocation");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}
