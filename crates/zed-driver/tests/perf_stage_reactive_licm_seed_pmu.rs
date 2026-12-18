//! Core-0 Hardware-PMU `1x -> 8x` scaling, 4-way differential parity (`< 1 MB`
//! stripped AOT ELF), and fail-closed negative controls for:
//! 1. `reactive/seed.rs` + `reactive/lattice.rs`: non-reactive called-function
//!    `LoopInvariant(0)` parameter seeding & direct-`Apply` wave/taint propagation.
//! 2. `bta/reach_wire.rs` + `bta/reach_par.rs`: loop-invariant `Theta` and
//!    branch-invariant `Gamma` precision keeping static configs/maps `Static`.
//! 3. `fact_wave.rs`: live residual call collection through `ParFork` branches.

#![forbid(unsafe_code)]

use std::error::Error;
use std::slice::from_ref;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source_with_mode,
    middle_end::MiddleEndLevel, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::hoist::{
    HoistDirective, HoistKind, HoistPlan, build_hoist_cert, hoist_invariant_subgraphs,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_stage::bta::{BtaConfig, BtaSeeds, analyze_bta};
use zed_stage::reactive::{
    ChangeStratum, ReactiveAction, ReactivityProfile, WaveRootSpec, plan_reactivity,
};
use zed_verify::{Grade, verify_hoist_cert};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ForkMode, JoinMode, ModuleBuilder, NodeId, ParForkEmitSpec,
    ParamSpec, PrimOp, RegionKind, ValueId, WorkQuantum, ZirModule, ZirType, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LICM_BTA_4WAY_SRC: &str = r#"
compute_kernel(n: int[1..=65536], k: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    inv = k * k + 17;
    acc' = acc + inv + i;
  }.acc
}

main() -> int = compute_kernel(32, 7);
"#;

struct MixedReactiveFixture {
    module: ZirModule,
    interner: Interner,
    main_wave: ValueId,
    main_cfg: ValueId,
    n_inv: NodeId,
    n_theta: NodeId,
}

fn build_mixed_reactive_fixture(
    chain_len: usize,
    pass_wave_to_helper: bool,
    cryptosafe_helper: bool,
) -> Result<MixedReactiveFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let pi = ParamSpec::typed(None, ZirType::Int);

    let (f_helper, r_h, p_h) = b.begin_function(
        interner.intern("helper"),
        &[pi.clone(), pi.clone()],
        false,
        sp,
    )?;
    if cryptosafe_helper {
        b.record_cryptosafe(f_helper);
    }
    let (_, c0) = b.emit_const(r_h, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (r_th, tp) =
        b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone(), pi.clone()])?;
    let (_, tc1) = b.emit_const(r_th, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, tc0) = b.emit_const(r_th, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (n_inv, mut cur) = b.emit_prim(r_th, PrimOp::Mul, &[tp[2], tp[2]], fi.clone(), sp)?;
    for _ in 1..chain_len {
        let (_, nxt) = b.emit_prim(r_th, PrimOp::Add, &[cur, tc1], fi.clone(), sp)?;
        cur = nxt;
    }
    let (_, v_acc) = b.emit_prim(r_th, PrimOp::Add, &[tp[1], cur], fi.clone(), sp)?;
    let (_, v_i) = b.emit_prim(r_th, PrimOp::Sub, &[tp[0], tc1], fi.clone(), sp)?;
    let (_, v_cont) = b.emit_prim(r_th, PrimOp::Gt, &[v_i, tc0], fb, sp)?;
    b.set_region_results(r_th, &[v_cont, v_i, v_acc, tp[2]])?;
    let (n_theta, t_outs) = b.emit_theta(
        r_h,
        r_th,
        &[p_h[0], c0, p_h[1]],
        &[fi.clone(), fi.clone(), fi.clone()],
        sp,
    )?;
    b.set_region_results(r_h, &[t_outs[1]])?;

    let (f_main, r_m, p_m) =
        b.begin_function(interner.intern("main"), &[pi.clone(), pi], true, sp)?;
    b.set_entry(f_main);
    let (_, c10) = b.emit_const(r_m, ConstVal::Int(Int::from(10)), fi.clone(), sp)?;
    let helper_k = if pass_wave_to_helper { p_m[0] } else { p_m[1] };
    let (_, call_outs) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(f_helper),
        &[c10, helper_k],
        from_ref(&fi),
        sp,
    )?;
    let (_, sum_out) = b.emit_prim(r_m, PrimOp::Add, &[call_outs[0], p_m[0]], fi, sp)?;
    b.set_region_results(r_m, &[sum_out])?;

    let module = b.finish();
    validate_module(&module)?;
    Ok(MixedReactiveFixture {
        module,
        interner,
        main_wave: p_m[0],
        main_cfg: p_m[1],
        n_inv,
        n_theta,
    })
}

#[test]
fn called_function_mixed_reactive_licm_seed_and_hoist_cert() -> TestRes {
    // 1. Non-reactive helper called in a module that ALSO has a wave root elsewhere.
    let fx = build_mixed_reactive_fixture(1, false, false)?;
    let mut spec = WaveRootSpec::default();
    spec.wave_values.insert(fx.main_wave);
    spec.loop_min_trips.insert(fx.n_theta, 8);
    let plan = plan_reactivity(&fx.module, &spec, &ReactivityProfile::balanced())?;
    assert_eq!(
        plan.stratum_of(fx.n_inv),
        Some(ChangeStratum::LoopInvariant(0))
    );
    assert_eq!(
        plan.action_of(fx.n_inv),
        Some(ReactiveAction::HoistLoopInvariant {
            target_depth: 0,
            lazy_guarded: false,
        })
    );

    let mut hplan = HoistPlan::default();
    hplan.directives.push(HoistDirective {
        node: fx.n_inv,
        kind: HoistKind::LoopInvariant {
            target_depth: 0,
            lazy_guarded: false,
        },
    });
    hplan.known_non_zero_trip_loops.insert(fx.n_theta);
    let outcome = hoist_invariant_subgraphs(&fx.module, &hplan)?;
    assert_eq!(outcome.report.hoisted_loop_invariant, 1);
    assert_eq!(outcome.report.refused_unsafe_count, 0);

    let cert = build_hoist_cert(&fx.module, &outcome, &hplan, &fx.interner)?;
    let audit = verify_hoist_cert(&fx.module, &outcome.module, &cert, &fx.interner)?;
    assert_eq!(audit.grade, Grade::Proved);
    assert_eq!(audit.steps_verified, 1);

    // 2. Negative control: when the wave root IS passed to helper, k becomes WaveReactive(0).
    let fx_wave = build_mixed_reactive_fixture(1, true, false)?;
    let mut spec_wave = WaveRootSpec::default();
    spec_wave.wave_values.insert(fx_wave.main_wave);
    spec_wave.loop_min_trips.insert(fx_wave.n_theta, 8);
    let wave_plan = plan_reactivity(&fx_wave.module, &spec_wave, &ReactivityProfile::balanced())?;
    assert_eq!(
        wave_plan.stratum_of(fx_wave.n_inv),
        Some(ChangeStratum::WaveReactive(0))
    );
    assert_eq!(
        wave_plan.action_of(fx_wave.n_inv),
        Some(ReactiveAction::InlineRecompute)
    );

    // 3. Negative control: secret & untrusted arguments propagate across direct Apply.
    let mut spec_sec = WaveRootSpec::default();
    spec_sec.secret_values.insert(fx.main_cfg);
    spec_sec.loop_min_trips.insert(fx.n_theta, 8);
    let sec_plan = plan_reactivity(&fx.module, &spec_sec, &ReactivityProfile::balanced())?;
    assert_eq!(
        sec_plan.stratum_of(fx.n_inv),
        Some(ChangeStratum::HotTransient)
    );
    assert_eq!(
        sec_plan.action_of(fx.n_inv),
        Some(ReactiveAction::InlineRecompute)
    );

    let mut spec_unt = WaveRootSpec::default();
    spec_unt.untrusted_values.insert(fx.main_cfg);
    spec_unt.loop_min_trips.insert(fx.n_theta, 8);
    let unt_plan = plan_reactivity(&fx.module, &spec_unt, &ReactivityProfile::tiny())?;
    assert_eq!(
        unt_plan.stratum_of(fx.n_inv),
        Some(ChangeStratum::LoopInvariant(0))
    );

    // 4. Negative control: @cryptosafe helper never hoists.
    let fx_cs = build_mixed_reactive_fixture(1, false, true)?;
    let cs_plan = plan_reactivity(
        &fx_cs.module,
        &WaveRootSpec::default(),
        &ReactivityProfile::balanced(),
    )?;
    assert_eq!(
        cs_plan.stratum_of(fx_cs.n_inv),
        Some(ChangeStratum::HotTransient)
    );
    assert_eq!(
        cs_plan.action_of(fx_cs.n_inv),
        Some(ReactiveAction::InlineRecompute)
    );
    Ok(())
}

#[test]
fn bta_preserves_static_configs_and_fact_wave_tracks_par_fork_calls() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let fs = EdgeFact::typed(ZirType::Str);
    let f_map = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Str), Box::new(ZirType::Int)));
    let pi = ParamSpec::typed(None, ZirType::Int);
    let pb = ParamSpec::typed(None, ZirType::Bool);
    let p_map = ParamSpec::typed(
        None,
        ZirType::Map(Box::new(ZirType::Str), Box::new(ZirType::Int)),
    );

    let (f_leaf, r_leaf, p_leaf) =
        b.begin_function(interner.intern("leaf"), from_ref(&pi), false, sp)?;
    let (_, lc1) = b.emit_const(r_leaf, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, l_out) = b.emit_prim(r_leaf, PrimOp::Add, &[p_leaf[0], lc1], fi.clone(), sp)?;
    b.set_region_results(r_leaf, &[l_out])?;

    let (f_main, r_m, p_m) =
        b.begin_function(interner.intern("main"), &[pi.clone(), pb], true, sp)?;
    b.set_entry(f_main);
    let (_, k_rate) = b.emit_const(r_m, ConstVal::Str("rate".into()), fs.clone(), sp)?;
    let (_, v_seven) = b.emit_const(r_m, ConstVal::Int(Int::from(7)), fi.clone(), sp)?;
    let (_, v_cfg) = b.emit_prim(r_m, PrimOp::MapMake, &[k_rate, v_seven], f_map.clone(), sp)?;
    let (_, c0) = b.emit_const(r_m, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;

    let (r_th, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pi.clone(), pi.clone(), p_map.clone()],
    )?;
    let (_, tc1) = b.emit_const(r_th, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, tc0) = b.emit_const(r_th, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (_, tk) = b.emit_const(r_th, ConstVal::Str("rate".into()), fs, sp)?;
    let (_, v_lookup) = b.emit_prim(r_th, PrimOp::MapGet, &[tp[2], tk], fi.clone(), sp)?;
    let (_, v_acc) = b.emit_prim(r_th, PrimOp::Add, &[tp[1], v_lookup], fi.clone(), sp)?;
    let (_, v_i) = b.emit_prim(r_th, PrimOp::Sub, &[tp[0], tc1], fi.clone(), sp)?;
    let (_, v_cont) = b.emit_prim(r_th, PrimOp::Gt, &[v_i, tc0], fb, sp)?;
    b.set_region_results(r_th, &[v_cont, v_i, v_acc, tp[2]])?;
    let (_, t_outs) = b.emit_theta(
        r_m,
        r_th,
        &[p_m[0], c0, v_cfg],
        &[fi.clone(), fi.clone(), f_map.clone()],
        sp,
    )?;

    let (rg0, gp0) = b.create_region(RegionKind::GammaBranch, &[p_map.clone(), pi.clone()])?;
    let (_, g0_add) = b.emit_prim(rg0, PrimOp::Add, &[gp0[1], v_seven], fi.clone(), sp)?;
    b.set_region_results(rg0, &[gp0[0], g0_add])?;
    let (rg1, gp1) = b.create_region(RegionKind::GammaBranch, &[p_map, pi.clone()])?;
    let (_, g1_sub) = b.emit_prim(rg1, PrimOp::Sub, &[gp1[1], v_seven], fi.clone(), sp)?;
    b.set_region_results(rg1, &[gp1[0], g1_sub])?;
    let (_, g_outs) = b.emit_gamma(
        r_m,
        p_m[1],
        &[t_outs[2], t_outs[1]],
        &[rg0, rg1],
        &[f_map, fi.clone()],
        sp,
    )?;

    let (pf0, pfp0) = b.create_region(RegionKind::ParForkBranch, from_ref(&pi))?;
    let (_, pf0_call) = b.emit_apply(
        pf0,
        ApplyTarget::Direct(f_leaf),
        &[pfp0[0]],
        from_ref(&fi),
        sp,
    )?;
    b.set_region_results(pf0, &[pf0_call[0]])?;
    let (pf1, pfp1) = b.create_region(RegionKind::ParForkBranch, &[pi])?;
    b.set_region_results(pf1, &[pfp1[0]])?;
    let (_, pf_outs) = b.emit_par_fork(
        r_m,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[g_outs[1]],
            branches: &[pf0, pf1],
            branch_quanta: vec![WorkQuantum::default(), WorkQuantum::default()],
            out_facts: &[fi.clone(), fi],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    b.set_region_results(r_m, &[pf_outs[0]])?;

    let module = b.finish();
    validate_module(&module)?;
    let sum = analyze_bta(
        &module,
        &BtaSeeds::default(),
        &interner,
        BtaConfig::default(),
    )?;
    assert!(sum.is_static(v_cfg) && sum.is_static(tp[2]) && sum.is_static(v_lookup));
    assert!(sum.is_static(t_outs[2]) && sum.is_static(g_outs[0]));
    assert!(!sum.is_static(tp[1]) && !sum.is_static(t_outs[1]) && !sum.is_static(g_outs[1]));

    assert!(!sum.is_static(pf_outs[0]) && !sum.is_static(pf_outs[1]));
    Ok(())
}

#[test]
fn reactive_licm_and_bta_4way_differential_parity_under_1mb() -> TestRes {
    let compiled = compile_source_with_mode(
        "perf_stage_reactive_licm_4way.zed",
        LICM_BTA_4WAY_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(!compiled.diagnostics.has_errors());
    let me = compiled.middle_end.ok_or("missing middle_end report")?;
    assert!(me.applied && me.skipped.is_none());

    let diff = verify_differential_with_mode(
        "perf_stage_reactive_licm_4way.zed",
        LICM_BTA_4WAY_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    // 32 * (49 + 17) + (0 + ... + 31) = 32 * 66 + 496 = 2112 + 496 = 2608
    assert_eq!(diff.max_check_executions, 1);
    assert_eq!(diff.kernel_canonical, "int:2608");
    assert_eq!(diff.jit_pre_pe_canonical, "int:2608");
    assert_eq!(diff.jit_post_pe_canonical, "int:2608");
    assert_eq!(diff.aot_canonical, "int:2608");
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

fn assert_linear(rep: &ScalingReport, expect_bytes: BytesExpectation) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(rep.assert_bytes(expect_bytes).is_ok());
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if matches!(expect_bytes, BytesExpectation::MustAllocate)
        && let Some(br) = rep.bytes_ratio
    {
        assert!(br <= PREFERRED_RATIO);
    }
}

#[test]
fn pmu_reactive_licm_seed_and_bta_linear_scaling_with_negative_controls() -> TestRes {
    let fx_s = build_mixed_reactive_fixture(128, false, false)?;
    let fx_l = build_mixed_reactive_fixture(1024, false, false)?;
    let (mut s_s, mut s_l) = (WaveRootSpec::default(), WaveRootSpec::default());
    s_s.wave_values.insert(fx_s.main_wave);
    s_s.loop_min_trips.insert(fx_s.n_theta, 8);
    s_l.wave_values.insert(fx_l.main_wave);
    s_l.loop_min_trips.insert(fx_l.n_theta, 8);
    let prof = ReactivityProfile::balanced();
    let rep_react = check_scaling_fresh(
        "reactive_licm_seed_plan_128_to_1024",
        128,
        5,
        |n| {
            if n == 128 {
                (&fx_s.module, &s_s)
            } else {
                (&fx_l.module, &s_l)
            }
        },
        |(m, s)| {
            let p = plan_reactivity(m, s, &prof);
            assert!(p.is_ok());
            black_box(p.map(|x| x.node_actions.len()).unwrap_or(0))
        },
    )?;
    assert_linear(&rep_react, BytesExpectation::MustAllocate);

    let seeds = BtaSeeds::default();
    let cfg = BtaConfig::default();
    let rep_bta = check_scaling_fresh(
        "bta_theta_invariant_128_to_1024",
        128,
        5,
        |n| {
            if n == 128 {
                (&fx_s.module, &fx_s.interner)
            } else {
                (&fx_l.module, &fx_l.interner)
            }
        },
        |(m, i)| {
            let r = analyze_bta(m, &seeds, i, cfg);
            assert!(r.is_ok());
            black_box(r.map(|x| x.values.len()).unwrap_or(0))
        },
    )?;
    assert_linear(&rep_bta, BytesExpectation::MustAllocate);

    let compiled = compile_source_with_mode(
        "perf_stage_reactive_licm_jit.zed",
        LICM_BTA_4WAY_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(!compiled.diagnostics.has_errors());
    let res = compiled.residual().ok_or("missing residual")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| compiled.interner.resolve(f.name) == Some("compute_kernel"))
        .map(|(id, _)| id)
        .ok_or("missing compute_kernel")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: compiled.atoms,
        },
    )?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let arg_k = OwnedWord::int(7);
    let rep_jit = check_scaling_fresh(
        "jit_called_licm_loop_2048_to_16384",
        2048,
        5,
        |n| OwnedWord::int(n as i64),
        |arg_n| {
            let out = jit.call_func_owned(fid, &mut rt, &[&arg_n, &arg_k]);
            assert!(out.is_ok());
            black_box(out.ok())
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    assert_linear(&rep_jit, BytesExpectation::ExpectZero);

    assert!(matches!(
        rep_react.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    assert!(matches!(
        rep_react.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        rep_jit.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
