//! Comprehensive unit and edge tests for `zed_stage::reactive` (`R9-01c/reactive-engine`):
//! - Five-tier variability stratum lattice ordering & join laws (`design/05-07 §2`).
//! - Four-axis tradeoff profiles (`#tiny`, `#balanced`, `#throughput`, `#playground`, custom).
//! - All 5 closed-form placement admission rules (`FoldStatic`, `EmitStaticLut` 2A/2B,
//!   `HoistInitOnce`, `HoistLoopInvariant` proved vs `lazy_guarded` vs conditional refusal,
//!   `MemoCheckpoint` density knapsack + narrow-waist early cutoff, `InlineRecompute`).
//! - Axis-4 non-overridable ceilings (`@cryptosafe`/`#secret`, `ParBool { full_scan: true }`,
//!   impure `PortCall`, `#untrusted` caps).
//! - Structured `Theta`, `Gamma`, `ElseHandle`, `ParFork`, `Lambda`, `LoadParam` propagation,
//!   deterministic BLAKE3 `plan_digest`, `--remarks=reactive` formatting, and fail-closed errors.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::reactive::{
    ChangeStratum, ReactiveAction, ReactivePlanError, ReactiveReason, ReactivityProfile,
    ReactivityProfileKind, WaveRootSpec, format_remarks_table, plan_reactivity,
};
use zed_zir::{
    ApplyTarget, ConstVal, CostHint, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder,
    NodeId, NodeKind, ParamSpec, PortOp, PrimOp, RegionKind, ValueId, ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn fact_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn fact_with_cost(ty: ZirType, cost: CostHint) -> EdgeFact {
    let mut f = EdgeFact::typed(ty);
    f.cost = cost;
    f
}

type MultiStratumFixture = (
    ZirModule,
    ValueId,
    ValueId,
    NodeId,
    NodeId,
    NodeId,
    NodeId,
    NodeId,
);

fn p_int() -> ParamSpec {
    ParamSpec::typed(None, ZirType::Int)
}

fn p_bool() -> ParamSpec {
    ParamSpec::typed(None, ZirType::Bool)
}

fn prim_f(
    b: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    op: PrimOp,
    ins: &[ValueId],
    f: EdgeFact,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    Ok(b.emit_prim(r, op, ins, f, Span::synthetic())?)
}

fn prim_c(
    b: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    op: PrimOp,
    ins: &[ValueId],
    cost: u64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    prim_f(
        b,
        r,
        op,
        ins,
        fact_with_cost(ZirType::Int, CostHint::Constant(cost)),
    )
}

fn reason_of(plan: &zed_stage::reactive::ReactivityPlan, n: NodeId) -> Option<ReactiveReason> {
    plan.remark_of(n).map(|r| r.reason)
}

fn c_int(
    b: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    v: i64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    Ok(b.emit_const(
        r,
        ConstVal::Int(Int::from(v)),
        fact_int(),
        Span::synthetic(),
    )?)
}

fn prim_i(
    b: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    op: PrimOp,
    ins: &[ValueId],
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    Ok(b.emit_prim(r, op, ins, fact_int(), Span::synthetic())?)
}

fn build_multi_stratum_module() -> Result<MultiStratumFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("pipeline");
    let (_, body, params) = b.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        Span::synthetic(),
    )?;
    let (init_p, wave_p) = (params[0], params[1]);
    let (_, c1) = c_int(&mut b, body, 10)?;
    let (_, c2) = c_int(&mut b, body, 32)?;
    let (n_static, v_static) = prim_i(&mut b, body, PrimOp::Add, &[c1, c2])?;
    let (n_init, v_init) = b.emit_prim(
        body,
        PrimOp::Mul,
        &[init_p, v_static],
        fact_with_cost(ZirType::Int, CostHint::Constant(40)),
        Span::synthetic(),
    )?;
    let (n_cheap_wave, v_cheap) = prim_i(&mut b, body, PrimOp::Add, &[wave_p, v_init])?;
    let (n_narrow, v_narrow) = b.emit_prim(
        body,
        PrimOp::Gt,
        &[v_cheap, v_static],
        fact_with_cost(ZirType::Bool, CostHint::Constant(300)),
        Span::synthetic(),
    )?;
    let (n_down, v_down) = b.emit_prim(
        body,
        PrimOp::TupleMake,
        &[v_narrow, v_cheap],
        fact_with_cost(
            ZirType::Tuple(vec![ZirType::Bool, ZirType::Int]),
            CostHint::LinearLog,
        ),
        Span::synthetic(),
    )?;
    b.emit_return(body, &[v_down], Span::synthetic())?;
    b.set_region_results(body, &[v_down])?;
    Ok((
        b.finish(),
        init_p,
        wave_p,
        n_static,
        n_init,
        n_cheap_wave,
        n_narrow,
        n_down,
    ))
}

#[test]
fn stratum_lattice_total_order_join_and_labels() {
    let chain = [
        ChangeStratum::Static,
        ChangeStratum::InitOnce,
        ChangeStratum::LoopInvariant(1),
        ChangeStratum::LoopInvariant(2),
        ChangeStratum::WaveReactive(0),
        ChangeStratum::WaveReactive(1),
        ChangeStratum::HotTransient,
    ];
    for w in chain.windows(2) {
        assert!(w[0] < w[1], "expected {:?} < {:?}", w[0], w[1]);
        assert_eq!(w[0].join(w[1]), w[1]);
        assert_eq!(w[1].join(w[0]), w[1]);
        assert_eq!(w[0].join(w[0]), w[0]);
    }
    assert!(
        !ChangeStratum::Static.is_hot_path(0)
            && !ChangeStratum::InitOnce.is_hot_path(0)
            && !ChangeStratum::LoopInvariant(3).is_hot_path(0)
            && ChangeStratum::WaveReactive(0).is_hot_path(0)
            && !ChangeStratum::WaveReactive(0).is_hot_path(1)
            && ChangeStratum::WaveReactive(1).is_hot_path(1)
            && ChangeStratum::HotTransient.is_hot_path(1)
    );
    let labels = [
        (ChangeStratum::Static, "Static"),
        (ChangeStratum::InitOnce, "InitOnce"),
        (ChangeStratum::LoopInvariant(1), "LoopInvariant"),
        (ChangeStratum::WaveReactive(0), "WaveReactive"),
        (ChangeStratum::HotTransient, "HotTransient"),
    ];
    for (s, exp) in labels {
        assert_eq!(s.label(), exp);
    }
}

#[test]
fn all_four_profiles_and_multi_stratum_rules_behave_deterministically() -> TestRes {
    let (module, init_p, wave_p, n_static, n_init, n_cheap, n_narrow, n_down) =
        build_multi_stratum_module()?;

    let mut spec = WaveRootSpec::default();
    spec.init_once_values.insert(init_p);
    spec.wave_values.insert(wave_p);
    spec.narrow_waist_nodes.insert(n_narrow);

    let p_tiny = ReactivityProfile::tiny();
    let p_bal = ReactivityProfile::default();
    let p_thr = ReactivityProfile::throughput();
    let p_play = ReactivityProfile::playground();
    assert_eq!(p_tiny.kind, ReactivityProfileKind::Tiny);
    assert_eq!(p_bal.kind, ReactivityProfileKind::Balanced);
    assert_eq!(p_thr.kind, ReactivityProfileKind::Throughput);
    assert_eq!(p_play.kind, ReactivityProfileKind::Playground);
    assert_eq!(ReactivityProfileKind::Custom.as_str(), "custom");

    let plan_tiny = plan_reactivity(&module, &spec, &p_tiny)?;
    let plan_bal = plan_reactivity(&module, &spec, &p_bal)?;
    let plan_bal2 = plan_reactivity(&module, &spec, &p_bal)?;
    let (plan_thr, plan_play) = (
        plan_reactivity(&module, &spec, &p_thr)?,
        plan_reactivity(&module, &spec, &p_play)?,
    );
    assert_eq!(plan_bal.plan_digest, plan_bal2.plan_digest);
    assert_ne!(plan_bal.plan_digest, plan_tiny.plan_digest);
    assert_eq!(plan_bal.stratum_of(n_static), Some(ChangeStratum::Static));
    assert_eq!(plan_bal.stratum_of(n_init), Some(ChangeStratum::InitOnce));
    assert_eq!(
        plan_bal.stratum_of(n_cheap),
        Some(ChangeStratum::WaveReactive(0))
    );
    assert_eq!(
        plan_bal.stratum_of(n_narrow),
        Some(ChangeStratum::WaveReactive(0))
    );
    assert_eq!(
        (
            plan_bal.stratum_of(NodeId(999)),
            plan_bal.action_of(NodeId(999)),
            plan_bal.remark_of(NodeId(999))
        ),
        (None, None, None)
    );
    assert_eq!(
        (plan_tiny.action_of(n_static), plan_tiny.action_of(n_init)),
        (
            Some(ReactiveAction::FoldStatic),
            Some(ReactiveAction::HoistInitOnce)
        )
    );
    assert_eq!(
        (plan_bal.action_of(n_static), plan_bal.action_of(n_init)),
        (
            Some(ReactiveAction::FoldStatic),
            Some(ReactiveAction::HoistInitOnce)
        )
    );
    assert_eq!(
        (
            plan_tiny.memo_bytes_used,
            plan_tiny.remark_of(n_narrow).map(|r| r.reason)
        ),
        (0, Some(ReactiveReason::ReactiveDisabled))
    );
    assert_eq!(
        (
            plan_bal.action_of(n_cheap),
            plan_bal.remark_of(n_cheap).map(|r| r.reason)
        ),
        (
            Some(ReactiveAction::InlineRecompute),
            Some(ReactiveReason::BelowMemoComputeFloor)
        )
    );
    assert!(matches!(
        plan_bal.action_of(n_narrow),
        Some(ReactiveAction::MemoCheckpoint { .. })
    ));
    assert!(matches!(
        plan_bal.action_of(n_down),
        Some(ReactiveAction::MemoCheckpoint { .. })
    ));
    assert!(
        plan_bal.hot_path_nodes.contains(&n_cheap)
            && plan_bal.hot_path_nodes.contains(&n_narrow)
            && !plan_bal.hot_path_nodes.contains(&n_init)
    );
    assert!(plan_thr.memo_bytes_used > 0 && plan_play.memo_bytes_used > 0);
    let table = format_remarks_table(&plan_bal);
    for kw in [
        "reactive-plan profile=#balanced",
        "FoldStatic",
        "HoistInitOnce",
        "MemoCheckpoint",
        "InlineRecompute",
    ] {
        assert!(table.contains(kw), "missing {kw}");
    }
    Ok(())
}

#[test]
fn rule2_static_precomp_and_jones_trick_finite_domain_luts() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("luts");

    let mut dom_iv = EdgeFact::typed(ZirType::Int);
    dom_iv.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(15),
    )));
    let mut dom_set = EdgeFact::typed(ZirType::Int);
    dom_set.domain = Some(DomainSummary {
        interval: None,
        congruence: None,
        finite_set: Some(vec![Int::from(1), Int::from(2), Int::from(4), Int::from(8)]),
        is_bottom: false,
    });
    let (_, body, params) = b.begin_function(
        f_sym,
        &[
            ParamSpec::new(dom_iv),
            ParamSpec::new(dom_set),
            p_bool(),
            ParamSpec::typed(None, ZirType::Unit),
        ],
        true,
        Span::synthetic(),
    )?;
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let (n_big_static, _) = b.emit_const(
        body,
        ConstVal::Int(Int::from(7)),
        fact_with_cost(arr_t.clone(), CostHint::Constant(2_000)),
        Span::synthetic(),
    )?;
    let (n_huge_static, _) = b.emit_const(
        body,
        ConstVal::Int(Int::from(9)),
        fact_with_cost(arr_t, CostHint::Constant(50_000)),
        Span::synthetic(),
    )?;
    let (n_iv_lut, v_iv) = prim_f(
        &mut b,
        body,
        PrimOp::Pow,
        &[params[0], params[0]],
        fact_with_cost(
            ZirType::Int,
            CostHint::Bounded {
                work: 100,
                alloc_bytes: 0,
            },
        ),
    )?;
    let (n_set_lut, v_set) = prim_f(
        &mut b,
        body,
        PrimOp::TupleMake,
        &[params[1], params[2], params[3]],
        fact_with_cost(
            ZirType::Int,
            CostHint::WorkSpan {
                work_lb: 600,
                work_ub: 600,
                depth_ub: 64,
                alloc_bytes_ub: 0,
                super_constant: false,
            },
        ),
    )?;
    let (n_exp_lut, v_exp) = prim_c(&mut b, body, PrimOp::Add, &[v_iv, v_set], 400)?;
    b.emit_return(body, &[v_exp], Span::synthetic())?;
    b.set_region_results(body, &[v_exp])?;
    let module = b.finish();

    let mut spec = WaveRootSpec::default();
    spec.finite_domain_cards.insert(n_exp_lut, 8);
    let prof = ReactivityProfile::throughput().with_budgets(40_000, 32_768, 4_096, 1);
    let plan = plan_reactivity(&module, &spec, &prof)?;
    assert!(matches!(
        plan.action_of(n_big_static),
        Some(ReactiveAction::EmitStaticLut {
            entries: 1,
            table_bytes: 256
        })
    ));
    assert_eq!(
        reason_of(&plan, n_huge_static),
        Some(ReactiveReason::CompileOrLutBudgetExhausted)
    );
    assert!(matches!(
        plan.action_of(n_iv_lut),
        Some(ReactiveAction::EmitStaticLut { entries: 256, .. })
    ));
    assert!(matches!(
        plan.action_of(n_set_lut),
        Some(ReactiveAction::EmitStaticLut { entries: 8, .. })
    ));
    assert!(matches!(
        plan.action_of(n_exp_lut),
        Some(ReactiveAction::EmitStaticLut { entries: 8, .. })
    ));
    assert!(plan.lut_bytes_used > 0 && plan.compile_work_used <= 40_000);
    let mut prof_low_runs = ReactivityProfile::tiny();
    prof_low_runs.expected_runs = 1;
    let plan_low = plan_reactivity(&module, &spec, &prof_low_runs)?;
    assert_eq!(
        plan_low.action_of(n_big_static),
        Some(ReactiveAction::InlineRecompute)
    );
    assert!(format_remarks_table(&plan).contains("EmitStaticLut"));
    Ok(())
}

#[test]
fn rule3_theta_loop_hoisting_trap_safety_and_memory_bounds() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("loop_hoist");
    let (_, body, f_params) =
        b.begin_function(f_sym, &[p_int(), p_int()], true, Span::synthetic())?;
    let (tbody, tparams) = b.create_region(RegionKind::ThetaBody, &[p_int(), p_int()])?;
    let (_, c1) = c_int(&mut b, tbody, 1)?;
    let (_, c0) = c_int(&mut b, tbody, 0)?;
    let _ = b.emit_apply(
        tbody,
        ApplyTarget::Direct(zed_zir::FuncId(0)),
        &[tparams[1], tparams[1]],
        &[fact_int()],
        Span::synthetic(),
    )?;
    let (n_pure_inv, _) = prim_i(&mut b, tbody, PrimOp::Mul, &[tparams[1], tparams[1]])?;
    let (n_div_inv, _) = prim_i(&mut b, tbody, PrimOp::Div, &[tparams[1], c1])?;
    let arr_10 = fact_with_cost(
        ZirType::Array(Box::new(ZirType::Int)),
        CostHint::Constant(10),
    );
    let (n_big_inv, _) = prim_f(&mut b, tbody, PrimOp::ArrayMake, &[tparams[1]], arr_10)?;
    let (_, v_pred_g) = prim_f(
        &mut b,
        tbody,
        PrimOp::Gt,
        &[tparams[1], c0],
        EdgeFact::typed(ZirType::Bool),
    )?;
    let (n_cond_div, _) = emit_branch_gamma(&mut b, tbody, v_pred_g, tparams[1], PrimOp::Div, 24)?;
    let (_, v_next_i) = prim_i(&mut b, tbody, PrimOp::Sub, &[tparams[0], c1])?;
    let (_, v_cond) = prim_f(
        &mut b,
        tbody,
        PrimOp::Gt,
        &[v_next_i, c0],
        EdgeFact::typed(ZirType::Bool),
    )?;
    b.set_region_results(tbody, &[v_cond, v_next_i, tparams[1]])?;
    let (n_theta, t_outs) = b.emit_theta(
        body,
        tbody,
        &[f_params[0], f_params[1]],
        &[fact_int(), fact_int()],
        Span::synthetic(),
    )?;
    b.emit_return(body, &[t_outs[0]], Span::synthetic())?;
    b.set_region_results(body, &[t_outs[0]])?;
    let module = b.finish();

    let mut spec_zero = WaveRootSpec::default();
    spec_zero.init_once_values.insert(f_params[1]);
    let plan_zero = plan_reactivity(&module, &spec_zero, &ReactivityProfile::balanced())?;
    assert_eq!(
        plan_zero.action_of(n_pure_inv),
        Some(ReactiveAction::HoistInitOnce)
    );
    assert_eq!(
        plan_zero.action_of(n_div_inv),
        Some(ReactiveAction::HoistLoopInvariant {
            target_depth: 0,
            lazy_guarded: true
        })
    );
    assert_eq!(
        reason_of(&plan_zero, n_div_inv),
        Some(ReactiveReason::LoopInvariantLazyGuarded)
    );
    assert_eq!(
        reason_of(&plan_zero, n_cond_div),
        Some(ReactiveReason::FallibleZeroTripRefused)
    );
    assert!(format_remarks_table(&plan_zero).contains("HoistLoopInvariant"));

    let plan_tiny = plan_reactivity(&module, &spec_zero, &ReactivityProfile::tiny())?;
    assert_eq!(
        reason_of(&plan_tiny, n_big_inv),
        Some(ReactiveReason::HoistMemoryCostTooHigh)
    );

    let mut spec_proved = WaveRootSpec::default();
    spec_proved.init_once_values.insert(f_params[1]);
    spec_proved.loop_min_trips.insert(n_theta, 10);
    spec_proved.discharged_fallible_nodes.insert(n_cond_div);
    let plan_proved = plan_reactivity(&module, &spec_proved, &ReactivityProfile::balanced())?;
    assert_eq!(
        plan_proved.action_of(n_div_inv),
        Some(ReactiveAction::HoistInitOnce)
    );
    Ok(())
}

#[test]
fn axis4_security_impurity_untrusted_caps_and_knapsack_priority() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("axis4");
    let port_sym = interner.intern("io");
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let (_, body, params) = b.begin_function(
        f_sym,
        &[
            p_int(),
            ParamSpec::typed(None, arr_ty.clone()),
            p_int(),
            ParamSpec::typed(None, ZirType::State(port_sym)),
        ],
        true,
        Span::synthetic(),
    )?;
    let (n_secret, _) = prim_c(&mut b, body, PrimOp::Pow, &[params[0], params[0]], 5_000)?;
    let (n_port, _) = b.emit_port_call(
        body,
        port_sym,
        PortOp::Read,
        &[params[3]],
        &[fact_int(), EdgeFact::typed(ZirType::State(port_sym))],
        Span::synthetic(),
    )?;
    let (n_high_density, v_hd) = prim_c(&mut b, body, PrimOp::ArrayLen, &[params[1]], 1_000)?;
    let (n_low_density, _) = prim_f(
        &mut b,
        body,
        PrimOp::ArrayMake,
        &[params[2]],
        fact_with_cost(arr_ty, CostHint::Constant(500)),
    )?;
    let (n_untrusted, v_unt) = prim_c(&mut b, body, PrimOp::Mul, &[params[2], params[2]], 600)?;
    let (n_down, v_down) = prim_c(&mut b, body, PrimOp::Add, &[v_hd, v_unt], 10_000)?;
    b.emit_return(body, &[v_down], Span::synthetic())?;
    b.set_region_results(body, &[v_down])?;
    let module = b.finish();

    let mut spec = WaveRootSpec::default();
    spec.secret_values.insert(params[0]);
    spec.wave_values.insert(params[1]);
    spec.wave_values.insert(params[2]);
    spec.untrusted_nodes.insert(n_untrusted);

    let mut prof = ReactivityProfile::balanced().with_budgets(100_000, 4_096, 240, 1);
    prof.max_untrusted_entries = 2;
    let plan = plan_reactivity(&module, &spec, &prof)?;
    assert_eq!(
        reason_of(&plan, n_secret),
        Some(ReactiveReason::SecretOrCryptosafeCeiling)
    );
    assert_eq!(
        reason_of(&plan, n_port),
        Some(ReactiveReason::ImpureEffectCeiling)
    );
    assert!(matches!(
        plan.action_of(n_high_density),
        Some(ReactiveAction::MemoCheckpoint { .. })
    ));
    assert!(matches!(
        plan.action_of(n_untrusted),
        Some(ReactiveAction::MemoCheckpoint { max_entries: 1, .. })
    ));
    assert_eq!(
        reason_of(&plan, n_low_density),
        Some(ReactiveReason::MemoBudgetExhausted)
    );
    assert!(plan.memo_bytes_used <= 240);
    let prof_u2 = ReactivityProfile::balanced().with_budgets(100_000, 4_096, 1_024, 1);
    let mut prof_u2 = prof_u2;
    prof_u2.max_untrusted_entries = 2;
    let plan_u2 = plan_reactivity(&module, &spec, &prof_u2)?;
    assert!(matches!(
        plan_u2.action_of(n_untrusted),
        Some(ReactiveAction::MemoCheckpoint { max_entries: 2, .. })
    ));
    assert!(plan_u2.memo_bytes_used <= 1_024);

    let mut prof_no_unt = ReactivityProfile::balanced();
    prof_no_unt.max_untrusted_entries = 0;
    assert_eq!(
        reason_of(&plan_reactivity(&module, &spec, &prof_no_unt)?, n_untrusted),
        Some(ReactiveReason::MemoBudgetExhausted)
    );

    let mut prof_insuff = ReactivityProfile::balanced().with_budgets(100_000, 4_096, 8_192, 100);
    prof_insuff.expected_waves = 1;
    assert_eq!(
        reason_of(
            &plan_reactivity(&module, &spec, &prof_insuff)?,
            n_high_density
        ),
        Some(ReactiveReason::InsufficientMemoBenefit)
    );

    let prof_zm = ReactivityProfile::balanced()
        .with_reactive_enabled(true)
        .with_budgets(100_000, 4_096, 0, 1);
    assert_eq!(
        reason_of(&plan_reactivity(&module, &spec, &prof_zm)?, n_down),
        Some(ReactiveReason::MemoBudgetExhausted)
    );

    let mut spec_crypto = spec.clone();
    spec_crypto.in_cryptosafe = true;
    let plan_crypto = plan_reactivity(&module, &spec_crypto, &ReactivityProfile::throughput())?;
    assert_eq!(
        (plan_crypto.memo_bytes_used, plan_crypto.lut_bytes_used),
        (0, 0)
    );
    assert_eq!(
        reason_of(&plan_crypto, n_high_density),
        Some(ReactiveReason::SecretOrCryptosafeCeiling)
    );
    Ok(())
}

#[test]
fn structured_regions_type_size_estimators_and_validation_errors() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("structured");
    let arm_sym = interner.intern("errAtom");
    let fld_sym = interner.intern("x");
    let (_, body, params) = b.begin_function(
        f_sym,
        &[p_int(), ParamSpec::typed(None, ZirType::Str)],
        true,
        Span::synthetic(),
    )?;
    let (_, v_lp) = b.emit_load_param(body, 0, fact_int(), Span::synthetic())?;
    let (ebody, _) = b.create_region(RegionKind::ElseBody, &[p_int()])?;
    let (_, vc) = c_int(&mut b, ebody, 5)?;
    b.set_region_results(ebody, &[vc])?;
    let eh_ps = [ParamSpec::typed(None, ZirType::Atom(None)), p_int()];
    let (ehand, ehp) = b.create_region(RegionKind::ElseHandler, &eh_ps)?;
    b.set_region_results(ehand, &[ehp[1]])?;
    let (edef, edp) = b.create_region(RegionKind::ElseHandler, &eh_ps)?;
    b.set_region_results(edef, &[edp[1]])?;
    let (_, e_outs) = b.emit_else_handle(
        body,
        ebody,
        &[ElseArm {
            atom: arm_sym,
            handler: ehand,
        }],
        Some(edef),
        &[v_lp],
        &[fact_int()],
        Span::synthetic(),
    )?;
    let (lbody, lparams) = b.create_region(RegionKind::Lambda, &[p_int()])?;
    b.set_region_results(lbody, &[lparams[0]])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, v_lam) = b.emit_lambda(body, lbody, 1, 1, &[], fn_ty.clone(), Span::synthetic())?;
    let (_, v_app) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[v_lam, e_outs[0]],
        &[EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Int,
            ZirType::Bool,
        ]))],
        Span::synthetic(),
    )?;
    let _ = prim_f(
        &mut b,
        body,
        PrimOp::TupleMake,
        &[v_lp],
        EdgeFact::typed(ZirType::Record(vec![(fld_sym, ZirType::Int)])),
    )?;
    let _ = prim_f(
        &mut b,
        body,
        PrimOp::BytesLen,
        &[params[1]],
        EdgeFact::typed(ZirType::Unknown),
    )?;
    let _ = prim_f(
        &mut b,
        body,
        PrimOp::MapLen,
        &[params[1]],
        EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Bool])),
    )?;
    let mut lin_str = fact_with_cost(ZirType::Str, CostHint::Linear);
    lin_str.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(999),
    )));
    let (_, v_big_dom) = prim_f(&mut b, body, PrimOp::BytesLen, &[params[1]], lin_str)?;
    let _ = prim_f(
        &mut b,
        body,
        PrimOp::Add,
        &[v_big_dom, v_big_dom],
        EdgeFact::typed(ZirType::Atom(None)),
    )?;
    let _ = prim_f(
        &mut b,
        body,
        PrimOp::PrefixScan,
        &[v_big_dom, v_lam, v_lp],
        fn_ty,
    )?;
    let _ = prim_f(
        &mut b,
        body,
        PrimOp::ArrayMake,
        &[],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
    )?;
    b.emit_return(body, &[v_app[0]], Span::synthetic())?;
    b.set_region_results(body, &[v_app[0]])?;
    let module = b.finish();

    let mut spec = WaveRootSpec::default();
    spec.wave_values.insert(params[0]);
    spec.untrusted_values.insert(params[1]);
    spec.explicit_node_costs.insert(NodeId(0), 10);
    spec.loop_induction_values.insert(v_app[0], 1);
    let plan = plan_reactivity(&module, &spec, &ReactivityProfile::balanced())?;
    assert_eq!(plan.node_actions.len(), module.nodes.len());

    let bal = ReactivityProfile::balanced();
    let mut bad_v = WaveRootSpec::default();
    bad_v.wave_values.insert(ValueId(99_999));
    assert!(matches!(
        plan_reactivity(&module, &bad_v, &bal),
        Err(ReactivePlanError::InvalidRootId { kind: "value", .. })
    ));
    let mut bad_n = WaveRootSpec::default();
    bad_n.secret_nodes.insert(NodeId(99_999));
    assert!(matches!(
        plan_reactivity(&module, &bad_n, &bal),
        Err(ReactivePlanError::InvalidRootId { kind: "node", .. })
    ));
    let mut bad_d = WaveRootSpec::default();
    bad_d.loop_induction_values.insert(params[0], 0);
    assert!(matches!(
        plan_reactivity(&module, &bad_d, &bal),
        Err(ReactivePlanError::InvalidLoopDepth { .. })
    ));
    let mut corrupt = module.clone();
    corrupt.entry = Some(zed_zir::FuncId(999));
    assert!(matches!(
        plan_reactivity(&corrupt, &WaveRootSpec::default(), &bal),
        Err(ReactivePlanError::InvalidModule(_))
    ));

    // Verify ParBool full_scan=true cryptosafe region inheritance directly
    let mut pb2 = ModuleBuilder::new();
    let (_, b2, _) = pb2.begin_function(f_sym, &[], true, Span::synthetic())?;
    let bf = EdgeFact::typed(ZirType::Bool);
    let (r2, _) = pb2.create_region(RegionKind::ParBoolBranch, &[])?;
    let (n_in_pb2, v_pb2) =
        pb2.emit_const(r2, ConstVal::Bool(true), bf.clone(), Span::synthetic())?;
    pb2.set_region_results(r2, &[v_pb2])?;
    let (r2b, _) = pb2.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, v_pb2b) = pb2.emit_const(r2b, ConstVal::Bool(false), bf.clone(), Span::synthetic())?;
    pb2.set_region_results(r2b, &[v_pb2b])?;
    let mut m2 = pb2.finish();
    let rs = m2.region_pool.len() as u32;
    m2.region_pool.extend_from_slice(&[r2, r2b]);
    let (out_v, pb_nid, out_start) = (
        ValueId(m2.values.len() as u32),
        NodeId(m2.nodes.len() as u32),
        m2.value_pool.len() as u32,
    );
    m2.value_pool.push(out_v);
    m2.values.try_push(zed_zir::ValueDef {
        region: b2,
        origin: zed_zir::ValueOrigin::NodeOutput {
            node: pb_nid,
            index: 0,
        },
        name: None,
    })?;
    m2.edge_facts.push(bf);
    m2.nodes.try_push(zed_zir::Node {
        region: b2,
        kind: NodeKind::ParBool {
            op: zed_zir::ParBoolOp::And,
            full_scan: true,
            branches: zed_zir::IdSpan::new(rs, 2),
        },
        inputs: zed_zir::IdSpan::EMPTY,
        outputs: zed_zir::IdSpan::new(out_start, 1),
    })?;
    m2.node_spans.push(Span::synthetic());
    let b2_reg = m2.regions.get_mut(b2).ok_or("missing b2")?;
    b2_reg.nodes.push(pb_nid);
    b2_reg.results.push(out_v);
    let plan_pb = plan_reactivity(&m2, &WaveRootSpec::default(), &bal)?;
    assert_eq!(
        reason_of(&plan_pb, n_in_pb2),
        Some(ReactiveReason::SecretOrCryptosafeCeiling)
    );
    Ok(())
}

fn emit_branch_gamma(
    b: &mut ModuleBuilder,
    parent: zed_zir::RegionId,
    sel: ValueId,
    arg: ValueId,
    op: PrimOp,
    cost: u64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (gt, tp) = b.create_region(RegionKind::GammaBranch, &[p_int()])?;
    let (nid, v) = prim_c(b, gt, op, &[tp[0], tp[0]], cost)?;
    b.set_region_results(gt, &[v])?;
    let (ge, ep) = b.create_region(RegionKind::GammaBranch, &[p_int()])?;
    let (_, z) = c_int(b, ge, 0)?;
    let _ = ep[0];
    b.set_region_results(ge, &[z])?;
    let (_, outs) = b.emit_gamma(
        parent,
        sel,
        &[arg],
        &[gt, ge],
        &[fact_int()],
        Span::synthetic(),
    )?;
    Ok((nid, outs[0]))
}

fn gt_zero(
    b: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    x: ValueId,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, z) = c_int(b, r, 0)?;
    Ok(prim_f(b, r, PrimOp::Gt, &[x, z], EdgeFact::typed(ZirType::Bool))?.1)
}

#[test]
fn p0_control_dependence_lambda_and_nested_theta_trap_safety() -> TestRes {
    use ChangeStratum as CS;
    use ReactiveAction as RA;
    use ReactiveReason as RR;
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("p0_regressions");
    let mut dom8 = EdgeFact::typed(ZirType::Int);
    dom8.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(7),
    )));
    let (_, body, p) = b.begin_function(
        f_sym,
        &[p_bool(), p_bool(), ParamSpec::new(dom8), p_int()],
        true,
        Span::synthetic(),
    )?;

    // P0-1a(i..ii-b): secret Gamma, wave Gamma, and pure InitOnce Gamma hoist refusal
    let (n_sec_branch, sg_v) = emit_branch_gamma(&mut b, body, p[0], p[2], PrimOp::Pow, 2_000)?;
    let (n_wave_branch, wg_v) = emit_branch_gamma(&mut b, body, p[1], p[2], PrimOp::Mul, 500)?;
    let v_iflag = gt_zero(&mut b, body, p[2])?;
    let (n_pure_cond, ig_v) = emit_branch_gamma(&mut b, body, v_iflag, p[2], PrimOp::Mul, 4)?;

    // P0-1a(iii): secret-predicate Theta body -> SecretOrCryptosafeCeiling!
    let (st_body, st_p) = b.create_region(RegionKind::ThetaBody, &[p_bool(), p_int()])?;
    let (n_in_sec_theta, v_ist) = prim_c(&mut b, st_body, PrimOp::Pow, &[st_p[1], st_p[1]], 2_000)?;
    b.set_region_results(st_body, &[st_p[0], st_p[0], v_ist])?;
    let (_, st_out) = b.emit_theta(
        body,
        st_body,
        &[p[0], p[2]],
        &[EdgeFact::typed(ZirType::Bool), fact_int()],
        Span::synthetic(),
    )?;

    // P0-1b & P0-1c: nested Theta (`T_outer` t_min=0 > `T_inner` t_min=10) + Lambda `|x| x + 1`!
    let (outer_b, op) = b.create_region(RegionKind::ThetaBody, &[p_int(), p_int()])?;
    let (inner_b, ip) = b.create_region(RegionKind::ThetaBody, &[p_int(), p_int(), p_int()])?;
    let (_, c1_in) = c_int(&mut b, inner_b, 1)?;
    let (n_div_to_d0, _) = prim_i(&mut b, inner_b, PrimOp::Div, &[ip[2], c1_in])?;
    let (n_div_to_d1, _) = prim_i(&mut b, inner_b, PrimOp::Div, &[ip[1], c1_in])?;
    let (lbody, lp) = b.create_region(RegionKind::Lambda, &[p_int()])?;
    let (_, c1_l) = c_int(&mut b, lbody, 1)?;
    let (n_lam_add, v_la) = prim_i(&mut b, lbody, PrimOp::Add, &[lp[0], c1_l])?;
    b.set_region_results(lbody, &[v_la])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let _ = b.emit_lambda(inner_b, lbody, 1, 1, &[], fn_ty, Span::synthetic())?;
    let (_, v_ni) = prim_i(&mut b, inner_b, PrimOp::Sub, &[ip[0], c1_in])?;
    let v_ci = gt_zero(&mut b, inner_b, v_ni)?;
    b.set_region_results(inner_b, &[v_ci, v_ni, ip[1], ip[2]])?;
    let (n_inner_theta, _) = b.emit_theta(
        outer_b,
        inner_b,
        &[op[0], op[0], op[1]],
        &[fact_int(), fact_int(), fact_int()],
        Span::synthetic(),
    )?;
    let (_, c1_out) = c_int(&mut b, outer_b, 1)?;
    let (_, v_no) = prim_i(&mut b, outer_b, PrimOp::Sub, &[op[0], c1_out])?;
    let v_co = gt_zero(&mut b, outer_b, v_no)?;
    b.set_region_results(outer_b, &[v_co, v_no, op[1]])?;
    let (n_outer_theta, out_t) = b.emit_theta(
        body,
        outer_b,
        &[p[3], p[2]],
        &[fact_int(), fact_int()],
        Span::synthetic(),
    )?;

    let (_, s0) = prim_i(&mut b, body, PrimOp::Add, &[sg_v, wg_v])?;
    let (_, s1) = prim_i(&mut b, body, PrimOp::Add, &[ig_v, st_out[1]])?;
    let (_, s2) = prim_i(&mut b, body, PrimOp::Add, &[s0, s1])?;
    let (_, ret) = prim_i(&mut b, body, PrimOp::Add, &[s2, out_t[0]])?;
    b.emit_return(body, &[ret], Span::synthetic())?;
    b.set_region_results(body, &[ret])?;
    let module = b.finish();

    let mut spec = WaveRootSpec::default();
    spec.secret_values.insert(p[0]);
    spec.wave_values.insert(p[1]);
    spec.narrow_waist_nodes.insert(n_sec_branch);
    spec.finite_domain_cards.insert(n_sec_branch, 8);
    spec.finite_domain_cards.insert(n_in_sec_theta, 8);
    spec.loop_min_trips.insert(n_inner_theta, 10);

    let plan = plan_reactivity(&module, &spec, &ReactivityProfile::throughput())?;
    assert_eq!(plan.stratum_of(n_sec_branch), Some(CS::HotTransient));
    assert_eq!(
        reason_of(&plan, n_sec_branch),
        Some(RR::SecretOrCryptosafeCeiling)
    );
    assert_eq!(plan.stratum_of(n_in_sec_theta), Some(CS::HotTransient));
    assert_eq!(
        reason_of(&plan, n_in_sec_theta),
        Some(RR::SecretOrCryptosafeCeiling)
    );
    assert_eq!(plan.stratum_of(n_wave_branch), Some(CS::WaveReactive(0)));
    assert!(plan.hot_path_nodes.contains(&n_wave_branch));
    assert_ne!(plan.action_of(n_wave_branch), Some(RA::HoistInitOnce));
    assert_eq!(plan.action_of(n_pure_cond), Some(RA::InlineRecompute));
    assert_eq!(
        reason_of(&plan, n_pure_cond),
        Some(RR::FallibleZeroTripRefused)
    );
    assert_eq!(plan.stratum_of(n_lam_add), Some(CS::WaveReactive(0)));
    assert_eq!(plan.action_of(n_lam_add), Some(RA::InlineRecompute));
    let g0 = RA::HoistLoopInvariant {
        target_depth: 0,
        lazy_guarded: true,
    };
    let u1 = RA::HoistLoopInvariant {
        target_depth: 1,
        lazy_guarded: false,
    };
    assert_eq!(
        (plan.action_of(n_div_to_d0), plan.action_of(n_div_to_d1)),
        (Some(g0), Some(u1))
    );

    spec.loop_min_trips.insert(n_outer_theta, 4);
    let plan_both = plan_reactivity(&module, &spec, &ReactivityProfile::throughput())?;
    assert_eq!(plan_both.action_of(n_div_to_d0), Some(RA::HoistInitOnce));
    Ok(())
}
