//! Comprehensive functional, soundness, adversarial, `#1077` negative-control,
//! and deep-graph non-overflow test suite for `R7-01/bta-graph`
//! (`design/05-02 §3.1–§3.7`, `design/04-06 §8.1–§8.3`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::standard_prelude_with_collections;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_types::{RecordField, RecordType, TypeArena, TypeNode};
use zed_zir::{
    ApplyTarget, Congruence, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval,
    ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ZirType,
};

use zed_stage::{
    BindingTime, BtaConfig, BtaError, BtaSeeds, HintEscapeKind, HintFacetKind, ShapeReadKind,
    SpecArg, SpecMask, StageError, StageLevel, StageLimits, SubtermCheckRequest, SubtermViolation,
    TrickConsumerKind, TrickRefusalReason, ValueBta, analyze_bta, analyze_staged_bta,
    augment_spec_mask_with_shape_triggers, check_finite_subterm_instantiations,
    check_introspective_scc_subterms, collect_regular_subterms_iterative,
    collect_regular_subterms_readonly, compile_unit_interleaved, compute_shape_spec_key,
    extract_staged_bta_seeds, scan_shape_triggers,
};

type TestRes = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn ps(f: &EdgeFact) -> ParamSpec {
    ParamSpec::new(f.clone())
}

fn bounded_int_f(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn cfg_limits(work: u64, mem: usize) -> BtaConfig {
    BtaConfig {
        limits: StageLimits {
            work_limit: work,
            mem_limit_bytes: mem,
        },
        ..BtaConfig::default()
    }
}

fn c_int(b: &mut ModuleBuilder, r: RegionId, n: i64) -> Result<zed_zir::ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(n)), int_f(), SP)?.1)
}

fn apply1(
    b: &mut ModuleBuilder,
    r: RegionId,
    tgt: ApplyTarget,
    args: &[zed_zir::ValueId],
) -> Result<(zed_zir::NodeId, zed_zir::ValueId), Box<dyn Error>> {
    let f = int_f();
    let (nid, outs) = b.emit_apply(r, tgt, args, std::slice::from_ref(&f), SP)?;
    Ok((nid, outs[0]))
}

fn emit_const_gamma(
    b: &mut ModuleBuilder,
    r: RegionId,
    pred: zed_zir::ValueId,
) -> Result<(zed_zir::NodeId, Vec<zed_zir::ValueId>), Box<dyn Error>> {
    let (r0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let v0 = c_int(b, r0, 0)?;
    b.set_region_results(r0, &[v0])?;
    let (r1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let v1 = c_int(b, r1, 1)?;
    b.set_region_results(r1, &[v1])?;
    let f = int_f();
    Ok(b.emit_gamma(r, pred, &[], &[r0, r1], std::slice::from_ref(&f), SP)?)
}

fn assert_escape(
    res: Result<zed_stage::BtaSummary, BtaError>,
    expected: HintEscapeKind,
) -> TestRes {
    match res {
        Err(BtaError::HintEscapesToDynamic { escapes }) => {
            assert!(escapes.iter().any(|e| e.kind == expected));
            Ok(())
        }
        other => Err(format!("expected {expected:?}, got {other:?}").into()),
    }
}

#[test]
fn bta_reachability_all_node_kinds_ports_multistage_and_alpha_digest() -> TestRes {
    let mut interner = Interner::new();
    let pinned_port = interner.intern("pinned_schema");
    let unpinned_port = interner.intern("sys_clock");
    let err_atom = interner.intern("err");
    let int_t = int_f();
    let one_int = std::slice::from_ref(&int_t);
    let ps_int = [ps(&int_t)];
    let st_clock = EdgeFact::typed(ZirType::State(unpinned_port));
    let st_pinned = EdgeFact::typed(ZirType::State(pinned_port));
    let fn_t = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    // f0: pure helper(x) = x + 1 (context-sensitive: static on const, dynamic on param)
    let (f_pure, r_pure, _) = b.begin_function(interner.intern("helper"), &ps_int, false, SP)?;
    let c1 = c_int(&mut b, r_pure, 1)?;
    let (_, lp_p) = b.emit_load_param(r_pure, 0, int_t.clone(), SP)?;
    let (_, p_out) = b.emit_prim(r_pure, PrimOp::Add, &[lp_p, c1], int_t.clone(), SP)?;
    b.set_region_results(r_pure, &[p_out])?;

    // f1: impure helper reading unpinned clock port
    let (f_imp, r_imp, p_imp) =
        b.begin_function(interner.intern("impure_fn"), &[ps(&st_clock)], false, SP)?;
    let (_, imp_outs) = b.emit_port_call(
        r_imp,
        unpinned_port,
        PortOp::Read,
        &[p_imp[0]],
        &[int_t.clone(), st_clock.clone()],
        SP,
    )?;
    b.set_region_results(r_imp, &[imp_outs[0]])?;

    // f2: self-recursive pure function
    let (f_rec, r_rec, p_rec) =
        b.begin_function(interner.intern("rec_pure"), &ps_int, false, SP)?;
    let (_, rec_call) = apply1(&mut b, r_rec, ApplyTarget::Direct(f_rec), &[p_rec[0]])?;
    b.set_region_results(r_rec, &[rec_call])?;

    // f3: main exercising Const, pinned Read, Push, TRMC, Lambda (pure/impure/lexical-cap),
    // Direct/Indirect Apply, ElseHandle, Return, multi-stage params & stage_lift.
    let main_ps = [
        ps(&int_t),     // 0: static stage-0 param
        ps(&int_t),     // 1: dynamic runtime param
        ps(&int_t),     // 2: multi-stage level 2 param
        ps(&st_pinned), // 3: pinned static state
        ps(&st_clock),  // 4: unpinned clock state
        ps(&fn_t),      // 5: runtime closure param
    ];
    let (f_main, r_main, p_main) = b.begin_function(interner.intern("main"), &main_ps, true, SP)?;
    let c10 = c_int(&mut b, r_main, 10)?;
    let (_, static_call) = apply1(&mut b, r_main, ApplyTarget::Direct(f_pure), &[p_main[0]])?;
    let (_, dyn_call) = apply1(&mut b, r_main, ApplyTarget::Direct(f_pure), &[p_main[1]])?;
    let (_, imp_call) = apply1(&mut b, r_main, ApplyTarget::Direct(f_imp), &[p_main[4]])?;
    let (_, pin_outs) = b.emit_port_call(
        r_main,
        pinned_port,
        PortOp::Read,
        &[p_main[3]],
        &[int_t.clone(), st_pinned.clone()],
        SP,
    )?;
    let _ = b.emit_port_call(
        r_main,
        pinned_port,
        PortOp::Push,
        &[pin_outs[1], c10],
        &[st_pinned],
        SP,
    )?;
    let (_, trmc_val) = b.emit_prim(
        r_main,
        PrimOp::BoxAllocZeroed,
        &[c10, c10],
        int_t.clone(),
        SP,
    )?;

    // Pure lambda with static capture + indirect call on static arg -> Static!
    let (lam_pure_r, lam_pure_p) =
        b.create_region(RegionKind::Lambda, &[ps(&int_t), ps(&int_t)])?;
    let (_, lam_sum) = b.emit_prim(
        lam_pure_r,
        PrimOp::Add,
        &[lam_pure_p[0], lam_pure_p[1]],
        int_t.clone(),
        SP,
    )?;
    b.set_region_results(lam_pure_r, &[lam_sum])?;
    let (_, lam_pure_v) = b.emit_lambda(r_main, lam_pure_r, 1, 1, &[c10], fn_t.clone(), SP)?;
    let (ind_pure_nid, ind_pure_out) = apply1(
        &mut b,
        r_main,
        ApplyTarget::Indirect,
        &[lam_pure_v, p_main[0]],
    )?;

    // Pure lambda with direct lexical capture of dynamic p_main[1] -> Dynamic!
    let (lam_lex_r, lam_lex_p) = b.create_region(RegionKind::Lambda, &ps_int)?;
    let (_, lex_sum) = b.emit_prim(
        lam_lex_r,
        PrimOp::Add,
        &[lam_lex_p[0], p_main[1]],
        int_t.clone(),
        SP,
    )?;
    b.set_region_results(lam_lex_r, &[lex_sum])?;
    let (_, lam_lex_v) = b.emit_lambda(r_main, lam_lex_r, 1, 1, &[], fn_t.clone(), SP)?;
    let (_, ind_lex_out) = apply1(&mut b, r_main, ApplyTarget::Indirect, &[lam_lex_v, c10])?;

    // Impure lambda executing TRMC alloc -> indirect call on static arg is Dynamic!
    let (lam_imp_r, lam_imp_p) = b.create_region(RegionKind::Lambda, &ps_int)?;
    let (_, li_trmc) = b.emit_prim(
        lam_imp_r,
        PrimOp::BoxAllocZeroed,
        &[lam_imp_p[0], lam_imp_p[0]],
        int_t.clone(),
        SP,
    )?;
    b.set_region_results(lam_imp_r, &[li_trmc])?;
    let (_, lam_imp_v) = b.emit_lambda(r_main, lam_imp_r, 1, 1, &[], fn_t, SP)?;
    let (ind_imp_nid, ind_imp_out) =
        apply1(&mut b, r_main, ApplyTarget::Indirect, &[lam_imp_v, c10])?;
    let _ = apply1(&mut b, r_main, ApplyTarget::Indirect, &[p_main[5], c10])?;

    // ElseHandle: static body/arm/default -> Static; dynamic body -> Dynamic.
    let atom_t = EdgeFact::typed(ZirType::Atom(Some(err_atom)));
    let (eb_s, eb_sp) = b.create_region(RegionKind::ElseBody, &ps_int)?;
    b.set_region_results(eb_s, &[eb_sp[0]])?;
    let (eh_s, eh_sp) = b.create_region(RegionKind::ElseHandler, &[ps(&atom_t), ps(&int_t)])?;
    b.set_region_results(eh_s, &[eh_sp[1]])?;
    let (ed_s, ed_sp) = b.create_region(RegionKind::ElseHandler, &[ps(&atom_t), ps(&int_t)])?;
    b.set_region_results(ed_s, &[ed_sp[1]])?;
    let (_, else_static) = b.emit_else_handle(
        r_main,
        eb_s,
        &[ElseArm {
            atom: err_atom,
            handler: eh_s,
        }],
        Some(ed_s),
        &[c10],
        one_int,
        SP,
    )?;

    let (eb_d, eb_dp) = b.create_region(RegionKind::ElseBody, &ps_int)?;
    b.set_region_results(eb_d, &[eb_dp[0]])?;
    let (eh_d, eh_dp) = b.create_region(
        RegionKind::ElseHandler,
        &[ps(&EdgeFact::typed(ZirType::Atom(None))), ps(&int_t)],
    )?;
    let eh_d_c = c_int(&mut b, eh_d, 0)?;
    b.set_region_results(eh_d, &[eh_d_c])?;
    let (_, else_dyn) = b.emit_else_handle(
        r_main,
        eb_d,
        &[ElseArm {
            atom: err_atom,
            handler: eh_d,
        }],
        None,
        &[p_main[1]],
        one_int,
        SP,
    )?;

    // Multi-stage lift node (StageLevel(3)) + Return node
    let (lift_nid, lift_v) =
        b.emit_prim(r_main, PrimOp::Add, &[c10, p_main[2]], int_t.clone(), SP)?;
    let _ = b.emit_return(r_main, &[static_call], SP)?;
    b.set_region_results(r_main, &[static_call])?;
    let module = b.finish();

    let mut seeds = BtaSeeds::default();
    seeds.pinned_ports.insert(pinned_port);
    seeds
        .static_params
        .insert((f_main, 0), StageLevel::COMPILE_TIME);
    seeds.static_params.insert((f_main, 2), StageLevel(2));
    seeds
        .static_params
        .insert((f_main, 3), StageLevel::COMPILE_TIME);
    seeds.settled_values.insert(c10, StageLevel::COMPILE_TIME);
    seeds.stage_lifts.insert(lift_nid, StageLevel(3));

    let sum = analyze_bta(&module, &seeds, &interner, BtaConfig::default())?;
    assert!(
        sum.func_summary(f_pure)
            .is_some_and(|s| s.is_pure_static_callable && !s.is_recursive)
    );
    assert!(
        sum.func_summary(f_imp)
            .is_some_and(|s| !s.is_pure_static_callable)
    );
    assert!(
        sum.func_summary(f_rec)
            .is_some_and(|s| s.is_pure_static_callable && s.is_recursive)
    );

    assert!(sum.is_static(static_call) && !sum.is_static(dyn_call) && !sum.is_static(imp_call));
    assert!(sum.is_static(pin_outs[0]) && !sum.is_static(trmc_val));
    assert!(sum.is_static(ind_pure_out));
    assert!(
        sum.node_bta(ind_pure_nid)
            .is_some_and(|n| n.is_pure && n.bt == BindingTime::Static)
    );
    assert!(!sum.is_static(ind_lex_out) && !sum.is_static(ind_imp_out));
    assert!(
        sum.node_bta(ind_imp_nid)
            .is_some_and(|n| !n.is_pure && n.bt == BindingTime::Dynamic)
    );
    assert!(
        sum.is_static(else_static[0]) && !sum.is_static(else_dyn[0]) && !sum.is_static(eh_dp[0])
    );
    assert!(!sum.is_static(p_main[2]) && sum.is_static_at(p_main[2], StageLevel(2)));
    assert!(!sum.is_static_at(lift_v, StageLevel(2)) && sum.is_static_at(lift_v, StageLevel(3)));

    // α-invariance and interning-order invariance of BtaSummary::digest()
    let mut i1 = Interner::new();
    let _ = i1.intern("pad_a");
    let mut b1 = ModuleBuilder::new();
    let (_, r1, _) = b1.begin_function(i1.intern("alpha_one"), &[], false, SP)?;
    let v1 = c_int(&mut b1, r1, 7)?;
    b1.set_region_results(r1, &[v1])?;
    let m1 = b1.finish();

    let mut i2 = Interner::new();
    let mut b2 = ModuleBuilder::new();
    let (_, r2, _) = b2.begin_function(i2.intern("renamed_fn"), &[], false, SP)?;
    let v2 = c_int(&mut b2, r2, 7)?;
    b2.set_region_results(r2, &[v2])?;
    let m2 = b2.finish();

    let d1 = analyze_bta(&m1, &BtaSeeds::default(), &i1, BtaConfig::default())?.digest();
    let d2 = analyze_bta(&m2, &BtaSeeds::default(), &i2, BtaConfig::default())?.digest();
    assert_eq!(
        d1, d2,
        "BtaSummary digest must be alpha- and interner-order invariant"
    );
    let cfg_alt = BtaConfig {
        max_finite_domain_cardinality: 8,
        ..BtaConfig::default()
    };
    assert_ne!(
        d1,
        analyze_bta(&m1, &BtaSeeds::default(), &i1, cfg_alt)?.digest()
    );
    Ok(())
}

#[test]
fn bta_theta_fixpoint_nested_loops_limits_and_20k_deep_chain() -> TestRes {
    let mut interner = Interner::new();
    let int_t = int_f();
    let bool_t = bool_f();

    // Case 1: Static trip count (i < 4) with static counter `i` and dynamic acc' = acc + dyn_x.
    let mut b = ModuleBuilder::new();
    let (_, r_f, p_f) =
        b.begin_function(interner.intern("mixed_theta"), &[ps(&int_t)], false, SP)?;
    let (c0, c1, c4) = (
        c_int(&mut b, r_f, 0)?,
        c_int(&mut b, r_f, 1)?,
        c_int(&mut b, r_f, 4)?,
    );
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ps(&int_t), ps(&int_t)])?;
    let (_, i_next) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], int_t.clone(), SP)?;
    let (_, acc_next) = b.emit_prim(tb, PrimOp::Add, &[tp[1], p_f[0]], int_t.clone(), SP)?;
    let (_, cond_s) = b.emit_prim(tb, PrimOp::Lt, &[i_next, c4], bool_t.clone(), SP)?;
    b.set_region_results(tb, &[cond_s, i_next, acc_next])?;
    let (_, th_outs_s) = b.emit_theta(r_f, tb, &[c0, c0], &[int_t.clone(), int_t.clone()], SP)?;

    // Case 2: Dynamic trip count (j < dyn_n) forces carried static counter `j` to Dynamic!
    let (tb2, tp2) = b.create_region(RegionKind::ThetaBody, &[ps(&int_t)])?;
    let (_, j_next) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], c1], int_t.clone(), SP)?;
    let (_, cond_d) = b.emit_prim(tb2, PrimOp::Lt, &[j_next, p_f[0]], bool_t, SP)?;
    b.set_region_results(tb2, &[cond_d, j_next])?;
    let (_, th_outs_d) = b.emit_theta(r_f, tb2, &[c0], std::slice::from_ref(&int_t), SP)?;
    b.set_region_results(r_f, &[th_outs_s[1]])?;
    let m = b.finish();

    let sum = analyze_bta(&m, &BtaSeeds::default(), &interner, BtaConfig::default())?;
    assert!(sum.is_static(tp[0]) && sum.is_static(th_outs_s[0]));
    assert!(!sum.is_static(tp[1]) && !sum.is_static(th_outs_s[1]));
    assert!(!sum.is_static(tp2[0]) && !sum.is_static(th_outs_d[0]));

    // Deep 20,000-node chain (must never stack overflow; strict O(V+E)).
    let mut deep_b = ModuleBuilder::new();
    let (_, dr, _) = deep_b.begin_function(interner.intern("deep_20k"), &[], false, SP)?;
    let mut cur = c_int(&mut deep_b, dr, 1)?;
    let one = c_int(&mut deep_b, dr, 1)?;
    for _ in 0..20_000 {
        cur = deep_b
            .emit_prim(dr, PrimOp::Add, &[cur, one], int_t.clone(), SP)?
            .1;
    }
    deep_b.set_region_results(dr, &[cur])?;
    let deep_m = deep_b.finish();
    assert!(
        analyze_bta(
            &deep_m,
            &BtaSeeds::default(),
            &interner,
            BtaConfig::default()
        )?
        .is_static(cur)
    );

    // Explicit StageLimits(W, M) refusals on deep graph
    let d_lim = StageLimits::default();
    assert!(matches!(
        analyze_bta(
            &deep_m,
            &BtaSeeds::default(),
            &interner,
            cfg_limits(50, d_lim.mem_limit_bytes)
        ),
        Err(BtaError::Stage(StageError::WorkLimitExceeded { limit: 50 }))
    ));
    assert!(matches!(
        analyze_bta(
            &deep_m,
            &BtaSeeds::default(),
            &interner,
            cfg_limits(d_lim.work_limit, 128)
        ),
        Err(BtaError::Stage(StageError::MemoryLimitExceeded {
            limit: 128
        }))
    ));
    Ok(())
}

#[test]
fn bta_hint_ceiling_proof_erasure_and_security_isolation() -> TestRes {
    let mut interner = Interner::new();
    let int_t = int_f();
    let bool_t = bool_f();

    // 1. Static hint scrutinee on Gamma with Dynamic arms -> ALLOWED & recorded in static_hint_guards.
    let mut b1 = ModuleBuilder::new();
    let (_, r1, p1) = b1.begin_function(
        interner.intern("static_hint_guard"),
        &[ps(&int_t)],
        true,
        SP,
    )?;
    let (hint_nid, hint_v) = b1.emit_const(r1, ConstVal::Bool(true), bool_t.clone(), SP)?;
    let (br0, bp0) = b1.create_region(RegionKind::GammaBranch, &[ps(&int_t)])?;
    b1.set_region_results(br0, &[bp0[0]])?;
    let (br1, bp1) = b1.create_region(RegionKind::GammaBranch, &[ps(&int_t)])?;
    b1.set_region_results(br1, &[bp1[0]])?;
    let (g_nid, g_out) = b1.emit_gamma(
        r1,
        hint_v,
        &[p1[0]],
        &[br0, br1],
        std::slice::from_ref(&int_t),
        SP,
    )?;
    b1.set_region_results(r1, &g_out)?;
    let mut s1 = BtaSeeds::default();
    s1.hint_nodes.insert(hint_nid);
    let res1 = analyze_bta(&b1.finish(), &s1, &interner, BtaConfig::default())?;
    assert_eq!(res1.static_hint_guards, vec![g_nid]);
    assert!(!res1.is_static(g_out[0]) && !res1.value_bta(g_out[0]).is_some_and(|v| v.is_hint));

    // 2. Hint flowing into Dynamic Prim (x + f::cost) -> REJECTED (DynamicFlow).
    let mut b2 = ModuleBuilder::new();
    let (_, r2, p2) =
        b2.begin_function(interner.intern("hint_dyn_leak"), &[ps(&int_t)], true, SP)?;
    let h_cost = c_int(&mut b2, r2, 42)?;
    let (_, leaked) = b2.emit_prim(r2, PrimOp::Add, &[p2[0], h_cost], int_t.clone(), SP)?;
    b2.set_region_results(r2, &[leaked])?;
    let mut s2 = BtaSeeds::default();
    s2.hint_values.insert(h_cost);
    assert_escape(
        analyze_bta(&b2.finish(), &s2, &interner, BtaConfig::default()),
        HintEscapeKind::DynamicFlow,
    )?;

    // 3. Static hint consumed by unpinned PortCall(Push) -> REJECTED (RuntimePortEscape).
    let out_port = interner.intern("stdout");
    let st_out = EdgeFact::typed(ZirType::State(out_port));
    let mut b3 = ModuleBuilder::new();
    let (_, r3, p3) =
        b3.begin_function(interner.intern("hint_port_leak"), &[ps(&st_out)], true, SP)?;
    let h_plan = c_int(&mut b3, r3, 1)?;
    let (_, po) = b3.emit_port_call(r3, out_port, PortOp::Push, &[p3[0], h_plan], &[st_out], SP)?;
    b3.set_region_results(r3, &po)?;
    let mut s3 = BtaSeeds::default();
    s3.hint_values.insert(h_plan);
    assert_escape(
        analyze_bta(&b3.finish(), &s3, &interner, BtaConfig::default()),
        HintEscapeKind::RuntimePortEscape,
    )?;

    // 4. Proof witness returned from exported function -> REJECTED (ExportedProofReturn).
    let mut b4 = ModuleBuilder::new();
    let (_, r4, _) = b4.begin_function(interner.intern("proof_export"), &[], true, SP)?;
    let (pf_nid, pf_v) = b4.emit_const(r4, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), SP)?;
    b4.set_region_results(r4, &[pf_v])?;
    let m4 = b4.finish();
    let mut s4 = BtaSeeds::default();
    s4.proof_nodes.insert(pf_nid);
    assert_escape(
        analyze_bta(&m4, &s4, &interner, BtaConfig::default()),
        HintEscapeKind::ExportedProofReturn,
    )?;
    let cfg_allow_pf = BtaConfig {
        reject_exported_proof_return: false,
        ..BtaConfig::default()
    };
    assert!(analyze_bta(&m4, &s4, &interner, cfg_allow_pf)?.is_static(pf_v));

    // 5. #untrusted & @cryptosafe secret values NEVER promoted to Static even if seeded Static!
    let mut b5 = ModuleBuilder::new();
    let (f5, r5, p5) = b5.begin_function(
        interner.intern("sec_iso"),
        &[ps(&bool_t), ps(&bool_t)],
        false,
        SP,
    )?;
    let (_, c_sec) = b5.emit_const(r5, ConstVal::Bool(true), bool_t.clone(), SP)?;
    let (_, c_unt) = b5.emit_const(r5, ConstVal::Bool(false), bool_t, SP)?;
    let (_, sec_g_out) = emit_const_gamma(&mut b5, r5, p5[0])?;
    let (_, unt_g_out) = emit_const_gamma(&mut b5, r5, p5[1])?;
    b5.set_region_results(r5, &sec_g_out)?;
    let mut s5 = BtaSeeds::default();
    s5.cryptosafe_funcs.insert(f5);
    s5.static_params.insert((f5, 0), StageLevel::COMPILE_TIME);
    s5.static_params.insert((f5, 1), StageLevel::COMPILE_TIME);
    s5.secret_params.insert((f5, 0));
    s5.untrusted_params.insert((f5, 1));
    s5.secret_values.insert(c_sec);
    s5.untrusted_values.insert(c_unt);
    let res5 = analyze_bta(&b5.finish(), &s5, &interner, BtaConfig::default())?;
    for v in [p5[0], c_sec, sec_g_out[0]] {
        let vb = res5.value_bta(v).ok_or("missing vb")?;
        assert!(vb.bt == BindingTime::Dynamic && vb.is_secret);
    }
    for v in [p5[1], c_unt, unt_g_out[0]] {
        let vb = res5.value_bta(v).ok_or("missing vb")?;
        assert!(vb.bt == BindingTime::Dynamic && vb.is_untrusted);
    }
    assert!(res5.admitted_tricks.is_empty());
    assert!(
        res5.refused_tricks
            .iter()
            .any(|r| r.reason == TrickRefusalReason::CryptosafeSecret)
    );
    assert!(
        res5.refused_tricks
            .iter()
            .any(|r| r.reason == TrickRefusalReason::UntrustedTaint)
    );
    assert_eq!(ValueBta::default(), ValueBta::STATIC);
    Ok(())
}

#[test]
fn bta_t_shape_triggers_staged_integration_and_finite_subterm_guard() -> TestRes {
    // 1. AST trigger scanning for T::shape, T::fields, T::members, T::values, and hint facets.
    let mut interner = Interner::new();
    let src = r#"
struct BoxT { v: int }
BoxT.inspect() -> int = { local _s = this::shape; this.v };
inspect_all(x: int) -> int = {
    local _a = x::shape; local _b = x::fields; local _c = x::members; local _d = x::values;
    local _h1 = x::cost; local _h2 = x::depth; local _h3 = x::plan;
    local _h4 = x::zir;  local _h5 = x::residual;
    x
};
"#;
    let parsed = zed_syntax::parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let table = scan_shape_triggers(&parsed.arena, &parsed.top_decls, &resolved, &interner);
    assert_eq!((table.triggers.len(), table.hint_reads.len()), (5, 5));
    for sk in [
        ShapeReadKind::Shape,
        ShapeReadKind::Fields,
        ShapeReadKind::Members,
        ShapeReadKind::Values,
    ] {
        assert!(table.triggers.iter().any(|t| t.kind == sk));
    }
    for hk in [
        HintFacetKind::Cost,
        HintFacetKind::Depth,
        HintFacetKind::Plan,
        HintFacetKind::Zir,
        HintFacetKind::Residual,
    ] {
        assert!(table.hint_reads.iter().any(|h| h.kind == hk));
    }
    let fn_def = table.triggers[1].func_def;
    assert!(table.has_triggers(fn_def) && table.triggers_for(fn_def).len() == 4);
    let aug =
        augment_spec_mask_with_shape_triggers(fn_def, &SpecMask::from_indices(2, vec![]), &table);
    assert!(aug.is_relevant(0));
    let sk = compute_shape_spec_key(
        fn_def,
        zed_hash::Digest::ZERO,
        &[SpecArg::Dynamic],
        &interner,
    );
    assert_eq!(sk.def, fn_def);

    // 2. End-to-end StagedUnit integration (cryptosafe, secret, untrusted, impure, error unit).
    let staged_src = r#"
@cryptosafe
cs_fn(k: bool with taint("secret"), u: int with taint(#untrusted), x: int) -> int =
    if k { x + u } else { x - u };
imp_fn(x: int) -> int = { stderr <- Utf8String(x); x };
pure_fn(flag: bool, x: int) -> int = if flag { x + 1 } else { x + 2 };
main() -> int = cs_fn(true, 1, 5) + pure_fn(true, 3);
"#;
    let staged =
        compile_unit_interleaved(FileId(1), staged_src, &mut interner, StageLimits::default())?;
    let seeds = extract_staged_bta_seeds(&staged, &interner);
    assert!(
        !seeds.cryptosafe_funcs.is_empty()
            && !seeds.secret_params.is_empty()
            && !seeds.untrusted_params.is_empty()
            && !seeds.impure_funcs.is_empty()
    );
    assert!(analyze_staged_bta(&staged, &interner, BtaConfig::default())?.is_some());
    let err_staged = compile_unit_interleaved(
        FileId(2),
        "bad(x: int) -> int = unknown_var;",
        &mut interner,
        StageLimits::default(),
    )?;
    assert!(analyze_staged_bta(&err_staged, &interner, BtaConfig::default())?.is_none());

    // 3. Finite Subterm Instantiation Checker (Rule 3 of design/04-06 §8.3) with Mu & mutual Mu!
    let mut arena = TypeArena::new();
    let (sym_nil, sym_cons) = (interner.intern("nil"), interner.intern("cons"));
    let (sym_a, sym_b, sym_extra) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("extra"),
    );

    let mv0 = arena.mu_var(0);
    let pair_int_x = arena.intern(TypeNode::Tuple(Box::from([arena.int_ty, mv0])));
    let cons_arm = arena.intern(TypeNode::AtomPayload {
        tag: sym_cons,
        payload: pair_int_x,
    });
    let nil_arm = arena.intern(TypeNode::Atom(sym_nil));
    let list_body = arena.intern(TypeNode::Union(Box::from([nil_arm, cons_arm])));
    let list_mu = arena.mu(Some(interner.intern("List")), list_body)?;

    let arr_int = arena.intern(TypeNode::Array {
        elem: arena.int_ty,
        len: None,
    });
    let set_bool = arena.intern(TypeNode::Set(arena.bool_ty));
    let rng_int = arena.intern(TypeNode::Range {
        elem: arena.int_ty,
        finite: true,
    });
    let morph = arena.intern(TypeNode::Morphism {
        guarantee: arena.str_ty,
        permission: arena.str_ty,
        val: arr_int,
        finite: true,
    });
    let fn_ty = arena.intern(TypeNode::Fn {
        params: Box::from([set_bool]),
        ret: rng_int,
    });
    let diff_ty = arena.intern(TypeNode::Diff(arena.int_ty, arena.bool_ty));
    let neg_ty = arena.intern(TypeNode::Neg(arena.unit));
    let inter_ty = arena.intern(TypeNode::Inter(Box::from([arena.any, arena.bytes_ty])));
    let (int_ty, str_ty) = (arena.int_ty, arena.str_ty);
    let tup_b = arena.intern(TypeNode::Tuple(Box::from([
        morph, fn_ty, diff_ty, neg_ty, inter_ty,
    ])));
    let rec_ty = arena.intern(TypeNode::Record(RecordType {
        fields: Box::from([
            RecordField {
                name: sym_a,
                ty: list_mu,
            },
            RecordField {
                name: sym_b,
                ty: tup_b,
            },
        ]),
        open: false,
    }));

    let ok_req = SubtermCheckRequest {
        func_name: "encode",
        root_ty: rec_ty,
        recursive_calls: &[
            (rec_ty, SP),
            (list_mu, SP),
            (int_ty, SP),
            (nil_arm, SP),
            (arr_int, SP),
            (set_bool, SP),
            (str_ty, SP),
        ],
    };
    let rep = check_finite_subterm_instantiations(
        &mut arena,
        &interner,
        &ok_req,
        StageLimits::default(),
    )?;
    assert!(rep.checked_calls == 7 && rep.regular_subterm_count >= 10);

    let (ro_set, _) =
        collect_regular_subterms_readonly(&arena, rec_ty, StageLimits::default().work_limit)?;
    assert!(ro_set.contains(&list_mu) && ro_set.contains(&int_ty));

    // Growing recursive instantiations: (T, T), [T], T | #extra -> REJECTED with witness!
    let grow_pair = arena.intern(TypeNode::Tuple(Box::from([list_mu, list_mu])));
    let grow_arr = arena.intern(TypeNode::Array {
        elem: list_mu,
        len: None,
    });
    let extra_atom = arena.intern(TypeNode::Atom(sym_extra));
    let grow_union = arena.intern(TypeNode::Union(Box::from([list_mu, extra_atom])));
    for offending in [grow_pair, grow_arr, grow_union] {
        let bad_req = SubtermCheckRequest {
            func_name: "encode",
            root_ty: list_mu,
            recursive_calls: &[(offending, SP)],
        };
        let err = match check_finite_subterm_instantiations(
            &mut arena,
            &interner,
            &bad_req,
            StageLimits::default(),
        ) {
            Err(e) => e,
            Ok(ok) => return Err(format!("expected growing type rejection, got {ok:?}").into()),
        };
        let viol = SubtermViolation::from_error(&err).ok_or("expected SubtermViolation")?;
        assert_eq!(viol.offending_ty, offending);
        assert_eq!(
            viol.diag.code,
            zed_check::introspect::E_INTROSPECT_NON_SUBTERM_REC
        );
    }

    // Mutually recursive introspective SCC check
    let (d0, d1) = (DefId(10), DefId(11));
    let ok_scc = check_introspective_scc_subterms(
        &mut arena,
        &interner,
        d0,
        "enc_a",
        list_mu,
        &[(d0, d1, int_ty, SP), (d1, d0, list_mu, SP)],
        StageLimits::default(),
    )?;
    assert_eq!(ok_scc.checked_calls, 2);
    assert!(matches!(
        check_introspective_scc_subterms(
            &mut arena,
            &interner,
            d0,
            "enc_a",
            list_mu,
            &[(d0, d1, int_ty, SP), (d1, d0, grow_pair, SP)],
            StageLimits::default(),
        ),
        Err(BtaError::NonSubtermRecursiveInstantiation { .. })
    ));

    // 20,000-deep TypeArena chain without stack overflow + tight work_limit refusal.
    let mut deep_ty = arena.int_ty;
    for _ in 0..20_000 {
        deep_ty = arena.intern(TypeNode::Array {
            elem: deep_ty,
            len: None,
        });
    }
    assert_eq!(
        collect_regular_subterms_iterative(&mut arena, deep_ty, 100_000)?
            .0
            .len(),
        20_001
    );
    assert!(matches!(
        collect_regular_subterms_iterative(&mut arena, deep_ty, 100),
        Err(BtaError::Stage(StageError::WorkLimitExceeded {
            limit: 100
        }))
    ));
    Ok(())
}

#[test]
fn bta_jones_trick_finite_domain_admission_and_all_refusals() -> TestRes {
    let mut interner = Interner::new();
    let (sym_add, sym_sub, sym_mul) = (
        interner.intern("add"),
        interner.intern("sub"),
        interner.intern("mul"),
    );
    let int_t = int_f();
    let bool_t = bool_f();

    let enum_union = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Atom(Some(sym_sub)),
        ZirType::Atom(Some(sym_add)),
        ZirType::Union(vec![ZirType::Atom(Some(sym_mul)), ZirType::Unit]),
    ]));
    let cong_iv = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(2), Int::from(10))),
        congruence: Congruence::new(Int::from(1), Int::from(3)),
        finite_set: None,
        is_bottom: false,
    });
    let fin_set = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0), Int::from(10))),
        congruence: None,
        finite_set: Some(vec![Int::from(1), Int::from(5), Int::from(99)]),
        is_bottom: false,
    });
    let cong_sing = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: None,
        congruence: Congruence::new(Int::from(7), Int::from(0)),
        finite_set: None,
        is_bottom: false,
    });

    let mut b = ModuleBuilder::new();
    let (f_cal, r_cal, p_cal) = b.begin_function(
        interner.intern("callee"),
        &[ps(&bounded_int_f(0, 3))],
        false,
        SP,
    )?;
    b.set_region_results(r_cal, &[p_cal[0]])?;

    let empty_cong_iv = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(2), Int::from(3))),
        congruence: Congruence::new(Int::from(0), Int::from(5)),
        finite_set: None,
        is_bottom: false,
    });
    let suite_ps = [
        ps(&bool_t),                                        // 0: Bool (|D|=2)
        ps(&enum_union),                                    // 1: Union(add,mul,sub,())
        ps(&bounded_int_f(0, 3)),                           // 2: [0..=3]
        ps(&cong_iv),                                       // 3: [2..=10] & 1 mod 3
        ps(&fin_set),                                       // 4: {1,5}
        ps(&cong_sing),                                     // 5: {7}
        ps(&EdgeFact::typed(ZirType::Unit)),                // 6: ()
        ps(&EdgeFact::typed(ZirType::Atom(Some(sym_add)))), // 7: #add
        ps(&bounded_int_f(0, 1_000_000_000)),               // 8: CardinalityExceeded
        ps(&EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::bottom())), // 9: EmptyDomain
        ps(&empty_cong_iv),                                 // 10: EmptyDomain (disjoint cong)
        ps(&int_t),                                         // 11: NonFiniteDomain (int)
        ps(&EdgeFact::typed(ZirType::Str)),                 // 12: NonFiniteDomain (str)
    ];
    let (_, r_m, p_m) = b.begin_function(interner.intern("trick_suite"), &suite_ps, false, SP)?;

    let (g_bool, _) = emit_const_gamma(&mut b, r_m, p_m[0])?;
    let (g_union, _) = emit_const_gamma(&mut b, r_m, p_m[1])?;
    let (app_iv, _) = apply1(&mut b, r_m, ApplyTarget::Direct(f_cal), &[p_m[2]])?;
    for idx in [3, 4, 5, 6, 12] {
        let _ = b.emit_prim(r_m, PrimOp::Eq, &[p_m[idx], p_m[idx]], bool_t.clone(), SP)?;
    }
    let _ = b.emit_prim(r_m, PrimOp::AtomIs(sym_add), &[p_m[7]], bool_t.clone(), SP)?;
    for idx in [8, 9, 10, 11] {
        let _ = b.emit_prim(r_m, PrimOp::Lt, &[p_m[idx], p_m[idx]], bool_t.clone(), SP)?;
    }
    b.set_region_results(r_m, &[p_m[2]])?;
    let module = b.finish();

    let mut seeds = BtaSeeds::default();
    seeds
        .spec_masks
        .insert(f_cal, SpecMask::from_indices(1, vec![0]));

    let sum = analyze_bta(&module, &seeds, &interner, BtaConfig::default())?;
    assert_eq!(sum.admitted_tricks.len(), 8);
    assert_eq!(
        sum.trick_for_consumer(g_bool).ok_or("bool")?.domain_values,
        vec![ConstVal::Bool(false), ConstVal::Bool(true)]
    );
    assert_eq!(
        sum.trick_for_consumer(g_union)
            .ok_or("union")?
            .domain_values,
        vec![
            ConstVal::Unit,
            ConstVal::Atom(sym_add),
            ConstVal::Atom(sym_mul),
            ConstVal::Atom(sym_sub),
        ]
    );
    let tr_app = sum.trick_for_consumer(app_iv).ok_or("apply")?;
    assert!(matches!(
        tr_app.consumer,
        TrickConsumerKind::ApplyStaticParam { callee: Some(c), param_index: 0, .. } if c == f_cal
    ));
    assert_eq!(tr_app.domain_values.len(), 4);
    assert_eq!(
        sum.admitted_tricks[3].domain_values,
        vec![
            ConstVal::Int(Int::from(4)),
            ConstVal::Int(Int::from(7)),
            ConstVal::Int(Int::from(10))
        ]
    );
    assert_eq!(
        sum.admitted_tricks[4].domain_values,
        vec![ConstVal::Int(Int::from(1)), ConstVal::Int(Int::from(5))]
    );
    assert_eq!(
        sum.admitted_tricks[5].domain_values,
        vec![ConstVal::Int(Int::from(7))]
    );

    assert!(sum.refused_tricks.iter().any(|r| matches!(
        r.reason,
        TrickRefusalReason::CardinalityExceeded {
            cardinality: 1_000_000_001,
            max_cardinality: 16
        }
    )));
    let cnt = |r: TrickRefusalReason| sum.refused_tricks.iter().filter(|x| x.reason == r).count();
    assert_eq!(
        (
            cnt(TrickRefusalReason::EmptyDomain),
            cnt(TrickRefusalReason::NonFiniteDomain)
        ),
        (2, 2)
    );

    // Explicit cardinality=0 & StageLimits work/memory cap refusals on Jones's Trick admission!
    let d_lim = StageLimits::default();
    let cap_zero = BtaConfig {
        max_finite_domain_cardinality: 0,
        ..BtaConfig::default()
    };
    assert!(
        analyze_bta(&module, &seeds, &interner, cap_zero)?
            .admitted_tricks
            .is_empty()
    );

    let s_tw = analyze_bta(
        &module,
        &seeds,
        &interner,
        cfg_limits(90, d_lim.mem_limit_bytes),
    )?;
    assert!(
        s_tw.refused_tricks
            .iter()
            .any(|r| matches!(r.reason, TrickRefusalReason::WorkLimitExceeded { .. }))
    );

    let s_tm = analyze_bta(
        &module,
        &seeds,
        &interner,
        cfg_limits(d_lim.work_limit, 2_500),
    )?;
    assert!(
        s_tm.refused_tricks
            .iter()
            .any(|r| matches!(r.reason, TrickRefusalReason::MemoryLimitExceeded { .. }))
    );
    Ok(())
}
