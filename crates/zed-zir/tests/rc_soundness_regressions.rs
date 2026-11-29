//! Adversarial soundness and verifier regression tests for `R1-06b` (#213):
//! 1. `ElseHandle` keeps forwarded inputs Borrowed across body + handlers (no UAF/double-free/reuse clobber).
//! 2. `LoadParam` conserves ownership across owned, aliased, and fixed-borrowed params.
//! 3. `Lambda` rejects uncaptured `outer_live_in` references (direct and nested).
//! 4. `verify_rc_balance` rejects non-consuming `Owned` modes, `func_param_modes` drift,
//!    non-topological schedules, scalar-region `param_modes` truncation, and non-RC reuse targets.
//! 5. `rc_liveness` orders out-of-order structural nodes with `outer_live_in` edges, and
//!    `rc_alias` propagates `AliasClass::Shared` into `Gamma` branch params.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval,
    ModuleBuilder, OwnershipMode, ParamSpec, PortOp, PrimOp, RcOp, RcPlanError, RegionKind,
    ZirType, analyze_liveness, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn else_handle_never_drops_or_reuses_forwarded_input_before_handler() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("else_soundness");
    let a_fail = interner.intern("fail");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let pair_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));
    let atom_any = EdgeFact::typed(ZirType::Atom(None));

    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f_main, &[], true, syn)?;
    let (_, s0) = b.emit_const(r0, ConstVal::Str("a".to_owned()), str_f.clone(), syn)?;
    let (_, s1) = b.emit_const(r0, ConstVal::Str("b".to_owned()), str_f.clone(), syn)?;
    let (_, pair_in) = b.emit_prim(r0, PrimOp::TupleMake, &[s0, s1], pair_f.clone(), syn)?;

    // Body projects pair_in and builds a new Tuple(2): MUST NOT Drop or TryReuse ep[0],
    // because a later op in body could raise #fail into the handler holding the same pair_in!
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(pair_f.clone())])?;
    let (_, x) = b.emit_prim(eb, PrimOp::TupleGet(0), &[ep[0]], str_f.clone(), syn)?;
    let (_, y) = b.emit_prim(eb, PrimOp::TupleGet(1), &[ep[0]], str_f.clone(), syn)?;
    let (n_body_mk, body_p) = b.emit_prim(eb, PrimOp::TupleMake, &[y, x], pair_f.clone(), syn)?;
    b.set_region_results(eb, &[body_p])?;

    // Handler reads and returns forwarded pair_in -> must Dup(ehp[1]) at exit, drop only atom!
    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(atom_any), ParamSpec::new(pair_f.clone())],
    )?;
    b.set_region_results(eh, &[ehp[1]])?;

    let (n_eh, eh_out) = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: a_fail,
            handler: eh,
        }],
        None,
        &[pair_in],
        std::slice::from_ref(&pair_f),
        syn,
    )?;
    b.set_region_results(r0, &[eh_out[0]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;

    assert_eq!(
        plan.node(n_eh).map(|n| &n.input_modes[..]),
        Some(&[OwnershipMode::Borrowed][..])
    );
    assert_eq!(
        plan.region(eb).map(|r| &r.param_modes[..]),
        Some(&[OwnershipMode::Borrowed][..])
    );
    assert_eq!(
        plan.region(eh).map(|r| &r.param_modes[..]),
        Some(&[OwnershipMode::Owned, OwnershipMode::Borrowed][..])
    );
    assert!(plan.node(n_body_mk).is_some_and(|n| n.pre.is_empty()));
    assert!(plan.region(eb).is_some_and(|r| r.entry_ops.is_empty()));
    assert_eq!(
        plan.region(eh).map(|r| &r.entry_ops[..]),
        Some(&[RcOp::Drop(ehp[0])][..])
    );
    assert_eq!(
        plan.region(eh).map(|r| &r.exit_ops[..]),
        Some(&[RcOp::Dup(ehp[1])][..])
    );
    assert_eq!(
        plan.node(n_eh).map(|n| &n.post[..]),
        Some(&[RcOp::Drop(pair_in)][..])
    );
    Ok(())
}

#[test]
fn load_param_conserves_ownership_for_aliased_owned_unused_and_fixed_borrowed() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("load_param_sound");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let pair_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![],
        results: vec![ZirType::Str],
    });

    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(str_f.clone()), // p0[0]: aliased by LoadParam + TupleMake(p0[0], v_lp)
            ParamSpec::new(str_f.clone()), // p0[1]: unused LoadParam -> consumed + dropped
            ParamSpec::new(str_f.clone()), // p0[2]: captured by Lambda; Lambda body uses LoadParam(0) on env!
        ],
        true,
        syn,
    )?;
    let (n_lp0, v_lp0) = b.emit_load_param(r0, 0, str_f.clone(), syn)?;
    let (_, pair_v) = b.emit_prim(r0, PrimOp::TupleMake, &[p0[0], v_lp0], pair_f.clone(), syn)?;
    let (n_lp1, v_lp1) = b.emit_load_param(r0, 1, str_f.clone(), syn)?;

    // Lambda with 0 call params and 1 captured env param (fixed Borrowed): LoadParam(0) MUST Dup!
    let (r_lam, p_lam) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(str_f.clone())])?;
    let (n_lam_lp, v_lam_lp) = b.emit_load_param(r_lam, 0, str_f.clone(), syn)?;
    b.set_region_results(r_lam, &[v_lam_lp])?;
    let (_, clos) = b.emit_lambda(r0, r_lam, 0, 1, &[p0[2]], fn_f, syn)?;
    b.set_region_results(r0, &[pair_v, clos])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;

    assert_eq!(
        plan.func_params(fid),
        &[
            OwnershipMode::Owned,
            OwnershipMode::Owned,
            OwnershipMode::Owned
        ]
    );
    // Aliased owned param: LoadParam emits Dup(p0[0]) so TupleMake(p0[0], v_lp0) has 2 credits.
    assert_eq!(
        plan.node(n_lp0).map(|n| &n.pre[..]),
        Some(&[RcOp::Dup(p0[0])][..])
    );
    // Single-use unused LoadParam: 0-Dup move of p0[1], then post Drop(v_lp1).
    assert!(plan.node(n_lp1).is_some_and(|n| n.pre.is_empty()));
    assert_eq!(
        plan.node(n_lp1).map(|n| &n.post[..]),
        Some(&[RcOp::Drop(v_lp1)][..])
    );
    // Fixed-borrowed Lambda env param: stays Borrowed and LoadParam emits explicit Dup(p_lam[0])!
    assert_eq!(
        plan.region(r_lam).map(|r| &r.param_modes[..]),
        Some(&[OwnershipMode::Borrowed][..])
    );
    assert_eq!(
        plan.node(n_lam_lp).map(|n| &n.pre[..]),
        Some(&[RcOp::Dup(p_lam[0])][..])
    );
    Ok(())
}

#[test]
fn rejects_uncaptured_lambda_outer_refs_and_orders_outer_capture_and_shared_gamma() -> TestRes {
    let mut interner = Interner::new();
    let f_bad = interner.intern("bad_lam");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let pair_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![],
        results: vec![ZirType::Str],
    });

    // 1. Uncaptured outer reference inside a nested Gamma inside Lambda -> UncapturedLambdaOuterRef!
    let mut b1 = ModuleBuilder::new();
    let (_, r0, p0) = b1.begin_function(f_bad, &[ParamSpec::new(bool_f.clone())], true, syn)?;
    let (_, outer_s) = b1.emit_const(r0, ConstVal::Str("leak".to_owned()), str_f.clone(), syn)?;
    let (r_lam, _) = b1.create_region(RegionKind::Lambda, &[])?;
    let (br0, _) = b1.create_region(RegionKind::GammaBranch, &[])?;
    b1.set_region_results(br0, &[outer_s])?;
    let (br1, _) = b1.create_region(RegionKind::GammaBranch, &[])?;
    let (_, alt) = b1.emit_const(br1, ConstVal::Str("ok".to_owned()), str_f.clone(), syn)?;
    b1.set_region_results(br1, &[alt])?;
    let (_, g_in_lam) = b1.emit_gamma(
        r_lam,
        p0[0],
        &[],
        &[br0, br1],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b1.set_region_results(r_lam, &[g_in_lam[0]])?;
    let (n_lam, clos) = b1.emit_lambda(r0, r_lam, 0, 1, &[], fn_f, syn)?;
    b1.set_region_results(r0, &[clos])?;
    let m_bad = b1.finish();
    assert!(matches!(
        plan_module_rc(&m_bad),
        Err(RcPlanError::UncapturedLambdaOuterRef { region, node, .. })
            if region == r_lam && node == n_lam
    ));

    // 2. Out-of-order structural Gamma with outer_live_in -> analyze_liveness orders producer first!
    let mut b2 = ModuleBuilder::new();
    let (_, r_ord, po) = b2.begin_function(f_bad, &[ParamSpec::new(bool_f.clone())], true, syn)?;
    let (n_s, s_loc) = b2.emit_const(r_ord, ConstVal::Str("s".to_owned()), str_f.clone(), syn)?;
    let (ob0, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    b2.set_region_results(ob0, &[s_loc])?;
    let (ob1, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, s_alt) = b2.emit_const(ob1, ConstVal::Str("a".to_owned()), str_f.clone(), syn)?;
    b2.set_region_results(ob1, &[s_alt])?;
    let (n_g, go) = b2.emit_gamma(
        r_ord,
        po[0],
        &[],
        &[ob0, ob1],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b2.set_region_results(r_ord, &[go[0]])?;
    let mut m_ord = b2.finish();
    m_ord.regions.get_mut(r_ord).expect("r_ord").nodes.reverse();
    let live = analyze_liveness(&m_ord)?;
    assert_eq!(
        live.region(r_ord).map(|r| &r.node_order[..]),
        Some(&[n_s, n_g][..])
    );

    // 3. Shared (Dup'd) tuple forwarded into Gamma propagates AliasClass::Shared (no futile TryReuse).
    let mut b3 = ModuleBuilder::new();
    let (_, r_sh, ps) = b3.begin_function(f_bad, &[ParamSpec::new(bool_f)], true, syn)?;
    let (_, x0) = b3.emit_const(r_sh, ConstVal::Str("x".to_owned()), str_f.clone(), syn)?;
    let (_, x1) = b3.emit_const(r_sh, ConstVal::Str("y".to_owned()), str_f.clone(), syn)?;
    let (_, tup) = b3.emit_prim(r_sh, PrimOp::TupleMake, &[x0, x1], pair_f.clone(), syn)?;
    let (sb0, sp0) =
        b3.create_region(RegionKind::GammaBranch, &[ParamSpec::new(pair_f.clone())])?;
    let (_, g0) = b3.emit_prim(sb0, PrimOp::TupleGet(0), &[sp0[0]], str_f.clone(), syn)?;
    let (_, g1) = b3.emit_prim(sb0, PrimOp::TupleGet(1), &[sp0[0]], str_f.clone(), syn)?;
    let (n_mk, mk) = b3.emit_prim(sb0, PrimOp::TupleMake, &[g1, g0], pair_f.clone(), syn)?;
    b3.set_region_results(sb0, &[mk])?;
    let (sb1, sp1) =
        b3.create_region(RegionKind::GammaBranch, &[ParamSpec::new(pair_f.clone())])?;
    b3.set_region_results(sb1, &[sp1[0]])?;
    let (_, gs) = b3.emit_gamma(
        r_sh,
        ps[0],
        &[tup],
        &[sb0, sb1],
        std::slice::from_ref(&pair_f),
        syn,
    )?;
    // Keep `tup` alive in results so Gamma must Dup(tup) -> tup is Shared!
    b3.set_region_results(r_sh, &[gs[0], tup])?;
    let m_sh = b3.finish();
    let plan_sh = plan_module_rc(&m_sh)?;
    verify_rc_balance(&m_sh, &plan_sh)?;
    assert_eq!(plan_sh.alias(sp0[0]), AliasClass::Shared);
    assert!(plan_sh.node(n_mk).is_some_and(|n| n.pre.is_empty()));
    Ok(())
}

#[test]
fn verify_rc_balance_closes_all_five_verifier_soundness_holes() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("holes");
    let f_sc = interner.intern("scalar_fn");
    let p_out = interner.intern("stdout");
    let a_err = interner.intern("err");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let u8_f = bounded_int(0, 255);
    let tup1_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str]));
    let atom_any = EdgeFact::typed(ZirType::Atom(None));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Str],
        results: vec![ZirType::Str],
    });

    let mut b = ModuleBuilder::new();
    // Scalar-only function for (4c) non-topological scalar schedule & (4d) scalar param_modes length.
    let (fid_sc, r_sc, p_sc) =
        b.begin_function(f_sc, &[ParamSpec::new(u8_f.clone())], false, syn)?;
    let (_, c1) = b.emit_const(r_sc, ConstVal::Int(Int::from(1)), u8_f.clone(), syn)?;
    let (_, sum) = b.emit_prim(r_sc, PrimOp::Add, &[p_sc[0], c1], bounded_int(0, 510), syn)?;
    b.set_region_results(r_sc, &[sum])?;

    let (_, r0, p0) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::typed(None, ZirType::State(p_out)),
        ],
        true,
        syn,
    )?;
    let (_, s_ro) = b.emit_const(r0, ConstVal::Str("ro".to_owned()), str_f.clone(), syn)?;
    let (_, s_ro2) = b.emit_const(r0, ConstVal::Str("ro2".to_owned()), str_f.clone(), syn)?;
    let (n_eq, _eq) = b.emit_prim(r0, PrimOp::Eq, &[s_ro, s_ro2], bool_f.clone(), syn)?;

    // Indirect Apply closure slot 0 must stay Borrowed.
    let (r_lam, p_lam) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(str_f.clone())])?;
    b.set_region_results(r_lam, &[p_lam[0]])?;
    let (_, clos) = b.emit_lambda(r0, r_lam, 1, 1, &[], fn_f, syn)?;
    let (_, arg) = b.emit_const(r0, ConstVal::Str("a".to_owned()), str_f.clone(), syn)?;
    let (n_ind, ind_o) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[clos, arg],
        std::slice::from_ref(&str_f),
        syn,
    )?;

    // ElseHandle forwarded param must stay Borrowed.
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(str_f.clone())])?;
    b.set_region_results(eb, &[ep[0]])?;
    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(atom_any), ParamSpec::new(str_f.clone())],
    )?;
    b.set_region_results(eh, &[ehp[1]])?;
    let (n_eh, eh_o) = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: a_err,
            handler: eh,
        }],
        None,
        &[ind_o[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;

    // PortCall(Push) state slot 0 must stay Borrowed.
    let (n_push, ps_o) = b.emit_port_call(
        r0,
        p_out,
        PortOp::Push,
        &[p0[1], eh_o[0]],
        &[EdgeFact::typed(ZirType::State(p_out))],
        syn,
    )?;

    // Tuple(1) dead value + scalar-typed TupleMake for (4e).
    let (_, t_in) = b.emit_const(r0, ConstVal::Str("t".to_owned()), str_f.clone(), syn)?;
    let (n_dead_t, dead_t) = b.emit_prim(r0, PrimOp::TupleMake, &[t_in], tup1_f, syn)?;
    let (n_fake_sc, _) = b.emit_prim(
        r0,
        PrimOp::TupleMake,
        &[p0[0]],
        EdgeFact::typed(ZirType::Unit),
        syn,
    )?;
    b.set_region_results(r0, &[ps_o[0]])?;

    let m = b.finish();
    let base = plan_module_rc(&m)?;
    verify_rc_balance(&m, &base)?;

    // (4a-1) Flip read-only PrimOp(Eq) slot 0 to Owned & remove Drop(s_ro): must reject ModeMismatch!
    let mut p_eq = base.clone();
    p_eq.node_ops.get_mut(n_eq).expect("n_eq").input_modes[0] = OwnershipMode::Owned;
    p_eq.node_ops
        .get_mut(n_eq)
        .expect("n_eq")
        .post
        .retain(|op| *op != RcOp::Drop(s_ro));
    assert!(matches!(
        verify_rc_balance(&m, &p_eq),
        Err(RcPlanError::ModeMismatch { node, .. }) if node == n_eq
    ));

    // (4a-2) Flip Apply(Indirect) closure slot 0 to Owned & remove Drop(clos): must reject ModeMismatch!
    let mut p_ind = base.clone();
    p_ind.node_ops.get_mut(n_ind).expect("n_ind").input_modes[0] = OwnershipMode::Owned;
    p_ind.node_ops.get_mut(n_ind).expect("n_ind").post.clear();
    assert!(matches!(
        verify_rc_balance(&m, &p_ind),
        Err(RcPlanError::ModeMismatch { node, .. }) if node == n_ind
    ));

    // (4a-3) Flip PortCall(Push) scalar state slot 0 to Owned: must reject ModeMismatch!
    let mut p_st = base.clone();
    p_st.node_ops.get_mut(n_push).expect("n_push").input_modes[0] = OwnershipMode::Owned;
    assert!(matches!(
        verify_rc_balance(&m, &p_st),
        Err(RcPlanError::ModeMismatch { node, .. }) if node == n_push
    ));

    // (4a-4) Flip ElseHandle forwarded param to Owned: must reject ModeMismatch!
    let mut p_eh = base.clone();
    p_eh.node_ops.get_mut(n_eh).expect("n_eh").input_modes[0] = OwnershipMode::Owned;
    p_eh.node_ops.get_mut(n_eh).expect("n_eh").post.clear();
    assert!(matches!(
        verify_rc_balance(&m, &p_eh),
        Err(RcPlanError::ModeMismatch { node, .. }) if node == n_eh
    ));

    // (4a-5) Flip scalar region param mode to Owned: must reject ModeMismatch!
    let mut p_sc_m = base.clone();
    p_sc_m.regions.get_mut(r_sc).expect("r_sc").param_modes[0] = OwnershipMode::Owned;
    p_sc_m.func_param_modes.get_mut(fid_sc).expect("fid_sc")[0] = OwnershipMode::Owned;
    assert!(matches!(
        verify_rc_balance(&m, &p_sc_m),
        Err(RcPlanError::ModeMismatch { region, .. }) if region == r_sc
    ));

    // (4b) Corrupt func_param_modes entry -> FuncParamModesMismatch!
    let mut p_fn = base.clone();
    p_fn.func_param_modes
        .get_mut(fid_sc)
        .expect("fid_sc")
        .clear();
    assert!(matches!(
        verify_rc_balance(&m, &p_fn),
        Err(RcPlanError::FuncParamModesMismatch { func, .. }) if func == fid_sc
    ));

    // (4c) Reverse scalar region node_order (Add before Const) -> NodeOrderMismatch!
    let mut p_topo = base.clone();
    p_topo
        .regions
        .get_mut(r_sc)
        .expect("r_sc")
        .node_order
        .reverse();
    assert!(matches!(
        verify_rc_balance(&m, &p_topo),
        Err(RcPlanError::NodeOrderMismatch { region, .. }) if region == r_sc
    ));

    // (4d) Truncate scalar-only region param_modes -> MissingRegionPlan!
    let mut p_sc_len = base.clone();
    p_sc_len
        .regions
        .get_mut(r_sc)
        .expect("r_sc")
        .param_modes
        .clear();
    assert!(matches!(
        verify_rc_balance(&m, &p_sc_len),
        Err(RcPlanError::MissingRegionPlan { region }) if region == r_sc
    ));

    // (4e) TryReuse targeting TupleMake whose output is non-RC (Unit) -> InvalidReuse!
    let mut p_nonrc = base;
    p_nonrc
        .node_ops
        .get_mut(n_dead_t)
        .expect("n_dead_t")
        .post
        .clear();
    p_nonrc
        .node_ops
        .get_mut(n_fake_sc)
        .expect("n_fake_sc")
        .pre
        .push(RcOp::TryReuse {
            from: dead_t,
            target_node: n_fake_sc,
        });
    assert!(matches!(
        verify_rc_balance(&m, &p_nonrc),
        Err(RcPlanError::InvalidReuse { node, .. }) if node == n_fake_sc
    ));
    Ok(())
}
