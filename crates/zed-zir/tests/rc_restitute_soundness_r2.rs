//! Round-2 soundness regression tests for `zed-zir` §2.4.1 & §2.4.2:
//! - #1 `join_else_present` must reject handler tags when `body` spent `vid`
//! - #2 `DismantleTake` forbidden on restitutable callee params (planner + verifier)
//! - #3a tag-keyed `guarded_unhandled_drops` vs leaf `guarded_drops`
//! - #3b `extra_callee_tag_drops` for partial-tag transitive callees
//! - #5 forwarded `ElseHandle` handler outer-capture & `ElseBody` child-mention

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RcOp, RcPlanError, RegionKind, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn reg1_join_else_present_rejects_spent_body_before_handler() -> TestRes {
    let mut interner = Interner::new();
    let err_a = interner.intern("errA");
    let err_b = interner.intern("errB");
    let sp = Span::synthetic();

    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let err_a_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
    let err_b_f = EdgeFact::typed(ZirType::Atom(Some(err_b)));
    let ret_a_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(err_a)),
    ]));
    let ret_b_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(err_b)),
    ]));
    let ret_ab_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t,
        ZirType::Atom(Some(err_a)),
        ZirType::Atom(Some(err_b)),
    ]));

    let mut b = ModuleBuilder::new();
    // Callee that SPENDS xs before returning `#errA`.
    let (fid_spend_a, r_sa, p_sa) = b.begin_function(
        interner.intern("spend_returning_errA"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, _ap) = b.emit_prim(
        r_sa,
        PrimOp::ArrayPush,
        &[p_sa[0], p_sa[1]],
        arr_f.clone(),
        sp,
    )?;
    let (_, ca) = b.emit_const(r_sa, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(r_sa, &[ca])?;

    // Callee that leaves xs UNTOUCHED on `#errA`.
    let (fid_keep_a, r_ka, p_ka) = b.begin_function(
        interner.intern("keep_returning_errA"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (bk0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cka) = b.emit_const(bk0, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(bk0, &[cka])?;
    let (bk1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, pk1) = b.emit_prim(
        bk1,
        PrimOp::ArrayPush,
        &[p_ka[0], p_ka[1]],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(bk1, &[pk1])?;
    let (_, gk) = b.emit_gamma(
        r_ka,
        p_ka[2],
        &[],
        &[bk0, bk1],
        std::slice::from_ref(&ret_a_f),
        sp,
    )?;
    b.set_region_results(r_ka, &[gk[0]])?;

    // Bad explicit-arm wrapper: `spend_returning_errA(xs) else #errA -> #errB`.
    let (fid_bad_exp, r_be, p_be) = b.begin_function(
        interner.intern("bad_explicit_retag"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (eb1, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, c1) = b.emit_apply(
        eb1,
        ApplyTarget::Direct(fid_spend_a),
        &[p_be[0], p_be[1]],
        std::slice::from_ref(&ret_a_f),
        sp,
    )?;
    b.set_region_results(eb1, &[c1[0]])?;
    let (ha1, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f.clone())])?;
    let (_, cb1) = b.emit_const(ha1, ConstVal::Atom(err_b), err_b_f.clone(), sp)?;
    b.set_region_results(ha1, &[cb1])?;
    let (_, eh1) = b.emit_else_handle(
        r_be,
        eb1,
        &[ElseArm {
            atom: err_a,
            handler: ha1,
        }],
        None,
        &[],
        std::slice::from_ref(&ret_b_f),
        sp,
    )?;
    b.set_region_results(r_be, &[eh1[0]])?;

    // Bad default-arm wrapper: `spend_returning_errA(xs) else _ -> #errB`.
    let (fid_bad_def, r_bd, p_bd) = b.begin_function(
        interner.intern("bad_default_retag"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, c2) = b.emit_apply(
        eb2,
        ApplyTarget::Direct(fid_spend_a),
        &[p_bd[0], p_bd[1]],
        std::slice::from_ref(&ret_a_f),
        sp,
    )?;
    b.set_region_results(eb2, &[c2[0]])?;
    let (df2, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
    )?;
    let (_, cb2) = b.emit_const(df2, ConstVal::Atom(err_b), err_b_f.clone(), sp)?;
    b.set_region_results(df2, &[cb2])?;
    let (_, eh2) = b.emit_else_handle(
        r_bd,
        eb2,
        &[],
        Some(df2),
        &[],
        std::slice::from_ref(&ret_b_f),
        sp,
    )?;
    b.set_region_results(r_bd, &[eh2[0]])?;

    // Good explicit-arm wrapper: `keep_returning_errA(xs) else #errA -> #errB` (MUST prove #errB untouched!).
    let (fid_good, r_gd, p_gd) = b.begin_function(
        interner.intern("good_retag"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f),
        ],
        false,
        sp,
    )?;
    let (eb3, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, c3) = b.emit_apply(
        eb3,
        ApplyTarget::Direct(fid_keep_a),
        &[p_gd[0], p_gd[1], p_gd[2]],
        std::slice::from_ref(&ret_a_f),
        sp,
    )?;
    b.set_region_results(eb3, &[c3[0]])?;
    let (ha3, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f)])?;
    let (_, cb3) = b.emit_const(ha3, ConstVal::Atom(err_b), err_b_f.clone(), sp)?;
    b.set_region_results(ha3, &[cb3])?;
    let (_, eh3) = b.emit_else_handle(
        r_gd,
        eb3,
        &[ElseArm {
            atom: err_a,
            handler: ha3,
        }],
        None,
        &[],
        std::slice::from_ref(&ret_ab_f),
        sp,
    )?;
    b.set_region_results(r_gd, &[eh3[0]])?;

    // Caller calling `bad_explicit_retag(xs) else #errB -> xs` must NOT restitute!
    let (_, r_c, p_c) = b.begin_function(
        interner.intern("caller_bad"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f)],
        false,
        sp,
    )?;
    let (ebc, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, cc) = b.emit_apply(
        ebc,
        ApplyTarget::Direct(fid_bad_exp),
        &[p_c[0], p_c[1]],
        std::slice::from_ref(&ret_b_f),
        sp,
    )?;
    b.set_region_results(ebc, &[cc[0]])?;
    let (hac, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_b_f)])?;
    b.set_region_results(hac, &[p_c[0]])?;
    let (_, ehc) = b.emit_else_handle(
        r_c,
        ebc,
        &[ElseArm {
            atom: err_b,
            handler: hac,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r_c, &[ehc[0]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert!(
        !plan
            .outcomes()
            .func_summary(fid_bad_exp)
            .unwrap()
            .is_param_untouched(0, err_b)
    );
    assert!(
        !plan
            .outcomes()
            .func_summary(fid_bad_def)
            .unwrap()
            .is_param_untouched(0, err_b)
    );
    assert!(
        plan.outcomes()
            .func_summary(fid_good)
            .unwrap()
            .is_param_untouched(0, err_b)
    );
    assert!(
        plan.region(hac)
            .unwrap()
            .entry_ops
            .iter()
            .all(|op| !matches!(op, RcOp::Restitute { .. }))
    );
    Ok(())
}

#[test]
fn reg2_reg3_reg5_dismantle_forbidden_on_restitutable_param_maps_and_edge_cases() -> TestRes {
    let mut interner = Interner::new();
    let f_xs = interner.intern("xs");
    let f_ys = interner.intern("ys");
    let err_a = interner.intern("errA");
    let err_b = interner.intern("errB");
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();

    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let rec_t = ZirType::Record(vec![(f_xs, arr_t.clone()), (f_ys, arr_t.clone())]);
    let rec_f = EdgeFact::typed(rec_t.clone());
    let err_a_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
    let err_b_f = EdgeFact::typed(ZirType::Atom(Some(err_b)));
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let rec_err_a_f = EdgeFact::typed(ZirType::Union(vec![rec_t, ZirType::Atom(Some(err_a))]));
    let arr_ab_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(err_a)),
        ZirType::Atom(Some(err_b)),
    ]));
    let arr_oob_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();

    // Regression #2: `f(state, flag) = if flag { state with { xs = ... } } else { xs = state.xs; ArrayPush(xs, 1); #errA }`.
    let (fid_rec_rest, rf, pf) = b.begin_function(
        interner.intern("restitutable_rec_no_dismantle"),
        &[
            ParamSpec::new(rec_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (bf0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (nid_get_xs, v_xs) =
        b.emit_prim(bf0, PrimOp::RecordGet(f_xs), &[pf[0]], arr_f.clone(), sp)?;
    let (_, _v_push) = b.emit_prim(bf0, PrimOp::ArrayPush, &[v_xs, pf[2]], arr_f.clone(), sp)?;
    let (_, c_ea) = b.emit_const(bf0, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(bf0, &[c_ea])?;
    let (bf1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, rw) = b.emit_prim(
        bf1,
        PrimOp::RecordWith(f_xs),
        &[pf[0], pf[1]],
        rec_f.clone(),
        sp,
    )?;
    b.set_region_results(bf1, &[rw])?;
    let (_, gf) = b.emit_gamma(
        rf,
        pf[3],
        &[],
        &[bf0, bf1],
        std::slice::from_ref(&rec_err_a_f),
        sp,
    )?;
    b.set_region_results(rf, &[gf[0]])?;

    // Regression #3b: `g(xs, sel)` untouched on `{#errA, #errB}`; `wrap(xs, flag, sel)` untouched ONLY on `{#errA}`!
    let (fid_g, rg, pg) = b.begin_function(
        interner.intern("g_two_err"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (bg0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cga) = b.emit_const(bg0, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(bg0, &[cga])?;
    let (bg1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cgb) = b.emit_const(bg1, ConstVal::Atom(err_b), err_b_f.clone(), sp)?;
    b.set_region_results(bg1, &[cgb])?;
    let (bg2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, pgb) = b.emit_prim(bg2, PrimOp::ArrayPush, &[pg[0], pg[1]], arr_f.clone(), sp)?;
    b.set_region_results(bg2, &[pgb])?;
    let (_, gg) = b.emit_gamma(
        rg,
        pg[1],
        &[],
        &[bg0, bg1, bg2],
        std::slice::from_ref(&arr_ab_f),
        sp,
    )?;
    b.set_region_results(rg, &[gg[0]])?;

    let (fid_wrap, rw_r, pw) = b.begin_function(
        interner.intern("wrap_partial_errA"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (bw0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _sp_b) = b.emit_prim(bw0, PrimOp::ArrayPush, &[pw[0], pw[1]], arr_f.clone(), sp)?;
    let (_, cwb) = b.emit_const(bw0, ConstVal::Atom(err_b), err_b_f.clone(), sp)?;
    b.set_region_results(bw0, &[cwb])?;
    let (bw1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (nid_call_g, cg) = b.emit_apply(
        bw1,
        ApplyTarget::Direct(fid_g),
        &[pw[0], pw[1]],
        std::slice::from_ref(&arr_ab_f),
        sp,
    )?;
    b.set_region_results(bw1, &[cg[0]])?;
    let (_, gw) = b.emit_gamma(
        rw_r,
        pw[2],
        &[],
        &[bw0, bw1],
        std::slice::from_ref(&arr_ab_f),
        sp,
    )?;
    b.set_region_results(rw_r, &[gw[0]])?;

    // Regression #3a: callee with ElseHandle (`default_arm: None`) -> guarded_unhandled_drops, NOT guarded_drops!
    let (_, r3a, p3a) = b.begin_function(
        interner.intern("else_unhandled_tag_keyed"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (eb3a, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, c3a) = b.emit_apply(
        eb3a,
        ApplyTarget::Direct(fid_g),
        &[p3a[0], p3a[1]],
        std::slice::from_ref(&arr_ab_f),
        sp,
    )?;
    b.set_region_results(eb3a, &[c3a[0]])?;
    let (ha3a, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_b_f)])?;
    let (_, m3a) = b.emit_prim(ha3a, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(ha3a, &[m3a])?;
    let (_, eh3a) = b.emit_else_handle(
        r3a,
        eb3a,
        &[ElseArm {
            atom: err_b,
            handler: ha3a,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_ab_f),
        sp,
    )?;
    b.set_region_results(r3a, &[eh3a[0]])?;

    // Regression #5a: forwarded ElseHandle where handler ALSO captures outer `a0` -> valid plan, passes verifier!
    let (_, r5a, p5a) = b.begin_function(
        interner.intern("fwd_else_with_handler_outer_capture"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, a0_5a) = b.emit_prim(r5a, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    let (eb5a, ebp5a) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (_, s5a) = b.emit_prim(
        eb5a,
        PrimOp::ArraySet,
        &[ebp5a[0], p5a[0], p5a[0]],
        arr_oob_f.clone(),
        sp,
    )?;
    b.set_region_results(eb5a, &[s5a])?;
    let (ha5a, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(oob_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    // Explicitly capture OUTER `a0_5a` instead of forwarded `hap[1]`!
    b.set_region_results(ha5a, &[a0_5a])?;
    let (_, eh5a) = b.emit_else_handle(
        r5a,
        eb5a,
        &[ElseArm {
            atom: oob,
            handler: ha5a,
        }],
        None,
        &[a0_5a],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r5a, &[eh5a[0]])?;

    // Regression #5b: ElseBody dismantling `st.xs` where `dst` is captured by nested Gamma inside ElseBody!
    let (_, r5b, p5b) = b.begin_function(
        interner.intern("else_dismantle_child_mentions_dst"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f),
        ],
        false,
        sp,
    )?;
    let (_, st5b) = b.emit_prim(
        r5b,
        PrimOp::RecordMake,
        &[p5b[0], p5b[0]],
        rec_f.clone(),
        sp,
    )?;
    let (eb5b, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, gx5b) = b.emit_prim(eb5b, PrimOp::RecordGet(f_xs), &[st5b], arr_f.clone(), sp)?;
    let (gb5b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, l5b) = b.emit_prim(gb5b0, PrimOp::ArrayLen, &[gx5b], int_f.clone(), sp)?;
    b.set_region_results(gb5b0, &[l5b])?;
    let (gb5b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb5b1, &[p5b[1]])?;
    let (_, idx5b) = b.emit_gamma(
        eb5b,
        p5b[2],
        &[],
        &[gb5b0, gb5b1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, s5b) = b.emit_prim(
        eb5b,
        PrimOp::ArraySet,
        &[gx5b, idx5b[0], p5b[1]],
        arr_oob_f,
        sp,
    )?;
    b.set_region_results(eb5b, &[s5b])?;
    let (ha5b, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    let (_, gh5b) = b.emit_prim(ha5b, PrimOp::RecordGet(f_xs), &[st5b], arr_f.clone(), sp)?;
    b.set_region_results(ha5b, &[gh5b])?;
    let (_, eh5b) = b.emit_else_handle(
        r5b,
        eb5b,
        &[ElseArm {
            atom: oob,
            handler: ha5b,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, rw5b) = b.emit_prim(r5b, PrimOp::RecordWith(f_xs), &[st5b, eh5b[0]], rec_f, sp)?;
    b.set_region_results(r5b, &[rw5b])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;

    // Check #2: `pf[0]` is restitutable on `#errA` and NOT dismantled in `bf0`!
    assert!(
        plan.outcomes()
            .func_summary(fid_rec_rest)
            .unwrap()
            .is_param_untouched(0, err_a)
    );
    assert!(plan.callee_restitute().is_restitutable_value(bf0, pf[0]));
    assert!(
        plan.node(nid_get_xs)
            .unwrap()
            .pre
            .iter()
            .all(|op| !matches!(op, RcOp::DismantleTake { .. }))
    );
    // Negative verifier test for #2: forging `DismantleTake` on `(bf0, pf[0])` MUST be rejected!
    let mut forged = plan.clone();
    forged
        .node_ops
        .get_mut(nid_get_xs)
        .unwrap()
        .pre
        .push(RcOp::DismantleTake {
            agg: pf[0],
            field_index: 0,
            slot_mask: 1,
            dst: v_xs,
        });
    assert!(matches!(
        verify_rc_balance(&m, &forged),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // Check #3a: `(r3a, p3a[0])` NOT in `guarded_drops`, IS in `guarded_unhandled_drops` for `err_a` only!
    assert!(
        !plan
            .callee_restitute()
            .guarded_drops
            .contains_key(&(r3a, p3a[0]))
    );
    assert_eq!(
        plan.callee_restitute()
            .guarded_unhandled_drops
            .get(&(r3a, p3a[0], err_a)),
        Some(&0)
    );
    assert!(
        !plan
            .callee_restitute()
            .guarded_unhandled_drops
            .contains_key(&(r3a, p3a[0], err_b))
    );

    // Check #3b: `wrap_partial_errA` propagates `nid_call_g` AND schedules `extra_callee_tag_drops` for `#errB`!
    assert!(
        plan.outcomes()
            .func_summary(fid_wrap)
            .unwrap()
            .is_param_untouched(0, err_a)
    );
    assert!(
        !plan
            .outcomes()
            .func_summary(fid_wrap)
            .unwrap()
            .is_param_untouched(0, err_b)
    );
    assert_eq!(
        plan.callee_restitute()
            .propagated_calls
            .get(&(nid_call_g, 0)),
        Some(&0)
    );
    assert_eq!(
        plan.callee_restitute()
            .extra_callee_tag_drops
            .get(&(nid_call_g, 0, err_b)),
        Some(&0)
    );
    Ok(())
}

/// Regression #1c: an `ElseHandle` whose non-restituted handler (`#errX`) uses
/// `xs` causes `plan_else_node` to abort moving `xs` into the `ElseHandle`
/// (dropping `xs` in parent `post_ops`); `rc_outcomes_row` MUST NOT mark `xs`
/// untouched on `#errC` emitted by another handler!
#[test]
fn regression_else_lockstep_rejects_unmoved_else_handle() -> TestRes {
    let mut interner = Interner::new();
    let err_a = interner.intern("errA");
    let err_x = interner.intern("errX");
    let err_c = interner.intern("errC");
    let sp = Span::synthetic();

    let int_f = bounded(0, 100);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let err_a_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
    let err_x_f = EdgeFact::typed(ZirType::Atom(Some(err_x)));
    let err_c_f = EdgeFact::typed(ZirType::Atom(Some(err_c)));
    let arr_ax_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(err_a)),
        ZirType::Atom(Some(err_x)),
    ]));
    let out_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t,
        ZirType::Int,
        ZirType::Atom(Some(err_c)),
    ]));

    let mut b = ModuleBuilder::new();
    // `g(xs, sel)`: sel==0 -> `#errA` (untouched), sel==1 -> `ArrayPush(xs, 1); #errX` (spent), else `ArrayPush(xs, 1)`.
    let (fid_g, rg, pg) = b.begin_function(
        interner.intern("g_partial_spent"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (bg0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ca) = b.emit_const(bg0, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(bg0, &[ca])?;
    let (bg1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _sp1) = b.emit_prim(bg1, PrimOp::ArrayPush, &[pg[0], pg[1]], arr_f.clone(), sp)?;
    let (_, cx) = b.emit_const(bg1, ConstVal::Atom(err_x), err_x_f.clone(), sp)?;
    b.set_region_results(bg1, &[cx])?;
    let (bg2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, p2) = b.emit_prim(bg2, PrimOp::ArrayPush, &[pg[0], pg[1]], arr_f.clone(), sp)?;
    b.set_region_results(bg2, &[p2])?;
    let (_, gg) = b.emit_gamma(
        rg,
        pg[1],
        &[],
        &[bg0, bg1, bg2],
        std::slice::from_ref(&arr_ax_f),
        sp,
    )?;
    b.set_region_results(rg, &[gg[0]])?;

    // `f(xs, sel) = (g(xs, sel)) else #errA -> #errC | #errX -> ArrayLen(xs)`
    let (fid_f, rf, pf) = b.begin_function(
        interner.intern("f_unmoved_else"),
        &[ParamSpec::new(arr_f), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid_f);
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, cg) = b.emit_apply(
        eb,
        ApplyTarget::Direct(fid_g),
        &[pf[0], pf[1]],
        std::slice::from_ref(&arr_ax_f),
        sp,
    )?;
    b.set_region_results(eb, &[cg[0]])?;
    let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f)])?;
    let (_, cc) = b.emit_const(ha, ConstVal::Atom(err_c), err_c_f, sp)?;
    b.set_region_results(ha, &[cc])?;
    let (hx, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_x_f)])?;
    let (_, lx) = b.emit_prim(hx, PrimOp::ArrayLen, &[pf[0]], int_f, sp)?;
    b.set_region_results(hx, &[lx])?;
    let (_, eh) = b.emit_else_handle(
        rf,
        eb,
        &[
            ElseArm {
                atom: err_a,
                handler: ha,
            },
            ElseArm {
                atom: err_x,
                handler: hx,
            },
        ],
        None,
        &[],
        std::slice::from_ref(&out_f),
        sp,
    )?;
    b.set_region_results(rf, &[eh[0]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert!(
        !plan
            .outcomes()
            .func_summary(fid_f)
            .unwrap()
            .is_param_untouched(0, err_c),
        "unmoved ElseHandle must NOT mark param 0 untouched on #errC"
    );
    Ok(())
}

/// Covers `compute_callee_restitute_map`, `value_live_after_node_in`,
/// `else_body_transfers_owned` before/after/non-call/borrowed branches, and
/// `join_else_present` default-arm tag rejection.
#[test]
fn regression_else_body_order_borrow_after_and_public_callee_map() -> TestRes {
    let mut interner = Interner::new();
    let oob = interner.intern("outOfBounds");
    let err_a = interner.intern("errA");
    let err_b = interner.intern("errB");
    let sp = Span::synthetic();

    let int_f = bounded(0, 100);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let err_a_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
    let err_b_f = EdgeFact::typed(ZirType::Atom(Some(err_b)));
    let arr_oob_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(oob)),
    ]));
    let arr_a_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(err_a)),
    ]));
    let arr_ab_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t,
        ZirType::Atom(Some(err_a)),
        ZirType::Atom(Some(err_b)),
    ]));

    let mut b = ModuleBuilder::new();

    // 1. Borrowing `ArrayLen(xs)` BEFORE `ArraySet(xs, i, v)` in ElseHandle body -> allowed & untouched on #errA!
    let (fid_pre_borrow, r1, p1) = b.begin_function(
        interner.intern("else_pre_borrow_ok"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid_pre_borrow);
    let (eb1, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, _l1) = b.emit_prim(eb1, PrimOp::ArrayLen, &[p1[0]], int_f.clone(), sp)?;
    let (_, s1) = b.emit_prim(
        eb1,
        PrimOp::ArraySet,
        &[p1[0], p1[1], p1[2]],
        arr_oob_f.clone(),
        sp,
    )?;
    b.set_region_results(eb1, &[s1])?;
    let (h1, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    let (_, ca1) = b.emit_const(h1, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(h1, &[ca1])?;
    let (_, eh1) = b.emit_else_handle(
        r1,
        eb1,
        &[ElseArm {
            atom: oob,
            handler: h1,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_a_f),
        sp,
    )?;
    b.set_region_results(r1, &[eh1[0]])?;

    // 2. Borrowing `ArrayLen(xs)` AFTER `ArraySet(xs, i, v)` inside ElseHandle body -> rejected!
    let (fid_post_borrow_body, r2, p2) = b.begin_function(
        interner.intern("else_post_borrow_rejected"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, s2) = b.emit_prim(
        eb2,
        PrimOp::ArraySet,
        &[p2[0], p2[1], p2[2]],
        arr_oob_f.clone(),
        sp,
    )?;
    let (_, _l2) = b.emit_prim(eb2, PrimOp::ArrayLen, &[p2[0]], int_f.clone(), sp)?;
    b.set_region_results(eb2, &[s2])?;
    let (h2, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    let (_, ca2) = b.emit_const(h2, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(h2, &[ca2])?;
    let (_, eh2) = b.emit_else_handle(
        r2,
        eb2,
        &[ElseArm {
            atom: oob,
            handler: h2,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_a_f),
        sp,
    )?;
    b.set_region_results(r2, &[eh2[0]])?;

    // 3. Owned `ArrayPush(xs, 1)` BEFORE `ArraySet(xs, i, v)` inside ElseHandle body -> rejected!
    let (fid_pre_owned_body, r3, p3) = b.begin_function(
        interner.intern("else_pre_owned_rejected"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (eb3, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, _p3) = b.emit_prim(eb3, PrimOp::ArrayPush, &[p3[0], p3[1]], arr_f.clone(), sp)?;
    let (_, s3) = b.emit_prim(
        eb3,
        PrimOp::ArraySet,
        &[p3[0], p3[1], p3[2]],
        arr_oob_f.clone(),
        sp,
    )?;
    b.set_region_results(eb3, &[s3])?;
    let (h3, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    let (_, ca3) = b.emit_const(h3, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(h3, &[ca3])?;
    let (_, eh3) = b.emit_else_handle(
        r3,
        eb3,
        &[ElseArm {
            atom: oob,
            handler: h3,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_a_f),
        sp,
    )?;
    b.set_region_results(r3, &[eh3[0]])?;

    // 4. Non-leaf `ArraySet` followed by borrowing `ArrayLen(xs)` in parent region -> rejected!
    let (fid_parent_after, r4, p4) = b.begin_function(
        interner.intern("parent_borrow_after_res_rejected"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, s4) = b.emit_prim(
        r4,
        PrimOp::ArraySet,
        &[p4[0], p4[1], p4[2]],
        arr_oob_f.clone(),
        sp,
    )?;
    let (_, _l4) = b.emit_prim(r4, PrimOp::ArrayLen, &[p4[0]], int_f.clone(), sp)?;
    b.set_region_results(r4, &[s4])?;

    // 5. ElseHandle with `default_arm: Some(def)` that may emit `#errA` -> `#errA` rejected!
    let (fid_def_reject, r5, p5) = b.begin_function(
        interner.intern("else_default_rejects_tag"),
        &[
            ParamSpec::new(arr_f),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f),
        ],
        false,
        sp,
    )?;
    let (eb5, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, s5) = b.emit_prim(eb5, PrimOp::ArraySet, &[p5[0], p5[1], p5[2]], arr_oob_f, sp)?;
    b.set_region_results(eb5, &[s5])?;
    let (h5, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    let (_, ca5) = b.emit_const(h5, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(h5, &[ca5])?;
    let (def5, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_b_f)])?;
    let (_, cdef5) = b.emit_const(def5, ConstVal::Atom(err_a), err_a_f, sp)?;
    b.set_region_results(def5, &[cdef5])?;
    let (_, eh5) = b.emit_else_handle(
        r5,
        eb5,
        &[ElseArm {
            atom: oob,
            handler: h5,
        }],
        Some(def5),
        &[],
        std::slice::from_ref(&arr_ab_f),
        sp,
    )?;
    b.set_region_results(r5, &[eh5[0]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert!(
        plan.outcomes()
            .func_summary(fid_pre_borrow)
            .unwrap()
            .is_param_untouched(0, err_a)
    );
    assert!(
        !plan
            .outcomes()
            .func_summary(fid_post_borrow_body)
            .unwrap()
            .is_param_untouched(0, err_a)
    );
    assert!(
        !plan
            .outcomes()
            .func_summary(fid_pre_owned_body)
            .unwrap()
            .is_param_untouched(0, err_a)
    );
    assert!(
        !plan
            .outcomes()
            .func_summary(fid_parent_after)
            .unwrap()
            .is_param_untouched(0, oob)
    );
    assert!(
        !plan
            .outcomes()
            .func_summary(fid_def_reject)
            .unwrap()
            .is_param_untouched(0, err_a)
    );

    // Exercise public `compute_callee_restitute_map` directly as well.
    let borrows = zed_zir::rc_borrow::infer_borrows(&m)?;
    let pub_map = zed_zir::rc_outcomes::compute_callee_restitute_map(&m, &borrows, plan.outcomes());
    assert!(!pub_map.guarded_drops.is_empty());
    Ok(())
}
