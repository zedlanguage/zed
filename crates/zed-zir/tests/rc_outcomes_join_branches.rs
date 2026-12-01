//! Targeted branch coverage for `rc_outcomes_join`, `rc_outcomes_row`, and
//! `rc_restitute_else` non-restituted handler / body-shape lockstep paths.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn else_body_transfer_rejections_gamma_dup_fwd_and_non_restituted_arm_dead_marking() -> TestRes {
    let mut interner = Interner::new();
    let oob = interner.intern("outOfBounds");
    let err_a = interner.intern("errA");
    let err_b = interner.intern("errB");
    let sp = Span::synthetic();

    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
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
    let int_a_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(err_a)),
    ]));

    let mut b = ModuleBuilder::new();

    // Helper taking two Owned arrays so `(xs, xs)` hits `owned_hits != 1`.
    let (fid_two, r_two, p_two) = b.begin_function(
        interner.intern("consume_two_arr"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, _p2a) = b.emit_prim(
        r_two,
        PrimOp::ArrayPush,
        &[p_two[0], p_two[2]],
        arr_f.clone(),
        sp,
    )?;
    let (_, p2b) = b.emit_prim(
        r_two,
        PrimOp::ArrayPush,
        &[p_two[1], p_two[2]],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(r_two, &[p2b])?;

    // 1. `rc_restitute_else`: outer-captured `ArraySet(xs, i, v)` with `#outOfBounds` (in tags)
    //    AND extra arm `#errB -> []` (NOT in tags, doesn't use `xs`) -> marks `xs` dead in `#errB` arm!
    let (fid_dead_arm, r1, p1) = b.begin_function(
        interner.intern("else_outer_dead_arm"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid_dead_arm);
    let (eb1, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, s1) = b.emit_prim(
        eb1,
        PrimOp::ArraySet,
        &[p1[0], p1[1], p1[2]],
        arr_oob_f.clone(),
        sp,
    )?;
    b.set_region_results(eb1, &[s1])?;
    let (h1_oob, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    b.set_region_results(h1_oob, &[p1[0]])?;
    let (h1_b, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_b_f.clone())])?;
    let (_, empty1) = b.emit_prim(h1_b, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(h1_b, &[empty1])?;
    let (_, eh1) = b.emit_else_handle(
        r1,
        eb1,
        &[
            ElseArm {
                atom: oob,
                handler: h1_oob,
            },
            ElseArm {
                atom: err_b,
                handler: h1_b,
            },
        ],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r1, &[eh1[0]])?;

    // 2. `Gamma` forwarding duplicate `[cond, xs, xs]` -> hits `fwd_slot.is_some()` in `push_gamma_row_steps`.
    let (_, r2, p2) = b.begin_function(
        interner.intern("gamma_dup_fwd"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (g2_0, g2_0p) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    let (_, ca2) = b.emit_const(g2_0, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(g2_0, &[ca2])?;
    let _ = g2_0p;
    let (g2_1, g2_1p) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    let (_, p2_1) = b.emit_prim(
        g2_1,
        PrimOp::ArrayPush,
        &[g2_1p[0], p2[2]],
        arr_f.clone(),
        sp,
    )?;
    let (_, _p2_2) = b.emit_prim(
        g2_1,
        PrimOp::ArrayPush,
        &[g2_1p[1], p2[2]],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(g2_1, &[p2_1])?;
    let (_, g2) = b.emit_gamma(
        r2,
        p2[1],
        &[p2[0], p2[0]],
        &[g2_0, g2_1],
        std::slice::from_ref(&arr_a_f),
        sp,
    )?;
    b.set_region_results(r2, &[g2[0]])?;

    // 3. `ElseHandle` body returning a param directly (not `NodeOutput`) -> `resolve_else_body_call` returns `None`.
    let (_, r3, p3) = b.begin_function(
        interner.intern("else_body_param_res"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (eb3, eb3p) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (_, _p3) = b.emit_prim(eb3, PrimOp::ArrayPush, &[eb3p[0], p3[1]], arr_f.clone(), sp)?;
    b.set_region_results(eb3, &[eb3p[0]])?;
    let (h3, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(err_a_f.clone()),
            ParamSpec::new(arr_f.clone()),
        ],
    )?;
    let (_, ca3) = b.emit_const(h3, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(h3, &[ca3])?;
    let (_, eh3) = b.emit_else_handle(
        r3,
        eb3,
        &[ElseArm {
            atom: err_a,
            handler: h3,
        }],
        None,
        &[p3[0]],
        std::slice::from_ref(&arr_a_f),
        sp,
    )?;
    b.set_region_results(r3, &[eh3[0]])?;

    // 4. `ElseHandle` body ending in `Gamma` (not `Prim`/`Direct Apply`) -> `resolve_else_body_call` returns `None`.
    let (_, r4, p4) = b.begin_function(
        interner.intern("else_body_gamma_res"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (eb4, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (eb4_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ca4) = b.emit_const(eb4_0, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(eb4_0, &[ca4])?;
    let (eb4_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, p4_1) = b.emit_prim(eb4_1, PrimOp::ArrayPush, &[p4[0], p4[2]], arr_f.clone(), sp)?;
    b.set_region_results(eb4_1, &[p4_1])?;
    let (_, g4) = b.emit_gamma(
        eb4,
        p4[1],
        &[],
        &[eb4_0, eb4_1],
        std::slice::from_ref(&arr_a_f),
        sp,
    )?;
    b.set_region_results(eb4, &[g4[0]])?;
    let (h4, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f.clone())])?;
    let (_, cb4) = b.emit_const(h4, ConstVal::Atom(err_b), err_b_f.clone(), sp)?;
    b.set_region_results(h4, &[cb4])?;
    let (_, eh4) = b.emit_else_handle(
        r4,
        eb4,
        &[ElseArm {
            atom: err_a,
            handler: h4,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_a_f),
        sp,
    )?;
    b.set_region_results(r4, &[eh4[0]])?;

    // 5. `ElseHandle` body ending in borrowing `ArrayLen(xs)` -> `modes[0] != Owned`!
    let (_, r5, p5) = b.begin_function(
        interner.intern("else_body_borrowed_call"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (b5_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, eb5_push) = b.emit_prim(b5_0, PrimOp::ArrayPush, &[p5[0], p5[2]], arr_f.clone(), sp)?;
    let (_, l5_0) = b.emit_prim(b5_0, PrimOp::ArrayLen, &[eb5_push], int_f.clone(), sp)?;
    b.set_region_results(b5_0, &[l5_0])?;
    let (b5_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (eb5, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, l5) = b.emit_prim(eb5, PrimOp::ArrayLen, &[p5[0]], int_f.clone(), sp)?;
    b.set_region_results(eb5, &[l5])?;
    let (h5, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f.clone())])?;
    let (_, ca5) = b.emit_const(h5, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(h5, &[ca5])?;
    let (_, eh5) = b.emit_else_handle(
        b5_1,
        eb5,
        &[ElseArm {
            atom: err_a,
            handler: h5,
        }],
        None,
        &[],
        std::slice::from_ref(&int_a_f),
        sp,
    )?;
    b.set_region_results(b5_1, &[eh5[0]])?;
    let (_, g5) = b.emit_gamma(
        r5,
        p5[1],
        &[],
        &[b5_0, b5_1],
        std::slice::from_ref(&int_a_f),
        sp,
    )?;
    b.set_region_results(r5, &[g5[0]])?;

    // 6. `ElseHandle` body passing `xs` twice `Owned` to `consume_two_arr(xs, xs, n)` -> `owned_hits != 1`!
    let (_, r6, p6) = b.begin_function(
        interner.intern("else_body_dup_owned_hits"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (eb6, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, c6) = b.emit_apply(
        eb6,
        ApplyTarget::Direct(fid_two),
        &[p6[0], p6[0], p6[1]],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(eb6, &[c6[0]])?;
    let (h6, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f.clone())])?;
    let (_, ca6) = b.emit_const(h6, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(h6, &[ca6])?;
    let (_, eh6) = b.emit_else_handle(
        r6,
        eb6,
        &[ElseArm {
            atom: err_a,
            handler: h6,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_a_f),
        sp,
    )?;
    b.set_region_results(r6, &[eh6[0]])?;

    // 7. `ElseHandle` body with child `Gamma` mentioning `xs` AFTER `ArraySet(xs, i, v)` -> hits `node_children_mention`!
    let (_, r7, p7) = b.begin_function(
        interner.intern("else_body_child_after_call"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f),
        ],
        false,
        sp,
    )?;
    let (eb7, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, s7) = b.emit_prim(eb7, PrimOp::ArraySet, &[p7[0], p7[1], p7[2]], arr_oob_f, sp)?;
    let (eb7_g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, l7_0) = b.emit_prim(eb7_g0, PrimOp::ArrayLen, &[p7[0]], int_f.clone(), sp)?;
    b.set_region_results(eb7_g0, &[l7_0])?;
    let (eb7_g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c7_1) = b.emit_const(eb7_g1, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    b.set_region_results(eb7_g1, &[c7_1])?;
    let (_, _dead_g7) = b.emit_gamma(
        eb7,
        p7[3],
        &[],
        &[eb7_g0, eb7_g1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(eb7, &[s7])?;
    let (h7, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    let (_, ca7) = b.emit_const(h7, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
    b.set_region_results(h7, &[ca7])?;
    let (_, eh7) = b.emit_else_handle(
        r7,
        eb7,
        &[ElseArm {
            atom: oob,
            handler: h7,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_a_f),
        sp,
    )?;
    b.set_region_results(r7, &[eh7[0]])?;

    // 8. `Gamma` whose selector is the tracked Owned RC param itself (`inputs[0] == vid`)!
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let (_, r8, p8) = b.begin_function(
        interner.intern("gamma_sel_is_owned_param"),
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f)],
        false,
        sp,
    )?;
    let (g8_0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk_f.clone())])?;
    let (_, ca8) = b.emit_const(g8_0, ConstVal::Atom(err_a), err_a_f, sp)?;
    b.set_region_results(g8_0, &[ca8])?;
    let (g8_1, g8_1p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk_f)])?;
    let (_, p8_1) = b.emit_prim(g8_1, PrimOp::ArrayPush, &[g8_1p[0], p8[1]], arr_f, sp)?;
    b.set_region_results(g8_1, &[p8_1])?;
    let (_, g8) = b.emit_gamma(
        r8,
        p8[0],
        &[p8[0]],
        &[g8_0, g8_1],
        std::slice::from_ref(&arr_a_f),
        sp,
    )?;
    b.set_region_results(r8, &[g8[0]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert_eq!(plan.restitute_count(), 1);
    Ok(())
}

/// Regression for Round-2 #1: `rc_reuse` MUST NOT pair `TryReuse` from a
/// restitutable callee parameter (neither from `entry_ops` nor `post_ops`),
/// and `verify_rc_balance` MUST reject a forged `TryReuse` with `InvalidReuse`.
#[test]
fn regression_reuse_excludes_restitutable_param_and_verifier_rejects_forged_reuse() -> TestRes {
    let mut interner = Interner::new();
    let err_a = interner.intern("errA");
    let sp = Span::synthetic();

    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let err_a_t = ZirType::Atom(Some(err_a));
    let err_a_f = EdgeFact::typed(err_a_t.clone());
    let pay_atom_f = EdgeFact::typed(ZirType::Atom(None));
    // 1-tuple has `ReuseLayout::Tuple(1)` (`WordSeq(1)`), layout-compatible with `AtomWrap(#errA, [99])`!
    let tup1_t = ZirType::Tuple(vec![ZirType::Int]);
    let tup1_f = EdgeFact::typed(tup1_t.clone());
    let out1_f = EdgeFact::typed(ZirType::Union(vec![tup1_t, ZirType::Atom(None)]));
    let tup2_t = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let tup2_f = EdgeFact::typed(tup2_t.clone());
    let tup2_a_f = EdgeFact::typed(ZirType::Union(vec![tup2_t, ZirType::Atom(Some(err_a))]));

    let mut b = ModuleBuilder::new();

    // Case A (`entry_ops` Drop): `f_tup1(t: (int,), flag) = if flag { t } else { #errA(99) }`
    let (fid_atom, ra, pa) = b.begin_function(
        interner.intern("rest_atom_no_reuse"),
        &[ParamSpec::new(tup1_f), ParamSpec::new(bool_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid_atom);
    let (ba0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k99) = b.emit_const(ba0, ConstVal::Int(Int::from(99)), bounded(99, 99), sp)?;
    let (nid_wrap_err, w_err) =
        b.emit_prim(ba0, PrimOp::AtomWrap(err_a), &[k99], pay_atom_f, sp)?;
    b.set_region_results(ba0, &[w_err])?;
    let (ba1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ba1, &[pa[0]])?;
    let (_, ga) = b.emit_gamma(
        ra,
        pa[1],
        &[],
        &[ba0, ba1],
        std::slice::from_ref(&out1_f),
        sp,
    )?;
    b.set_region_results(ra, &[ga[0]])?;

    // Case B (`post_ops` Drop): `f_tup(t: (int, int), flag) = if flag { t } else { _a = t.0; _u = (9, 10); #errA }`
    let (fid_tup, rt, pt) = b.begin_function(
        interner.intern("rest_tup_post_drop_no_reuse"),
        &[ParamSpec::new(tup2_f.clone()), ParamSpec::new(bool_f)],
        false,
        sp,
    )?;
    let (bt0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _f0) = b.emit_prim(bt0, PrimOp::TupleGet(0), &[pt[0]], int_f, sp)?;
    let (_, k9) = b.emit_const(bt0, ConstVal::Int(Int::from(9)), bounded(9, 9), sp)?;
    let (_, k10) = b.emit_const(bt0, ConstVal::Int(Int::from(10)), bounded(10, 10), sp)?;
    let (nid_tup_mk, _tm) = b.emit_prim(bt0, PrimOp::TupleMake, &[k9, k10], tup2_f, sp)?;
    let (_, ca_t) = b.emit_const(bt0, ConstVal::Atom(err_a), err_a_f, sp)?;
    b.set_region_results(bt0, &[ca_t])?;
    let (bt1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(bt1, &[pt[0]])?;
    let (_, gt) = b.emit_gamma(
        rt,
        pt[1],
        &[],
        &[bt0, bt1],
        std::slice::from_ref(&tup2_a_f),
        sp,
    )?;
    b.set_region_results(rt, &[gt[0]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert!(
        plan.outcomes()
            .func_summary(fid_atom)
            .unwrap()
            .is_param_untouched(0, err_a)
    );
    assert!(
        plan.outcomes()
            .func_summary(fid_tup)
            .unwrap()
            .is_param_untouched(0, err_a)
    );
    assert!(
        plan.node(nid_wrap_err)
            .unwrap()
            .pre
            .iter()
            .all(|op| !matches!(op, zed_zir::RcOp::TryReuse { .. })),
        "AtomWrap(#errA, 99) must NOT TryReuse restitutable 1-tuple param"
    );
    assert!(
        plan.node(nid_tup_mk)
            .unwrap()
            .pre
            .iter()
            .all(|op| !matches!(op, zed_zir::RcOp::TryReuse { .. })),
        "TupleMake after post_ops Drop(t) must NOT TryReuse restitutable param t"
    );

    // Negative verifier test: forging `TryReuse { from: pa[0], target_node: nid_wrap_err }`
    // MUST fail specifically on the restitutable-parameter check (layouts ARE compatible!).
    let mut forged = plan.clone();
    forged
        .regions
        .get_mut(ba0)
        .unwrap()
        .entry_ops
        .retain(|op| *op != zed_zir::RcOp::Drop(pa[0]));
    forged
        .node_ops
        .get_mut(nid_wrap_err)
        .unwrap()
        .pre
        .push(zed_zir::RcOp::TryReuse {
            from: pa[0],
            target_node: nid_wrap_err,
        });
    assert!(matches!(
        verify_rc_balance(&m, &forged),
        Err(zed_zir::RcPlanError::InvalidReuse { reason, .. })
            if reason.contains("restitutable")
    ));
    Ok(())
}
