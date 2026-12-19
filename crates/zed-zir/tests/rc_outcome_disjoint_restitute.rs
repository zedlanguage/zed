//! Targeted unit and soundness tests for generalized `else _ -> xs` outcome-disjoint
//! ownership restitution across `rc_restitute_else`, `rc_outcomes_join`, and `rc_verify_ext`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, OwnershipMode, ParamSpec, PrimOp,
    RcOp, RcPlanError, RegionKind, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn outer_and_fwd_default_arm_restitute_and_transitive_composition() -> TestRes {
    let mut interner = Interner::new();
    let oob = interner.intern("outOfBounds");
    let neg = interner.intern("negIdx");
    let wrapped = interner.intern("wrappedErr");
    let spent = interner.intern("spentErr");
    let sp = Span::synthetic();

    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let neg_f = EdgeFact::typed(ZirType::Atom(Some(neg)));
    let wrap_f = EdgeFact::typed(ZirType::Atom(Some(wrapped)));
    let spent_f = EdgeFact::typed(ZirType::Atom(Some(spent)));
    let any_atom_f = EdgeFact::typed(ZirType::Atom(None));
    let arr_oob_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(oob)),
    ]));
    let arr_oob_neg_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(oob)),
        ZirType::Atom(Some(neg)),
    ]));
    let arr_wrap_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(wrapped)),
    ]));
    let arr_oob_spent_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(oob)),
        ZirType::Atom(Some(spent)),
    ]));

    let mut b = ModuleBuilder::new();

    // Helper 1: checked_set(xs, idx, val, is_neg) -> [int] | #outOfBounds | #negIdx
    // Both #outOfBounds and #negIdx leave `xs` untouched!
    let (fn_checked, r_chk, p_chk) = b.begin_function(
        interner.intern("checked_set"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (g_neg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_neg) = b.emit_const(g_neg, ConstVal::Atom(neg), neg_f.clone(), sp)?;
    b.set_region_results(g_neg, &[c_neg])?;
    let (g_set, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v_set) = b.emit_prim(
        g_set,
        PrimOp::ArraySet,
        &[p_chk[0], p_chk[1], p_chk[2]],
        arr_oob_f.clone(),
        sp,
    )?;
    b.set_region_results(g_set, &[v_set])?;
    let (_, g_res) = b.emit_gamma(
        r_chk,
        p_chk[3],
        &[],
        &[g_neg, g_set],
        std::slice::from_ref(&arr_oob_neg_f),
        sp,
    )?;
    b.set_region_results(r_chk, &[g_res[0]])?;

    // Helper 2: wrap_wild(xs, idx, val, is_neg) -> [int] | #wrappedErr
    // Uses `ElseHandle` with `default_arm` returning `#wrappedErr` (untouched!).
    let (fn_wrap, r_wrap, p_wrap) = b.begin_function(
        interner.intern("wrap_wild"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (eb_w, ebp_w) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (_, cw_out) = b.emit_apply(
        eb_w,
        ApplyTarget::Direct(fn_checked),
        &[ebp_w[0], p_wrap[1], p_wrap[2], p_wrap[3]],
        std::slice::from_ref(&arr_oob_neg_f),
        sp,
    )?;
    b.set_region_results(eb_w, &[cw_out[0]])?;
    let (def_w, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(any_atom_f.clone()),
            ParamSpec::new(arr_f.clone()),
        ],
    )?;
    let (_, c_wrap) = b.emit_const(def_w, ConstVal::Atom(wrapped), wrap_f.clone(), sp)?;
    b.set_region_results(def_w, &[c_wrap])?;
    let (_, eh_w_out) = b.emit_else_handle(
        r_wrap,
        eb_w,
        &[],
        Some(def_w),
        &[p_wrap[0]],
        std::slice::from_ref(&arr_wrap_f),
        sp,
    )?;
    b.set_region_results(r_wrap, &[eh_w_out[0]])?;

    // Fn 3: Pattern A (outer) + Pattern B (forwarded) + mixed explicit/default + transitive wrap_wild!
    let (_fn_outer, r_out, p_out) = b.begin_function(
        interner.intern("outer_wild_restitute"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    // Pattern A: outer capture `p_out[0]` with `else _ -> p_out[0]` via `wrap_wild`!
    let (eb_a, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ca_out) = b.emit_apply(
        eb_a,
        ApplyTarget::Direct(fn_wrap),
        &[p_out[0], p_out[1], p_out[2], p_out[3]],
        std::slice::from_ref(&arr_wrap_f),
        sp,
    )?;
    b.set_region_results(eb_a, &[ca_out[0]])?;
    let (def_a, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(any_atom_f.clone())],
    )?;
    b.set_region_results(def_a, &[p_out[0]])?;
    let (_, eh_a_out) = b.emit_else_handle(
        r_out,
        eb_a,
        &[],
        Some(def_a),
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r_out, &[eh_a_out[0]])?;

    // Fn 4: Pattern B (forwarded) with mixed explicit `#negIdx` arm + `default_arm` catching `#outOfBounds`.
    let (_fn_mixed, r_mix, p_mix) = b.begin_function(
        interner.intern("fwd_mixed_explicit_and_default"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (eb_m, ebp_m) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (_, cm_out) = b.emit_apply(
        eb_m,
        ApplyTarget::Direct(fn_checked),
        &[ebp_m[0], p_mix[1], p_mix[2], p_mix[3]],
        std::slice::from_ref(&arr_oob_neg_f),
        sp,
    )?;
    b.set_region_results(eb_m, &[cm_out[0]])?;
    let (h_neg, hp_neg) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(neg_f), ParamSpec::new(arr_f.clone())],
    )?;
    b.set_region_results(h_neg, &[hp_neg[1]])?;
    let (def_m, dp_m) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(any_atom_f.clone()),
            ParamSpec::new(arr_f.clone()),
        ],
    )?;
    b.set_region_results(def_m, &[dp_m[1]])?;
    let (nid_eh_mix, eh_m_out) = b.emit_else_handle(
        r_mix,
        eb_m,
        &[ElseArm {
            atom: neg,
            handler: h_neg,
        }],
        Some(def_m),
        &[p_mix[0]],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r_mix, &[eh_m_out[0]])?;

    // Fn 5: Negative control — callee has `#outOfBounds` (untouched) AND `#spentErr` (spent).
    // `default_arm` MUST NOT restitute!
    let (fn_spent, r_sp, p_sp) = b.begin_function(
        interner.intern("spent_or_oob"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (gs0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z0) = b.emit_const(gs0, ConstVal::Int(0.into()), int_f.clone(), sp)?;
    let (_, s0) = b.emit_prim(gs0, PrimOp::ArraySet, &[p_sp[0], z0, z0], arr_oob_f, sp)?;
    b.set_region_results(gs0, &[s0])?;
    let (gs1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z1) = b.emit_const(gs1, ConstVal::Int(0.into()), int_f, sp)?;
    let (_, _) = b.emit_prim(gs1, PrimOp::ArrayPush, &[p_sp[0], z1], arr_f.clone(), sp)?;
    let (_, c_sp) = b.emit_const(gs1, ConstVal::Atom(spent), spent_f, sp)?;
    b.set_region_results(gs1, &[c_sp])?;
    let (_, gs_res) = b.emit_gamma(
        r_sp,
        p_sp[1],
        &[],
        &[gs0, gs1],
        std::slice::from_ref(&arr_oob_spent_f),
        sp,
    )?;
    b.set_region_results(r_sp, &[gs_res[0]])?;

    let (_fn_neg, r_neg, p_neg) = b.begin_function(
        interner.intern("reject_spent_default"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(bool_f)],
        false,
        sp,
    )?;
    let (eb_n, ebp_n) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (_, cn_out) = b.emit_apply(
        eb_n,
        ApplyTarget::Direct(fn_spent),
        &[ebp_n[0], p_neg[1]],
        std::slice::from_ref(&arr_oob_spent_f),
        sp,
    )?;
    b.set_region_results(eb_n, &[cn_out[0]])?;
    let (def_n, dp_n) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(any_atom_f), ParamSpec::new(arr_f.clone())],
    )?;
    b.set_region_results(def_n, &[dp_n[1]])?;
    let (nid_eh_neg, eh_n_out) = b.emit_else_handle(
        r_neg,
        eb_n,
        &[],
        Some(def_n),
        &[p_neg[0]],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r_neg, &[eh_n_out[0]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    let wrap_summary = plan
        .outcomes()
        .func_summary(fn_wrap)
        .ok_or("missing wrap_wild summary")?;
    assert!(
        wrap_summary.is_param_untouched(0, wrapped),
        "wrap_wild must transitively preserve param 0 untouched on #wrappedErr"
    );
    assert!(
        verify_rc_balance(&m, &plan).is_ok(),
        "planned RC must verify cleanly: {:?}",
        verify_rc_balance(&m, &plan)
    );

    // Verify `def_a` (Pattern A outer capture via transitive `wrap_wild`) got a `Restitute` op.
    let def_a_plan = plan.regions.get(def_a).ok_or("missing def_a plan")?;
    assert!(
        def_a_plan
            .entry_ops
            .iter()
            .any(|op| matches!(op, RcOp::Restitute { value, .. } if *value == p_out[0])),
        "def_a must restitute outer capture p_out[0]"
    );

    // Verify `h_neg` AND `def_m` (Pattern B mixed explicit + default) both got `Restitute` ops.
    let h_neg_plan = plan.regions.get(h_neg).ok_or("missing h_neg plan")?;
    let def_m_plan = plan.regions.get(def_m).ok_or("missing def_m plan")?;
    assert!(
        h_neg_plan
            .entry_ops
            .iter()
            .any(|op| matches!(op, RcOp::Restitute { value, tag, .. } if *value == hp_neg[1] && *tag == neg)),
        "h_neg must restitute hp_neg[1] on #negIdx"
    );
    assert!(
        def_m_plan
            .entry_ops
            .iter()
            .any(|op| matches!(op, RcOp::Restitute { value, tag, .. } if *value == dp_m[1] && *tag == oob)),
        "def_m must restitute dp_m[1] on uncaught #outOfBounds"
    );
    assert_eq!(
        plan.node_ops.get(nid_eh_mix).map(|n| n.input_modes[0]),
        Some(OwnershipMode::Owned)
    );

    // Verify `def_n` (spent atom `#spentErr`) did NOT restitute, and forging Owned fails verification.
    let def_n_plan = plan.regions.get(def_n).ok_or("missing def_n plan")?;
    assert!(
        !def_n_plan
            .entry_ops
            .iter()
            .any(|op| matches!(op, RcOp::Restitute { .. })),
        "def_n must NOT restitute when an uncaught atom (#spentErr) spends the argument"
    );
    assert_eq!(
        plan.node_ops.get(nid_eh_neg).map(|n| n.input_modes[0]),
        Some(OwnershipMode::Borrowed)
    );
    let mut forged = plan.clone();
    forged
        .node_ops
        .get_mut(nid_eh_neg)
        .ok_or("missing eh_neg")?
        .input_modes[0] = OwnershipMode::Owned;
    forged
        .regions
        .get_mut(eb_n)
        .ok_or("missing eb_n")?
        .param_modes[0] = OwnershipMode::Owned;
    assert!(matches!(
        verify_rc_balance(&m, &forged),
        Err(RcPlanError::ModeMismatch { .. })
    ));

    Ok(())
}
