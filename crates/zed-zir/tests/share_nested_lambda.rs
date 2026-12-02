//! Soundness, precision, and adversarial verifier tests for multi-level nested
//! `Lambda` uncaptured and explicit outer references (`O(V + E)` parent->child
//! lambda sharing propagation) and higher-order callback capture escape.

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    PromoteKind, RegionKind, ShareError, ShareMode, SharePlan, ShareRoots, ZirType, analyze_share,
    verify_share_plan,
};

fn f(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

fn f_i64() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0i64),
        Int::from(1000i64),
    )))
}

fn resign(plan: &mut SharePlan) {
    plan.digest = plan.compute_digest();
}

#[test]
fn nested_lambda_parent_child_propagation_precision_and_verifier() -> Result<(), ShareError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Str));
    let fn_ty = ZirType::Function {
        params: vec![],
        results: vec![ZirType::Int],
    };

    let (fid, r_main, p) = b
        .begin_function(
            interner.intern("nested_lams"),
            &[
                ParamSpec::new(f(arr_ty.clone())), // 0: v_root (uncaptured in L3, delta=4)
                ParamSpec::new(f(arr_ty.clone())), // 1: v_explicit (explicitly captured by L2)
            ],
            true,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(fid);

    // Depth 1: L0. Defines `v_l0` (referenced by L3) and `v_l0_priv` (never captured by children).
    let (r0, _) = b
        .create_region(RegionKind::Lambda, &[])
        .map_err(ShareError::InvalidZir)?;
    let (_, s0) = b
        .emit_const(r0, ConstVal::Str("l0".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, v_l0) = b
        .emit_prim(r0, PrimOp::ArrayMake, &[s0], f(arr_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, s0_priv) = b
        .emit_const(r0, ConstVal::Str("l0_priv".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, v_l0_priv) = b
        .emit_prim(r0, PrimOp::ArrayMake, &[s0_priv], f(arr_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, n_l0_priv) = b
        .emit_prim(r0, PrimOp::ArrayLen, &[v_l0_priv], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;

    // Depth 2: L1. Defines `v_l1`.
    let (r1, _) = b
        .create_region(RegionKind::Lambda, &[])
        .map_err(ShareError::InvalidZir)?;
    let (_, s1) = b
        .emit_const(r1, ConstVal::Str("l1".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, v_l1) = b
        .emit_prim(r1, PrimOp::ArrayMake, &[s1], f(arr_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;

    // Depth 3: L2. Explicitly captures `p[1]` from `r_main` (crossing L0+L1) and defines `v_l2`.
    let (r2, r2p) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(f(arr_ty.clone()))])
        .map_err(ShareError::InvalidZir)?;
    let (_, s2) = b
        .emit_const(r2, ConstVal::Str("l2".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, v_l2) = b
        .emit_prim(r2, PrimOp::ArrayMake, &[s2], f(arr_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;

    // Depth 4: L3. References `p[0]` (delta=4), `v_l0` (delta=3), `v_l1` (delta=2), `v_l2` (delta=1),
    // and allocates a strictly private local array `v_l3_priv` (stays Local even when L3 is shared!).
    let (r3, _) = b
        .create_region(RegionKind::Lambda, &[])
        .map_err(ShareError::InvalidZir)?;
    let (_, s3_priv) = b
        .emit_const(r3, ConstVal::Str("l3_priv".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, v_l3_priv) = b
        .emit_prim(r3, PrimOp::ArrayMake, &[s3_priv], f(arr_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, n_l3_priv) = b
        .emit_prim(r3, PrimOp::ArrayLen, &[v_l3_priv], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, n0) = b
        .emit_prim(r3, PrimOp::ArrayLen, &[p[0]], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, n1) = b
        .emit_prim(r3, PrimOp::ArrayLen, &[v_l0], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, n2) = b
        .emit_prim(r3, PrimOp::ArrayLen, &[v_l1], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, n3) = b
        .emit_prim(r3, PrimOp::ArrayLen, &[v_l2], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, n4) = b
        .emit_prim(r3, PrimOp::ArrayLen, &[r2p[0]], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, s01) = b
        .emit_prim(r3, PrimOp::Add, &[n0, n1], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, s23) = b
        .emit_prim(r3, PrimOp::Add, &[n2, n3], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, s_all) = b
        .emit_prim(r3, PrimOp::Add, &[s01, s23], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, s_n4) = b
        .emit_prim(r3, PrimOp::Add, &[s_all, n4], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, s_fin) = b
        .emit_prim(r3, PrimOp::Add, &[s_n4, n_l3_priv], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r3, &[s_fin])
        .map_err(ShareError::InvalidZir)?;

    let (_, l3_val) = b
        .emit_lambda(r2, r3, 0, 1, &[], f(fn_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, c3) = b
        .emit_apply(r2, ApplyTarget::Indirect, &[l3_val], &[f_i64()], sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, z2) = b
        .emit_const(r2, ConstVal::Int(Int::zero()), f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, out2) = b
        .emit_prim(r2, PrimOp::Add, &[c3[0], z2], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r2, &[out2])
        .map_err(ShareError::InvalidZir)?;

    let (l2_nid, l2_val) = b
        .emit_lambda(r1, r2, 0, 1, &[p[1]], f(fn_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, c2) = b
        .emit_apply(r1, ApplyTarget::Indirect, &[l2_val], &[f_i64()], sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, z1) = b
        .emit_const(r1, ConstVal::Int(Int::zero()), f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, out1) = b
        .emit_prim(r1, PrimOp::Add, &[c2[0], z1], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r1, &[out1])
        .map_err(ShareError::InvalidZir)?;

    let (_, l1_val) = b
        .emit_lambda(r0, r1, 0, 1, &[], f(fn_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, c1) = b
        .emit_apply(r0, ApplyTarget::Indirect, &[l1_val], &[f_i64()], sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, out0) = b
        .emit_prim(r0, PrimOp::Add, &[c1[0], n_l0_priv], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r0, &[out0])
        .map_err(ShareError::InvalidZir)?;

    let (_, l0_val) = b
        .emit_lambda(r_main, r0, 0, 1, &[], f(fn_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;

    // Unshared sibling lambda at depth 1 (must stay Local when L0 or L1 is shared!).
    let (r_sib, _) = b
        .create_region(RegionKind::Lambda, &[])
        .map_err(ShareError::InvalidZir)?;
    let (_, s_sib) = b
        .emit_const(r_sib, ConstVal::Str("sib".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, v_sib) = b
        .emit_prim(r_sib, PrimOp::ArrayMake, &[s_sib], f(arr_ty), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, n_sib) = b
        .emit_prim(r_sib, PrimOp::ArrayLen, &[v_sib], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r_sib, &[n_sib])
        .map_err(ShareError::InvalidZir)?;
    let (_, l_sib_val) = b
        .emit_lambda(r_main, r_sib, 0, 1, &[], f(fn_ty), sp)
        .map_err(ShareError::InvalidZir)?;
    let _ = b
        .emit_apply(r_main, ApplyTarget::Indirect, &[l_sib_val], &[f_i64()], sp)
        .map_err(ShareError::InvalidZir)?;

    b.set_region_results(r_main, &[l0_val])
        .map_err(ShareError::InvalidZir)?;

    let module = b.finish();

    // Case A: L0 is shared -> propagates down parent->child edges to L1, L2, L3!
    let roots_l0 = ShareRoots::new().with_shared_value(l0_val);
    let plan_l0 = analyze_share(&module, &roots_l0)?;
    verify_share_plan(&module, &roots_l0, &plan_l0)?;

    for v in [
        l0_val, l1_val, l2_val, l3_val, p[0], p[1], r2p[0], v_l0, v_l1, v_l2,
    ] {
        assert_eq!(plan_l0.value_mode(v), ShareMode::MaybeShared);
    }
    // Precision: non-escaping body locals and unshared sibling lambdas stay Local!
    for v in [v_l0_priv, v_l3_priv, l_sib_val, v_sib] {
        assert_eq!(plan_l0.value_mode(v), ShareMode::Local);
    }
    assert!(
        plan_l0
            .promote_to_atomic
            .iter()
            .any(|s| s.value == p[0] && s.kind == PromoteKind::SharedLambdaCapture)
    );
    assert!(
        plan_l0
            .promote_sites_for_node(l2_nid)
            .iter()
            .any(|s| s.value == p[1] && s.kind == PromoteKind::SharedLambdaCapture)
    );

    // Adversarial 1: downgrading `p[0]` back to Local while L0..L3 are shared MUST fail verifier!
    let mut bad_outer = plan_l0.clone();
    bad_outer.value_modes.insert(p[0], ShareMode::Local);
    resign(&mut bad_outer);
    assert!(matches!(
        verify_share_plan(&module, &roots_l0, &bad_outer),
        Err(ShareError::ClosureShareMismatch { .. })
    ));

    // Adversarial 2: downgrading child lambda L1 while enclosing parent L0 is shared MUST fail verifier!
    let mut bad_child = plan_l0;
    bad_child.value_modes.insert(l1_val, ShareMode::Local);
    bad_child.value_modes.insert(out1, ShareMode::Local);
    bad_child.value_modes.insert(c1[0], ShareMode::Local);
    resign(&mut bad_child);
    assert!(matches!(
        verify_share_plan(&module, &roots_l0, &bad_child),
        Err(ShareError::ClosureShareMismatch { .. })
    ));

    // Case B: ONLY L1 is shared (depth 2) -> directed propagation leaves parent L0 Local!
    let roots_l1 = ShareRoots::new().with_shared_value(l1_val);
    let plan_l1 = analyze_share(&module, &roots_l1)?;
    verify_share_plan(&module, &roots_l1, &plan_l1)?;
    assert_eq!(plan_l1.value_mode(l0_val), ShareMode::Local);
    assert_eq!(plan_l1.value_mode(v_l0_priv), ShareMode::Local);
    assert_eq!(plan_l1.value_mode(v_l3_priv), ShareMode::Local);
    assert_eq!(plan_l1.value_mode(l_sib_val), ShareMode::Local);
    for v in [l1_val, l2_val, l3_val, p[0], p[1], v_l0, v_l1, v_l2] {
        assert_eq!(plan_l1.value_mode(v), ShareMode::MaybeShared);
    }
    Ok(())
}
