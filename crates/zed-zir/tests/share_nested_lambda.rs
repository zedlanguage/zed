//! Soundness, precision, and adversarial verifier tests for multi-level nested
//! `Lambda` uncaptured and explicit outer references (`O(L log L)` binary lifting).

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
fn nested_lambda_uncaptured_and_explicit_outer_refs_with_binary_lifting() -> Result<(), ShareError>
{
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

    // Depth 1: L0 (shared). Defines v_l0.
    let (r0, _) = b
        .create_region(RegionKind::Lambda, &[])
        .map_err(ShareError::InvalidZir)?;
    let (_, s0) = b
        .emit_const(r0, ConstVal::Str("l0".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, v_l0) = b
        .emit_prim(r0, PrimOp::ArrayMake, &[s0], f(arr_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;

    // Depth 2: L1 (Local initially; tested Shared in second pass). Defines v_l1.
    let (r1, _) = b
        .create_region(RegionKind::Lambda, &[])
        .map_err(ShareError::InvalidZir)?;
    let (_, s1) = b
        .emit_const(r1, ConstVal::Str("l1".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, v_l1) = b
        .emit_prim(r1, PrimOp::ArrayMake, &[s1], f(arr_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;

    // Depth 3: L2 (Local). Explicitly captures `p[1]` from `r_main` (crossing L0+L1) and defines v_l2.
    let (r2, r2p) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(f(arr_ty.clone()))])
        .map_err(ShareError::InvalidZir)?;
    let (_, s2) = b
        .emit_const(r2, ConstVal::Str("l2".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, v_l2) = b
        .emit_prim(r2, PrimOp::ArrayMake, &[s2], f(arr_ty), sp)
        .map_err(ShareError::InvalidZir)?;

    // Depth 4: L3 (Local). References v_root (delta=4), v_l0 (delta=3 -> 2-block overlap!),
    // v_l1 (delta=2), and v_l2 (delta=1).
    let (r3, _) = b
        .create_region(RegionKind::Lambda, &[])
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
    let (_, s_fin) = b
        .emit_prim(r3, PrimOp::Add, &[s_all, n4], f_i64(), sp)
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
    let (_, z0) = b
        .emit_const(r0, ConstVal::Int(Int::zero()), f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, out0) = b
        .emit_prim(r0, PrimOp::Add, &[c1[0], z0], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r0, &[out0])
        .map_err(ShareError::InvalidZir)?;

    let (_, l0_val) = b
        .emit_lambda(r_main, r0, 0, 1, &[], f(fn_ty), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r_main, &[l0_val])
        .map_err(ShareError::InvalidZir)?;

    let module = b.finish();

    // Case A: ONLY L0 is shared; L1, L2, L3 stay Local!
    let roots_l0 = ShareRoots::new().with_shared_value(l0_val);
    let plan_l0 = analyze_share(&module, &roots_l0)?;
    verify_share_plan(&module, &roots_l0, &plan_l0)?;

    assert_eq!(plan_l0.value_mode(l0_val), ShareMode::MaybeShared);
    assert_eq!(plan_l0.value_mode(l1_val), ShareMode::Local);
    assert_eq!(plan_l0.value_mode(l2_val), ShareMode::Local);
    assert_eq!(plan_l0.value_mode(l3_val), ShareMode::Local);
    // Both `p[0]` (uncaptured in L3, delta=4) and `p[1]` (explicitly captured by L2 in L1) MUST be shared!
    assert_eq!(plan_l0.value_mode(p[0]), ShareMode::MaybeShared);
    assert_eq!(plan_l0.value_mode(p[1]), ShareMode::MaybeShared);
    assert_eq!(plan_l0.value_mode(r2p[0]), ShareMode::MaybeShared);
    // Precision: values allocated inside L0/L1/L2 stay Local since L1/L2/L3 are Local!
    assert_eq!(plan_l0.value_mode(v_l0), ShareMode::Local);
    assert_eq!(plan_l0.value_mode(v_l1), ShareMode::Local);
    assert_eq!(plan_l0.value_mode(v_l2), ShareMode::Local);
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

    // Adversarial: downgrading `p[0]` back to Local while L0 is shared MUST fail verifier!
    let mut bad = plan_l0;
    bad.value_modes.insert(p[0], ShareMode::Local);
    resign(&mut bad);
    assert!(matches!(
        verify_share_plan(&module, &roots_l0, &bad),
        Err(ShareError::ClosureShareMismatch { .. })
    ));

    // Case B: ONLY L1 is shared (depth 2); L3 references `v_l0` (depth 1 -> delta=3, 2-block overlap!).
    let roots_l1 = ShareRoots::new().with_shared_value(l1_val);
    let plan_l1 = analyze_share(&module, &roots_l1)?;
    verify_share_plan(&module, &roots_l1, &plan_l1)?;
    assert_eq!(plan_l1.value_mode(p[0]), ShareMode::MaybeShared);
    assert_eq!(plan_l1.value_mode(v_l0), ShareMode::MaybeShared);
    assert_eq!(plan_l1.value_mode(v_l1), ShareMode::Local);
    assert_eq!(plan_l1.value_mode(v_l2), ShareMode::Local);
    Ok(())
}
