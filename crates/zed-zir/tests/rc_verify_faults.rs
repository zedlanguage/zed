//! Exhaustive fault-injection tests for `verify_rc_balance` across leaks,
//! double-frees, use-after-drops, scalar ops, calling-convention mode mismatches,
//! and malformed `TryReuse` plans.

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, OwnershipMode, ParamSpec, PrimOp,
    RcOp, RcPlanError, RegionId, RegionKind, ValueId, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn verify_rc_balance_rejects_leaks_double_frees_use_after_drop_and_scalar_ops() -> TestRes {
    let mut interner = Interner::new();
    let f_id = interner.intern("id");
    let f_main = interner.intern("faults");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let tup1_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str]));
    let tup2_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));

    let mut b = ModuleBuilder::new();
    let (fid_id, r_id, p_id) =
        b.begin_function(f_id, &[ParamSpec::new(str_f.clone())], false, syn)?;
    b.set_region_results(r_id, &[p_id[0]])?;

    let (_, r0, p0) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(bool_f.clone()), // p0[0]: scalar
            ParamSpec::new(str_f.clone()),  // p0[1]: purely Borrowed
            ParamSpec::new(str_f.clone()),  // p0[2]: Owned (stored in TupleMake)
        ],
        true,
        syn,
    )?;
    let (n_eq, _eq) = b.emit_prim(r0, PrimOp::Eq, &[p0[1], p0[1]], bool_f.clone(), syn)?;
    let (n_dead, v_dead) =
        b.emit_const(r0, ConstVal::Str("dead".to_owned()), str_f.clone(), syn)?;
    let (_, s1) = b.emit_const(r0, ConstVal::Str("s1".to_owned()), str_f.clone(), syn)?;
    let (n_t1, t1) = b.emit_prim(r0, PrimOp::TupleMake, &[s1], tup1_f.clone(), syn)?;
    let (n_call, c_out) = b.emit_apply(
        r0,
        ApplyTarget::Direct(fid_id),
        &[s1],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    let (n_t2, t2) = b.emit_prim(
        r0,
        PrimOp::TupleMake,
        &[c_out[0], p0[2]],
        tup2_f.clone(),
        syn,
    )?;
    b.set_region_results(r0, &[t1, t2])?;

    let m = b.finish();
    let base = plan_module_rc(&m)?;
    verify_rc_balance(&m, &base)?;

    // 1. Leak: drop removal.
    let mut p_leak = base.clone();
    p_leak
        .node_ops
        .get_mut(n_dead)
        .expect("n_dead")
        .post
        .clear();
    assert!(matches!(
        verify_rc_balance(&m, &p_leak),
        Err(RcPlanError::LeakedValue { value, .. }) if value == v_dead
    ));

    // 2. Double-free on owned local & dropping Borrowed param.
    let mut p_df = base.clone();
    p_df.node_ops
        .get_mut(n_dead)
        .expect("n_dead")
        .post
        .push(RcOp::Drop(v_dead));
    assert!(matches!(
        verify_rc_balance(&m, &p_df),
        Err(RcPlanError::DoubleFreeOrDropUnowned { value, .. }) if value == v_dead
    ));

    let mut p_drop_bor = base.clone();
    p_drop_bor
        .regions
        .get_mut(r0)
        .expect("r0")
        .entry_ops
        .push(RcOp::Drop(p0[1]));
    assert!(matches!(
        verify_rc_balance(&m, &p_drop_bor),
        Err(RcPlanError::DoubleFreeOrDropUnowned { value, .. }) if value == p0[1]
    ));

    // 3. Use-after-drop via Dup on dead value & Borrowed read of dropped owned value.
    let mut p_uad = base.clone();
    p_uad
        .node_ops
        .get_mut(n_dead)
        .expect("n_dead")
        .post
        .push(RcOp::Dup(v_dead));
    assert!(matches!(
        verify_rc_balance(&m, &p_uad),
        Err(RcPlanError::UseAfterDrop { value, .. }) if value == v_dead
    ));

    let mut p_uad_bor = base.clone();
    p_uad_bor
        .regions
        .get_mut(r0)
        .expect("r0")
        .entry_ops
        .push(RcOp::Drop(p0[2]));
    p_uad_bor.node_ops.get_mut(n_t2).expect("n_t2").input_modes[1] = OwnershipMode::Borrowed;
    assert!(matches!(
        verify_rc_balance(&m, &p_uad_bor),
        Err(RcPlanError::UseAfterDrop { value, .. }) if value == p0[2]
    ));

    // 4. OwnedUseWithoutOwnership: delete Dup(s1) before n_t1.
    let mut p_own = base.clone();
    p_own.node_ops.get_mut(n_t1).expect("n_t1").pre.clear();
    assert!(matches!(
        verify_rc_balance(&m, &p_own),
        Err(RcPlanError::OwnedUseWithoutOwnership { node, .. }) if node == n_call
    ));

    // 5. ReturnUnownedValue: flip r_id param to Borrowed without exit Dup.
    let mut p_ret = base.clone();
    p_ret.regions.get_mut(r_id).expect("r_id").param_modes[0] = OwnershipMode::Borrowed;
    assert!(matches!(
        verify_rc_balance(&m, &p_ret),
        Err(RcPlanError::ReturnUnownedValue { region, .. }) if region == r_id
    ));

    // 6. RcOpOnScalar & OOB ValueId.
    let mut p_sc = base.clone();
    p_sc.regions
        .get_mut(r0)
        .expect("r0")
        .entry_ops
        .push(RcOp::Dup(p0[0]));
    assert!(matches!(
        verify_rc_balance(&m, &p_sc),
        Err(RcPlanError::RcOpOnScalar { value, .. }) if value == p0[0]
    ));

    let mut p_oob = base.clone();
    p_oob
        .node_ops
        .get_mut(n_eq)
        .expect("n_eq")
        .pre
        .push(RcOp::Dup(ValueId(9999)));
    assert!(matches!(
        verify_rc_balance(&m, &p_oob),
        Err(RcPlanError::InvalidZir(_))
    ));

    // 7. MissingRegionPlan, MissingNodePlan, NodeOrderMismatch (missing + duplicate).
    let mut p_miss_r = base.clone();
    let _ = p_miss_r.regions.remove(RegionId(0));
    assert!(matches!(
        verify_rc_balance(&m, &p_miss_r),
        Err(RcPlanError::MissingRegionPlan { .. })
    ));

    let mut p_miss_n = base.clone();
    let _ = p_miss_n.node_ops.remove(n_eq);
    assert!(matches!(
        verify_rc_balance(&m, &p_miss_n),
        Err(RcPlanError::MissingNodePlan { .. })
    ));

    let mut p_order_short = base.clone();
    p_order_short
        .regions
        .get_mut(r0)
        .expect("r0")
        .node_order
        .pop();
    assert!(matches!(
        verify_rc_balance(&m, &p_order_short),
        Err(RcPlanError::NodeOrderMismatch { .. })
    ));

    let mut p_order_dup = base;
    let first = p_order_dup.regions.get(r0).expect("r0").node_order[0];
    p_order_dup
        .regions
        .get_mut(r0)
        .expect("r0")
        .node_order
        .push(first);
    assert!(matches!(
        verify_rc_balance(&m, &p_order_dup),
        Err(RcPlanError::NodeOrderMismatch { .. })
    ));
    Ok(())
}

#[test]
fn verify_rc_balance_rejects_mode_mismatches_and_invalid_reuses() -> TestRes {
    let mut interner = Interner::new();
    let f_id = interner.intern("id");
    let f_main = interner.intern("modes_and_reuse");
    let a_err = interner.intern("err");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let atom_any = EdgeFact::typed(ZirType::Atom(None));
    let tup1_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str]));
    let tup2_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Str],
        results: vec![ZirType::Str],
    });

    let mut b = ModuleBuilder::new();
    let (fid_id, r_id, p_id) =
        b.begin_function(f_id, &[ParamSpec::new(str_f.clone())], false, syn)?;
    b.set_region_results(r_id, &[p_id[0]])?;

    let (_, r0, p0) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(tup1_f.clone()),
        ],
        true,
        syn,
    )?;
    // Direct Apply, Lambda, Theta, ElseHandle, TupleMake(2) for reuse faults.
    let (n_call, call_o) = b.emit_apply(
        r0,
        ApplyTarget::Direct(fid_id),
        &[p0[1]],
        std::slice::from_ref(&str_f),
        syn,
    )?;

    let (r_lam, p_lam) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(str_f.clone()), ParamSpec::new(str_f.clone())],
    )?;
    b.set_region_results(r_lam, &[p_lam[0]])?;
    let (_, lam_v) = b.emit_lambda(r0, r_lam, 1, 1, &[call_o[0]], fn_f.clone(), syn)?;

    let (r_th, p_th) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(str_f.clone())])?;
    let (_, done) = b.emit_const(r_th, ConstVal::Bool(false), bool_f.clone(), syn)?;
    b.set_region_results(r_th, &[done, p_th[0]])?;
    let (_, s_th) = b.emit_const(r0, ConstVal::Str("loop".to_owned()), str_f.clone(), syn)?;
    let (_, th_o) = b.emit_theta(r0, r_th, &[s_th], std::slice::from_ref(&str_f), syn)?;

    let (r_eb, p_eb) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(str_f.clone())])?;
    b.set_region_results(r_eb, &[p_eb[0]])?;
    let (r_eh, _p_eh) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(atom_any.clone()),
            ParamSpec::new(str_f.clone()),
        ],
    )?;
    let (_, fb) = b.emit_const(r_eh, ConstVal::Str("fb".to_owned()), str_f.clone(), syn)?;
    b.set_region_results(r_eh, &[fb])?;
    let (_, eh_o) = b.emit_else_handle(
        r0,
        r_eb,
        &[ElseArm {
            atom: a_err,
            handler: r_eh,
        }],
        None,
        &[th_o[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;

    let (n_eq, _eq) = b.emit_prim(r0, PrimOp::Eq, &[eh_o[0], eh_o[0]], bool_f.clone(), syn)?;
    let (_, e0) = b.emit_prim(r0, PrimOp::TupleGet(0), &[p0[2]], str_f.clone(), syn)?;
    let (n_t2, t2) = b.emit_prim(r0, PrimOp::TupleMake, &[e0, eh_o[0]], tup2_f.clone(), syn)?;
    b.set_region_results(r0, &[lam_v, t2])?;

    let m = b.finish();
    let base = plan_module_rc(&m)?;
    verify_rc_balance(&m, &base)?;

    // ModeMismatch: Direct Apply caller vs callee.
    let mut p_mm = base.clone();
    p_mm.node_ops.get_mut(n_call).expect("n_call").input_modes[0] = OwnershipMode::Borrowed;
    p_mm.node_ops
        .get_mut(n_call)
        .expect("n_call")
        .post
        .push(RcOp::Drop(p0[1]));
    assert!(matches!(
        verify_rc_balance(&m, &p_mm),
        Err(RcPlanError::ModeMismatch { node, .. }) if node == n_call
    ));

    // ModeMismatch: Lambda captured env param marked Owned instead of Borrowed.
    let mut p_lam_env = base.clone();
    p_lam_env.regions.get_mut(r_lam).expect("r_lam").param_modes[1] = OwnershipMode::Owned;
    p_lam_env
        .regions
        .get_mut(r_lam)
        .expect("r_lam")
        .entry_ops
        .push(RcOp::Drop(p_lam[1]));
    assert!(matches!(
        verify_rc_balance(&m, &p_lam_env),
        Err(RcPlanError::ModeMismatch { region, .. }) if region == r_lam
    ));

    // ModeMismatch: Lambda call param marked Borrowed instead of Owned.
    let mut p_lam_arg = base.clone();
    p_lam_arg.regions.get_mut(r_lam).expect("r_lam").param_modes[0] = OwnershipMode::Borrowed;
    p_lam_arg
        .regions
        .get_mut(r_lam)
        .expect("r_lam")
        .exit_ops
        .push(RcOp::Dup(p_lam[0]));
    assert!(matches!(
        verify_rc_balance(&m, &p_lam_arg),
        Err(RcPlanError::ModeMismatch { region, .. }) if region == r_lam
    ));

    // ModeMismatch: Theta loop-carried param marked Borrowed.
    let mut p_th_mm = base.clone();
    p_th_mm.regions.get_mut(r_th).expect("r_th").param_modes[0] = OwnershipMode::Borrowed;
    p_th_mm
        .regions
        .get_mut(r_th)
        .expect("r_th")
        .exit_ops
        .push(RcOp::Dup(p_th[0]));
    assert!(matches!(
        verify_rc_balance(&m, &p_th_mm),
        Err(RcPlanError::ModeMismatch { region, .. }) if region == r_th
    ));

    // ModeMismatch: ElseHandler caught atom param marked Borrowed.
    let mut p_eh_mm = base.clone();
    p_eh_mm.regions.get_mut(r_eh).expect("r_eh").param_modes[0] = OwnershipMode::Borrowed;
    p_eh_mm
        .regions
        .get_mut(r_eh)
        .expect("r_eh")
        .entry_ops
        .remove(0);
    assert!(matches!(
        verify_rc_balance(&m, &p_eh_mm),
        Err(RcPlanError::ModeMismatch { region, .. }) if region == r_eh
    ));

    // ModeMismatch: TupleMake input marked Borrowed.
    let mut p_tup_mm = base.clone();
    p_tup_mm.node_ops.get_mut(n_t2).expect("n_t2").input_modes[0] = OwnershipMode::Borrowed;
    p_tup_mm
        .node_ops
        .get_mut(n_t2)
        .expect("n_t2")
        .post
        .push(RcOp::Drop(e0));
    assert!(matches!(
        verify_rc_balance(&m, &p_tup_mm),
        Err(RcPlanError::ModeMismatch { node, .. }) if node == n_t2
    ));

    // InvalidReuse: post_ops, wrong target_node, non-alloc target, incompatible layout, aliasing input.
    let mut p_r_post = base.clone();
    p_r_post
        .node_ops
        .get_mut(n_t2)
        .expect("n_t2")
        .post
        .push(RcOp::TryReuse {
            from: p0[2],
            target_node: n_t2,
        });
    assert!(matches!(
        verify_rc_balance(&m, &p_r_post),
        Err(RcPlanError::InvalidReuse { .. })
    ));

    let mut p_r_wrong = base.clone();
    p_r_wrong
        .node_ops
        .get_mut(n_t2)
        .expect("n_t2")
        .pre
        .push(RcOp::TryReuse {
            from: p0[2],
            target_node: n_eq,
        });
    assert!(matches!(
        verify_rc_balance(&m, &p_r_wrong),
        Err(RcPlanError::InvalidReuse { .. })
    ));

    let mut p_r_nonalloc = base.clone();
    p_r_nonalloc
        .node_ops
        .get_mut(n_eq)
        .expect("n_eq")
        .pre
        .push(RcOp::TryReuse {
            from: p0[2],
            target_node: n_eq,
        });
    assert!(matches!(
        verify_rc_balance(&m, &p_r_nonalloc),
        Err(RcPlanError::InvalidReuse { .. })
    ));

    let mut p_r_incompat = base.clone();
    // p0[2] is Tuple(1), n_t2 is Tuple(2): incompatible layouts!
    p_r_incompat
        .node_ops
        .get_mut(n_t2)
        .expect("n_t2")
        .pre
        .push(RcOp::TryReuse {
            from: p0[2],
            target_node: n_t2,
        });
    assert!(matches!(
        verify_rc_balance(&m, &p_r_incompat),
        Err(RcPlanError::InvalidReuse { .. })
    ));

    let mut p_r_alias = base;
    p_r_alias
        .node_ops
        .get_mut(n_t2)
        .expect("n_t2")
        .pre
        .push(RcOp::TryReuse {
            from: eh_o[0],
            target_node: n_t2,
        });
    assert!(matches!(
        verify_rc_balance(&m, &p_r_alias),
        Err(RcPlanError::InvalidReuse { .. })
    ));
    Ok(())
}
