//! Tests for minimal free-variable closure captures, out-of-order topological
//! scheduling, and direct lexical outer-region captures.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval,
    ModuleBuilder, NodeId, NodeKind, OwnershipMode, ParamSpec, PrimOp, RcOp, RcPlanError, RegionId,
    RegionKind, ZirError, ZirType, analyze_liveness, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_int_fact(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn minimal_free_variable_closure_capture_leaves_siblings_uncaptured() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("closure_captures");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let u8_f = bounded_int_fact(0, 255);
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Str],
        results: vec![ZirType::Tuple(vec![ZirType::Str, ZirType::Str])],
    });

    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f_main, &[], true, syn)?;

    // Local bindings {a, b, c, scalar_k}: closures capture ONLY {a, scalar_k}, never {b, c}!
    let (_, a) = b.emit_const(r0, ConstVal::Str("a".to_owned()), str_f.clone(), syn)?;
    let (_, b_val) = b.emit_const(r0, ConstVal::Str("b".to_owned()), str_f.clone(), syn)?;
    let (n_c, c_val) = b.emit_const(r0, ConstVal::Str("c".to_owned()), str_f.clone(), syn)?;
    let (_, scalar_k) = b.emit_const(r0, ConstVal::Int(Int::from(7)), u8_f.clone(), syn)?;

    // b_val is borrowed once by Eq then dropped; c_val is unused and dropped at n_c.
    let (n_eq_b, _eq) = b.emit_prim(
        r0,
        PrimOp::Eq,
        &[b_val, b_val],
        EdgeFact::typed(ZirType::Bool),
        syn,
    )?;

    // Closure 1 captures {a, scalar_k} while `a` stays live for Closure 2 -> Dup(a), 0 RC for scalar_k!
    let (r_lam1, p_lam1) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(str_f.clone()), // call arg (Owned)
            ParamSpec::new(str_f.clone()), // captured `a` (Borrowed from closure)
            ParamSpec::new(u8_f.clone()),  // captured `scalar_k` (UnboxedScalar)
        ],
    )?;
    let (n_pair1, v_pair1) = b.emit_prim(
        r_lam1,
        PrimOp::TupleMake,
        &[p_lam1[0], p_lam1[1]],
        tup_f.clone(),
        syn,
    )?;
    b.set_region_results(r_lam1, &[v_pair1])?;
    let (n_lam1, clos1) = b.emit_lambda(r0, r_lam1, 1, 1, &[a, scalar_k], fn_f.clone(), syn)?;

    // Closure 2 captures ONLY {a} as `a`'s last use -> pure move (0 Dup(a))!
    let (r_lam2, p_lam2) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(str_f.clone()), // call arg
            ParamSpec::new(str_f.clone()), // captured `a`
        ],
    )?;
    let (_, v_pair2) = b.emit_prim(
        r_lam2,
        PrimOp::TupleMake,
        &[p_lam2[0], p_lam2[1]],
        tup_f.clone(),
        syn,
    )?;
    b.set_region_results(r_lam2, &[v_pair2])?;
    let (n_lam2, clos2) = b.emit_lambda(r0, r_lam2, 1, 1, &[a], fn_f.clone(), syn)?;

    // Call clos1 TWICE via Apply(Indirect): clos1 is Borrowed on both calls, dropped after 2nd!
    let (_, arg1) = b.emit_const(r0, ConstVal::Str("x".to_owned()), str_f.clone(), syn)?;
    let (_, arg2) = b.emit_const(r0, ConstVal::Str("y".to_owned()), str_f.clone(), syn)?;
    let (_, arg3) = b.emit_const(r0, ConstVal::Str("z".to_owned()), str_f.clone(), syn)?;
    let (n_call1, o1) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[clos1, arg1],
        std::slice::from_ref(&tup_f),
        syn,
    )?;
    let (n_call2, o2) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[clos1, arg2],
        std::slice::from_ref(&tup_f),
        syn,
    )?;
    let (n_call3, o3) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[clos2, arg3],
        std::slice::from_ref(&tup_f),
        syn,
    )?;
    b.set_region_results(r0, &[o1[0], o2[0], o3[0]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;

    assert_eq!(
        plan.node(n_c).map(|n| &n.post[..]),
        Some(&[RcOp::Drop(c_val)][..])
    );
    assert_eq!(
        plan.node(n_eq_b).map(|n| &n.post[..]),
        Some(&[RcOp::Drop(b_val)][..])
    );
    assert_eq!(
        plan.node(n_lam1).map(|n| &n.pre[..]),
        Some(&[RcOp::Dup(a)][..])
    );
    assert_eq!(
        plan.node(n_lam1).map(|n| &n.input_modes[..]),
        Some(&[OwnershipMode::Owned, OwnershipMode::Borrowed][..])
    );
    assert_eq!(
        plan.region(r_lam1).map(|r| &r.param_modes[..]),
        Some(
            &[
                OwnershipMode::Owned,
                OwnershipMode::Borrowed,
                OwnershipMode::Borrowed
            ][..]
        )
    );
    assert_eq!(
        plan.node(n_pair1).map(|n| &n.pre[..]),
        Some(&[RcOp::Dup(p_lam1[1])][..])
    );
    assert!(plan.node(n_lam2).is_some_and(|n| n.pre.is_empty()));
    assert!(
        plan.node(n_call1)
            .is_some_and(|n| n.pre.is_empty() && n.post.is_empty())
    );
    assert_eq!(
        plan.node(n_call2).map(|n| &n.post[..]),
        Some(&[RcOp::Drop(clos1)][..])
    );
    assert_eq!(
        plan.node(n_call3).map(|n| &n.post[..]),
        Some(&[RcOp::Drop(clos2)][..])
    );
    Ok(())
}

#[test]
fn else_handle_unique_container_propagation_entry_reuse_and_liveness_edges() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("else_unique_reuse");
    let a_err = interner.intern("err");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr2_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let atom_any = EdgeFact::typed(ZirType::Atom(None));

    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f_main, &[], true, syn)?;
    // Secondary root function (exercises multi-root discovery & direct liveness error tests).
    let (_, r_orphan, p_orphan) = b.begin_function(
        interner.intern("rc_helper"),
        &[ParamSpec::new(str_f.clone())],
        false,
        syn,
    )?;
    let (_, v_un) = b.emit_const(r_orphan, ConstVal::Str("un".to_owned()), str_f.clone(), syn)?;
    b.set_region_results(r_orphan, &[p_orphan[0]])?;

    // Build Unique ArrayMake(2) and forward into Gamma (arms mutually exclusive -> entry TryReuse!)
    // plus ElseHandle where every arm yields a fresh Unique ArrayMake(2).
    let (_, cond_b) = b.emit_const(r0, ConstVal::Bool(true), bool_f.clone(), syn)?;
    let (_, s0) = b.emit_const(r0, ConstVal::Str("x".to_owned()), str_f.clone(), syn)?;
    let (_, s1) = b.emit_const(r0, ConstVal::Str("y".to_owned()), str_f.clone(), syn)?;
    let (_, a_in) = b.emit_prim(r0, PrimOp::ArrayMake, &[s0, s1], arr2_f.clone(), syn)?;

    let (gb0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr2_f.clone())])?;
    b.set_region_results(gb0, &[gp0[0]])?;
    // Gamma arm 1 ignores gp1[0] (dropped at entry_ops!) and immediately allocates ArrayMake(2) -> Entry TryReuse!
    let (gb1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr2_f.clone())])?;
    let (_, h0) = b.emit_const(gb1, ConstVal::Str("h0".to_owned()), str_f.clone(), syn)?;
    let (_, h1) = b.emit_const(gb1, ConstVal::Str("h1".to_owned()), str_f.clone(), syn)?;
    let (n_h_arr, v_h_arr) = b.emit_prim(gb1, PrimOp::ArrayMake, &[h0, h1], arr2_f.clone(), syn)?;
    b.set_region_results(gb1, &[v_h_arr])?;
    let (_, g_arr) = b.emit_gamma(
        r0,
        cond_b,
        &[a_in],
        &[gb0, gb1],
        std::slice::from_ref(&arr2_f),
        syn,
    )?;

    // ElseHandle where body, arm, and default_arm all return freshly allocated Unique arrays.
    let (eb, _ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr2_f.clone())])?;
    let (_, eb0) = b.emit_const(eb, ConstVal::Str("eb0".to_owned()), str_f.clone(), syn)?;
    let (_, eb1) = b.emit_const(eb, ConstVal::Str("eb1".to_owned()), str_f.clone(), syn)?;
    let (_, eb_arr) = b.emit_prim(eb, PrimOp::ArrayMake, &[eb0, eb1], arr2_f.clone(), syn)?;
    b.set_region_results(eb, &[eb_arr])?;
    let (eh1, _ehp1) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(atom_any.clone()),
            ParamSpec::new(arr2_f.clone()),
        ],
    )?;
    let (_, e1a) = b.emit_const(eh1, ConstVal::Str("e1a".to_owned()), str_f.clone(), syn)?;
    let (_, e1b) = b.emit_const(eh1, ConstVal::Str("e1b".to_owned()), str_f.clone(), syn)?;
    let (_, e1_arr) = b.emit_prim(eh1, PrimOp::ArrayMake, &[e1a, e1b], arr2_f.clone(), syn)?;
    b.set_region_results(eh1, &[e1_arr])?;
    let (eh_def, _ehpd) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(atom_any.clone()),
            ParamSpec::new(arr2_f.clone()),
        ],
    )?;
    let (_, eda) = b.emit_const(eh_def, ConstVal::Str("eda".to_owned()), str_f.clone(), syn)?;
    let (_, edb) = b.emit_const(eh_def, ConstVal::Str("edb".to_owned()), str_f.clone(), syn)?;
    let (_, ed_arr) = b.emit_prim(eh_def, PrimOp::ArrayMake, &[eda, edb], arr2_f.clone(), syn)?;
    b.set_region_results(eh_def, &[ed_arr])?;

    let (_, eh_out) = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: a_err,
            handler: eh1,
        }],
        Some(eh_def),
        &[g_arr[0]],
        std::slice::from_ref(&arr2_f),
        syn,
    )?;

    // Multi-drop post_ops compaction: Eq borrows both `str_keep` (no layout) and `arr_dead` (Array(2)),
    // then ArrayMake(2) reuses ONLY `arr_dead` while keeping `Drop(str_keep)` in Eq's post_ops!
    let (_, str_keep) = b.emit_const(r0, ConstVal::Str("keep".to_owned()), str_f.clone(), syn)?;
    let (_, a_el0) = b.emit_const(r0, ConstVal::Str("e0".to_owned()), str_f.clone(), syn)?;
    let (_, a_el1) = b.emit_const(r0, ConstVal::Str("e1".to_owned()), str_f.clone(), syn)?;
    let (_, arr_dead) = b.emit_prim(r0, PrimOp::ArrayMake, &[a_el0, a_el1], arr2_f.clone(), syn)?;
    let (n_eq, _eq) = b.emit_prim(r0, PrimOp::Eq, &[str_keep, arr_dead], bool_f, syn)?;
    let (_, r_el0) = b.emit_const(r0, ConstVal::Str("r0".to_owned()), str_f.clone(), syn)?;
    let (_, r_el1) = b.emit_const(r0, ConstVal::Str("r1".to_owned()), str_f.clone(), syn)?;
    let (n_reused, arr_reused) =
        b.emit_prim(r0, PrimOp::ArrayMake, &[r_el0, r_el1], arr2_f.clone(), syn)?;
    b.set_region_results(r0, &[eh_out[0], arr_reused])?;

    let m = b.finish();
    let live = analyze_liveness(&m)?;
    assert!(!live.is_live_after(v_un, 0));

    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert_eq!(plan.alias(eh_out[0]), AliasClass::Unique);
    assert_eq!(
        plan.node(n_h_arr).map(|n| &n.pre[..]),
        Some(
            &[RcOp::TryReuse {
                from: gp1[0],
                target_node: n_h_arr,
            }][..]
        )
    );
    assert_eq!(
        plan.node(n_eq).map(|n| &n.post[..]),
        Some(&[RcOp::Drop(str_keep)][..])
    );
    assert_eq!(
        plan.node(n_reused).map(|n| &n.pre[..]),
        Some(
            &[RcOp::TryReuse {
                from: arr_dead,
                target_node: n_reused,
            }][..]
        )
    );

    // Direct analyze_liveness error checks: ValueCycle and RegionOutOfBounds.
    let mut cyc_m = m.clone();
    let n0_id = cyc_m.regions.get(r_orphan).expect("orphan").nodes[0];
    let n0_out = cyc_m.node_outputs(n0_id).expect("out")[0];
    cyc_m.value_pool.push(n0_out);
    let last_idx = u32::try_from(cyc_m.value_pool.len() - 1).expect("u32");
    cyc_m.nodes.get_mut(n0_id).expect("n0").inputs = zed_zir::IdSpan::new(last_idx, 1);
    assert!(matches!(
        analyze_liveness(&cyc_m),
        Err(ZirError::ValueCycle { .. })
    ));

    let mut oob_r = m;
    oob_r.nodes.get_mut(n0_id).expect("n0").kind = NodeKind::Theta {
        body: RegionId(999),
    };
    assert!(matches!(
        analyze_liveness(&oob_r),
        Err(ZirError::RegionOutOfBounds { .. })
    ));
    Ok(())
}

#[test]
fn verify_rc_balance_catches_load_param_outer_capture_and_extra_reuse_faults() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("extra_faults");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let tup1_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str]));

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(tup1_f.clone()),
        ],
        true,
        syn,
    )?;
    let (n_lp, v_lp) = b.emit_load_param(r0, 1, str_f.clone(), syn)?;
    let (_, s_out) = b.emit_const(r0, ConstVal::Str("outer".to_owned()), str_f.clone(), syn)?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br0, &[s_out])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, s_alt) = b.emit_const(br1, ConstVal::Str("alt".to_owned()), str_f.clone(), syn)?;
    b.set_region_results(br1, &[s_alt])?;
    let (n_gam, g_out) = b.emit_gamma(
        r0,
        p0[0],
        &[],
        &[br0, br1],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    let (n_t1, t1) = b.emit_prim(r0, PrimOp::TupleMake, &[p0[1]], tup1_f.clone(), syn)?;
    let (n_t2, t2) = b.emit_prim(r0, PrimOp::TupleMake, &[g_out[0]], tup1_f.clone(), syn)?;
    b.set_region_results(r0, &[v_lp, t1, t2, p0[2]])?;

    let m = b.finish();
    let base = plan_module_rc(&m)?;
    verify_rc_balance(&m, &base)?;

    // 1. param_modes truncated -> MissingRegionPlan.
    let mut p_pm = base.clone();
    p_pm.regions.get_mut(r0).expect("r0").param_modes.pop();
    assert!(matches!(
        verify_rc_balance(&m, &p_pm),
        Err(RcPlanError::MissingRegionPlan { .. })
    ));

    // 2. node_order contains an extra foreign node -> NodeOrderMismatch.
    let mut p_extra = base.clone();
    p_extra
        .regions
        .get_mut(br0)
        .expect("br0")
        .node_order
        .push(NodeId(0));
    assert!(matches!(
        verify_rc_balance(&m, &p_extra),
        Err(RcPlanError::NodeOrderMismatch { .. })
    ));

    // 3. input_modes length mismatch -> MissingNodePlan.
    let mut p_im = base.clone();
    p_im.node_ops
        .get_mut(n_t1)
        .expect("n_t1")
        .input_modes
        .clear();
    assert!(matches!(
        verify_rc_balance(&m, &p_im),
        Err(RcPlanError::MissingNodePlan { .. })
    ));

    // 4. LoadParam missing required Dup / ownership credit -> OwnedUseWithoutOwnership.
    let mut p_lp = base.clone();
    p_lp.node_ops.get_mut(n_lp).expect("n_lp").pre = vec![RcOp::Drop(p0[1])];
    assert!(matches!(
        verify_rc_balance(&m, &p_lp),
        Err(RcPlanError::OwnedUseWithoutOwnership { value, .. }) if value == p0[1]
    ));

    // 5. Outer capture dropped before Gamma -> UseAfterDrop.
    let mut p_oc = base.clone();
    p_oc.node_ops
        .get_mut(n_gam)
        .expect("n_gam")
        .pre
        .push(RcOp::Drop(s_out));
    assert!(matches!(
        verify_rc_balance(&m, &p_oc),
        Err(RcPlanError::UseAfterDrop { value, .. }) if value == s_out
    ));

    // 6. Duplicate TryReuse on same node -> InvalidReuse.
    let mut p_dup_r = base.clone();
    p_dup_r
        .node_ops
        .get_mut(n_t2)
        .expect("n_t2")
        .pre
        .push(RcOp::TryReuse {
            from: p0[2],
            target_node: n_t2,
        });
    p_dup_r
        .node_ops
        .get_mut(n_t2)
        .expect("n_t2")
        .pre
        .push(RcOp::TryReuse {
            from: p0[2],
            target_node: n_t2,
        });
    assert!(matches!(
        verify_rc_balance(&m, &p_dup_r),
        Err(RcPlanError::InvalidReuse { .. })
    ));

    // 7. TryReuse from value with unknown reuse layout (Str) -> InvalidReuse.
    let mut p_unk_l = base.clone();
    p_unk_l
        .node_ops
        .get_mut(n_t2)
        .expect("n_t2")
        .pre
        .push(RcOp::TryReuse {
            from: v_lp,
            target_node: n_t2,
        });
    assert!(matches!(
        verify_rc_balance(&m, &p_unk_l),
        Err(RcPlanError::InvalidReuse { .. })
    ));

    // 8. TryReuse on already-dropped tuple -> DoubleFreeOrDropUnowned.
    let mut p_df_r = base;
    p_df_r
        .regions
        .get_mut(r0)
        .expect("r0")
        .entry_ops
        .push(RcOp::Drop(p0[2]));
    p_df_r
        .node_ops
        .get_mut(n_t2)
        .expect("n_t2")
        .pre
        .push(RcOp::TryReuse {
            from: p0[2],
            target_node: n_t2,
        });
    assert!(matches!(
        verify_rc_balance(&m, &p_df_r),
        Err(RcPlanError::DoubleFreeOrDropUnowned { value, .. }) if value == p0[2]
    ));
    Ok(())
}
