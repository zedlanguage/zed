//! Functional, precision, and interprocedural SCC tests for static share
//! analysis (`R3-04/share-ana`).

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, NodeId,
    ParamSpec, PortOp, PrimOp, PromoteKind, RcKind, RegionId, RegionKind, ShareError, ShareMode,
    ShareRoots, ValueId, ValueRepr, ZirModule, ZirType, analyze_share, verify_share_plan,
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

#[test]
fn lattice_rc_kind_and_roots_validation() {
    assert_eq!(ShareMode::default(), ShareMode::Local);
    assert!(ShareMode::Local.is_local());
    assert!(!ShareMode::Local.is_shared());
    assert!(ShareMode::MaybeShared.is_shared());
    assert!(!ShareMode::MaybeShared.is_local());
    assert_eq!(ShareMode::Local.join(ShareMode::Local), ShareMode::Local);
    assert_eq!(
        ShareMode::Local.join(ShareMode::MaybeShared),
        ShareMode::MaybeShared
    );
    assert_eq!(
        ShareMode::MaybeShared.join(ShareMode::Local),
        ShareMode::MaybeShared
    );
    assert_eq!(
        ShareMode::MaybeShared.join(ShareMode::MaybeShared),
        ShareMode::MaybeShared
    );

    for mode in [ShareMode::Local, ShareMode::MaybeShared] {
        assert_eq!(
            RcKind::from_repr_and_mode(ValueRepr::UnboxedScalar, mode),
            RcKind::None
        );
    }
    for repr in [ValueRepr::HeapRc, ValueRepr::Mixed] {
        assert_eq!(
            RcKind::from_repr_and_mode(repr, ShareMode::Local),
            RcKind::NonAtomic
        );
        assert_eq!(
            RcKind::from_repr_and_mode(repr, ShareMode::MaybeShared),
            RcKind::Atomic
        );
    }

    let empty = ZirModule::new();
    assert!(matches!(
        ShareRoots::new()
            .with_parallel_region(RegionId(0))
            .validate(&empty),
        Err(ShareError::InvalidRoot {
            kind: "parallel_region",
            ..
        })
    ));
    assert!(matches!(
        ShareRoots::new()
            .with_parallel_node(NodeId(0))
            .validate(&empty),
        Err(ShareError::InvalidRoot {
            kind: "parallel_node",
            ..
        })
    ));
    assert!(matches!(
        ShareRoots::new()
            .with_parallel_func(FuncId(0))
            .validate(&empty),
        Err(ShareError::InvalidRoot {
            kind: "parallel_func",
            ..
        })
    ));
    assert!(matches!(
        ShareRoots::new()
            .with_shared_value(ValueId(0))
            .validate(&empty),
        Err(ShareError::InvalidRoot {
            kind: "shared_value",
            ..
        })
    ));
}

#[test]
fn sequential_module_stays_fully_local_and_non_atomic() -> Result<(), ShareError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Str));
    let tup_ty = ZirType::Tuple(vec![arr_ty.clone(), ZirType::Str]);
    let port = interner.intern("stdio");
    let st_f = f(ZirType::State(port));

    let (fid, r, p) = b
        .begin_function(
            interner.intern("seq_main"),
            &[
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(st_f.clone()),
            ],
            true,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(fid);
    let (_, s0) = b
        .emit_load_param(r, 0, f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, arr) = b
        .emit_prim(r, PrimOp::ArrayMake, &[s0], f(arr_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, tup) = b
        .emit_prim(r, PrimOp::TupleMake, &[arr, p[0]], f(tup_ty), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, proj) = b
        .emit_prim(r, PrimOp::TupleGet(0), &[tup], f(arr_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, pred) = b
        .emit_const(r, ConstVal::Bool(true), f(ZirType::Bool), sp)
        .map_err(ShareError::InvalidZir)?;

    let (lb, lbp) = b
        .create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(f(arr_ty.clone())),
            ],
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, pushed) = b
        .emit_prim(
            lb,
            PrimOp::ArrayPush,
            &[lbp[1], lbp[0]],
            f(arr_ty.clone()),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(lb, &[pushed])
        .map_err(ShareError::InvalidZir)?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Str],
        results: vec![arr_ty.clone()],
    };
    let (_, lam) = b
        .emit_lambda(r, lb, 1, 1, &[proj], f(fn_ty), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, app_out) = b
        .emit_apply(
            r,
            ApplyTarget::Indirect,
            &[lam, p[0]],
            &[f(arr_ty.clone())],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, st_out) = b
        .emit_port_call(
            r,
            port,
            PortOp::Push,
            &[p[1], app_out[0]],
            std::slice::from_ref(&st_f),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r, &[pred, st_out[0]])
        .map_err(ShareError::InvalidZir)?;
    let _ = b
        .emit_return(r, &[pred, st_out[0]], sp)
        .map_err(ShareError::InvalidZir)?;

    let module = b.finish();
    let roots = ShareRoots::new().with_ports_share(false);
    let plan = analyze_share(&module, &roots)?;
    verify_share_plan(&module, &roots, &plan)?;
    assert!(plan.promote_to_atomic.is_empty());
    let stats = plan.stats(&module);
    assert_eq!(stats.shared_heap_values, 0);
    assert!(stats.local_heap_values >= 6);
    assert!(stats.scalar_values >= 2);
    assert_eq!(plan.rc_kind(&module, pred), RcKind::None);
    assert_eq!(plan.rc_kind(&module, arr), RcKind::NonAtomic);
    assert_eq!(plan.rc_kind(&module, lam), RcKind::NonAtomic);
    assert!(!plan.is_region_parallel(r));
    Ok(())
}

#[test]
fn parallel_worker_keeps_private_scratch_local_while_promoting_crossings() -> Result<(), ShareError>
{
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_str = ZirType::Array(Box::new(ZirType::Str));

    // Worker function (parallel entrypoint): takes shared `table` + scalar `idx`,
    // reads `elem` (shared!), allocates private `scratch` (stays Local!), returns `elem` (shared!).
    let (worker_fid, wr, wp) = b
        .begin_function(
            interner.intern("worker"),
            &[ParamSpec::new(f(arr_str.clone())), ParamSpec::new(f_i64())],
            false,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, elem) = b
        .emit_prim(wr, PrimOp::ArrayGet, &[wp[0], wp[1]], f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, tmp_s) = b
        .emit_const(wr, ConstVal::Str("scratch".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, scratch) = b
        .emit_prim(wr, PrimOp::ArrayMake, &[tmp_s], f(arr_str.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, scratch_len) = b
        .emit_prim(wr, PrimOp::ArrayLen, &[scratch], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(wr, &[elem, scratch_len])
        .map_err(ShareError::InvalidZir)?;

    // Sequential helper called inside a parallel Theta with worker-private data.
    let (len_fid, lr, lp) = b
        .begin_function(
            interner.intern("helper_len"),
            &[ParamSpec::new(f(arr_str.clone()))],
            false,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, hl) = b
        .emit_prim(lr, PrimOp::ArrayLen, &[lp[0]], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(lr, &[hl])
        .map_err(ShareError::InvalidZir)?;

    // Main builds `table` & `broadcast`, calls `worker(table, idx)`, and runs a
    // parallel `Theta` that directly captures `broadcast` from `main`.
    let (main_fid, mr, _) = b
        .begin_function(interner.intern("main"), &[], true, sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(main_fid);
    let (_, s_a) = b
        .emit_const(mr, ConstVal::Str("a".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, s_b) = b
        .emit_const(mr, ConstVal::Str("b".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, table) = b
        .emit_prim(mr, PrimOp::ArrayMake, &[s_a], f(arr_str.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, broadcast) = b
        .emit_prim(mr, PrimOp::ArrayMake, &[s_b], f(arr_str.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, idx) = b
        .emit_const(mr, ConstVal::Int(Int::zero()), f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (call_nid, w_out) = b
        .emit_apply(
            mr,
            ApplyTarget::Direct(worker_fid),
            &[table, idx],
            &[f(ZirType::Str), f_i64()],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;

    let (tb, tbp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_i64())])
        .map_err(ShareError::InvalidZir)?;
    let (outer_use_nid, _) = b
        .emit_prim(
            tb,
            PrimOp::ArrayGet,
            &[broadcast, tbp[0]],
            f(ZirType::Str),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, p_str) = b
        .emit_const(tb, ConstVal::Str("priv".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, p_arr) = b
        .emit_prim(tb, PrimOp::ArrayMake, &[p_str], f(arr_str.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, h_out) = b
        .emit_apply(tb, ApplyTarget::Direct(len_fid), &[p_arr], &[f_i64()], sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, cont) = b
        .emit_const(tb, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(tb, &[cont, h_out[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, t_out) = b
        .emit_theta(mr, tb, &[idx], &[f_i64()], sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(mr, &[w_out[0], t_out[0]])
        .map_err(ShareError::InvalidZir)?;

    let module = b.finish();
    let roots = ShareRoots::new()
        .with_parallel_func(worker_fid)
        .with_parallel_region(tb);
    let plan = analyze_share(&module, &roots)?;
    verify_share_plan(&module, &roots, &plan)?;

    // Shared values get Atomic RC; unboxed scalars get None; worker-private scratch stays NonAtomic!
    assert_eq!(plan.rc_kind(&module, table), RcKind::Atomic);
    assert_eq!(plan.rc_kind(&module, s_a), RcKind::Atomic);
    assert_eq!(plan.rc_kind(&module, elem), RcKind::Atomic);
    assert_eq!(plan.rc_kind(&module, broadcast), RcKind::Atomic);
    assert_eq!(plan.rc_kind(&module, s_b), RcKind::Atomic);
    assert_eq!(plan.rc_kind(&module, idx), RcKind::None);
    assert_eq!(plan.rc_kind(&module, scratch), RcKind::NonAtomic);
    assert_eq!(plan.rc_kind(&module, tmp_s), RcKind::NonAtomic);
    assert_eq!(plan.rc_kind(&module, p_arr), RcKind::NonAtomic);
    assert_eq!(plan.rc_kind(&module, lp[0]), RcKind::NonAtomic);
    assert!(
        plan.func_summary(len_fid)
            .is_some_and(|s| s.may_run_in_parallel)
    );
    assert!(
        plan.promote_sites_for_node(call_nid)
            .iter()
            .any(|s| s.value == table && s.kind == PromoteKind::ParallelFuncArg)
    );
    assert!(
        plan.promote_sites_for_node(outer_use_nid)
            .iter()
            .any(|s| s.value == broadcast && s.kind == PromoteKind::ParallelRegionEntry)
    );
    // Scalar `idx` must never produce a promote site.
    assert!(plan.promote_to_atomic.iter().all(|s| s.value != idx));
    Ok(())
}

#[test]
fn verifier_rejects_theta_gamma_and_port_sync_push_mismatches() -> Result<(), ShareError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let port = interner.intern("p_chk");
    let st_f = f(ZirType::State(port));

    let (fid, r, p) = b
        .begin_function(
            interner.intern("ctrl_ports_chk"),
            &[
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(st_f.clone()),
            ],
            true,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(fid);
    let (_, pred) = b
        .emit_const(r, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(ShareError::InvalidZir)?;
    let (g0, gp0) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(g0, &[gp0[0]])
        .map_err(ShareError::InvalidZir)?;
    let (g1, gp1) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(g1, &[gp1[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, g_out) = b
        .emit_gamma(r, pred, &[p[0]], &[g0, g1], &[f(ZirType::Str)], sp)
        .map_err(ShareError::InvalidZir)?;
    let (tb, tbp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    let (_, t_next) = b
        .emit_const(tb, ConstVal::Str("next".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, c) = b
        .emit_const(tb, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(tb, &[c, t_next])
        .map_err(ShareError::InvalidZir)?;
    let (_, t_out) = b
        .emit_theta(r, tb, &[g_out[0]], &[f(ZirType::Str)], sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, push_st) = b
        .emit_port_call(
            r,
            port,
            PortOp::Push,
            &[p[2], t_out[0]],
            std::slice::from_ref(&st_f),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, sync_outs) = b
        .emit_port_call(
            r,
            port,
            PortOp::Sync,
            &[push_st[0], p[1]],
            &[st_f, f(ZirType::Str)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r, &[sync_outs[1]])
        .map_err(ShareError::InvalidZir)?;

    let module = b.finish();
    let roots = ShareRoots::new();
    let plan = analyze_share(&module, &roots)?;
    verify_share_plan(&module, &roots, &plan)?;

    // Test every individual mismatch cleanly without earlier checks masking it.
    let mut bad_gp = plan.clone();
    bad_gp.value_modes.insert(gp0[0], ShareMode::Local);
    bad_gp.digest = bad_gp.compute_digest();
    assert!(matches!(
        verify_share_plan(&module, &roots, &bad_gp),
        Err(ShareError::ControlFlowShareMismatch { .. })
    ));

    for v in [tbp[0], t_next, t_out[0]] {
        let mut bad_t = plan.clone();
        bad_t.value_modes.insert(v, ShareMode::Local);
        bad_t.digest = bad_t.compute_digest();
        assert!(matches!(
            verify_share_plan(&module, &roots, &bad_t),
            Err(ShareError::ControlFlowShareMismatch { .. })
        ));
    }

    // Downgrade entire chain into Push so Push itself fails `UnpromotedEscape`.
    let mut bad_push = plan.clone();
    for v in [p[0], gp0[0], gp1[0], g_out[0], tbp[0], t_next, t_out[0]] {
        bad_push.value_modes.insert(v, ShareMode::Local);
    }
    bad_push.digest = bad_push.compute_digest();
    assert!(matches!(
        verify_share_plan(&module, &roots, &bad_push),
        Err(ShareError::UnpromotedEscape { .. })
    ));

    // Downgrade Sync arg and Sync result individually.
    for v in [p[1], sync_outs[1]] {
        let mut bad_sync = plan.clone();
        bad_sync.value_modes.insert(v, ShareMode::Local);
        bad_sync.digest = bad_sync.compute_digest();
        assert!(matches!(
            verify_share_plan(&module, &roots, &bad_sync),
            Err(ShareError::UnpromotedEscape { .. })
        ));
    }
    Ok(())
}
