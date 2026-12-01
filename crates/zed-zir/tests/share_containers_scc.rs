//! Container transitivity, higher-order closure capture, Tarjan SCC mutual
//! recursion, nested `ElseHandle`, and `PortCall` share-analysis tests.

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PortOp, PrimOp, PromoteKind, RcKind, RegionKind, ShareError, ShareMode, ShareRoots, ZirType,
    analyze_share, verify_share_plan,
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
fn containers_closures_scc_else_handle_and_ports_propagate_soundly() -> Result<(), ShareError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let map_ty = ZirType::Map(Box::new(ZirType::Str), Box::new(ZirType::Str));
    let set_ty = ZirType::Set(Box::new(ZirType::Str));
    let port = interner.intern("chan");
    let err_a = interner.intern("errA");
    let err_b = interner.intern("errB");
    let st_f = f(ZirType::State(port));

    // Mutual-recursion SCC: ping <-> pong (2 functions in the same Tarjan SCC).
    let (ping_fid, ping_r, ping_p) = b
        .begin_function(
            interner.intern("ping"),
            &[ParamSpec::new(f(ZirType::Str))],
            false,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (pong_fid, pong_r, pong_p) = b
        .begin_function(
            interner.intern("pong"),
            &[ParamSpec::new(f(ZirType::Str))],
            false,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, p1) = b
        .emit_apply(
            ping_r,
            ApplyTarget::Direct(pong_fid),
            &[ping_p[0]],
            &[f(ZirType::Str)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(ping_r, &[p1[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, p2) = b
        .emit_apply(
            pong_r,
            ApplyTarget::Direct(ping_fid),
            &[pong_p[0]],
            &[f(ZirType::Str)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(pong_r, &[p2[0]])
        .map_err(ShareError::InvalidZir)?;

    // Main exercises: container chain (BytesSlice, MapSet, SetDiff, ArraySet),
    // nested partial ElseHandle + AtomWrap, shared Lambda (capture + uncaptured outer ref),
    // mutual-recursion call, and PortCall::{Read, Push, Sync}.
    let (main_fid, r, p) = b
        .begin_function(
            interner.intern("main_all"),
            &[
                ParamSpec::new(f(ZirType::Bytes)),
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(st_f.clone()),
            ],
            true,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(main_fid);
    let (_, zero) = b
        .emit_const(r, ConstVal::Int(Int::zero()), f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, bslice) = b
        .emit_prim(
            r,
            PrimOp::BytesSlice,
            &[p[0], zero, zero],
            f(ZirType::Bytes),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, m0) = b
        .emit_prim(r, PrimOp::MapMake, &[p[1], p[2]], f(map_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, m1) = b
        .emit_prim(r, PrimOp::MapRemove, &[m0, p[1]], f(map_ty), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, set_a) = b
        .emit_prim(r, PrimOp::SetMake, &[p[1]], f(set_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, set_b) = b
        .emit_prim(r, PrimOp::SetMake, &[p[2]], f(set_ty.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, set_d) = b
        .emit_prim(r, PrimOp::SetDiff, &[set_a, set_b], f(set_ty), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, ping_out) = b
        .emit_apply(
            r,
            ApplyTarget::Direct(ping_fid),
            &[p[1]],
            &[f(ZirType::Str)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;

    // Nested partial ElseHandle: inner catches `#errA` (no default), outer catches `#errB`.
    let (eb_out, _) = b
        .create_region(RegionKind::ElseBody, &[])
        .map_err(ShareError::InvalidZir)?;
    let (eb_in, _) = b
        .create_region(RegionKind::ElseBody, &[])
        .map_err(ShareError::InvalidZir)?;
    let (_, wrapped) = b
        .emit_prim(
            eb_in,
            PrimOp::AtomWrap(err_b),
            &[bslice],
            f(ZirType::Atom(None)),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eb_in, &[wrapped])
        .map_err(ShareError::InvalidZir)?;
    let (eh_in, ehp_in) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(f(ZirType::Atom(None)))],
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eh_in, &[ehp_in[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, in_res) = b
        .emit_else_handle(
            eb_out,
            eb_in,
            &[ElseArm {
                atom: err_a,
                handler: eh_in,
            }],
            None,
            &[],
            &[f(ZirType::Atom(None))],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eb_out, &[in_res[0]])
        .map_err(ShareError::InvalidZir)?;
    let (eh_out, ehp_out) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(f(ZirType::Atom(None)))],
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eh_out, &[ehp_out[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, out_eh) = b
        .emit_else_handle(
            r,
            eb_out,
            &[ElseArm {
                atom: err_b,
                handler: eh_out,
            }],
            None,
            &[],
            &[f(ZirType::Atom(None))],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;

    // Shared Lambda capturing `m1` explicitly AND referencing `set_d` directly as outer ref.
    let (lb, lbp) = b
        .create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(f(ZirType::Unknown)),
            ],
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, _) = b
        .emit_prim(lb, PrimOp::SetLen, &[set_d], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(lb, &[lbp[0]])
        .map_err(ShareError::InvalidZir)?;
    let (lam_nid, lam_val) = b
        .emit_lambda(
            r,
            lb,
            1,
            1,
            &[m1],
            f(ZirType::Function {
                params: vec![ZirType::Str],
                results: vec![ZirType::Str],
            }),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;

    // PortCall::{Read, Push, Sync} sharing values.
    let (_, read_outs) = b
        .emit_port_call(
            r,
            port,
            PortOp::Read,
            &[p[3]],
            &[f(ZirType::Str), st_f.clone()],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (push_nid, push_outs) = b
        .emit_port_call(
            r,
            port,
            PortOp::Push,
            &[read_outs[1], lam_val],
            std::slice::from_ref(&st_f),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (sync_nid, sync_outs) = b
        .emit_port_call(
            r,
            port,
            PortOp::Sync,
            &[push_outs[0], out_eh[0], ping_out[0]],
            &[st_f, f(ZirType::Str)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, f_const) = b
        .emit_const(r, ConstVal::F64(CanonF64::new(1.0)), f(ZirType::F64), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r, &[sync_outs[1], f_const])
        .map_err(ShareError::InvalidZir)?;

    let module = b.finish();
    let roots = ShareRoots::new().with_exported_parallel(false);
    let plan = analyze_share(&module, &roots)?;
    verify_share_plan(&module, &roots, &plan)?;

    // Tarjan SCC: ping and pong share one SCC distinct from main.
    let ping_sum = plan.func_summary(ping_fid).expect("ping");
    let pong_sum = plan.func_summary(pong_fid).expect("pong");
    let main_sum = plan.func_summary(main_fid).expect("main");
    assert_eq!(ping_sum.call_scc, pong_sum.call_scc);
    assert_ne!(ping_sum.call_scc, main_sum.call_scc);
    assert_eq!(ping_sum.param_modes, vec![ShareMode::MaybeShared]);
    assert_eq!(pong_sum.result_modes, vec![ShareMode::MaybeShared]);

    // BytesSlice + nested partial ElseHandle + Lambda captures + PortCall all propagate soundly.
    assert_eq!(plan.value_mode(p[0]), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(ehp_out[0]), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(ehp_in[0]), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(set_d), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(set_a), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(read_outs[0]), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(sync_outs[1]), ShareMode::MaybeShared);
    assert_eq!(plan.rc_kind(&module, f_const), RcKind::None);
    // `set_b` was constructed from `p[2]`, which also escaped via `m0` -> `m1` -> shared `Lambda`.
    assert_eq!(plan.value_mode(set_b), ShareMode::MaybeShared);
    assert!(
        plan.promote_sites_for_node(lam_nid)
            .iter()
            .any(|s| s.value == m1 && s.kind == PromoteKind::SharedLambdaCapture)
    );
    assert!(
        plan.promote_sites_for_node(push_nid)
            .iter()
            .any(|s| s.value == lam_val && s.kind == PromoteKind::PortChannelEscape)
    );
    assert!(
        plan.promote_sites_for_node(sync_nid)
            .iter()
            .any(|s| s.value == out_eh[0] && s.kind == PromoteKind::PortChannelEscape)
    );

    // Determinism: digest is identical across repeated runs.
    let plan2 = analyze_share(&module, &roots)?;
    assert_eq!(plan.digest, plan2.digest);
    Ok(())
}

#[test]
fn parallel_gamma_else_default_array_set_and_2hop_call_chain() -> Result<(), ShareError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Str));
    let err_a = interner.intern("eDef");

    // 2-hop call chain: leaf <- mid <- main(par_gamma).
    let (leaf_fid, lr, lp) = b
        .begin_function(
            interner.intern("leaf"),
            &[ParamSpec::new(f_i64())],
            false,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(lr, &[lp[0]])
        .map_err(ShareError::InvalidZir)?;
    let (mid_fid, mr, mp) = b
        .begin_function(
            interner.intern("mid"),
            &[ParamSpec::new(f_i64())],
            false,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, m_out) = b
        .emit_apply(mr, ApplyTarget::Direct(leaf_fid), &[mp[0]], &[f_i64()], sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(mr, &[m_out[0]])
        .map_err(ShareError::InvalidZir)?;

    let (main_fid, r, p) = b
        .begin_function(
            interner.intern("par_ctrl_main"),
            &[
                ParamSpec::new(f(arr_ty.clone())),
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(f_i64()),
            ],
            true,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(main_fid);
    // `ArraySet` aliases slot 0 (arr) and slot 2 (val), NOT slot 1 (idx).
    let (_, updated) = b
        .emit_prim(
            r,
            PrimOp::ArraySet,
            &[p[0], p[2], p[1]],
            f(arr_ty.clone()),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, pred) = b
        .emit_const(r, ConstVal::Bool(true), f(ZirType::Bool), sp)
        .map_err(ShareError::InvalidZir)?;
    // Gamma with parallel branch `g0` calling `mid_fid` (propagating `may_run_in_parallel` to `leaf_fid`).
    let (g0, gp0) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f(arr_ty.clone()))],
        )
        .map_err(ShareError::InvalidZir)?;
    let _ = b
        .emit_apply(g0, ApplyTarget::Direct(mid_fid), &[p[2]], &[f_i64()], sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(g0, &[gp0[0]])
        .map_err(ShareError::InvalidZir)?;
    let (g1, gp1) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f(arr_ty.clone()))],
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(g1, &[gp1[0]])
        .map_err(ShareError::InvalidZir)?;
    let (gamma_nid, g_outs) = b
        .emit_gamma(r, pred, &[updated], &[g0, g1], &[f(arr_ty.clone())], sp)
        .map_err(ShareError::InvalidZir)?;

    // ElseHandle with parallel `default_arm` (`ed` in `parallel_regions`).
    let (eb, ebp) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(f(arr_ty.clone()))])
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eb, &[ebp[0]])
        .map_err(ShareError::InvalidZir)?;
    let (eh, ehp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(f(ZirType::Atom(None))),
                ParamSpec::new(f(arr_ty.clone())),
            ],
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eh, &[ehp[1]])
        .map_err(ShareError::InvalidZir)?;
    let (ed, edp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(f(ZirType::Atom(None))),
                ParamSpec::new(f(arr_ty.clone())),
            ],
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(ed, &[edp[1]])
        .map_err(ShareError::InvalidZir)?;
    let (eh_nid, eh_outs) = b
        .emit_else_handle(
            r,
            eb,
            &[ElseArm {
                atom: err_a,
                handler: eh,
            }],
            Some(ed),
            &[g_outs[0]],
            &[f(arr_ty)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r, &[eh_outs[0]])
        .map_err(ShareError::InvalidZir)?;

    let module = b.finish();
    let roots = ShareRoots::new()
        .with_parallel_region(g0)
        .with_parallel_region(ed);
    let plan = analyze_share(&module, &roots)?;
    verify_share_plan(&module, &roots, &plan)?;

    assert_eq!(plan.rc_kind(&module, p[0]), RcKind::Atomic);
    assert_eq!(plan.rc_kind(&module, p[1]), RcKind::Atomic);
    assert_eq!(plan.rc_kind(&module, p[2]), RcKind::None);
    assert!(
        plan.func_summary(leaf_fid)
            .is_some_and(|s| s.may_run_in_parallel)
    );
    assert!(
        plan.promote_sites_for_node(gamma_nid)
            .iter()
            .any(|s| s.value == updated && s.kind == PromoteKind::ParallelRegionEntry)
    );
    assert!(
        plan.promote_sites_for_node(eh_nid)
            .iter()
            .any(|s| s.value == g_outs[0] && s.kind == PromoteKind::ParallelRegionEntry)
    );
    Ok(())
}
