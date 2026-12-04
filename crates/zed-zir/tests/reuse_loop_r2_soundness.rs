//! Round-2 soundness & TCB verifier regression suite for `zed-zir::reuse_loop`:
//! - Finding 2a: inner `Lambda` returned from outer `Lambda` -> `HeapRc` (forging rejected).
//! - Finding 2b: `ThetaBody`-local `Lambda` escaping into `ThetaBody.results[1..]` (direct,
//!   via `Gamma`, and across nested `Theta`s) -> `HeapRc`, while outer loop-invariant
//!   `Lambda` threaded through `Theta` remains `FrameCallable`.
//! - Finding 2c: direct `analyze_frame_callables` validates ZIR and rejects uncaptured
//!   outer references inside `Lambda` bodies fail-closed.
//! - Finding 3a: `exit_ops` `Dup` and duplicate `reg.results` block `StaticUnconditionalInPlace`
//!   and reject forged static reuse.
//! - Finding 3b: `verify_reuse_loop_plan` rejects omitting any `RcOp::TryReuse` from `reuse_sites`.
//! - Finding 4a: TRMC detection & lowering honor topological `node_order` (non-topological
//!   `reg.nodes`), reject post-`Gamma` nodes and post-call consumers, and never drop nodes.
//! - Finding 4b: TRMC rejects `ZirType::State(_)` params (direct & nested), `PortCall`, and `Return`.
//! - Finding 4c: `lower_trmc_module` preserves and remaps `module.remaps`, `module.keypaths`
//!   (including `source` and `KeyStep::DynamicKey`), and `AliasClass::Region` metadata.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ClosureAllocMode, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId,
    KeyPath, KeyStep, LineageTransform, ModuleBuilder, NodeKind, OriginDescriptor, ParamSpec,
    PortOp, PrimOp, REFCOUNT_FRAME, RegionId, RegionKind, ReuseDispatchKind, ReuseLoopError,
    ValueKeyPath, ZirModule, ZirType, alpha_hash_module, analyze_frame_callables,
    compute_reuse_loop_digest, detect_trmc_candidates, lower_trmc_module, plan_reuse_loop,
    plan_reuse_loop_with_trmc, validate_module, verify_reuse_loop_plan,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_tup2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}
fn f_fn_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn build_map_list_trmc(interner: &mut Interner, name: &str) -> Result<ZirModule, Box<dyn Error>> {
    let fname = interner.intern(name);
    let nil_tag = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(fname, &[ParamSpec::new(f_unk())], true, sp())?;
    b.set_entry(fid);
    let (_, nil_c) = b.emit_const(rid, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    let (_, is_nil) = b.emit_prim(rid, PrimOp::Eq, &[ps[0], nil_c], f_bool(), sp())?;

    // Branch 0: recursive cons case `(head + 1, map_list(tail))`.
    let f_cons = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Unknown]));
    let (rec_br, rps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_cons)])?;
    let (_, hd) = b.emit_prim(rec_br, PrimOp::TupleGet(0), &[rps[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(rec_br, PrimOp::TupleGet(1), &[rps[0]], f_unk(), sp())?;
    let (_, one) = b.emit_const(rec_br, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, hd1) = b.emit_prim(rec_br, PrimOp::Add, &[hd, one], f_int(), sp())?;
    let (_, rec_v) = b.emit_apply(rec_br, ApplyTarget::Direct(fid), &[tl], &[f_unk()], sp())?;
    let (_, cons) = b.emit_prim(rec_br, PrimOp::TupleMake, &[hd1, rec_v[0]], f_unk(), sp())?;
    b.set_region_results(rec_br, &[cons])?;

    // Branch 1: base nil case.
    let (base_br, _bps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, base_nil) = b.emit_const(base_br, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    b.set_region_results(base_br, &[base_nil])?;

    let (_, gouts) = b.emit_gamma(rid, is_nil, &[ps[0]], &[rec_br, base_br], &[f_unk()], sp())?;
    b.set_region_results(rid, &[gouts[0]])?;
    Ok(b.finish())
}

#[test]
fn r2_finding_2a_inner_lambda_returned_from_outer_lambda_is_heap_rc() -> TestRes {
    let mut interner = Interner::new();
    let fname = interner.intern("nested_lam_escape");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(fname, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);

    // Inner lambda `|z| z + y` (captures `y` from outer lambda) returned as outer lambda result!
    let (outer_r, outer_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (inner_r, inner_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, sum) = b.emit_prim(
        inner_r,
        PrimOp::Add,
        &[inner_p[0], inner_p[1]],
        f_int(),
        sp(),
    )?;
    b.set_region_results(inner_r, &[sum])?;
    let (inner_nid, inner_v) =
        b.emit_lambda(outer_r, inner_r, 1, 1, &[outer_p[0]], f_fn_int(), sp())?;
    b.set_region_results(outer_r, &[inner_v])?;

    // Outer lambda `|y| (|z| z + y)` is called directly inside `rid` (does NOT escape `rid`).
    let f_outer_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Unknown],
    });
    let (outer_nid, outer_v) = b.emit_lambda(rid, outer_r, 1, 1, &[], f_outer_ty, sp())?;
    let (_, returned_inner) = b.emit_apply(
        rid,
        ApplyTarget::Indirect,
        &[outer_v, ps[0]],
        &[f_fn_int()],
        sp(),
    )?;
    let (_, call_res) = b.emit_apply(
        rid,
        ApplyTarget::Indirect,
        &[returned_inner[0], ps[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(rid, &[call_res[0]])?;
    let m = b.finish();

    let (mut plan, rc_plan) = plan_reuse_loop(&m, &interner)?;
    verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner)?;

    let outer_site = plan
        .closure_sites
        .iter()
        .find(|s| s.lambda_node == outer_nid)
        .ok_or("missing outer lambda site")?;
    assert_eq!(outer_site.alloc_mode, ClosureAllocMode::FrameCallable);

    let inner_site = plan
        .closure_sites
        .iter()
        .find(|s| s.lambda_node == inner_nid)
        .ok_or("missing inner lambda site")?;
    assert_eq!(inner_site.alloc_mode, ClosureAllocMode::HeapRc);
    assert_eq!(inner_site.refcount_sentinel, None);

    // Adversarial forge: attempt to downgrade escaping inner lambda to FrameCallable -> REJECTED!
    if let Some(site) = plan
        .closure_sites
        .iter_mut()
        .find(|s| s.lambda_node == inner_nid)
    {
        site.alloc_mode = ClosureAllocMode::FrameCallable;
        site.refcount_sentinel = Some(REFCOUNT_FRAME);
    }
    plan.stats.frame_callable_closures += 1;
    plan.stats.heap_rc_closures -= 1;
    plan.digest = compute_reuse_loop_digest(&plan, &m, &interner)?;
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner),
        Err(ReuseLoopError::EscapingFrameCallable { lambda_node, .. }) if lambda_node == inner_nid
    ));
    Ok(())
}

#[test]
fn r2_finding_2b_theta_local_escaping_vs_loop_invariant_lambdas() -> TestRes {
    let mut interner = Interner::new();

    // Case 1: `Lambda` created inside `ThetaBody` flowing directly into `ThetaBody.results[1]`.
    // Plus outer loop-invariant `Lambda` passed in `Theta` init slot 0 and called inside `Theta`.
    let f1 = interner.intern("theta_local_vs_outer");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f1, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (olr, olp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(olr, &[olp[0]])?;
    let (outer_lam_nid, outer_lam) = b.emit_lambda(rid, olr, 1, 1, &[], f_fn_int(), sp())?;

    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_fn_int()),
            ParamSpec::new(f_fn_int()),
        ],
    )?;
    // Local lambda created per iteration capturing loop counter `tp[0]` and returned in `results[3]`!
    let (llr, llp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, lsum) = b.emit_prim(llr, PrimOp::Add, &[llp[0], llp[1]], f_int(), sp())?;
    b.set_region_results(llr, &[lsum])?;
    let (local_lam_nid, local_lam) = b.emit_lambda(tb, llr, 1, 1, &[tp[0]], f_fn_int(), sp())?;

    // Call both `tp[1]` (outer loop-invariant) and `tp[2]` (previous iter's local lambda).
    let (_, r1) = b.emit_apply(tb, ApplyTarget::Indirect, &[tp[1], tp[0]], &[f_int()], sp())?;
    let (_, r2) = b.emit_apply(tb, ApplyTarget::Indirect, &[tp[2], r1[0]], &[f_int()], sp())?;
    let (_, zero) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Gt, &[r2[0], zero], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, r2[0], tp[1], local_lam])?;

    let (_, t_outs) = b.emit_theta(
        rid,
        tb,
        &[ps[0], outer_lam, outer_lam],
        &[f_int(), f_fn_int(), f_fn_int()],
        sp(),
    )?;
    let (_, after) = b.emit_apply(
        rid,
        ApplyTarget::Indirect,
        &[t_outs[2], t_outs[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(rid, &[after[0]])?;
    let m1 = b.finish();

    let (mut p1, rc1) = plan_reuse_loop(&m1, &interner)?;
    verify_reuse_loop_plan(&m1, &rc1, &p1, &interner)?;
    let outer_cs = p1
        .closure_sites
        .iter()
        .find(|s| s.lambda_node == outer_lam_nid)
        .ok_or("missing outer_lam site")?;
    assert_eq!(outer_cs.alloc_mode, ClosureAllocMode::FrameCallable);
    let local_cs = p1
        .closure_sites
        .iter()
        .find(|s| s.lambda_node == local_lam_nid)
        .ok_or("missing local_lam site")?;
    assert_eq!(local_cs.alloc_mode, ClosureAllocMode::HeapRc);

    // Forging `FrameCallable` on `ThetaBody`-escaping local lambda -> rejected!
    if let Some(cs) = p1
        .closure_sites
        .iter_mut()
        .find(|s| s.lambda_node == local_lam_nid)
    {
        cs.alloc_mode = ClosureAllocMode::FrameCallable;
        cs.refcount_sentinel = Some(REFCOUNT_FRAME);
    }
    p1.stats.frame_callable_closures += 1;
    p1.stats.heap_rc_closures -= 1;
    p1.digest = compute_reuse_loop_digest(&p1, &m1, &interner)?;
    assert!(matches!(
        verify_reuse_loop_plan(&m1, &rc1, &p1, &interner),
        Err(ReuseLoopError::EscapingFrameCallable { lambda_node, .. }) if lambda_node == local_lam_nid
    ));

    // Case 2: Nested `Theta`s: `lam_d1` created in outer `tb1`, passed loop-invariantly
    // into inner `tb2`. Test BOTH `return_from_outer = false` (FrameCallable) and `true` (HeapRc),
    // while `lam_d2` created inside `tb2` and returned in `tb2.results[1]` is ALWAYS HeapRc!
    for return_from_outer in [false, true] {
        let fn_name = interner.intern(if return_from_outer {
            "nested_theta_esc"
        } else {
            "nested_theta_stay"
        });
        let mut bn = ModuleBuilder::new();
        let (nfid, nrid, nps) =
            bn.begin_function(fn_name, &[ParamSpec::new(f_int())], true, sp())?;
        bn.set_entry(nfid);

        let (dlr, dlp) = bn.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        bn.set_region_results(dlr, &[dlp[0]])?;
        let (_, init_lam) = bn.emit_lambda(nrid, dlr, 1, 1, &[], f_fn_int(), sp())?;

        let (tb1, tp1) = bn.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_fn_int())],
        )?;
        let (l1r, l1p) = bn.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, l1s) = bn.emit_prim(l1r, PrimOp::Add, &[l1p[0], l1p[1]], f_int(), sp())?;
        bn.set_region_results(l1r, &[l1s])?;
        let (lam_d1_nid, lam_d1) = bn.emit_lambda(tb1, l1r, 1, 1, &[tp1[0]], f_fn_int(), sp())?;

        let (tb2, tp2) = bn.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(f_fn_int()),
                ParamSpec::new(f_fn_int()),
            ],
        )?;
        let (l2r, l2p) = bn.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, l2s) = bn.emit_prim(l2r, PrimOp::Add, &[l2p[0], l2p[1]], f_int(), sp())?;
        bn.set_region_results(l2r, &[l2s])?;
        let (lam_d2_nid, lam_d2) = bn.emit_lambda(tb2, l2r, 1, 1, &[tp2[0]], f_fn_int(), sp())?;
        let (_, c2) = bn.emit_const(tb2, ConstVal::Bool(false), f_bool(), sp())?;
        bn.set_region_results(tb2, &[c2, tp2[0], tp2[1], lam_d2])?;

        let (_, t2_outs) = bn.emit_theta(
            tb1,
            tb2,
            &[tp1[0], lam_d1, init_lam],
            &[f_int(), f_fn_int(), f_fn_int()],
            sp(),
        )?;
        let (_, call_d1) = bn.emit_apply(
            tb1,
            ApplyTarget::Indirect,
            &[t2_outs[1], t2_outs[0]],
            &[f_int()],
            sp(),
        )?;
        let (_, c1) = bn.emit_const(tb1, ConstVal::Bool(false), f_bool(), sp())?;
        let next_fn = if return_from_outer {
            t2_outs[1]
        } else {
            tp1[1]
        };
        bn.set_region_results(tb1, &[c1, call_d1[0], next_fn])?;

        let (_, t1_outs) =
            bn.emit_theta(nrid, tb1, &[nps[0], init_lam], &[f_int(), f_fn_int()], sp())?;
        bn.set_region_results(nrid, &[t1_outs[0]])?;
        let mn = bn.finish();

        let (pn, rcn) = plan_reuse_loop(&mn, &interner)?;
        verify_reuse_loop_plan(&mn, &rcn, &pn, &interner)?;
        let d1_mode = pn
            .closure_sites
            .iter()
            .find(|s| s.lambda_node == lam_d1_nid)
            .ok_or("missing lam_d1")?
            .alloc_mode;
        let d2_mode = pn
            .closure_sites
            .iter()
            .find(|s| s.lambda_node == lam_d2_nid)
            .ok_or("missing lam_d2")?
            .alloc_mode;
        assert_eq!(d2_mode, ClosureAllocMode::HeapRc);
        assert_eq!(
            d1_mode,
            if return_from_outer {
                ClosureAllocMode::HeapRc
            } else {
                ClosureAllocMode::FrameCallable
            }
        );
    }

    // Case 3: Outer value (v_td = 0 < d = 1) directly referenced in ThetaBody.results[1]
    // (exercises `v_td < d` boundary in `drain_theta_depth_work` without misclassifying outer lam).
    let f3 = interner.intern("theta_outer_direct_res");
    let mut b3 = ModuleBuilder::new();
    let (fid3, rid3, ps3) = b3.begin_function(f3, &[ParamSpec::new(f_int())], true, sp())?;
    b3.set_entry(fid3);
    let (l3r, l3p) = b3.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b3.set_region_results(l3r, &[l3p[0]])?;
    let (l3_nid, l3_v) = b3.emit_lambda(rid3, l3r, 1, 1, &[], f_fn_int(), sp())?;
    let (tb3, _tp3) = b3.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_fn_int())])?;
    let (_, c3) = b3.emit_const(tb3, ConstVal::Bool(false), f_bool(), sp())?;
    // Directly return outer `l3_v` (`v_td == 0 < d == 1`) from `tb3.results[1]`.
    b3.set_region_results(tb3, &[c3, l3_v])?;
    let (_, t3_outs) = b3.emit_theta(rid3, tb3, &[l3_v], &[f_fn_int()], sp())?;
    let (_, r3) = b3.emit_apply(
        rid3,
        ApplyTarget::Indirect,
        &[t3_outs[0], ps3[0]],
        &[f_int()],
        sp(),
    )?;
    b3.set_region_results(rid3, &[r3[0]])?;
    let m3 = b3.finish();
    let (p3, rc3) = plan_reuse_loop(&m3, &interner)?;
    verify_reuse_loop_plan(&m3, &rc3, &p3, &interner)?;
    assert_eq!(
        p3.closure_sites
            .iter()
            .find(|s| s.lambda_node == l3_nid)
            .ok_or("missing l3_nid")?
            .alloc_mode,
        ClosureAllocMode::FrameCallable
    );
    Ok(())
}

#[test]
fn r2_finding_2c_analyze_frame_callables_validates_and_rejects_uncaptured_refs() -> TestRes {
    // 1. Structurally invalid ZIR -> InvalidZir.
    let invalid = ZirModule {
        entry: Some(FuncId(99)),
        ..ZirModule::default()
    };
    assert!(matches!(
        analyze_frame_callables(&invalid),
        Err(ReuseLoopError::InvalidZir(_))
    ));

    // 2. Valid-syntax ZIR where a Lambda body references an outer parameter without capturing it
    //    -> rejected fail-closed with ReuseLoopError::RcBalance(_).
    let mut interner = Interner::new();
    let f = interner.intern("uncaptured_lam");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    // Directly reference `ps[0]` inside `lr` without listing it in `captures`!
    let (_, sum) = b.emit_prim(lr, PrimOp::Add, &[lp[0], ps[0]], f_int(), sp())?;
    b.set_region_results(lr, &[sum])?;
    let (_, lam) = b.emit_lambda(rid, lr, 1, 1, &[], f_fn_int(), sp())?;
    let (_, res) = b.emit_apply(rid, ApplyTarget::Indirect, &[lam, ps[0]], &[f_int()], sp())?;
    b.set_region_results(rid, &[res[0]])?;
    let m = b.finish();
    validate_module(&m)?;
    assert!(matches!(
        analyze_frame_callables(&m),
        Err(ReuseLoopError::RcBalance(_))
    ));
    Ok(())
}

#[test]
fn r2_finding_3a_exit_ops_dup_and_duplicate_region_results_block_static_unique() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("dup_gamma_res_alias");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);

    // Branch 0 allocates `t` once and returns `[t, t]` -> `exit_ops` emits `Dup(t)` AND
    // `b0.results` duplicates `t`. Thus `g0` and `g1` alias when branch 0 executes!
    let (b0, b0p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, t0) = b.emit_prim(b0, PrimOp::TupleMake, &[b0p[0], b0p[0]], f_tup2(), sp())?;
    b.set_region_results(b0, &[t0, t0])?;

    // Branch 1 allocates two distinct unique tuples `[u1, u2]`.
    let (b1, b1p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, u1) = b.emit_prim(b1, PrimOp::TupleMake, &[b1p[0], b1p[0]], f_tup2(), sp())?;
    let (_, u2) = b.emit_prim(b1, PrimOp::TupleMake, &[b1p[0], b1p[0]], f_tup2(), sp())?;
    b.set_region_results(b1, &[u1, u2])?;

    let (_, gouts) = b.emit_gamma(rid, ps[0], &[ps[1]], &[b0, b1], &[f_tup2(), f_tup2()], sp())?;
    // Dismantle & reuse `gouts[0]` while `gouts[1]` stays live!
    let (_, x) = b.emit_prim(rid, PrimOp::TupleGet(0), &[gouts[0]], f_int(), sp())?;
    let (_, y) = b.emit_prim(rid, PrimOp::TupleGet(1), &[gouts[0]], f_int(), sp())?;
    let (rebuilt_nid, rebuilt) = b.emit_prim(rid, PrimOp::TupleMake, &[y, x], f_tup2(), sp())?;
    let (_, pair) = b.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[rebuilt, gouts[1]],
        EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Tuple(vec![ZirType::Int, ZirType::Int]),
            ZirType::Tuple(vec![ZirType::Int, ZirType::Int]),
        ])),
        sp(),
    )?;
    b.set_region_results(rid, &[pair])?;
    let m = b.finish();

    let (mut plan, rc_plan) = plan_reuse_loop(&m, &interner)?;
    verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner)?;

    // Confirm `b0.exit_ops` actually emitted `Dup(t0)`.
    let b0_has_exit_dup = rc_plan.region(b0).is_some_and(|rp| {
        rp.exit_ops
            .iter()
            .any(|op| matches!(op, zed_zir::RcOp::Dup(v) if *v == t0))
    });
    assert!(b0_has_exit_dup, "expected exit_ops Dup(t0) on branch 0");

    let site = plan
        .reuse_sites
        .iter()
        .find(|s| s.target_node == rebuilt_nid)
        .ok_or("expected reuse site on rebuilt TupleMake")?;
    assert_eq!(site.dispatch, ReuseDispatchKind::DynamicCheckRcOne);

    // Adversarial forge: upgrading aliased `gouts[0]` reuse to StaticUnconditionalInPlace -> REJECTED!
    if let Some(s) = plan
        .reuse_sites
        .iter_mut()
        .find(|s| s.target_node == rebuilt_nid)
    {
        s.dispatch = ReuseDispatchKind::StaticUnconditionalInPlace;
    }
    plan.stats.static_unique_reuses += 1;
    plan.stats.dynamic_rc_reuses -= 1;
    plan.digest = compute_reuse_loop_digest(&plan, &m, &interner)?;
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner),
        Err(ReuseLoopError::ForgedUniqueReuse { .. })
    ));
    Ok(())
}

#[test]
fn r2_finding_3b_verify_rejects_omitted_try_reuse_site() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("omit_try_reuse");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (_, t) = b.emit_prim(rid, PrimOp::TupleMake, &[ps[0], ps[0]], f_tup2(), sp())?;
    let (_, a) = b.emit_prim(rid, PrimOp::TupleGet(0), &[t], f_int(), sp())?;
    let (_, c) = b.emit_prim(rid, PrimOp::TupleGet(1), &[t], f_int(), sp())?;
    let (_, t2) = b.emit_prim(rid, PrimOp::TupleMake, &[c, a], f_tup2(), sp())?;
    b.set_region_results(rid, &[t2])?;
    let m = b.finish();

    let (mut plan, rc_plan) = plan_reuse_loop(&m, &interner)?;
    assert_eq!(plan.reuse_sites.len(), 1);
    verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner)?;

    // Drop the ReuseSitePlan while keeping stats + digest consistent -> MUST fail closed!
    plan.reuse_sites.clear();
    plan.stats.total_reuse_sites = 0;
    plan.stats.static_unique_reuses = 0;
    plan.stats.dynamic_rc_reuses = 0;
    plan.stats.dismantle_composed_reuses = 0;
    plan.digest = compute_reuse_loop_digest(&plan, &m, &interner)?;
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner),
        Err(ReuseLoopError::InvalidReuseSite { .. })
    ));
    Ok(())
}

#[test]
fn r2_finding_4a_non_topological_trmc_and_post_gamma_rejection() -> TestRes {
    let mut interner = Interner::new();

    // 1. Reversed `reg.nodes` in `func.body`, `rec_br`, and `base_br` -> valid RVSDG that MUST
    //    be detected, lowered cleanly in topological order, and verify!
    let m_fwd = build_map_list_trmc(&mut interner, "map_list_topo")?;
    let mut m_rev = m_fwd.clone();
    for idx in 0..m_rev.regions.len() {
        if let Some(reg) = m_rev.regions.get_mut(RegionId(idx as u32)) {
            reg.nodes.reverse();
        }
    }
    validate_module(&m_rev)?;
    assert_eq!(detect_trmc_candidates(&m_rev).len(), 1);
    let (out_fwd, trmc_fwd) = lower_trmc_module(&m_fwd)?;
    let (out_rev, trmc_rev) = lower_trmc_module(&m_rev)?;
    assert_eq!(trmc_fwd.len(), 1);
    assert_eq!(trmc_rev.len(), 1);
    validate_module(&out_rev)?;
    let (plan_rev, rc_rev) = plan_reuse_loop_with_trmc(&out_rev, trmc_rev, &interner)?;
    verify_reuse_loop_plan(&out_rev, &rc_rev, &plan_rev, &interner)?;
    // Verify identical structure/hash regardless of `reg.nodes` permutation (once topo-ordered).
    assert_eq!(
        alpha_hash_module(&out_fwd, &interner)?,
        alpha_hash_module(&out_rev, &interner)?
    );

    // 2. Post-Gamma node in `func.body` -> MUST reject TRMC so no node is silently dropped!
    let f_post = interner.intern("map_list_post_gamma");
    let nil_tag = interner.intern("nil");
    let mut bp = ModuleBuilder::new();
    let (pfid, prid, pps) = bp.begin_function(f_post, &[ParamSpec::new(f_unk())], true, sp())?;
    bp.set_entry(pfid);
    let (_, nil_c) = bp.emit_const(prid, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    let (_, is_nil) = bp.emit_prim(prid, PrimOp::Eq, &[pps[0], nil_c], f_bool(), sp())?;
    let (rbr, rps) = bp.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = bp.emit_prim(rbr, PrimOp::TupleGet(0), &[rps[0]], f_int(), sp())?;
    let (_, tl) = bp.emit_prim(rbr, PrimOp::TupleGet(1), &[rps[0]], f_unk(), sp())?;
    let (_, rv) = bp.emit_apply(rbr, ApplyTarget::Direct(pfid), &[tl], &[f_unk()], sp())?;
    let (_, cn) = bp.emit_prim(rbr, PrimOp::TupleMake, &[hd, rv[0]], f_unk(), sp())?;
    bp.set_region_results(rbr, &[cn])?;
    let (bbr, _) = bp.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, bn) = bp.emit_const(bbr, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    bp.set_region_results(bbr, &[bn])?;
    let (_, go) = bp.emit_gamma(prid, is_nil, &[pps[0]], &[rbr, bbr], &[f_unk()], sp())?;
    // Post-Gamma node consuming `go[0]` (must NOT be dropped!).
    let (_, _extra) = bp.emit_prim(prid, PrimOp::Eq, &[go[0], nil_c], f_bool(), sp())?;
    bp.set_region_results(prid, &[go[0]])?;
    let m_post = bp.finish();
    assert!(detect_trmc_candidates(&m_post).is_empty());

    // 3. Extra consumer of `call_val` in `rec_br` -> MUST reject TRMC!
    let f_extra = interner.intern("map_list_post_call");
    let mut be = ModuleBuilder::new();
    let (efid, erid, eps) = be.begin_function(f_extra, &[ParamSpec::new(f_unk())], true, sp())?;
    be.set_entry(efid);
    let (_, enil) = be.emit_const(erid, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    let (_, e_is) = be.emit_prim(erid, PrimOp::Eq, &[eps[0], enil], f_bool(), sp())?;
    let (erbr, erps) = be.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, etl) = be.emit_prim(erbr, PrimOp::TupleGet(1), &[erps[0]], f_unk(), sp())?;
    let (_, erv) = be.emit_apply(erbr, ApplyTarget::Direct(efid), &[etl], &[f_unk()], sp())?;
    // Intermediate node consuming `erv[0]` before constructor!
    let (_, dep) = be.emit_prim(erbr, PrimOp::TupleGet(0), &[erv[0]], f_int(), sp())?;
    let (_, ecn) = be.emit_prim(erbr, PrimOp::TupleMake, &[dep, erv[0]], f_unk(), sp())?;
    be.set_region_results(erbr, &[ecn])?;
    let (ebbr, _) = be.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, ebn) = be.emit_const(ebbr, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    be.set_region_results(ebbr, &[ebn])?;
    let (_, ego) = be.emit_gamma(erid, e_is, &[eps[0]], &[erbr, ebbr], &[f_unk()], sp())?;
    be.set_region_results(erid, &[ego[0]])?;
    let m_extra = be.finish();
    assert!(detect_trmc_candidates(&m_extra).is_empty());

    // 4. Both branches self-recursive (tree recursion) -> rejected; invalid module -> empty.
    let f_both = interner.intern("both_br_rec");
    let mut bb2 = ModuleBuilder::new();
    let (bfid, brid, bps) = bb2.begin_function(f_both, &[ParamSpec::new(f_unk())], true, sp())?;
    bb2.set_entry(bfid);
    let (_, bnil) = bb2.emit_const(brid, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    let (_, bis) = bb2.emit_prim(brid, PrimOp::Eq, &[bps[0], bnil], f_bool(), sp())?;
    let mut brs = Vec::new();
    for _ in 0..2 {
        let (br, rps) = bb2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, hd) = bb2.emit_prim(br, PrimOp::TupleGet(0), &[rps[0]], f_int(), sp())?;
        let (_, tl) = bb2.emit_prim(br, PrimOp::TupleGet(1), &[rps[0]], f_unk(), sp())?;
        let (_, rv) = bb2.emit_apply(br, ApplyTarget::Direct(bfid), &[tl], &[f_unk()], sp())?;
        let (_, cn) = bb2.emit_prim(br, PrimOp::TupleMake, &[hd, rv[0]], f_unk(), sp())?;
        bb2.set_region_results(br, &[cn])?;
        brs.push(br);
    }
    let (_, bgo) = bb2.emit_gamma(brid, bis, &[bps[0]], &brs, &[f_unk()], sp())?;
    bb2.set_region_results(brid, &[bgo[0]])?;
    assert!(detect_trmc_candidates(&bb2.finish()).is_empty());

    // 5. Additional TRMC boundary rejections: empty-body function, constructor ignoring `call_val`,
    //    and child `Gamma` branch returning `call_val` directly.
    let f_empty = interner.intern("empty_body_id");
    let mut b_emp = ModuleBuilder::new();
    let (ef0, er0, ep0) = b_emp.begin_function(f_empty, &[ParamSpec::new(f_int())], true, sp())?;
    b_emp.set_entry(ef0);
    b_emp.set_region_results(er0, &[ep0[0]])?;
    assert!(detect_trmc_candidates(&b_emp.finish()).is_empty());

    let f_nohole = interner.intern("ctor_without_call_hole");
    let mut b_nh = ModuleBuilder::new();
    let (nf0, nr0, np0) = b_nh.begin_function(f_nohole, &[ParamSpec::new(f_unk())], true, sp())?;
    b_nh.set_entry(nf0);
    let (_, nnil) = b_nh.emit_const(nr0, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    let (_, nis) = b_nh.emit_prim(nr0, PrimOp::Eq, &[np0[0], nnil], f_bool(), sp())?;
    let (nrbr, nrps) = b_nh.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nhd) = b_nh.emit_prim(nrbr, PrimOp::TupleGet(0), &[nrps[0]], f_int(), sp())?;
    let (_, ntl) = b_nh.emit_prim(nrbr, PrimOp::TupleGet(1), &[nrps[0]], f_unk(), sp())?;
    let (_, _nrv) = b_nh.emit_apply(nrbr, ApplyTarget::Direct(nf0), &[ntl], &[f_unk()], sp())?;
    let (_, ncn) = b_nh.emit_prim(nrbr, PrimOp::TupleMake, &[nhd, nhd], f_unk(), sp())?;
    b_nh.set_region_results(nrbr, &[ncn])?;
    let (nbbr, _) = b_nh.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nbn) = b_nh.emit_const(nbbr, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    b_nh.set_region_results(nbbr, &[nbn])?;
    let (_, ngo) = b_nh.emit_gamma(nr0, nis, &[np0[0]], &[nrbr, nbbr], &[f_unk()], sp())?;
    b_nh.set_region_results(nr0, &[ngo[0]])?;
    assert!(detect_trmc_candidates(&b_nh.finish()).is_empty());

    let f_child_use = interner.intern("child_gamma_returns_call_val");
    let mut b_cu = ModuleBuilder::new();
    let (cf0, cr0, cp0) =
        b_cu.begin_function(f_child_use, &[ParamSpec::new(f_unk())], true, sp())?;
    b_cu.set_entry(cf0);
    let (_, cnil) = b_cu.emit_const(cr0, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    let (_, cis) = b_cu.emit_prim(cr0, PrimOp::Eq, &[cp0[0], cnil], f_bool(), sp())?;
    let (crbr, crps) = b_cu.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, chd) = b_cu.emit_prim(crbr, PrimOp::TupleGet(0), &[crps[0]], f_int(), sp())?;
    let (_, ctl) = b_cu.emit_prim(crbr, PrimOp::TupleGet(1), &[crps[0]], f_unk(), sp())?;
    let (_, crv) = b_cu.emit_apply(crbr, ApplyTarget::Direct(cf0), &[ctl], &[f_unk()], sp())?;
    let (_, cpred) = b_cu.emit_const(crbr, ConstVal::Bool(true), f_bool(), sp())?;
    let (ig0, _) = b_cu.create_region(RegionKind::GammaBranch, &[])?;
    b_cu.set_region_results(ig0, &[crv[0]])?;
    let (ig1, _) = b_cu.create_region(RegionKind::GammaBranch, &[])?;
    b_cu.set_region_results(ig1, &[crv[0]])?;
    let (_, igo) = b_cu.emit_gamma(crbr, cpred, &[], &[ig0, ig1], &[f_unk()], sp())?;
    let (_, ccn) = b_cu.emit_prim(crbr, PrimOp::TupleMake, &[chd, igo[0]], f_unk(), sp())?;
    b_cu.set_region_results(crbr, &[ccn])?;
    let (cbbr, _) = b_cu.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, cbn) = b_cu.emit_const(cbbr, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    b_cu.set_region_results(cbbr, &[cbn])?;
    let (_, cgo) = b_cu.emit_gamma(cr0, cis, &[cp0[0]], &[crbr, cbbr], &[f_unk()], sp())?;
    b_cu.set_region_results(cr0, &[cgo[0]])?;
    assert!(detect_trmc_candidates(&b_cu.finish()).is_empty());

    // Invalid module (func pointing at OOB RegionId) -> detect_trmc_candidates returns empty.
    let mut bad_m = m_fwd;
    if let Some(f) = bad_m.funcs.get_mut(FuncId(0)) {
        f.body = RegionId(99);
    }
    assert!(detect_trmc_candidates(&bad_m).is_empty());
    Ok(())
}

#[test]
fn r2_finding_4b_trmc_rejects_state_params_port_calls_and_returns() -> TestRes {
    let mut interner = Interner::new();
    let io = interner.intern("io");
    let fld = interner.intern("st");
    let nil_tag = interner.intern("nil");

    // 1. State parameter variants (direct, Tuple, Record, Array, Map, Function) -> ALL rejected!
    let state_types = [
        ZirType::State(io),
        ZirType::Tuple(vec![ZirType::Int, ZirType::State(io)]),
        ZirType::Record(vec![(fld, ZirType::State(io))]),
        ZirType::Array(Box::new(ZirType::State(io))),
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::State(io))),
        ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::State(io)],
        },
    ];
    for (idx, st_ty) in state_types.into_iter().enumerate() {
        let fname = interner.intern(&format!("trmc_state_{idx}"));
        let mut b = ModuleBuilder::new();
        let st_fact = EdgeFact::typed(st_ty);
        let (fid, rid, ps) = b.begin_function(
            fname,
            &[ParamSpec::new(f_unk()), ParamSpec::new(st_fact.clone())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, nil_c) = b.emit_const(rid, ConstVal::Atom(nil_tag), f_unk(), sp())?;
        let (_, is_nil) = b.emit_prim(rid, PrimOp::Eq, &[ps[0], nil_c], f_bool(), sp())?;
        let (rbr, rps) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f_unk()), ParamSpec::new(st_fact.clone())],
        )?;
        let (_, hd) = b.emit_prim(rbr, PrimOp::TupleGet(0), &[rps[0]], f_int(), sp())?;
        let (_, tl) = b.emit_prim(rbr, PrimOp::TupleGet(1), &[rps[0]], f_unk(), sp())?;
        let (_, rv) = b.emit_apply(
            rbr,
            ApplyTarget::Direct(fid),
            &[tl, rps[1]],
            &[f_unk()],
            sp(),
        )?;
        let (_, cn) = b.emit_prim(rbr, PrimOp::TupleMake, &[hd, rv[0]], f_unk(), sp())?;
        b.set_region_results(rbr, &[cn])?;
        let (bbr, _) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f_unk()), ParamSpec::new(st_fact)],
        )?;
        let (_, bn) = b.emit_const(bbr, ConstVal::Atom(nil_tag), f_unk(), sp())?;
        b.set_region_results(bbr, &[bn])?;
        let (_, go) = b.emit_gamma(rid, is_nil, &[ps[0], ps[1]], &[rbr, bbr], &[f_unk()], sp())?;
        b.set_region_results(rid, &[go[0]])?;
        let m = b.finish();
        assert!(
            detect_trmc_candidates(&m).is_empty(),
            "state param variant {idx} must reject TRMC"
        );
    }

    // 2. Early `NodeKind::Return` inside base branch -> MUST reject TRMC!
    let f_ret = interner.intern("trmc_early_return");
    let mut br = ModuleBuilder::new();
    let (rfid, rrid, rps0) = br.begin_function(f_ret, &[ParamSpec::new(f_unk())], true, sp())?;
    br.set_entry(rfid);
    let (_, nil_c) = br.emit_const(rrid, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    let (_, is_nil) = br.emit_prim(rrid, PrimOp::Eq, &[rps0[0], nil_c], f_bool(), sp())?;
    let (rbr, rps) = br.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = br.emit_prim(rbr, PrimOp::TupleGet(0), &[rps[0]], f_int(), sp())?;
    let (_, tl) = br.emit_prim(rbr, PrimOp::TupleGet(1), &[rps[0]], f_unk(), sp())?;
    let (_, rv) = br.emit_apply(rbr, ApplyTarget::Direct(rfid), &[tl], &[f_unk()], sp())?;
    let (_, cn) = br.emit_prim(rbr, PrimOp::TupleMake, &[hd, rv[0]], f_unk(), sp())?;
    br.set_region_results(rbr, &[cn])?;
    let (bbr, _) = br.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, bn) = br.emit_const(bbr, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    let _ = br.emit_return(bbr, &[bn], sp())?;
    br.set_region_results(bbr, &[bn])?;
    let (_, go) = br.emit_gamma(rrid, is_nil, &[rps0[0]], &[rbr, bbr], &[f_unk()], sp())?;
    br.set_region_results(rrid, &[go[0]])?;
    let m_ret = br.finish();
    validate_module(&m_ret)?;
    assert!(detect_trmc_candidates(&m_ret).is_empty());

    // 3. `NodeKind::PortCall` inside a branch -> MUST reject TRMC!
    let f_pc = interner.intern("trmc_port_call");
    let mut bp = ModuleBuilder::new();
    let (pfid, prid, pps0) = bp.begin_function(f_pc, &[ParamSpec::new(f_unk())], true, sp())?;
    bp.set_entry(pfid);
    let (_, nil_c2) = bp.emit_const(prid, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    let (_, is_nil2) = bp.emit_prim(prid, PrimOp::Eq, &[pps0[0], nil_c2], f_bool(), sp())?;
    let (prbr, prps) = bp.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd2) = bp.emit_prim(prbr, PrimOp::TupleGet(0), &[prps[0]], f_int(), sp())?;
    let (_, tl2) = bp.emit_prim(prbr, PrimOp::TupleGet(1), &[prps[0]], f_unk(), sp())?;
    let (_, rv2) = bp.emit_apply(prbr, ApplyTarget::Direct(pfid), &[tl2], &[f_unk()], sp())?;
    let (_, cn2) = bp.emit_prim(prbr, PrimOp::TupleMake, &[hd2, rv2[0]], f_unk(), sp())?;
    bp.set_region_results(prbr, &[cn2])?;
    let (pbbr, pbps) = bp.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, pc_out) = bp.emit_port_call(pbbr, io, PortOp::Sync, &[pbps[0]], &[f_unk()], sp())?;
    bp.set_region_results(pbbr, &[pc_out[0]])?;
    let (_, go2) = bp.emit_gamma(prid, is_nil2, &[pps0[0]], &[prbr, pbbr], &[f_unk()], sp())?;
    bp.set_region_results(prid, &[go2[0]])?;
    let m_pc = bp.finish();
    assert!(detect_trmc_candidates(&m_pc).is_empty());
    Ok(())
}

#[test]
fn r2_finding_4c_trmc_preserves_and_remaps_remaps_keypaths_and_region_alias() -> TestRes {
    let mut interner = Interner::new();
    let nil_tag = interner.intern("nil");
    let f_trmc = interner.intern("map_trmc");
    let f_helper = interner.intern("helper_with_metadata");
    let f_trmc_remap = interner.intern("trmc_with_remap_skipped");
    let f_trmc_kp = interner.intern("trmc_with_keypath_skipped");

    let mut b = ModuleBuilder::new();

    // Func 0: Valid TRMC `map_list` (WILL be lowered).
    let (f0, r0, p0) = b.begin_function(f_trmc, &[ParamSpec::new(f_unk())], true, sp())?;
    b.set_entry(f0);
    let (_, nil0) = b.emit_const(r0, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    let (_, is0) = b.emit_prim(r0, PrimOp::Eq, &[p0[0], nil0], f_bool(), sp())?;
    let (rbr0, rps0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd0) = b.emit_prim(rbr0, PrimOp::TupleGet(0), &[rps0[0]], f_int(), sp())?;
    let (_, tl0) = b.emit_prim(rbr0, PrimOp::TupleGet(1), &[rps0[0]], f_unk(), sp())?;
    let (_, rv0) = b.emit_apply(rbr0, ApplyTarget::Direct(f0), &[tl0], &[f_unk()], sp())?;
    let (_, cn0) = b.emit_prim(rbr0, PrimOp::TupleMake, &[hd0, rv0[0]], f_unk(), sp())?;
    b.set_region_results(rbr0, &[cn0])?;
    let (bbr0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, bn0) = b.emit_const(bbr0, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    b.set_region_results(bbr0, &[bn0])?;
    let (_, go0) = b.emit_gamma(r0, is0, &[p0[0]], &[rbr0, bbr0], &[f_unk()], sp())?;
    b.set_region_results(r0, &[go0[0]])?;

    // Func 1: Untouched helper carrying `module.remaps`, `module.keypaths` (both root and
    // derived with `KeyStep::DynamicKey`), AND an `AliasClass::Region(r1)` edge fact!
    let (_f1, r1, p1) = b.begin_function(
        f_helper,
        &[
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_fn_int()),
            ParamSpec::new(f_int()),
        ],
        false,
        sp(),
    )?;
    let mut reg_fact = f_unk();
    reg_fact.alias = AliasClass::Region(r1);
    let root_kp = ValueKeyPath::root(
        p1[0],
        KeyPath::from_steps(vec![KeyStep::Rank(0)]),
        OriginDescriptor::synthetic(),
    );
    let (_, disc_out) = b.emit_discard(
        r1,
        p1[0],
        p1[1],
        false,
        EmptyLevelPolicy::PreserveEmpty,
        Some(root_kp),
        reg_fact,
        sp(),
    )?;
    let (_, derived_out) = b.emit_prim(r1, PrimOp::TupleMake, &[disc_out, p1[2]], f_unk(), sp())?;
    b.attach_keypath(ValueKeyPath::derived(
        derived_out,
        disc_out,
        LineageTransform::Widen,
        KeyPath::from_steps(vec![KeyStep::Rank(0), KeyStep::DynamicKey(p1[2])]),
        OriginDescriptor::synthetic(),
    ))?;
    b.set_region_results(r1, &[derived_out])?;

    // Func 2: TRMC-shaped function whose recursive branch contains a remap-annotated `Discard`
    // -> MUST be skipped from TRMC lowering, preserving its `NodeRemapInfo`!
    let (f2, r2, p2) = b.begin_function(
        f_trmc_remap,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_fn_int())],
        false,
        sp(),
    )?;
    let (_, nil2) = b.emit_const(r2, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    let (_, is2) = b.emit_prim(r2, PrimOp::Eq, &[p2[0], nil2], f_bool(), sp())?;
    let (rbr2, rps2) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_fn_int())],
    )?;
    let (_, hd2) = b.emit_prim(rbr2, PrimOp::TupleGet(0), &[rps2[0]], f_unk(), sp())?;
    let (_, hd2_d) = b.emit_discard(
        rbr2,
        hd2,
        rps2[1],
        false,
        EmptyLevelPolicy::PreserveEmpty,
        None,
        f_unk(),
        sp(),
    )?;
    let (_, tl2) = b.emit_prim(rbr2, PrimOp::TupleGet(1), &[rps2[0]], f_unk(), sp())?;
    let (_, rv2) = b.emit_apply(
        rbr2,
        ApplyTarget::Direct(f2),
        &[tl2, rps2[1]],
        &[f_unk()],
        sp(),
    )?;
    let (_, cn2) = b.emit_prim(rbr2, PrimOp::TupleMake, &[hd2_d, rv2[0]], f_unk(), sp())?;
    b.set_region_results(rbr2, &[cn2])?;
    let (bbr2, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_fn_int())],
    )?;
    let (_, bn2) = b.emit_const(bbr2, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    b.set_region_results(bbr2, &[bn2])?;
    let (_, go2) = b.emit_gamma(r2, is2, &[p2[0], p2[1]], &[rbr2, bbr2], &[f_unk()], sp())?;
    b.set_region_results(r2, &[go2[0]])?;

    // Func 3: TRMC-shaped function carrying a `ValueKeyPath` -> MUST be skipped from TRMC!
    let (f3, r3, p3) = b.begin_function(f_trmc_kp, &[ParamSpec::new(f_unk())], false, sp())?;
    b.attach_keypath(ValueKeyPath::root(
        p3[0],
        KeyPath::from_steps(vec![KeyStep::Rank(7)]),
        OriginDescriptor::synthetic(),
    ))?;
    let (_, nil3) = b.emit_const(r3, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    let (_, is3) = b.emit_prim(r3, PrimOp::Eq, &[p3[0], nil3], f_bool(), sp())?;
    let (rbr3, rps3) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd3) = b.emit_prim(rbr3, PrimOp::TupleGet(0), &[rps3[0]], f_int(), sp())?;
    let (_, tl3) = b.emit_prim(rbr3, PrimOp::TupleGet(1), &[rps3[0]], f_unk(), sp())?;
    let (_, rv3) = b.emit_apply(rbr3, ApplyTarget::Direct(f3), &[tl3], &[f_unk()], sp())?;
    let (_, cn3) = b.emit_prim(rbr3, PrimOp::TupleMake, &[hd3, rv3[0]], f_unk(), sp())?;
    b.set_region_results(rbr3, &[cn3])?;
    let (bbr3, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, bn3) = b.emit_const(bbr3, ConstVal::Atom(nil_tag), f_unk(), sp())?;
    b.set_region_results(bbr3, &[bn3])?;
    let (_, go3) = b.emit_gamma(r3, is3, &[p3[0]], &[rbr3, bbr3], &[f_unk()], sp())?;
    b.set_region_results(r3, &[go3[0]])?;

    let m = b.finish();
    validate_module(&m)?;
    assert_eq!(m.remaps.len(), 2);
    assert_eq!(m.keypaths.len(), 3);

    let (out, lowered) = lower_trmc_module(&m)?;
    validate_module(&out)?;
    assert_eq!(lowered.len(), 1, "only func 0 should lower as TRMC");
    assert_eq!(lowered[0].func, FuncId(0));

    // All `remaps` preserved & remapped to actual `PrimOp::Discard` nodes in `out`!
    assert_eq!(out.remaps.len(), 2);
    for info in &out.remaps {
        assert!(matches!(
            out.nodes.get(info.node).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::Discard))
        ));
    }

    // All `keypaths` preserved & remapped cleanly (including `source` and `DynamicKey`)!
    assert_eq!(out.keypaths.len(), 3);
    assert!(out.keypaths.iter().any(|kp| {
        kp.source.is_some()
            && kp
                .keypath
                .as_slice()
                .iter()
                .any(|s| matches!(s, KeyStep::DynamicKey(_)))
    }));

    // Verify `AliasClass::Region` on helper function's discard output remapped to new `f1.body`!
    let new_r1: RegionId = out.funcs.get(FuncId(1)).ok_or("missing func 1")?.body;
    assert_ne!(new_r1, r1, "TRMC lowering must shift helper RegionId");
    assert!(
        out.edge_facts
            .iter()
            .any(|ef| ef.alias == AliasClass::Region(new_r1)),
        "AliasClass::Region must remap to new helper body region"
    );

    let (plan, rc_plan) = plan_reuse_loop_with_trmc(&out, lowered, &interner)?;
    verify_reuse_loop_plan(&out, &rc_plan, &plan, &interner)?;
    Ok(())
}
