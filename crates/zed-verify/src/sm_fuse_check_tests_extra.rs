//! Additional adversarial tests for [`crate::sm_fuse_check`].

#![forbid(unsafe_code)]

use super::*;

#[test]
fn rejects_escaping_intermediate_and_unsound_early_exit() {
    let mut interner = Interner::new();
    let post = make_fused_module(&mut interner);

    let (pre_esc, _, prod, cons) = make_unfused_pair(&mut interner, None, true, false, false);
    let cert = build_cert_for(&pre_esc, &post, prod, cons, false, true, &interner);
    assert!(matches!(
        verify_sm_fuse_cert(&pre_esc, &post, &cert, &interner),
        Err(SmFuseCertError::EscapingIntermediateCollection(_))
    ));

    let (pre_len_esc, _, prod, cons) = make_unfused_pair(&mut interner, None, false, true, false);
    let cert = build_cert_for(&pre_len_esc, &post, prod, cons, false, true, &interner);
    assert!(matches!(
        verify_sm_fuse_cert(&pre_len_esc, &post, &cert, &interner),
        Err(SmFuseCertError::EscapingIntermediateCollection(_))
    ));

    let (pre_ok, _, prod, cons) = make_unfused_pair(&mut interner, None, false, false, false);
    let cert_not_total = build_cert_for(&pre_ok, &post, prod, cons, true, false, &interner);
    assert!(matches!(
        verify_sm_fuse_cert(&pre_ok, &post, &cert_not_total, &interner),
        Err(SmFuseCertError::UnsoundEarlyExitShortCircuit(_))
    ));

    for extra in [
        ExtraOp::Div,
        ExtraOp::AtomWrap,
        ExtraOp::ElseHandle,
        ExtraOp::Apply,
    ] {
        let (pre_fallible, _, prod, cons) =
            make_unfused_pair(&mut interner, Some(extra), false, false, false);
        let cert = build_cert_for(&pre_fallible, &post, prod, cons, true, true, &interner);
        let res = verify_sm_fuse_cert(&pre_fallible, &post, &cert, &interner);
        assert!(
            matches!(res, Err(SmFuseCertError::UnsoundEarlyExitShortCircuit(_))),
            "unexpected: {res:?}"
        );
    }
}

#[test]
fn rejects_invalid_modules_and_non_loop_producer() {
    let mut interner = Interner::new();
    let (pre, _, prod, cons) = make_unfused_pair(&mut interner, None, false, false, false);
    let post = make_fused_module(&mut interner);
    let cert = build_cert_for(&pre, &post, prod, cons, false, true, &interner);

    let mut bad_pre = pre.clone();
    bad_pre.funcs.get_mut(zed_zir::FuncId(0)).expect("f").body = zed_zir::RegionId(999);
    assert!(matches!(
        verify_sm_fuse_cert(&bad_pre, &post, &cert, &interner),
        Err(SmFuseCertError::InvalidPreModule(_))
    ));
    let mut bad_post = post.clone();
    bad_post.funcs.get_mut(zed_zir::FuncId(0)).expect("f").body = zed_zir::RegionId(999);
    assert!(matches!(
        verify_sm_fuse_cert(&pre, &bad_post, &cert, &interner),
        Err(SmFuseCertError::InvalidPostModule(_))
    ));

    let bad_prod_cert = build_cert_for(&pre, &post, NodeId(0), cons, false, true, &interner);
    assert!(matches!(
        verify_sm_fuse_cert(&pre, &post, &bad_prod_cert, &interner),
        Err(SmFuseCertError::InvalidProducerNode(NodeId(0)))
    ));
}

#[test]
fn rejects_returned_mid_and_port_call_early_exit() {
    let mut interner = Interner::new();
    let post = make_fused_module(&mut interner);
    let (pre_port, _, prod, cons) =
        make_unfused_pair(&mut interner, Some(ExtraOp::PortCall), false, false, false);
    // PortCall hits isolation first, and find_fallible_op_in_subtree also flags it if called directly.
    let cert_p = build_cert_for(&pre_port, &post, prod, cons, true, true, &interner);
    assert!(verify_sm_fuse_cert(&pre_port, &post, &cert_p, &interner).is_err());

    let (mut pre_ret, fid, prod, cons) =
        make_unfused_pair(&mut interner, None, false, false, false);
    let mid = pre_ret.node_outputs(prod).expect("outs")[1];
    let root = pre_ret.funcs.get(fid).expect("f").body;
    pre_ret.regions.get_mut(root).expect("r").results = vec![mid];
    let cert_r = build_cert_for(&pre_ret, &post, prod, cons, false, true, &interner);
    assert!(matches!(
        verify_sm_fuse_cert(&pre_ret, &post, &cert_r, &interner),
        Err(SmFuseCertError::EscapingIntermediateCollection(_))
    ));
}

#[test]
fn finds_owning_func_for_nested_loop_and_invalid_node() {
    let mut interner = Interner::new();
    let (mut pre, fid, prod, cons) = make_unfused_pair(&mut interner, None, false, false, true);
    let post = make_fused_module(&mut interner);
    // Use the inner Theta inside the consumer's Gamma branch to exercise recursive owner search.
    let inner_theta = (0..pre.nodes.len())
        .map(|i| NodeId(i as u32))
        .find(|&nid| {
            nid != prod
                && pre.nodes.get(nid).is_some_and(|n| {
                    matches!(n.kind, zed_zir::NodeKind::Theta { .. })
                        && n.region != pre.funcs.get(fid).expect("f").body
                })
        })
        .expect("inner consumer theta");
    let cert = build_cert_for(&pre, &post, prod, inner_theta, false, true, &interner);
    assert!(matches!(
        verify_sm_fuse_cert(&pre, &post, &cert, &interner),
        Err(SmFuseCertError::EscapingIntermediateCollection(_))
    ));

    // Non-existent node id exercises find_owning_func -> None -> InvalidConsumerNode.
    let bad_cons = build_cert_for(&pre, &post, prod, NodeId(9999), false, true, &interner);
    assert!(matches!(
        verify_sm_fuse_cert(&pre, &post, &bad_cons, &interner),
        Err(SmFuseCertError::InvalidConsumerNode(NodeId(9999)))
    ));
    let _ = cons;
    let _ = &mut pre;
}

#[test]
fn verifies_distinct_owner_funcs_and_consumer_isolation() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let a_f = EdgeFact::typed(arr_ty.clone());
    let mut b = ModuleBuilder::new();

    let (r1, p1) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("r1");
    let _f1 = b
        .add_function(interner.intern("prod_f"), r1, true, sp)
        .expect("f1");
    let (_, z1) = b
        .emit_const(r1, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("z1");
    let (_, mk) = b
        .emit_prim(r1, PrimOp::ArrayMake, &[], a_f.clone(), sp)
        .expect("mk");
    let (pb, pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, arr_ty),
            ],
        )
        .expect("pb");
    let (_, pa) = b
        .emit_prim(pb, PrimOp::ArrayPush, &[pp[1], pp[0]], a_f.clone(), sp)
        .expect("push");
    let (_, pc) = b
        .emit_prim(pb, PrimOp::Lt, &[pp[0], p1[0]], b_f.clone(), sp)
        .expect("lt");
    b.set_region_results(pb, &[pc, pp[0], pa]).expect("pbr");
    let (prod, po) = b
        .emit_theta(r1, pb, &[z1, mk], &[i_f.clone(), a_f], sp)
        .expect("pt");
    b.set_region_results(r1, &[po[0]]).expect("r1r");

    let (r2, p2) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("r2");
    let f2 = b
        .add_function(interner.intern("cons_f"), r2, true, sp)
        .expect("f2");
    let (_, z2) = b
        .emit_const(r2, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("z2");
    let (cb, cp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("cb");
    let (_, cc) = b
        .emit_prim(cb, PrimOp::Lt, &[cp[0], p2[0]], b_f, sp)
        .expect("lt2");
    b.set_region_results(cb, &[cc, cp[0]]).expect("cbr");
    let (cons, co) = b.emit_theta(r2, cb, &[z2], &[i_f], sp).expect("ct");
    b.set_region_results(r2, &[co[0]]).expect("r2r");

    let mut pre = b.finish();
    let post = make_fused_module(&mut interner);
    let cert = build_cert_for(&pre, &post, prod, cons, false, true, &interner);
    assert!(verify_sm_fuse_cert(&pre, &post, &cert, &interner).is_ok());

    pre.memoized_funcs.push(f2);
    let cert_memo = build_cert_for(&pre, &post, prod, cons, false, true, &interner);
    assert!(matches!(
        verify_sm_fuse_cert(&pre, &post, &cert_memo, &interner),
        Err(SmFuseCertError::ForbiddenIsolationBoundary("@memoized"))
    ));
}
