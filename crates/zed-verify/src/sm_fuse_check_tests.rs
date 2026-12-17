//! Unit tests for `zed-verify::sm_fuse_check`.

use zed_ds::Id;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ForkMode, FuncId, JoinMode, ModuleBuilder, NodeId,
    ParForkEmitSpec, ParamSpec, PortOp, PrimOp, RegionKind, WorkQuantum, ZirModule, ZirType,
    alpha_hash_module,
};

use super::*;

#[derive(Clone, Copy)]
enum ExtraOp {
    Div,
    AtomWrap,
    PortCall,
    ParFork,
    ElseHandle,
    Apply,
}

fn make_unfused_pair(
    interner: &mut Interner,
    producer_extra: Option<ExtraOp>,
    escape_mid: bool,
    len_escapes: bool,
    use_gamma_guard: bool,
) -> (ZirModule, FuncId, NodeId, NodeId) {
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let a_f = EdgeFact::typed(arr_ty.clone());
    let mut b = ModuleBuilder::new();
    let (root, root_params) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("root");
    let n_param = root_params[0];
    let fn_sym = interner.intern("pipeline");
    let fid = b.add_function(fn_sym, root, true, sp).expect("fn");
    let (_, zero) = b
        .emit_const(root, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("0");
    let (_, one) = b
        .emit_const(root, ConstVal::Int(Int::one()), i_f.clone(), sp)
        .expect("1");
    let (_, empty_arr) = b
        .emit_prim(root, PrimOp::ArrayMake, &[], a_f.clone(), sp)
        .expect("arr");

    // Producer Theta
    let is_port = matches!(producer_extra, Some(ExtraOp::PortCall));
    let port_sym = interner.intern("io");
    let mut p_param_specs = vec![
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, arr_ty.clone()),
    ];
    let mut p_inits = vec![zero, empty_arr];
    let mut p_out_facts = vec![i_f.clone(), a_f.clone()];
    if is_port {
        let (_, u0) = b
            .emit_const(root, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)
            .expect("u0");
        let (_, st0) = b
            .emit_port_call(
                root,
                port_sym,
                PortOp::Push,
                &[u0, zero],
                &[EdgeFact::typed(ZirType::State(port_sym))],
                sp,
            )
            .expect("st0");
        p_param_specs.push(ParamSpec::typed(None, ZirType::State(port_sym)));
        p_inits.push(st0[0]);
        p_out_facts.push(EdgeFact::typed(ZirType::State(port_sym)));
    }
    let (prod_body, p_params) = b
        .create_region(RegionKind::ThetaBody, &p_param_specs)
        .expect("prod_body");
    let (p_i, p_arr) = (p_params[0], p_params[1]);
    let (_, p_arr2) = b
        .emit_prim(prod_body, PrimOp::ArrayPush, &[p_arr, p_i], a_f.clone(), sp)
        .expect("push");
    let mut p_st_next = None;
    if let Some(extra) = producer_extra {
        match extra {
            ExtraOp::Div => {
                let _ = b.emit_prim(prod_body, PrimOp::Div, &[p_i, one], i_f.clone(), sp);
            }
            ExtraOp::AtomWrap => {
                let fail = interner.intern("bad");
                let _ = b.emit_prim(prod_body, PrimOp::AtomWrap(fail), &[p_i], i_f.clone(), sp);
            }
            ExtraOp::PortCall => {
                let (_, st1) = b
                    .emit_port_call(
                        prod_body,
                        port_sym,
                        PortOp::Push,
                        &[p_params[2], p_i],
                        &[EdgeFact::typed(ZirType::State(port_sym))],
                        sp,
                    )
                    .expect("st1");
                p_st_next = Some(st1[0]);
            }
            ExtraOp::ParFork => {
                let (b0, p0) = b
                    .create_region(
                        RegionKind::ParForkBranch,
                        &[ParamSpec::typed(None, ZirType::Int)],
                    )
                    .expect("b0");
                b.set_region_results(b0, &[p0[0]]).expect("r0");
                let (b1, p1) = b
                    .create_region(
                        RegionKind::ParForkBranch,
                        &[ParamSpec::typed(None, ZirType::Int)],
                    )
                    .expect("b1");
                b.set_region_results(b1, &[p1[0]]).expect("r1");
                let _ = b.emit_par_fork(
                    prod_body,
                    ParForkEmitSpec {
                        fork_mode: ForkMode::Always,
                        join_mode: JoinMode::All,
                        spec_arm_mask: 0,
                        guard: None,
                        forwarded_inputs: &[p_i],
                        branches: &[b0, b1],
                        branch_quanta: vec![WorkQuantum::ZERO, WorkQuantum::ZERO],
                        spec_mem_headroom_pct: 0,
                        cryptosafe: false,
                        out_facts: &[i_f.clone(), i_f.clone()],
                    },
                    sp,
                );
            }
            ExtraOp::ElseHandle => {
                let (inner, _) = b.create_region(RegionKind::ElseBody, &[]).expect("inner");
                b.set_region_results(inner, &[p_i]).expect("ri");
                let (def, _) = b
                    .create_region(
                        RegionKind::ElseHandler,
                        &[ParamSpec::typed(None, ZirType::Int)],
                    )
                    .expect("def");
                b.set_region_results(def, &[zero]).expect("rd");
                let _ = b.emit_else_handle(
                    prod_body,
                    inner,
                    &[],
                    Some(def),
                    &[],
                    std::slice::from_ref(&i_f),
                    sp,
                );
            }
            ExtraOp::Apply => {
                let _ = b.emit_apply(
                    prod_body,
                    ApplyTarget::Direct(fid),
                    &[p_i],
                    std::slice::from_ref(&i_f),
                    sp,
                );
            }
        }
    }
    let (_, p_i_next) = b
        .emit_prim(prod_body, PrimOp::Add, &[p_i, one], i_f.clone(), sp)
        .expect("add");
    let (_, p_cont) = b
        .emit_prim(prod_body, PrimOp::Lt, &[p_i_next, n_param], b_f.clone(), sp)
        .expect("lt");
    let mut p_res = vec![p_cont, p_i_next, p_arr2];
    if let Some(st) = p_st_next {
        p_res.push(st);
    }
    b.set_region_results(prod_body, &p_res).expect("prod_res");
    let (prod_nid, prod_outs) = b
        .emit_theta(root, prod_body, &p_inits, &p_out_facts, sp)
        .expect("prod_theta");
    let mid = prod_outs[1];

    let (_, mid_len) = b
        .emit_prim(root, PrimOp::ArrayLen, &[mid], i_f.clone(), sp)
        .expect("len");
    let (cons_body, c_params) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("cons_body");
    let (c_i, c_sum) = (c_params[0], c_params[1]);
    let (_, elem) = b
        .emit_prim(cons_body, PrimOp::ArrayGet, &[mid, c_i], i_f.clone(), sp)
        .expect("get");
    let (_, c_sum2) = b
        .emit_prim(cons_body, PrimOp::Add, &[c_sum, elem], i_f.clone(), sp)
        .expect("add");
    let (_, c_i2) = b
        .emit_prim(cons_body, PrimOp::Add, &[c_i, one], i_f.clone(), sp)
        .expect("inc");
    let (_, c_cont) = b
        .emit_prim(cons_body, PrimOp::Lt, &[c_i2, mid_len], b_f.clone(), sp)
        .expect("lt");
    b.set_region_results(cons_body, &[c_cont, c_i2, c_sum2])
        .expect("cons_res");
    let (cons_nid, cons_sum) = if use_gamma_guard {
        let (_, has_elems) = b
            .emit_prim(root, PrimOp::Gt, &[mid_len, zero], b_f.clone(), sp)
            .expect("gt");
        let (br_empty, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("br0");
        b.set_region_results(br_empty, &[zero]).expect("r_br0");
        let (br_run, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("br1");
        let (_, c_outs) = b
            .emit_theta(
                br_run,
                cons_body,
                &[zero, zero],
                &[i_f.clone(), i_f.clone()],
                sp,
            )
            .expect("ct");
        b.set_region_results(br_run, &[c_outs[1]]).expect("r_br1");
        let (gnid, gouts) = b
            .emit_gamma(
                root,
                has_elems,
                &[],
                &[br_empty, br_run],
                std::slice::from_ref(&i_f),
                sp,
            )
            .expect("gamma");
        (gnid, gouts[0])
    } else {
        let (cnid, c_outs) = b
            .emit_theta(
                root,
                cons_body,
                &[zero, zero],
                &[i_f.clone(), i_f.clone()],
                sp,
            )
            .expect("ct");
        (cnid, c_outs[1])
    };

    let final_val = if escape_mid {
        let (_, extra_get) = b
            .emit_prim(root, PrimOp::ArrayGet, &[mid, zero], i_f.clone(), sp)
            .expect("eg");
        b.emit_prim(root, PrimOp::Add, &[cons_sum, extra_get], i_f, sp)
            .expect("ea")
            .1
    } else if len_escapes {
        b.emit_prim(root, PrimOp::Add, &[cons_sum, mid_len], i_f, sp)
            .expect("el")
            .1
    } else {
        cons_sum
    };
    b.set_region_results(root, &[final_val]).expect("root_res");
    (b.finish(), fid, prod_nid, cons_nid)
}

fn make_fused_module(interner: &mut Interner) -> ZirModule {
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (root, rp) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("root");
    let fn_sym = interner.intern("pipeline");
    let _ = b.add_function(fn_sym, root, true, sp).expect("fn");
    let (_, zero) = b
        .emit_const(root, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("0");
    let (_, one) = b
        .emit_const(root, ConstVal::Int(Int::one()), i_f.clone(), sp)
        .expect("1");
    let (body, bp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("body");
    let (_, sum2) = b
        .emit_prim(body, PrimOp::Add, &[bp[1], bp[0]], i_f.clone(), sp)
        .expect("add");
    let (_, i2) = b
        .emit_prim(body, PrimOp::Add, &[bp[0], one], i_f.clone(), sp)
        .expect("inc");
    let (_, cont) = b
        .emit_prim(body, PrimOp::Lt, &[i2, rp[0]], b_f, sp)
        .expect("lt");
    b.set_region_results(body, &[cont, i2, sum2]).expect("res");
    let (_, outs) = b
        .emit_theta(root, body, &[zero, zero], &[i_f.clone(), i_f], sp)
        .expect("theta");
    b.set_region_results(root, &[outs[1]]).expect("root_res");
    b.finish()
}

fn build_cert_for(
    pre: &ZirModule,
    post: &ZirModule,
    prod: NodeId,
    cons: NodeId,
    early_exit: bool,
    total: bool,
    interner: &Interner,
) -> SmFuseCert {
    build_sm_fuse_cert(SmFuseCertSpec {
        pre_module_digest: alpha_hash_module(pre, interner).expect("pre hash"),
        post_module_digest: alpha_hash_module(post, interner).expect("post hash"),
        producer_loop_node: prod,
        consumer_loop_node: cons,
        producer_state_arity: 1,
        consumer_state_arity: 1,
        early_exit_short_circuit: early_exit,
        producer_proved_total: total,
    })
}

#[test]
fn accepts_valid_fused_cert_and_gamma_guard() {
    let mut interner = Interner::new();
    let (pre, _, prod, cons) = make_unfused_pair(&mut interner, None, false, false, true);
    let post = make_fused_module(&mut interner);
    let cert = build_cert_for(&pre, &post, prod, cons, true, true, &interner);
    let report = verify_sm_fuse_cert(&pre, &post, &cert, &interner).expect("valid");
    assert_eq!(report.grade, Grade::Proved);
    assert_eq!(report.producer_loop_node, prod);
    assert_eq!(report.consumer_loop_node, cons);
    assert!(report.early_exit_short_circuit);
    assert!(report.producer_proved_total);
    assert_eq!(report.pre_collection_ops, 2);
    assert_eq!(report.post_collection_ops, 0);
}

#[test]
fn rejects_tampered_digests_and_invalid_nodes() {
    let mut interner = Interner::new();
    let (pre, _, prod, cons) = make_unfused_pair(&mut interner, None, false, false, false);
    let post = make_fused_module(&mut interner);

    let mut cert = build_cert_for(&pre, &post, prod, cons, false, true, &interner);
    cert.cert_digest = Digest::from_bytes([0xAA; 32]);
    assert_eq!(
        verify_sm_fuse_cert(&pre, &post, &cert, &interner),
        Err(SmFuseCertError::CertDigestMismatch)
    );

    let bad_pre = build_sm_fuse_cert(SmFuseCertSpec {
        pre_module_digest: Digest::from_bytes([0x11; 32]),
        post_module_digest: alpha_hash_module(&post, &interner).expect("h"),
        producer_loop_node: prod,
        consumer_loop_node: cons,
        producer_state_arity: 1,
        consumer_state_arity: 1,
        early_exit_short_circuit: false,
        producer_proved_total: true,
    });
    assert_eq!(
        verify_sm_fuse_cert(&pre, &post, &bad_pre, &interner),
        Err(SmFuseCertError::PreDigestMismatch)
    );

    let bad_post = build_sm_fuse_cert(SmFuseCertSpec {
        pre_module_digest: alpha_hash_module(&pre, &interner).expect("h"),
        post_module_digest: Digest::from_bytes([0x22; 32]),
        producer_loop_node: prod,
        consumer_loop_node: cons,
        producer_state_arity: 1,
        consumer_state_arity: 1,
        early_exit_short_circuit: false,
        producer_proved_total: true,
    });
    assert_eq!(
        verify_sm_fuse_cert(&pre, &post, &bad_post, &interner),
        Err(SmFuseCertError::PostDigestMismatch)
    );

    let same = build_cert_for(&pre, &post, prod, prod, false, true, &interner);
    assert_eq!(
        verify_sm_fuse_cert(&pre, &post, &same, &interner),
        Err(SmFuseCertError::InvalidConsumerNode(prod))
    );

    let bad_prod = NodeId::from_u32(9999);
    let missing = build_cert_for(&pre, &post, bad_prod, cons, false, true, &interner);
    assert_eq!(
        verify_sm_fuse_cert(&pre, &post, &missing, &interner),
        Err(SmFuseCertError::InvalidProducerNode(bad_prod))
    );

    let non_loop = NodeId::from_u32(0);
    let bad_cons = build_cert_for(&pre, &post, prod, non_loop, false, true, &interner);
    assert_eq!(
        verify_sm_fuse_cert(&pre, &post, &bad_cons, &interner),
        Err(SmFuseCertError::InvalidConsumerNode(non_loop))
    );

    let unelim = build_cert_for(&pre, &pre, prod, cons, false, true, &interner);
    assert_eq!(
        verify_sm_fuse_cert(&pre, &pre, &unelim, &interner),
        Err(SmFuseCertError::IntermediateNotEliminated {
            pre_ops: 2,
            post_ops: 2,
        })
    );
}

#[test]
fn rejects_isolation_boundaries() {
    let mut interner = Interner::new();
    let post = make_fused_module(&mut interner);

    let (mut pre_crypto, fid, prod, cons) =
        make_unfused_pair(&mut interner, None, false, false, false);
    pre_crypto.cryptosafe_funcs.push(fid);
    let cert = build_cert_for(&pre_crypto, &post, prod, cons, false, true, &interner);
    assert_eq!(
        verify_sm_fuse_cert(&pre_crypto, &post, &cert, &interner),
        Err(SmFuseCertError::ForbiddenIsolationBoundary("@cryptosafe"))
    );

    let (mut pre_memo, fid, prod, cons) =
        make_unfused_pair(&mut interner, None, false, false, false);
    pre_memo.memoized_funcs.push(fid);
    let cert = build_cert_for(&pre_memo, &post, prod, cons, false, true, &interner);
    assert_eq!(
        verify_sm_fuse_cert(&pre_memo, &post, &cert, &interner),
        Err(SmFuseCertError::ForbiddenIsolationBoundary("@memoized"))
    );

    let (pre_port, _, prod, cons) =
        make_unfused_pair(&mut interner, Some(ExtraOp::PortCall), false, false, false);
    let cert = build_cert_for(&pre_port, &post, prod, cons, false, true, &interner);
    assert_eq!(
        verify_sm_fuse_cert(&pre_port, &post, &cert, &interner),
        Err(SmFuseCertError::ForbiddenIsolationBoundary("PortCall"))
    );

    let (pre_par, _, prod, cons) =
        make_unfused_pair(&mut interner, Some(ExtraOp::ParFork), false, false, false);
    let cert = build_cert_for(&pre_par, &post, prod, cons, false, true, &interner);
    assert_eq!(
        verify_sm_fuse_cert(&pre_par, &post, &cert, &interner),
        Err(SmFuseCertError::ForbiddenIsolationBoundary("ParFork"))
    );
}

#[path = "sm_fuse_check_tests_extra.rs"]
mod extra;
