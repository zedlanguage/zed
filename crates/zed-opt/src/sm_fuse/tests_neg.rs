//! Negative-shape & rejection branch coverage tests for `zed-opt::sm_fuse`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PortOp, PrimOp, RegionId,
    RegionKind, ZirType,
};

use super::emit_helpers::clone_plain_node;
use super::emit_zir::inline_direct_call_in_region;
use super::extract::{
    extract_consumer, extract_producer, is_const_bool, is_const_int, unwrap_loop_node,
    violates_isolation,
};
use super::product::{find_inter_proc_candidate, find_intra_proc_candidate, intermediate_escapes};
use super::*;

fn base_facts() -> (Span, EdgeFact, EdgeFact, ZirType, EdgeFact) {
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    (
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        arr_ty.clone(),
        EdgeFact::typed(arr_ty),
    )
}

/// Exercises negative branches in `extract.rs`, `extract_consumer.rs`, `product.rs`, and `emit_zir.rs`.
#[test]
fn rejects_malformed_and_disallowed_shapes_cleanly() {
    let mut interner = Interner::new();
    let (sp, i_f, _b_f, arr_ty, a_f) = base_facts();
    let mut b = ModuleBuilder::new();
    let (root, rp) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Bool),
            ],
        )
        .expect("root");
    let fid = b
        .add_function(interner.intern("neg"), root, true, sp)
        .expect("fn");
    let (_, zero) = b
        .emit_const(root, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("0");
    let (_, two) = b
        .emit_const(root, ConstVal::Int(Int::from(2)), i_f.clone(), sp)
        .expect("2");
    let (_, mk1) = b
        .emit_prim(root, PrimOp::ArrayMake, &[], a_f.clone(), sp)
        .expect("mk1");
    let (_, mk2) = b
        .emit_prim(root, PrimOp::ArrayMake, &[], a_f.clone(), sp)
        .expect("mk2");

    // 1. 3-branch Gamma -> unwrap_loop_node returns None
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("b0");
    b.set_region_results(b0, &[zero]).expect("b0r");
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("b1");
    b.set_region_results(b1, &[zero]).expect("b1r");
    let (b2, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("b2");
    b.set_region_results(b2, &[zero]).expect("b2r");
    let (g3, _) = b
        .emit_gamma(
            root,
            rp[1],
            &[],
            &[b0, b1, b2],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("g3");

    // 2. Producer with 2 empty ArrayMake slots -> extract_producer returns None
    let (p2b, p2p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, arr_ty.clone()),
                ParamSpec::typed(None, arr_ty.clone()),
            ],
        )
        .expect("p2b");
    b.set_region_results(p2b, &[rp[1], p2p[0], p2p[1]])
        .expect("p2br");
    let (two_coll, _) = b
        .emit_theta(root, p2b, &[mk1, mk2], &[a_f.clone(), a_f.clone()], sp)
        .expect("p2t");

    // 3. Producer with nested Theta reading coll + PortCall -> extract_producer None & violates_isolation true
    let (p3b, p3p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, arr_ty.clone())],
        )
        .expect("p3b");
    let (inner_t, _) = b.create_region(RegionKind::ThetaBody, &[]).expect("it");
    let _ = b
        .emit_prim(inner_t, PrimOp::ArrayLen, &[p3p[0]], i_f.clone(), sp)
        .expect("ilen");
    b.set_region_results(inner_t, &[rp[1]]).expect("itr");
    let _ = b.emit_theta(p3b, inner_t, &[], &[], sp).expect("ith");
    let _ = b
        .emit_port_call(
            p3b,
            interner.intern("io"),
            PortOp::Push,
            &[],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("pc");
    b.set_region_results(p3b, &[rp[1], p3p[0]]).expect("p3br");
    let (nested_coll, _) = b
        .emit_theta(root, p3b, &[mk1], std::slice::from_ref(&a_f), sp)
        .expect("p3t");

    // 4. Producer with self-push / ArrayLen touching coll -> rejected
    let (p4b, p4p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, arr_ty.clone())],
        )
        .expect("p4b");
    let _ = b
        .emit_prim(p4b, PrimOp::ArrayLen, &[p4p[0]], i_f.clone(), sp)
        .expect("al");
    b.set_region_results(p4b, &[rp[1], p4p[0]]).expect("p4br");
    let (bad_use_coll, _) = b
        .emit_theta(root, p4b, &[mk1], std::slice::from_ref(&a_f), sp)
        .expect("p4t");

    // 5. Consumer with step=2 (non-unit) & no ArrayLen -> rejected
    let (c1b, c1p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("c1b");
    let (_, c1n) = b
        .emit_prim(c1b, PrimOp::Add, &[c1p[0], two], i_f.clone(), sp)
        .expect("add2");
    b.set_region_results(c1b, &[rp[1], c1n]).expect("c1br");
    let (bad_cons, _) = b
        .emit_theta(root, c1b, &[zero], std::slice::from_ref(&i_f), sp)
        .expect("c1t");

    // 6. Recursive callee -> callee_eligible returns false
    let (rec_r, rec_p) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("rr");
    let rec_fid = b
        .add_function(interner.intern("rec_f"), rec_r, false, sp)
        .expect("rf");
    let (_, rec_o) = b
        .emit_apply(
            rec_r,
            ApplyTarget::Direct(rec_fid),
            &[rec_p[0]],
            std::slice::from_ref(&a_f),
            sp,
        )
        .expect("ra");
    b.set_region_results(rec_r, &[rec_o[0]]).expect("rrr");

    let (call_n, _) = b
        .emit_apply(root, ApplyTarget::Direct(rec_fid), &[rp[0]], &[a_f], sp)
        .expect("cn");
    b.set_region_results(root, &[zero]).expect("rr");

    let mut module = b.finish();
    assert!(unwrap_loop_node(&module, g3).is_none());
    assert!(extract_producer(&module, two_coll, 4).is_none());
    assert!(extract_producer(&module, nested_coll, 4).is_none());
    assert!(extract_producer(&module, bad_use_coll, 4).is_none());
    assert!(violates_isolation(&module, fid, nested_coll));
    assert!(extract_consumer(&module, bad_cons, mk1).is_none());
    assert!(find_inter_proc_candidate(&module, fid, &SmFuseConfig::default()).is_none());
    assert!(find_intra_proc_candidate(&module, fid, &SmFuseConfig::default()).is_none());

    // Inline arity mismatch returns None (fid takes 2 params, call_n has 1 input).
    assert!(inline_direct_call_in_region(&mut module, fid, root, call_n, fid).is_none());
    // Invalid FuncId -> intermediate_escapes returns true
    let dummy_cons = super::extract::ConsumerAutomaton {
        outer_node: bad_cons,
        theta_node: bad_cons,
        body_region: RegionId(0),
        len_nodes: Vec::new(),
        idx_slot: 0,
        idx_used_in_body: false,
        item_get_nodes: Default::default(),
        idx_inc_node: NodeId(0),
        early_exit: None,
        state_arity: 0,
        outer_to_theta_out: Vec::new(),
        init_values: Vec::new(),
        gamma_param_map: Vec::new(),
    };
    assert!(intermediate_escapes(
        &module,
        zed_zir::FuncId(999),
        mk1,
        &dummy_cons
    ));
    module.cryptosafe_funcs.push(fid);
    assert!(violates_isolation(&module, fid, bad_cons));
    assert!(find_inter_proc_candidate(&module, fid, &SmFuseConfig::default()).is_none());
}

#[test]
fn covers_extract_producer_and_unwrap_rejections() {
    let mut interner = Interner::new();
    let (sp, i_f, b_f, arr_ty, a_f) = base_facts();
    let mut b = ModuleBuilder::new();
    let (root, rp) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Bool),
            ],
        )
        .expect("root");
    let _fid = b
        .add_function(interner.intern("ext_neg"), root, true, sp)
        .expect("fn");
    let (_, zero) = b
        .emit_const(root, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("0");
    let (_, one) = b
        .emit_const(root, ConstVal::Int(Int::one()), i_f.clone(), sp)
        .expect("1");
    let (_, mk) = b
        .emit_prim(root, PrimOp::ArrayMake, &[], a_f.clone(), sp)
        .expect("mk");

    // 1. Gamma with 2 Thetas in br1 -> unwrap_loop_node None
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gb0");
    b.set_region_results(gb0, &[zero]).expect("gb0r");
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gb1");
    let (tb1, _) = b.create_region(RegionKind::ThetaBody, &[]).expect("tb1");
    b.set_region_results(tb1, &[rp[1]]).expect("tb1r");
    let _ = b.emit_theta(gb1, tb1, &[], &[], sp).expect("t1");
    let (tb2, _) = b.create_region(RegionKind::ThetaBody, &[]).expect("tb2");
    b.set_region_results(tb2, &[rp[1]]).expect("tb2r");
    let _ = b.emit_theta(gb1, tb2, &[], &[], sp).expect("t2");
    b.set_region_results(gb1, &[zero]).expect("gb1r");
    let (g_two_theta, _) = b
        .emit_gamma(
            root,
            rp[1],
            &[],
            &[gb0, gb1],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("g2t");

    // 2. Gamma where br0 result mismatches Theta init -> unwrap_loop_node None
    let (mb0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("mb0");
    b.set_region_results(mb0, &[one]).expect("mb0r");
    let (mb1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("mb1");
    let (mtb, mtp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("mtb");
    b.set_region_results(mtb, &[rp[1], mtp[0]]).expect("mtbr");
    let (_, mto) = b
        .emit_theta(mb1, mtb, &[zero], std::slice::from_ref(&i_f), sp)
        .expect("mt");
    b.set_region_results(mb1, &[mto[0]]).expect("mb1r");
    let (g_mismatch, _) = b
        .emit_gamma(
            root,
            rp[1],
            &[],
            &[mb0, mb1],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("gm");

    // 3. Producer with 0 emissions -> None
    let (z_pb, z_pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, arr_ty.clone())],
        )
        .expect("zpb");
    b.set_region_results(z_pb, &[rp[1], z_pp[0]]).expect("zpbr");
    let (p_zero_emit, _) = b
        .emit_theta(root, z_pb, &[mk], std::slice::from_ref(&a_f), sp)
        .expect("pz");

    // 4. Producer returning coll in 2 slots -> None
    let (d_pb, d_pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, arr_ty.clone()),
                ParamSpec::typed(None, arr_ty.clone()),
            ],
        )
        .expect("dpb");
    let (_, dp1) = b
        .emit_prim(d_pb, PrimOp::ArrayPush, &[d_pp[0], zero], a_f.clone(), sp)
        .expect("dpu");
    b.set_region_results(d_pb, &[rp[1], dp1, dp1])
        .expect("dpbr");
    let (p_dup_res, _) = b
        .emit_theta(root, d_pb, &[mk, mk], &[a_f.clone(), a_f.clone()], sp)
        .expect("pd");

    // 5. Producer with max_sites exceeded (2 pushes, max_sites = 1)
    let (m_pb, m_pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, arr_ty.clone())],
        )
        .expect("mpb");
    let (_, mp1) = b
        .emit_prim(m_pb, PrimOp::ArrayPush, &[m_pp[0], zero], a_f.clone(), sp)
        .expect("mp1");
    let (_, mp2) = b
        .emit_prim(m_pb, PrimOp::ArrayPush, &[mp1, one], a_f.clone(), sp)
        .expect("mp2");
    b.set_region_results(m_pb, &[rp[1], mp2]).expect("mpbr");
    let (p_two_push, _) = b
        .emit_theta(root, m_pb, &[mk], std::slice::from_ref(&a_f), sp)
        .expect("pm");

    // 6. Producer with ArrayPush(coll, coll) -> rejected
    let (s_pb, s_pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, arr_ty.clone())],
        )
        .expect("spb");
    let (_, sp1) = b
        .emit_prim(
            s_pb,
            PrimOp::ArrayPush,
            &[s_pp[0], s_pp[0]],
            a_f.clone(),
            sp,
        )
        .expect("spu");
    b.set_region_results(s_pb, &[rp[1], sp1]).expect("spbr");
    let (p_self_push, _) = b
        .emit_theta(root, s_pb, &[mk], std::slice::from_ref(&a_f), sp)
        .expect("ps");

    // 7. Producer with Gamma touching coll as input, asymmetric Gamma, and inner Theta taking coll
    let (g_pb, g_pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, arr_ty.clone())],
        )
        .expect("gpb");
    let (ag0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ag0");
    b.set_region_results(ag0, &[g_pp[0]]).expect("ag0r");
    let (ag1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ag1");
    b.set_region_results(ag1, &[mk]).expect("ag1r");
    let (_, ago) = b
        .emit_gamma(
            g_pb,
            rp[1],
            &[],
            &[ag0, ag1],
            std::slice::from_ref(&a_f),
            sp,
        )
        .expect("ag");
    b.set_region_results(g_pb, &[rp[1], ago[0]]).expect("gpbr");
    let (p_asym_gamma, _) = b
        .emit_theta(root, g_pb, &[mk], std::slice::from_ref(&a_f), sp)
        .expect("pag");

    let (t_pb, t_pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, arr_ty.clone())],
        )
        .expect("tpb");
    let (itb, itp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::typed(None, arr_ty)])
        .expect("itb");
    b.set_region_results(itb, &[rp[1], itp[0]]).expect("itbr");
    let (_, ito) = b
        .emit_theta(t_pb, itb, &[t_pp[0]], std::slice::from_ref(&a_f), sp)
        .expect("it");
    b.set_region_results(t_pb, &[rp[1], ito[0]]).expect("tpbr");
    let (p_theta_coll, _) = b.emit_theta(root, t_pb, &[mk], &[a_f], sp).expect("ptc");

    let (_, add_n) = b
        .emit_prim(root, PrimOp::Add, &[rp[0], one], i_f, sp)
        .expect("add");
    b.set_region_results(root, &[add_n]).expect("rr");

    let mut module = b.finish();
    assert!(unwrap_loop_node(&module, g_two_theta).is_none());
    assert!(unwrap_loop_node(&module, g_mismatch).is_none());
    assert!(extract_producer(&module, p_zero_emit, 4).is_none());
    assert!(extract_producer(&module, p_dup_res, 4).is_none());
    assert!(extract_producer(&module, p_two_push, 1).is_none());
    assert!(extract_producer(&module, p_self_push, 4).is_none());
    assert!(extract_producer(&module, p_asym_gamma, 4).is_none());
    assert!(extract_producer(&module, p_theta_coll, 4).is_none());
    assert!(!is_const_int(&module, rp[0], 0));
    assert!(!is_const_int(&module, add_n, 0));
    assert!(!is_const_bool(&module, rp[1], false));
    assert!(!is_const_bool(&module, add_n, false));
    // Exercise clone_plain_node on Theta & invalid node id
    let mut vm = zed_hash::FastHashMap::default();
    assert!(clone_plain_node(&mut module, p_zero_emit, root, &mut vm).is_some());
    assert!(clone_plain_node(&mut module, NodeId(9999), root, &mut vm).is_none());
    // Exercise inline_inter_calls failure paths
    let bad_ic = super::product::InterProcCandidate {
        caller: zed_zir::FuncId(0),
        region: root,
        prod_call: Some((NodeId(9999), zed_zir::FuncId(0))),
        cons_call: None,
    };
    assert!(!inline_inter_calls(&mut module, bad_ic));
    let bad_ic2 = super::product::InterProcCandidate {
        caller: zed_zir::FuncId(0),
        region: root,
        prod_call: None,
        cons_call: Some((NodeId(9999), zed_zir::FuncId(0))),
    };
    assert!(!inline_inter_calls(&mut module, bad_ic2));
    let _ = b_f;
}
