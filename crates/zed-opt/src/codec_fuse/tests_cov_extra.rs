//! Additional structural-rejection branch-coverage tests for `codec_fuse`.

//! Targeted branch-coverage unit tests for `codec_fuse` edge cases, predicates,
//! bare `Theta` producers, swapped operand orders, `Str` carriers, nested `Theta`
//! cloning, and fail-closed structural rejections.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, LineageTransform, ModuleBuilder,
    NodeKind, NodeRemapInfo, ParamSpec, PrimOp, RegionKind, ZirRemapOp, ZirType,
};

use super::cert::CarrierKind;
use super::graph::{scan_region_stage_graph, verify_append_only_buf};
use super::scan::{empty_buffer_init, find_single_elem_get};

fn sp() -> Span {
    Span::synthetic()
}
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn fby() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}
fn farr() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn graph_and_fuse_pair_structural_rejections() {
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec::new(farr()),
                ParamSpec::new(fby()),
                ParamSpec::new(fb()),
            ],
        )
        .unwrap_or_else(|_| unreachable!());
    let (n_c0, c0) = b
        .emit_const(mr, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (n_c1, c1) = b
        .emit_const(mr, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, ea) = b
        .emit_prim(mr, PrimOp::ArrayMake, &[], farr(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, eb) = b
        .emit_prim(mr, PrimOp::BytesMake, &[], fby(), sp())
        .unwrap_or_else(|_| unreachable!());
    // 1) ArrayPush(other, buf) -> rejected (lines 292-294)
    let (r_ap, ap_p) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(farr())])
        .unwrap_or_else(|_| unreachable!());
    let (_, bad_ap) = b
        .emit_prim(r_ap, PrimOp::ArrayPush, &[mp[0], ap_p[0]], farr(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(r_ap, &[mp[2], bad_ap]);
    // 2) BytesConcat(buf, other_bytes) -> rejected (lines 304-306)
    let (r_bc, bc_p) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(fby())])
        .unwrap_or_else(|_| unreachable!());
    let (_, bad_bc) = b
        .emit_prim(r_bc, PrimOp::BytesConcat, &[bc_p[0], mp[1]], fby(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(r_bc, &[mp[2], bad_bc]);
    // 3) Nested Theta using tracked in 2 slots -> rejected (line 321)
    let (r_nt, nt_p) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(farr())])
        .unwrap_or_else(|_| unreachable!());
    let (r_in, in_p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(farr()), ParamSpec::new(farr())],
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(r_in, &[mp[2], in_p[0], in_p[1]]);
    let (_, nt_o) = b
        .emit_node(
            r_nt,
            NodeKind::Theta { body: r_in },
            &[nt_p[0], nt_p[0]],
            &[farr(), farr()],
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(r_nt, &[mp[2], nt_o[0]]);
    // 4) Gamma where neither branch outputs buf, yet one uses tracked (line 377)
    let (r_g1, g1_p) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(farr())])
        .unwrap_or_else(|_| unreachable!());
    let (g1_f, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (_, g1_len) = b
        .emit_prim(g1_f, PrimOp::ArrayLen, &[g1_p[0]], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(g1_f, &[g1_len]);
    let (g1_t, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(g1_t, &[c0]);
    let _ = b
        .emit_gamma(r_g1, mp[2], &[], &[g1_f, g1_t], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(r_g1, &[mp[2], g1_p[0]]);
    // 5) Gamma where branch 0 outputs buf and branch 1 does not (line 380)
    let (r_g2, g2_p) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(farr())])
        .unwrap_or_else(|_| unreachable!());
    let (g2_f, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(g2_f, &[g2_p[0]]);
    let (g2_t, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(g2_t, &[mp[0]]);
    let (_, g2_o) = b
        .emit_gamma(r_g2, mp[2], &[], &[g2_f, g2_t], &[farr()], sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(r_g2, &[mp[2], g2_o[0]]);
    // 6) 3-branch Gamma + 0-emit Theta + non-append Theta + bad false-branch Gamma producer
    let (b3_0, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (b3_1, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (b3_2, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    for br in [b3_0, b3_1, b3_2] {
        let _ = b.set_region_results(br, &[c0]);
    }
    let _ = b
        .emit_gamma(mr, c0, &[], &[b3_0, b3_1, b3_2], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    let (r_zero, zp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(farr())])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(r_zero, &[mp[2], zp[0]]);
    let _ = b
        .emit_node(mr, NodeKind::Theta { body: r_zero }, &[ea], &[farr()], sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b
        .emit_node(mr, NodeKind::Theta { body: r_ap }, &[ea], &[farr()], sp())
        .unwrap_or_else(|_| unreachable!());
    let (r_ok, okp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(farr())])
        .unwrap_or_else(|_| unreachable!());
    let (_, ok_p) = b
        .emit_prim(r_ok, PrimOp::ArrayPush, &[okp[0], c1], farr(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(r_ok, &[mp[2], ok_p]);
    let (bf_f, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(bf_f, &[eb]);
    let (bf_t, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (_, bft_o) = b
        .emit_node(bf_t, NodeKind::Theta { body: r_ok }, &[ea], &[farr()], sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(bf_t, &[bft_o[0]]);
    let _ = b
        .emit_gamma(mr, mp[2], &[], &[bf_f, bf_t], &[farr()], sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(mr, &[c0]);
    let mut m = b.finish();

    assert!(verify_append_only_buf(&m, r_ap, ap_p[0], bad_ap, CarrierKind::Array).is_none());
    assert!(verify_append_only_buf(&m, r_bc, bc_p[0], bad_bc, CarrierKind::Bytes).is_none());
    assert!(verify_append_only_buf(&m, r_nt, nt_p[0], nt_o[0], CarrierKind::Array).is_none());
    assert!(verify_append_only_buf(&m, r_g1, g1_p[0], g1_p[0], CarrierKind::Array).is_none());
    assert!(verify_append_only_buf(&m, r_g2, g2_p[0], g2_o[0], CarrierKind::Array).is_none());
    assert!(scan_region_stage_graph(&m, mr, false).next_pair.is_none());
    assert!(
        super::fuse_pair::hoist_independent_nodes_before_prod(&mut m, mr, n_c1, n_c0).is_none()
    );
    // Cover Gamma with tracked value as direct input & Theta with malformed body results.
    let mut b2 = ModuleBuilder::new();
    let (mr2, mp2) = b2
        .create_region(RegionKind::Function, &[ParamSpec::new(farr())])
        .unwrap_or_else(|_| unreachable!());
    let (_, c0_2) = b2
        .emit_const(mr2, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, ea2) = b2
        .emit_prim(mr2, PrimOp::ArrayMake, &[], farr(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (rg, gp) = b2
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(farr())])
        .unwrap_or_else(|_| unreachable!());
    let (gf, _) = b2
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b2.set_region_results(gf, &[c0_2]);
    let _ = b2
        .emit_gamma(rg, gp[0], &[], &[gf, gf], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b2.set_region_results(rg, &[c0_2, gp[0]]);
    let (rm, _) = b2
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(farr())])
        .unwrap_or_else(|_| unreachable!());
    let _ = b2
        .emit_node(mr2, NodeKind::Theta { body: rm }, &[ea2], &[farr()], sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b2.set_region_results(mr2, &[mp2[0]]);
    let m2 = b2.finish();
    assert!(verify_append_only_buf(&m2, rg, gp[0], gp[0], CarrierKind::Array).is_none());
    assert!(scan_region_stage_graph(&m2, mr2, false).next_pair.is_none());
}

#[test]
fn scan_consumer_and_else_handle_rejections() {
    let mut interner = Interner::new();
    let sym_err = interner.intern("badEncoding");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec::new(farr()),
                ParamSpec::new(fi()),
                ParamSpec::new(fb()),
            ],
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, c0) = b
        .emit_const(mr, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, c1) = b
        .emit_const(mr, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (n_add, v_add) = b
        .emit_prim(mr, PrimOp::Add, &[mp[1], c1], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (n_len, v_len) = b
        .emit_prim(mr, PrimOp::ArrayLen, &[mp[0]], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, v_gt) = b
        .emit_prim(mr, PrimOp::Gt, &[v_len, c0], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, v_eq) = b
        .emit_prim(mr, PrimOp::Eq, &[v_len, c0], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    // ElseHandle for collect_fail_atoms
    let (eh_r, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(eh_r, &[c0]);
    let _ = b.emit_else_handle(
        mr,
        eh_r,
        &[zed_zir::ElseArm {
            atom: sym_err,
            handler: eh_r,
        }],
        None,
        &[],
        &[fi()],
        sp(),
    );
    // region_tree_uses_any in reg.results
    let (res_r, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(res_r, &[mp[1]]);
    // Consumer rejections: 3-branch, param guard, non-gt guard, t_nodes!=1, non-Theta, f_res!=t_res, fv!=init
    let (g3, _) = b
        .emit_gamma(mr, v_gt, &[], &[res_r, res_r, res_r], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    let (gp, _) = b
        .emit_gamma(mr, mp[2], &[], &[res_r, res_r], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    let (geq, _) = b
        .emit_gamma(mr, v_eq, &[], &[res_r, res_r], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    let (t_emp, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(t_emp, &[c0]);
    let (g_emp, _) = b
        .emit_gamma(mr, v_gt, &[], &[t_emp, t_emp], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    let (t_nt, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (_, t_nt_v) = b
        .emit_prim(t_nt, PrimOp::Add, &[c0, c1], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(t_nt, &[t_nt_v]);
    let (g_nt, _) = b
        .emit_gamma(mr, v_gt, &[], &[t_emp, t_nt], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    // Valid Theta body, mismatched f_res != state_inits
    let (cb, cp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, el) = b
        .emit_prim(cb, PrimOp::ArrayGet, &[mp[0], cp[0]], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, sum) = b
        .emit_prim(cb, PrimOp::Add, &[cp[1], el], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, ci) = b
        .emit_prim(cb, PrimOp::Add, &[cp[0], c1], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, cg) = b
        .emit_prim(cb, PrimOp::Lt, &[ci, v_len], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(cb, &[cg, ci, sum]);
    let (bf_bad, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(bf_bad, &[c1]);
    let (bt_ok, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (_, cto) = b
        .emit_node(
            bt_ok,
            NodeKind::Theta { body: cb },
            &[c0, c0],
            &[fi(), fi()],
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(bt_ok, &[cto[1]]);
    let (g_fv, _) = b
        .emit_gamma(mr, v_gt, &[], &[bf_bad, bt_ok], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    let (bf_len, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(bf_len, &[c0, c1]);
    let (g_len, _) = b
        .emit_gamma(mr, v_gt, &[], &[bf_len, bt_ok], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(mr, &[c0]);
    let m = b.finish();

    assert!(empty_buffer_init(&m, v_add).is_none());
    assert!(find_single_elem_get(&m, mr, mp[0], mp[1], n_add, CarrierKind::Array).is_none());
    assert_eq!(super::emit::collect_fail_atoms(&m, mr, None), vec![sym_err]);
    let mut set = zed_hash::FastHashSet::default();
    set.insert(mp[1]);
    assert!(super::scan::region_tree_uses_any(&m, res_r, &set));
    for cand in [n_add, g3, gp, geq, g_emp, g_nt, g_fv, g_len] {
        assert!(
            super::scan::recognize_consumer(&m, mp[0], CarrierKind::Array, n_len, v_len, cand)
                .is_none()
        );
    }
}

#[test]
fn clone_node_into_preserves_remap_and_covers_nested_regions() {
    let mut it = Interner::new();
    let sym_err = it.intern("err");
    let mut b = ModuleBuilder::new();
    let (fid, mr, mp) = b
        .begin_function(
            it.intern("f"),
            &[ParamSpec::new(fi()), ParamSpec::new(fb())],
            true,
            sp(),
        )
        .expect("fn");
    let (_, c0) = b
        .emit_const(mr, ConstVal::Int(Int::from(0)), fi(), sp())
        .expect("c0");
    let (n_inv, v_inv) = b
        .emit_prim(mr, PrimOp::MapInverse, &[mp[0]], EdgeFact::unknown(), sp())
        .expect("inv");
    // Parameterized Theta body so clone_subregion exercises param cloning + Theta kind.
    let (tb, tp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])
        .expect("tb");
    let (_, f_false) = b
        .emit_const(tb, ConstVal::Bool(false), fb(), sp())
        .expect("ff");
    b.set_region_results(tb, &[f_false, tp[0]]).expect("tb res");
    let (n_theta, _) = b.emit_theta(mr, tb, &[c0], &[fi()], sp()).expect("theta");
    // Gamma with two branches.
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    b.set_region_results(g0, &[c0]).expect("g0 res");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    b.set_region_results(g1, &[mp[0]]).expect("g1 res");
    let (n_gamma, _) = b
        .emit_gamma(mr, mp[1], &[], &[g0, g1], &[fi()], sp())
        .expect("gamma");
    // ElseHandle with arm + default_arm = None, and another with default_arm = Some.
    let (eb1, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb1");
    b.set_region_results(eb1, &[c0]).expect("eb1 res");
    let (eh1, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("eh1");
    b.set_region_results(eh1, &[c0]).expect("eh1 res");
    let (n_else_none, _) = b
        .emit_else_handle(
            mr,
            eb1,
            &[ElseArm {
                atom: sym_err,
                handler: eh1,
            }],
            None,
            &[],
            &[fi()],
            sp(),
        )
        .expect("else none");
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb2");
    b.set_region_results(eb2, &[c0]).expect("eb2 res");
    let (ed2, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("ed2");
    b.set_region_results(ed2, &[c0]).expect("ed2 res");
    let (n_else_some, _) = b
        .emit_else_handle(mr, eb2, &[], Some(ed2), &[], &[fi()], sp())
        .expect("else some");
    // Unsupported Apply kind -> clone_node_into returns None.
    let (n_apply, _) = b
        .emit_apply(mr, ApplyTarget::Direct(fid), &[mp[0], mp[1]], &[fi()], sp())
        .expect("apply");
    b.set_region_results(mr, &[v_inv]).expect("res");
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: n_inv,
        op: ZirRemapOp::Inverse,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let dst = super::clone::create_empty_region(&mut m, RegionKind::ThetaBody);
    let mut vmap = FastHashMap::default();
    let cloned_inv = super::clone::clone_node_into(&mut m, n_inv, dst, &mut vmap).expect("inv");
    assert!(m.remaps.iter().any(|r| r.node == cloned_inv));
    assert!(super::clone::clone_node_into(&mut m, n_theta, dst, &mut vmap).is_some());
    assert!(super::clone::clone_node_into(&mut m, n_gamma, dst, &mut vmap).is_some());
    assert!(super::clone::clone_node_into(&mut m, n_else_none, dst, &mut vmap).is_some());
    assert!(super::clone::clone_node_into(&mut m, n_else_some, dst, &mut vmap).is_some());
    assert!(super::clone::clone_node_into(&mut m, n_apply, dst, &mut vmap).is_none());
}
