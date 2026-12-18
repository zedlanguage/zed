//! Targeted branch-coverage unit tests for `codec_fuse` edge cases, predicates,
//! bare `Theta` producers, swapped operand orders, `Str` carriers, nested `Theta`
//! cloning, and fail-closed structural rejections.

#![forbid(unsafe_code)]

use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirModule, ZirType,
};

use super::cert::{
    CarrierKind, CodecFuseCert, CodecFuseCertError, CodecStageSummary, StageRole,
    verify_codec_fuse_cert,
};
use super::clone::clone_node_into;
use super::graph::{RejectReason, scan_region_stage_graph, verify_append_only_buf};
use super::scan::{
    empty_buffer_init, find_idx_plus_one, find_single_elem_get, is_const_one, is_const_zero,
    is_len_gt_zero_guard, node_tree_uses_val, parse_continue_pred,
};
use super::{CodecFuseConfig, fuse_codec_pipelines};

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
fn fstr() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn farr() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn config_disabled_uncertified_and_invalid_cert_modules() {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (mr, _) = b
        .create_region(RegionKind::Function, &[])
        .unwrap_or_else(|_| unreachable!());
    let (_, c0) = b
        .emit_const(mr, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(mr, &[c0]);
    let fid = b
        .add_function(f_main, mr, true, sp())
        .unwrap_or_else(|_| unreachable!());
    b.set_entry(fid);
    let mut m = b.finish();

    let off = CodecFuseConfig {
        enabled: false,
        ..CodecFuseConfig::release()
    };
    let r_off = fuse_codec_pipelines(&mut m, &interner, &off).unwrap_or_else(|_| unreachable!());
    assert!(!r_off.report.changed() && r_off.cert.is_none());

    let zero_r = CodecFuseConfig {
        max_rounds: 0,
        ..CodecFuseConfig::release()
    };
    let r_z = fuse_codec_pipelines(&mut m, &interner, &zero_r).unwrap_or_else(|_| unreachable!());
    assert!(!r_z.report.changed());

    let def_cfg = CodecFuseConfig::default();
    assert!(def_cfg.enabled && def_cfg.certify);

    // Invalid modules hit validate_module(before)? and validate_module(after)? in verify_codec_fuse_cert.
    let mut bad_mod = m.clone();
    if let Some(r) = bad_mod.regions.get_mut(RegionId(0)) {
        r.results.push(ValueId(9999));
    }
    let dummy_cert = CodecFuseCert {
        before_digest: Digest::from_bytes([0; 32]),
        after_digest: Digest::from_bytes([0; 32]),
        stages: vec![CodecStageSummary {
            func: fid,
            producer_role: StageRole::Producer1ToN,
            consumer_role: StageRole::TerminalSink,
            carrier: CarrierKind::Array,
            emit_sites_rewritten: 1,
            carried_state_slots: 1,
            has_early_stop: false,
        }],
        sroa_records_eliminated: 0,
        cert_digest: Digest::from_bytes([0; 32]),
    };
    assert!(matches!(
        verify_codec_fuse_cert(&bad_mod, &m, &interner, &dummy_cert),
        Err(CodecFuseCertError::Zir(_))
    ));
    assert!(matches!(
        verify_codec_fuse_cert(&m, &bad_mod, &interner, &dummy_cert),
        Err(CodecFuseCertError::Zir(_))
    ));
}

/// Builds a bare `Theta` producer (no outer `Gamma` guard) + consumer with swapped
/// operand orders (`0 < len`, `1 + i`, `early && (ni < len)`, nested inner `Theta` in consumer).
#[test]
fn bare_theta_producer_swapped_preds_nested_consumer_theta_and_no_cert() {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b
        .create_region(RegionKind::Function, &[ParamSpec::new(fby())])
        .unwrap_or_else(|_| unreachable!());
    let (_, c0) = b
        .emit_const(mr, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, c1) = b
        .emit_const(mr, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, c5) = b
        .emit_const(mr, ConstVal::Int(Int::from(5_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, rlen) = b
        .emit_prim(mr, PrimOp::BytesLen, &[mp[0]], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, ea) = b
        .emit_prim(mr, PrimOp::ArrayMake, &[], farr(), sp())
        .unwrap_or_else(|_| unreachable!());

    // Bare Theta producer (outer_node == theta_node).
    let (pb, pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(farr())],
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, bv) = b
        .emit_prim(pb, PrimOp::BytesGet, &[mp[0], pp[0]], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, na) = b
        .emit_prim(pb, PrimOp::ArrayPush, &[pp[1], bv], farr(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, ni) = b
        .emit_prim(pb, PrimOp::Add, &[c1, pp[0]], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, go) = b
        .emit_prim(pb, PrimOp::Gt, &[rlen, ni], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(pb, &[go, ni, na]);
    let (_, p_outs) = b
        .emit_node(
            mr,
            NodeKind::Theta { body: pb },
            &[c0, ea],
            &[fi(), farr()],
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let buf = p_outs[1];

    // Consumer with `0 < buf_len`, `1 + cp[0]`, `under_cap && (buf_len > ci)`, and a nested inner Theta.
    let (_, blen) = b
        .emit_prim(mr, PrimOp::ArrayLen, &[buf], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, c_cond) = b
        .emit_prim(mr, PrimOp::Lt, &[c0, blen], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (cb, cp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, el) = b
        .emit_prim(cb, PrimOp::ArrayGet, &[buf, cp[0]], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    // Tiny nested Theta inside consumer step body (exercises clone_node_kind::Theta + params).
    let (ib, ip) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])
        .unwrap_or_else(|_| unreachable!());
    let (_, isum) = b
        .emit_prim(ib, PrimOp::Add, &[ip[0], el], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, cfalse) = b
        .emit_const(ib, ConstVal::Bool(false), fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(ib, &[cfalse, isum]);
    let (_, it_out) = b
        .emit_node(cb, NodeKind::Theta { body: ib }, &[cp[1]], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, ci) = b
        .emit_prim(cb, PrimOp::Add, &[c1, cp[0]], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, in_b) = b
        .emit_prim(cb, PrimOp::Gt, &[blen, ci], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, cap) = b
        .emit_prim(cb, PrimOp::Lt, &[it_out[0], c5], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, cont) = b
        .emit_prim(cb, PrimOp::And, &[cap, in_b], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(cb, &[cont, ci, it_out[0]]);

    let (cf, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(cf, &[c0]);
    let (ct, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (_, co) = b
        .emit_node(
            ct,
            NodeKind::Theta { body: cb },
            &[c0, c0],
            &[fi(), fi()],
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(ct, &[co[1]]);
    let (_, c_outs) = b
        .emit_gamma(mr, c_cond, &[], &[cf, ct], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(mr, &[c_outs[0]]);
    let fid = b
        .add_function(f_main, mr, true, sp())
        .unwrap_or_else(|_| unreachable!());
    b.set_entry(fid);
    let mut m = b.finish();

    let cfg = CodecFuseConfig {
        certify: false,
        run_sroa_handoff: false,
        ..CodecFuseConfig::release()
    };
    let res = fuse_codec_pipelines(&mut m, &interner, &cfg).unwrap_or_else(|_| unreachable!());
    assert_eq!(res.report.stages_fused, 1);
    assert!(res.cert.is_none());
}

#[test]
fn scan_and_clone_edge_predicates_and_rejections() {
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::new(fstr()), ParamSpec::new(fi())],
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, c0) = b
        .emit_const(mr, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, c1) = b
        .emit_const(mr, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, es) = b
        .emit_const(mr, ConstVal::Str(String::new()), fstr(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, ns) = b
        .emit_const(mr, ConstVal::Str("x".into()), fstr(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (n_ne1, _) = b
        .emit_prim(mr, PrimOp::Ne, &[mp[1], c0], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (n_ne2, _) = b
        .emit_prim(mr, PrimOp::Ne, &[c0, mp[1]], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (n_eq, _) = b
        .emit_prim(mr, PrimOp::Eq, &[mp[1], c0], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (n_b2, v_b2) = b
        .emit_prim(mr, PrimOp::BytesMake, &[c0, c1], fby(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, v_sub) = b
        .emit_prim(mr, PrimOp::Sub, &[mp[1], c1], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, v_str_at) = b
        .emit_prim(mr, PrimOp::StrByteAt, &[mp[0], mp[1]], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (n_str_add, _) = b
        .emit_prim(mr, PrimOp::Add, &[mp[1], c1], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (n_extra, _) = b
        .emit_prim(mr, PrimOp::Add, &[mp[1], v_str_at], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (lam_r, _) = b
        .create_region(RegionKind::Lambda, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(lam_r, &[c0]);
    let (n_lam, _) = b
        .emit_node(
            mr,
            NodeKind::Lambda {
                body: lam_r,
                param_count: 0,
                result_count: 1,
            },
            &[],
            &[EdgeFact::default()],
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(mr, &[v_sub]);
    let mut m = b.finish();

    // empty_buffer_init: Str("") hits Str, non-empty Str("x") & param hit None.
    assert_eq!(
        empty_buffer_init(&m, es).map(|(_, c)| c),
        Some(CarrierKind::Str)
    );
    assert!(empty_buffer_init(&m, ns).is_none());
    assert!(empty_buffer_init(&m, mp[0]).is_none());
    // recognize_emit_op on non-concat node returns None.
    let empty_set = zed_hash::FastHashSet::default();
    assert!(super::emit::recognize_emit_op(&m, n_b2, CarrierKind::Bytes, &empty_set).is_none());
    assert!(!is_const_zero(&m, mp[1]) && !is_const_zero(&m, v_b2));
    assert!(!is_const_one(&m, mp[1]) && !is_const_one(&m, v_b2));
    // is_len_gt_zero_guard variants + invalid NodeId.
    assert!(is_len_gt_zero_guard(&m, n_ne1, mp[1]));
    assert!(is_len_gt_zero_guard(&m, n_ne2, mp[1]));
    assert!(!is_len_gt_zero_guard(&m, n_eq, mp[1]));
    assert!(!is_len_gt_zero_guard(&m, NodeId(9999), mp[1]));
    assert!(!is_len_gt_zero_guard(&m, n_b2, mp[1]));
    // find_idx_plus_one negatives.
    assert!(find_idx_plus_one(&m, mp[1], mp[1]).is_none());
    assert!(find_idx_plus_one(&m, mp[1], v_sub).is_none());
    assert!(find_idx_plus_one(&m, mp[1], c0).is_none());
    // find_single_elem_get Str carrier with extra idx use sets keep_idx_state = true.
    assert!(matches!(
        find_single_elem_get(&m, mr, mp[0], mp[1], n_str_add, CarrierKind::Str),
        Some((_, v, true)) if v == v_str_at
    ));
    let _ = n_extra;
    // parse_continue_pred negatives.
    assert!(parse_continue_pred(&m, mp[1], c0, c1).is_none());
    assert!(parse_continue_pred(&m, v_sub, c0, c1).is_none());
    // node_tree_uses_val invalid NodeId.
    assert!(!node_tree_uses_val(&m, NodeId(9999), mp[0]));
    // scan_region_stage_graph invalid RegionId.
    assert!(
        scan_region_stage_graph(&m, RegionId(9999), false)
            .next_pair
            .is_none()
    );
    // clone_node_into rejects Lambda (fail-closed `_ => None`).
    let mut vmap = FastHashMap::default();
    assert!(clone_node_into(&mut m, n_lam, mr, &mut vmap).is_none());
    // verify_append_only_buf on region with non-append use returns None.
    assert!(verify_append_only_buf(&m, mr, mp[0], mp[0], CarrierKind::Str).is_none());
}

#[test]
fn escaping_len_val_and_non_append_producer_fail_closed() {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b
        .create_region(RegionKind::Function, &[ParamSpec::new(fby())])
        .unwrap_or_else(|_| unreachable!());
    let (_, c0) = b
        .emit_const(mr, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, c1) = b
        .emit_const(mr, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, rlen) = b
        .emit_prim(mr, PrimOp::BytesLen, &[mp[0]], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, ea) = b
        .emit_prim(mr, PrimOp::ArrayMake, &[], farr(), sp())
        .unwrap_or_else(|_| unreachable!());

    let (pb, pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(farr())],
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, bv) = b
        .emit_prim(pb, PrimOp::BytesGet, &[mp[0], pp[0]], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, na) = b
        .emit_prim(pb, PrimOp::ArrayPush, &[pp[1], bv], farr(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, ni) = b
        .emit_prim(pb, PrimOp::Add, &[pp[0], c1], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, go) = b
        .emit_prim(pb, PrimOp::Lt, &[ni, rlen], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(pb, &[go, ni, na]);
    let (_, po) = b
        .emit_node(
            mr,
            NodeKind::Theta { body: pb },
            &[c0, ea],
            &[fi(), farr()],
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let buf = po[1];
    // Consumer uses buf_len, AND mr ALSO returns buf_len -> EscapingIntermediate!
    let (_, blen) = b
        .emit_prim(mr, PrimOp::ArrayLen, &[buf], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, g_ok) = b
        .emit_prim(mr, PrimOp::Gt, &[blen, c0], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (cb, cp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, el) = b
        .emit_prim(cb, PrimOp::ArrayGet, &[buf, cp[0]], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, sum) = b
        .emit_prim(cb, PrimOp::Add, &[cp[1], el], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, ci) = b
        .emit_prim(cb, PrimOp::Add, &[cp[0], c1], fi(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, cg) = b
        .emit_prim(cb, PrimOp::Lt, &[ci, blen], fb(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(cb, &[cg, ci, sum]);
    let (cf, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(cf, &[c0]);
    let (ct, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (_, co) = b
        .emit_node(
            ct,
            NodeKind::Theta { body: cb },
            &[c0, c0],
            &[fi(), fi()],
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(ct, &[co[1]]);
    let _ = b
        .emit_gamma(mr, g_ok, &[], &[cf, ct], &[fi()], sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(mr, &[blen]);
    let fid = b
        .add_function(f_main, mr, true, sp())
        .unwrap_or_else(|_| unreachable!());
    b.set_entry(fid);
    let mut m: ZirModule = b.finish();

    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::release())
        .unwrap_or_else(|_| unreachable!());
    assert!(!res.report.changed());
    assert!(
        res.report
            .rejections
            .contains(&RejectReason::EscapingIntermediate)
    );
}
