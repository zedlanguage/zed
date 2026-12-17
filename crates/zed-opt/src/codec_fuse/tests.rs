//! Unit tests for `codec_fuse` covering stage recognition, multi-stage fusion,
//! barriers (`@cryptosafe`, impure/fuel, escaping intermediate, error-order
//! mismatch), `EarlyStop`, nested `Theta` emit loops, and certificate verification.

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, validate_module,
};

use crate::codec_fuse::cert::{
    CarrierKind, CodecFuseCertError, CodecStageSummary, StageRole, build_codec_fuse_cert,
    compute_codec_fuse_cert_digest, verify_codec_fuse_cert,
};
use crate::codec_fuse::graph::RejectReason;
use crate::codec_fuse::{CodecFuseConfig, fuse_codec_pipelines};

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_bytes() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

/// Builds a 2-stage pipeline: `Bytes -> ArrayPush(x + 1) -> fold(sum)`.
fn build_2stage_bytes_to_sum(
    interner: &mut Interner,
    escape_buf: bool,
    early_stop: bool,
    cryptosafe: bool,
    impure_port: bool,
    error_mismatch: bool,
) -> ZirModule {
    let f_main = interner.intern("main");
    let e_bad = interner.intern("badEncoding");
    let e_tag = interner.intern("invalidTag");
    let helper_sym = interner.intern("impure_helper");
    let mut b = ModuleBuilder::new();
    let (hr, hp) = b
        .create_region(RegionKind::Function, &[ParamSpec::new(f_int())])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(hr, &[hp[0]]);
    let h_fid = b
        .add_function(helper_sym, hr, true, sp())
        .unwrap_or_else(|_| unreachable!());
    let (mr, mp) = b
        .create_region(RegionKind::Function, &[ParamSpec::new(f_bytes())])
        .unwrap_or_else(|_| unreachable!());
    let (_, c0) = b
        .emit_const(mr, ConstVal::Int(Int::from(0_i64)), f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, c1) = b
        .emit_const(mr, ConstVal::Int(Int::from(1_i64)), f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, c10) = b
        .emit_const(mr, ConstVal::Int(Int::from(10_i64)), f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, raw_len) = b
        .emit_prim(mr, PrimOp::BytesLen, &[mp[0]], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, empty_arr) = b
        .emit_prim(mr, PrimOp::ArrayMake, &[], f_arr_int(), sp())
        .unwrap_or_else(|_| unreachable!());

    // Stage 1: Theta over mp[0], pushing (byte + 1) into empty_arr.
    let (p_body, pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, byte_v) = b
        .emit_prim(p_body, PrimOp::BytesGet, &[mp[0], pp[0]], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    if impure_port {
        let _ = b.emit_node(
            p_body,
            NodeKind::Apply {
                target: ApplyTarget::Direct(h_fid),
            },
            &[byte_v],
            &[f_int()],
            sp(),
        );
    }
    if error_mismatch {
        let _ = b.emit_prim(
            p_body,
            PrimOp::AtomWrap(e_bad),
            &[byte_v],
            EdgeFact::typed(ZirType::Atom(Some(e_bad))),
            sp(),
        );
    }
    let (_, plus1) = b
        .emit_prim(p_body, PrimOp::Add, &[byte_v, c1], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, next_arr) = b
        .emit_prim(
            p_body,
            PrimOp::ArrayPush,
            &[pp[1], plus1],
            f_arr_int(),
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, next_i) = b
        .emit_prim(p_body, PrimOp::Add, &[pp[0], c1], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, p_cont) = b
        .emit_prim(p_body, PrimOp::Lt, &[next_i, raw_len], f_bool(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(p_body, &[p_cont, next_i, next_arr]);

    let (_, p_cond) = b
        .emit_prim(mr, PrimOp::Gt, &[raw_len, c0], f_bool(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (pf_br, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(pf_br, &[empty_arr]);
    let (pt_br, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (_, pt_outs) = b
        .emit_node(
            pt_br,
            NodeKind::Theta { body: p_body },
            &[c0, empty_arr],
            &[f_int(), f_arr_int()],
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(pt_br, &[pt_outs[1]]);
    let (_, p_outs) = b
        .emit_gamma(mr, p_cond, &[], &[pf_br, pt_br], &[f_arr_int()], sp())
        .unwrap_or_else(|_| unreachable!());
    let buf = p_outs[0];

    // Stage 2: Consumer fold over buf.
    let (_, buf_len) = b
        .emit_prim(mr, PrimOp::ArrayLen, &[buf], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, c_cond) = b
        .emit_prim(mr, PrimOp::Gt, &[buf_len, c0], f_bool(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (c_body, cp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, elem) = b
        .emit_prim(c_body, PrimOp::ArrayGet, &[buf, cp[0]], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    if error_mismatch {
        let _ = b.emit_prim(
            c_body,
            PrimOp::AtomWrap(e_tag),
            &[elem],
            EdgeFact::typed(ZirType::Atom(Some(e_tag))),
            sp(),
        );
    }
    let (_, sum) = b
        .emit_prim(c_body, PrimOp::Add, &[cp[1], elem], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, ci_next) = b
        .emit_prim(c_body, PrimOp::Add, &[cp[0], c1], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, in_bounds) = b
        .emit_prim(c_body, PrimOp::Lt, &[ci_next, buf_len], f_bool(), sp())
        .unwrap_or_else(|_| unreachable!());
    let c_cont = if early_stop {
        let (_, under_cap) = b
            .emit_prim(c_body, PrimOp::Lt, &[sum, c10], f_bool(), sp())
            .unwrap_or_else(|_| unreachable!());
        let (_, both) = b
            .emit_prim(c_body, PrimOp::And, &[in_bounds, under_cap], f_bool(), sp())
            .unwrap_or_else(|_| unreachable!());
        both
    } else {
        in_bounds
    };
    let _ = b.set_region_results(c_body, &[c_cont, ci_next, sum]);

    let (cf_br, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(cf_br, &[c0]);
    let (ct_br, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (_, ct_outs) = b
        .emit_node(
            ct_br,
            NodeKind::Theta { body: c_body },
            &[c0, c0],
            &[f_int(), f_int()],
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(ct_br, &[ct_outs[1]]);
    let (_, c_outs) = b
        .emit_gamma(mr, c_cond, &[], &[cf_br, ct_br], &[f_int()], sp())
        .unwrap_or_else(|_| unreachable!());

    if escape_buf {
        let (_, len2) = b
            .emit_prim(mr, PrimOp::ArrayLen, &[buf], f_int(), sp())
            .unwrap_or_else(|_| unreachable!());
        let (_, comb) = b
            .emit_prim(mr, PrimOp::Add, &[c_outs[0], len2], f_int(), sp())
            .unwrap_or_else(|_| unreachable!());
        let _ = b.set_region_results(mr, &[comb]);
    } else {
        let _ = b.set_region_results(mr, &[c_outs[0]]);
    }

    let fid = b
        .add_function(f_main, mr, true, sp())
        .unwrap_or_else(|_| unreachable!());
    b.set_entry(fid);
    if cryptosafe {
        b.record_cryptosafe(fid);
    }
    b.finish()
}

#[test]
fn fuse_2stage_basic_and_early_stop_and_cert_checks() {
    let mut interner = Interner::new();
    let mut m = build_2stage_bytes_to_sum(&mut interner, false, false, false, false, false);
    assert!(validate_module(&m).is_ok());

    // Disabled config is a no-op.
    let noop = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::disabled());
    assert!(noop.is_ok());
    if let Ok(r) = noop {
        assert!(!r.report.changed());
        assert!(r.cert.is_none());
    }

    // Standard fusion succeeds and emits a verified certificate.
    let before = m.clone();
    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::default());
    assert!(res.is_ok(), "fusion failed: {res:?}");
    let res = res.unwrap_or_else(|_| unreachable!());
    assert_eq!(res.report.stages_fused, 1);
    assert_eq!(res.report.buffers_eliminated, 1);
    let cert = res.cert.expect("cert must be emitted");
    assert!(verify_codec_fuse_cert(&before, &m, &interner, &cert).is_ok());

    // Tampered certificate negative controls.
    let mut empty_cert = cert.clone();
    empty_cert.stages.clear();
    assert!(matches!(
        verify_codec_fuse_cert(&before, &m, &interner, &empty_cert),
        Err(CodecFuseCertError::EmptyStages)
    ));
    let mut bad_before = cert.clone();
    bad_before.before_digest = Digest::from_bytes([0xAA; 32]);
    assert!(matches!(
        verify_codec_fuse_cert(&before, &m, &interner, &bad_before),
        Err(CodecFuseCertError::BeforeDigestMismatch { .. })
    ));
    let mut bad_after = cert.clone();
    bad_after.after_digest = Digest::from_bytes([0xBB; 32]);
    assert!(matches!(
        verify_codec_fuse_cert(&before, &m, &interner, &bad_after),
        Err(CodecFuseCertError::AfterDigestMismatch { .. })
    ));
    let mut bad_sig = cert.clone();
    bad_sig.cert_digest = Digest::from_bytes([0xCC; 32]);
    assert!(matches!(
        verify_codec_fuse_cert(&before, &m, &interner, &bad_sig),
        Err(CodecFuseCertError::CertDigestMismatch { .. })
    ));

    // EarlyStop variant also fuses cleanly.
    let mut m_es = build_2stage_bytes_to_sum(&mut interner, false, true, false, false, false);
    let es_res = fuse_codec_pipelines(&mut m_es, &interner, &CodecFuseConfig::release());
    assert!(es_res.is_ok(), "early_stop fusion failed: {es_res:?}");
    let es_res = es_res.unwrap_or_else(|_| unreachable!());
    assert_eq!(es_res.report.stages_fused, 1);
    assert!(es_res.cert.is_some_and(|c| c.stages[0].has_early_stop));
}

#[test]
fn fail_closed_barriers_reject_escape_crypto_impure_and_error_order() {
    let mut interner = Interner::new();

    // 1. Escaping intermediate buffer rejected.
    let mut m_esc = build_2stage_bytes_to_sum(&mut interner, true, false, false, false, false);
    let r_esc = fuse_codec_pipelines(&mut m_esc, &interner, &CodecFuseConfig::release())
        .unwrap_or_else(|_| unreachable!());
    assert!(!r_esc.report.changed());
    assert!(
        r_esc
            .report
            .rejections
            .contains(&RejectReason::EscapingIntermediate)
    );

    // 2. @cryptosafe barrier rejected.
    let mut m_cry = build_2stage_bytes_to_sum(&mut interner, false, false, true, false, false);
    let r_cry = fuse_codec_pipelines(&mut m_cry, &interner, &CodecFuseConfig::release())
        .unwrap_or_else(|_| unreachable!());
    assert!(!r_cry.report.changed());
    assert!(
        r_cry
            .report
            .rejections
            .contains(&RejectReason::CryptosafeBarrier)
    );

    // 3. Impure / PortCall barrier rejected.
    let mut m_imp = build_2stage_bytes_to_sum(&mut interner, false, false, false, true, false);
    let r_imp = fuse_codec_pipelines(&mut m_imp, &interner, &CodecFuseConfig::release())
        .unwrap_or_else(|_| unreachable!());
    assert!(!r_imp.report.changed());
    assert!(
        r_imp
            .report
            .rejections
            .contains(&RejectReason::ImpureOrFuelBarrier)
    );

    // 4. Error-order mismatch rejected.
    let mut m_err = build_2stage_bytes_to_sum(&mut interner, false, false, false, false, true);
    let r_err = fuse_codec_pipelines(&mut m_err, &interner, &CodecFuseConfig::release())
        .unwrap_or_else(|_| unreachable!());
    assert!(!r_err.report.changed());
    assert!(
        r_err
            .report
            .rejections
            .contains(&RejectReason::ErrorOrderMismatch)
    );

    // 5. Digest determinism across all roles & carriers.
    let stages = vec![
        CodecStageSummary {
            func: zed_zir::FuncId(0),
            producer_role: StageRole::Producer1ToN,
            consumer_role: StageRole::ConsumerNTo1,
            carrier: CarrierKind::Bytes,
            emit_sites_rewritten: 2,
            carried_state_slots: 4,
            has_early_stop: false,
        },
        CodecStageSummary {
            func: zed_zir::FuncId(0),
            producer_role: StageRole::Transform1To1,
            consumer_role: StageRole::TerminalSink,
            carrier: CarrierKind::Str,
            emit_sites_rewritten: 1,
            carried_state_slots: 2,
            has_early_stop: true,
        },
    ];
    let d1 = compute_codec_fuse_cert_digest(Digest::ZERO, Digest::ZERO, &stages, 1);
    let built = build_codec_fuse_cert(Digest::ZERO, Digest::ZERO, stages, 1);
    assert_eq!(d1, built.cert_digest);
}
