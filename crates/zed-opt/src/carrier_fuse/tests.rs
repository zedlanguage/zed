//! Comprehensive unit, soundness, UTF-8 boundary, and coverage tests for `carrier_fuse`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec, PortOp,
    PrimOp, RegionKind, ZirModule, ZirType,
};

use super::{
    CarrierFuseConfig, CarrierKind, CarrierLawKind, ElidedCarrierPlan, SkipReason, fuse_carriers,
    verify_carrier_fuse_cert,
};

type Res = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();

fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn fs() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn fbytes() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}
fn farr() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn fi_range(lo: i64, hi: Option<i64>) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
        lo: Some(Int::from(lo)),
        hi: hi.map(Int::from),
    }))
}

#[test]
fn config_tags_invalid_zir_and_cert_tamper_detection() -> Res {
    assert!(!CarrierFuseConfig::disabled().enabled);
    assert_eq!(CarrierFuseConfig::default(), CarrierFuseConfig::release());
    assert_eq!(CarrierKind::Bytes.tag(), 1);
    assert_eq!(CarrierKind::Utf8String.tag(), 2);
    assert_eq!(CarrierKind::Array.tag(), 3);
    assert_eq!(CarrierKind::Seq.tag(), 4);
    assert_eq!(CarrierLawKind::NestedSliceCollapse.tag(), 1);
    assert_eq!(CarrierLawKind::ConcatLenFold.tag(), 2);
    assert_eq!(CarrierLawKind::IndexedSliceProject.tag(), 3);

    // Invalid ZIR module fails closed at entry validation.
    let mut bad_mod = ZirModule::new();
    bad_mod.entry = Some(zed_ds::Id::from_u32(99));
    let mut interner = Interner::new();
    assert!(fuse_carriers(&mut bad_mod, &mut interner, CarrierFuseConfig::release()).is_err());

    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(interner.intern("noop"), &[], true, SP)?;
    b.set_entry(fid);
    let (_, c) = b.emit_const(root, ConstVal::Int(Int::from(7)), fi(), SP)?;
    b.set_region_results(root, &[c])?;
    let mut m = b.finish();
    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::disabled())?;
    assert!(!rep.stats.changed());
    let mut half_cfg = CarrierFuseConfig::release();
    half_cfg.algebraic_laws = false;
    half_cfg.hoist_producers = false;
    assert!(
        !fuse_carriers(&mut m, &mut interner, half_cfg)?
            .stats
            .changed()
    );

    let mut cert = super::rewrite::make_cert(
        fid,
        CarrierKind::Seq,
        ElidedCarrierPlan::AlgebraicDeforest {
            carrier: CarrierKind::Seq,
            law: CarrierLawKind::ConcatLenFold,
            root_node: zed_ds::Id::from_u32(0),
        },
    );
    assert!(verify_carrier_fuse_cert(&cert));
    cert.non_escape_verified = false;
    assert!(!verify_carrier_fuse_cert(&cert));
    cert.non_escape_verified = true;
    cert.carrier = CarrierKind::Bytes;
    assert!(!verify_carrier_fuse_cert(&cert));
    Ok(())
}

#[test]
fn algebraic_nested_slice_static_and_dynamic_all_carriers() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("slices"),
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
        true,
        SP,
    )?;
    b.set_entry(fid);
    let (pa, pb, pc, pd) = (ps[0], ps[1], ps[2], ps[3]);
    let (_, cm2) = b.emit_const(root, ConstVal::Int(Int::from(-2)), fi(), SP)?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c4) = b.emit_const(root, ConstVal::Int(Int::from(4)), fi(), SP)?;

    let (_, bs) = b.emit_const(root, ConstVal::Bytes(vec![1, 2, 3, 4, 5]), fbytes(), SP)?;
    let (_, bs1) = b.emit_prim(root, PrimOp::BytesSlice, &[bs, pa, pb], fbytes(), SP)?;
    let (_, bs2) = b.emit_prim(root, PrimOp::BytesSlice, &[bs1, pc, pd], fbytes(), SP)?;
    let (_, blen) = b.emit_prim(root, PrimOp::BytesLen, &[bs2], fi(), SP)?;

    let (_, st) = b.emit_const(root, ConstVal::Str("αβγδε".to_owned()), fs(), SP)?;
    let (_, st1) = b.emit_prim(root, PrimOp::StrSlice, &[st, cm2, c4], fs(), SP)?;
    let (_, st2) = b.emit_prim(root, PrimOp::StrSlice, &[st1, c4, c1], fs(), SP)?;
    let (_, slen) = b.emit_prim(root, PrimOp::StrLen, &[st2], fi(), SP)?;

    let (_, arr) = b.emit_prim(root, PrimOp::ArrayMake, &[c1, c4, c1, c4], farr(), SP)?;
    let (_, ar1) = b.emit_prim(root, PrimOp::ArraySlice, &[arr, c1, c4], farr(), SP)?;
    let (_, ar2) = b.emit_prim(root, PrimOp::ArraySlice, &[ar1, cm2, c1], farr(), SP)?;
    let (_, alen) = b.emit_prim(root, PrimOp::ArrayLen, &[ar2], fi(), SP)?;

    let (_, seq) = b.emit_prim(root, PrimOp::SeqMake, &[c1, c4], farr(), SP)?;
    let (_, sq1) = b.emit_prim(root, PrimOp::SeqSlice, &[seq, c1, c4], farr(), SP)?;
    let (_, sq2) = b.emit_prim(root, PrimOp::SeqSlice, &[sq1, c1, c4], farr(), SP)?;
    let (_, qlen) = b.emit_prim(root, PrimOp::ArrayLen, &[sq2], fi(), SP)?;

    let (_, s0) = b.emit_prim(root, PrimOp::Add, &[blen, slen], fi(), SP)?;
    let (_, s1) = b.emit_prim(root, PrimOp::Add, &[alen, qlen], fi(), SP)?;
    let (_, tot) = b.emit_prim(root, PrimOp::Add, &[s0, s1], fi(), SP)?;
    b.set_region_results(root, &[tot])?;
    let mut m = b.finish();

    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::release())?;
    assert_eq!(rep.stats.nested_slices_collapsed, 4);
    assert!(rep.certs.iter().all(verify_carrier_fuse_cert));
    Ok(())
}

#[test]
fn algebraic_concat_len_and_indexed_slice_including_utf8_and_child_regions() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("concat_idx"),
        &[ParamSpec::new(fi())],
        true,
        SP,
    )?;
    b.set_entry(fid);
    let dyn_i = ps[0];
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c3) = b.emit_const(root, ConstVal::Int(Int::from(3)), fi(), SP)?;
    let (_, c65) = b.emit_const(
        root,
        ConstVal::Int(Int::from(65)),
        fi_range(65, Some(65)),
        SP,
    )?;
    let (_, cm1) = b.emit_const(root, ConstVal::Int(Int::from(-1)), fi(), SP)?;

    // ASCII via StrFromCodepoint + StrLower + StrSlice + Add_Str
    let (_, scp) = b.emit_prim(root, PrimOp::StrFromCodepoint, &[c65], fs(), SP)?;
    let (_, sa) = b.emit_const(root, ConstVal::Str("AbC".to_owned()), fs(), SP)?;
    let (_, s_low) = b.emit_prim(root, PrimOp::StrLower, &[sa], fs(), SP)?;
    let (_, s_cat) = b.emit_prim(root, PrimOp::Add, &[s_low, scp], fs(), SP)?;
    let (_, s_blen) = b.emit_prim(root, PrimOp::StrByteLen, &[s_cat], fi(), SP)?;
    let (_, s_clen) = b.emit_prim(root, PrimOp::StrLen, &[s_cat], fi(), SP)?;
    let (_, s_sl) = b.emit_prim(root, PrimOp::StrSlice, &[s_cat, c1, c3], fs(), SP)?;
    let (_, s_bat) = b.emit_prim(root, PrimOp::StrByteAt, &[s_sl, c0], fi(), SP)?;
    let (_, s_cat_ch) = b.emit_prim(root, PrimOp::StrCharAt, &[s_sl, cm1], fs(), SP)?;
    let (_, s_ch_len) = b.emit_prim(root, PrimOp::StrLen, &[s_cat_ch], fi(), SP)?;

    // Non-ASCII StrByteAt(StrSlice) MUST fail closed with Utf8BoundaryUnsafe
    let (_, utf8_s) = b.emit_const(root, ConstVal::Str("αβγ".to_owned()), fs(), SP)?;
    let (_, u_sl) = b.emit_prim(root, PrimOp::StrSlice, &[utf8_s, c1, c3], fs(), SP)?;
    let (_, u_bat) = b.emit_prim(root, PrimOp::StrByteAt, &[u_sl, c0], fi(), SP)?;

    // ArrayConcat + SeqConcat length folding + ArrayGet(ArraySlice) static OOB + dynamic
    let (_, a1) = b.emit_prim(root, PrimOp::ArrayMake, &[c1, c3], farr(), SP)?;
    let (_, a2) = b.emit_prim(root, PrimOp::ArrayConcat, &[a1, a1], farr(), SP)?;
    let (_, a_len) = b.emit_prim(root, PrimOp::ArrayLen, &[a2], fi(), SP)?;
    let (_, a_sl) = b.emit_prim(root, PrimOp::ArraySlice, &[a1, c0, c1], farr(), SP)?;
    let (_, a_oob) = b.emit_prim(root, PrimOp::ArrayGet, &[a_sl, c3], fi(), SP)?;
    let (_, a_dyn) = b.emit_prim(root, PrimOp::ArrayGet, &[a_sl, dyn_i], fi(), SP)?;
    let (_, q1) = b.emit_prim(root, PrimOp::SeqMake, &[c1], farr(), SP)?;
    let (_, q2) = b.emit_prim(root, PrimOp::SeqConcat, &[q1, q1], farr(), SP)?;
    let (_, q_len) = b.emit_prim(root, PrimOp::ArrayLen, &[q2], fi(), SP)?;

    // ElseHandle child region + Lambda child region coverage
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, e_v) = b.emit_const(eb, ConstVal::Int(Int::from(2)), fi(), SP)?;
    b.set_region_results(eb, &[e_v])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec {
            name: None,
            fact: fi(),
        }],
    )?;
    let (_, eh_v) = b.emit_const(eh, ConstVal::Int(Int::from(0)), fi(), SP)?;
    b.set_region_results(eh, &[eh_v])?;
    let (ed, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec {
            name: None,
            fact: fi(),
        }],
    )?;
    let (_, ed_v) = b.emit_const(ed, ConstVal::Int(Int::from(0)), fi(), SP)?;
    b.set_region_results(ed, &[ed_v])?;
    let oob = interner.intern("outOfBounds");
    let (_, eh_out) = b.emit_else_handle(
        root,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        Some(ed),
        &[],
        &[fi()],
        SP,
    )?;

    let mut acc = s_blen;
    for v in [
        s_clen, s_bat, s_ch_len, u_bat, a_len, a_oob, a_dyn, q_len, eh_out[0],
    ] {
        acc = b.emit_prim(root, PrimOp::Add, &[acc, v], fi(), SP)?.1;
    }
    b.set_region_results(root, &[acc])?;
    let mut m = b.finish();

    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::release())?;
    assert_eq!(rep.stats.concat_lens_folded, 4);
    assert_eq!(rep.stats.indexed_slices_projected, 4);
    assert!(
        rep.skipped
            .iter()
            .any(|s| s.reason == SkipReason::Utf8BoundaryUnsafe)
    );
    Ok(())
}

#[test]
fn hoist_bridges_array_push_seq_concat_str_char_at_and_negative_controls() -> Res {
    // 1. ConstVal::Bytes([]) -> ASCII StrFromBytes bridge -> StrByteAt consumer (FUSED!)
    //    AND escaping bridge output (SKIPPED: CarrierEscapes!)
    for escape_bridge in [false, true] {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, root, ps) = b.begin_function(
            interner.intern("bytes_to_str"),
            &[ParamSpec::new(fi_range(0, None))],
            true,
            SP,
        )?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi_range(0, Some(0)), SP)?;
        let (_, empty_b) = b.emit_const(root, ConstVal::Bytes(Vec::new()), fbytes(), SP)?;
        let (pb, pp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(fi_range(0, None)),
                ParamSpec::new(fbytes()),
                ParamSpec::new(fi_range(0, None)),
            ],
        )?;
        let (_, c1) = b.emit_const(pb, ConstVal::Int(Int::from(1)), fi_range(1, Some(1)), SP)?;
        let (_, c65) =
            b.emit_const(pb, ConstVal::Int(Int::from(65)), fi_range(65, Some(65)), SP)?;
        let (_, one_b) = b.emit_prim(pb, PrimOp::BytesMake, &[c65], fbytes(), SP)?;
        let (_, next_b) = b.emit_prim(pb, PrimOp::BytesConcat, &[pp[1], one_b], fbytes(), SP)?;
        let (_, i_n) = b.emit_prim(pb, PrimOp::Add, &[pp[0], c1], fi_range(0, None), SP)?;
        let (_, p_c) = b.emit_prim(pb, PrimOp::Lt, &[i_n, pp[2]], fb(), SP)?;
        b.set_region_results(pb, &[p_c, i_n, next_b, pp[2]])?;
        let (_, po) = b.emit_theta(
            root,
            pb,
            &[c0, empty_b, ps[0]],
            &[fi_range(0, None), fbytes(), fi_range(0, None)],
            SP,
        )?;
        let (_, sv) = b.emit_prim(root, PrimOp::StrFromBytes, &[po[1]], fs(), SP)?;
        let (_, sl) = b.emit_prim(root, PrimOp::StrByteLen, &[sv], fi(), SP)?;
        let (cb, cp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(fi()),
                ParamSpec::new(fs()),
                ParamSpec::new(fi()),
                ParamSpec::new(fi()),
            ],
        )?;
        let (_, c1c) = b.emit_const(cb, ConstVal::Int(Int::from(1)), fi(), SP)?;
        let (_, bt) = b.emit_prim(cb, PrimOp::StrByteAt, &[cp[1], cp[0]], fi(), SP)?;
        let (_, an) = b.emit_prim(cb, PrimOp::Add, &[cp[2], bt], fi(), SP)?;
        let (_, jn) = b.emit_prim(cb, PrimOp::Add, &[cp[0], c1c], fi(), SP)?;
        let (_, cc) = b.emit_prim(cb, PrimOp::Lt, &[jn, cp[3]], fb(), SP)?;
        b.set_region_results(cb, &[cc, jn, cp[1], an, cp[3]])?;
        let (_, co) = b.emit_theta(root, cb, &[c0, sv, c0, sl], &[fi(), fs(), fi(), fi()], SP)?;
        if escape_bridge {
            let (_, extra) = b.emit_prim(root, PrimOp::StrLen, &[sv], fi(), SP)?;
            let (_, tot) = b.emit_prim(root, PrimOp::Add, &[co[2], extra], fi(), SP)?;
            b.set_region_results(root, &[tot])?;
        } else {
            b.set_region_results(root, &[co[2]])?;
        }
        let mut m = b.finish();
        let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::release())?;
        if escape_bridge {
            assert_eq!(rep.stats.bytes_streams_fused, 0);
            assert!(
                rep.skipped
                    .iter()
                    .any(|s| s.reason == SkipReason::CarrierEscapes)
            );
        } else {
            assert_eq!(rep.stats.bytes_streams_fused, 1);
        }
    }

    // 2. Modes 0..=5: StrLower+StrBytes(OK), StrCharAt(OK), ArrayPush(OK), SeqConcat(OK),
    //    non-ASCII StrByteAt(SKIPPED: Utf8BoundaryUnsafe), non-ASCII StrBytes(SKIPPED: Utf8BoundaryUnsafe)
    for mode in 0_u8..=5 {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, root, ps) = b.begin_function(
            interner.intern("mode_fn"),
            &[ParamSpec::new(fi_range(0, None))],
            true,
            SP,
        )?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;
        let (init_c, cf) = match mode {
            0 | 1 | 4 | 5 => (
                b.emit_const(root, ConstVal::Str(String::new()), fs(), SP)?
                    .1,
                fs(),
            ),
            2 => (
                b.emit_prim(root, PrimOp::ArrayMake, &[], farr(), SP)?.1,
                farr(),
            ),
            _ => (
                b.emit_prim(root, PrimOp::SeqMake, &[], farr(), SP)?.1,
                farr(),
            ),
        };
        let (pb, pp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(fi_range(0, None)),
                ParamSpec::new(cf.clone()),
                ParamSpec::new(fi()),
            ],
        )?;
        let (_, c1) = b.emit_const(pb, ConstVal::Int(Int::from(1)), fi(), SP)?;
        let cp_num = if mode >= 4 { 0x03B1 } else { 65 };
        let (_, c_cp) = b.emit_const(pb, ConstVal::Int(Int::from(cp_num)), fi(), SP)?;
        let next_c = match mode {
            0 => {
                let (_, ch) = b.emit_prim(pb, PrimOp::StrFromCodepoint, &[c_cp], fs(), SP)?;
                let (_, lo) = b.emit_prim(pb, PrimOp::StrLower, &[ch], fs(), SP)?;
                b.emit_prim(pb, PrimOp::Add, &[pp[1], lo], fs(), SP)?.1
            }
            1 | 4 | 5 => {
                let (_, ch) = b.emit_prim(pb, PrimOp::StrFromCodepoint, &[c_cp], fs(), SP)?;
                b.emit_prim(pb, PrimOp::Add, &[pp[1], ch], fs(), SP)?.1
            }
            2 => {
                b.emit_prim(pb, PrimOp::ArrayPush, &[pp[1], pp[0]], farr(), SP)?
                    .1
            }
            _ => {
                let (_, sq1) = b.emit_prim(pb, PrimOp::SeqMake, &[pp[0]], farr(), SP)?;
                b.emit_prim(pb, PrimOp::SeqConcat, &[pp[1], sq1], farr(), SP)?
                    .1
            }
        };
        let (_, i_n) = b.emit_prim(pb, PrimOp::Add, &[pp[0], c1], fi_range(0, None), SP)?;
        let (_, p_c) = b.emit_prim(pb, PrimOp::Lt, &[i_n, pp[2]], fb(), SP)?;
        b.set_region_results(pb, &[p_c, i_n, next_c, pp[2]])?;
        let (_, po) = b.emit_theta(
            root,
            pb,
            &[c0, init_c, ps[0]],
            &[fi_range(0, None), cf, fi()],
            SP,
        )?;

        let (c_val, c_fact, len_op, get_op, get_fact) = match mode {
            0 | 5 => {
                let (_, br) = b.emit_prim(root, PrimOp::StrBytes, &[po[1]], fbytes(), SP)?;
                (br, fbytes(), PrimOp::BytesLen, PrimOp::BytesGet, fi())
            }
            1 => (po[1], fs(), PrimOp::StrLen, PrimOp::StrCharAt, fs()),
            4 => (po[1], fs(), PrimOp::StrByteLen, PrimOp::StrByteAt, fi()),
            _ => (po[1], farr(), PrimOp::ArrayLen, PrimOp::ArrayGet, fi()),
        };
        let (_, clen) = b.emit_prim(root, len_op, &[c_val], fi(), SP)?;
        let (cb, cp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(fi()),
                ParamSpec::new(c_fact.clone()),
                ParamSpec::new(fi()),
                ParamSpec::new(fi()),
            ],
        )?;
        let (_, c1c) = b.emit_const(cb, ConstVal::Int(Int::from(1)), fi(), SP)?;
        let (_, got) = b.emit_prim(cb, get_op, &[cp[1], cp[0]], get_fact, SP)?;
        let addend = if mode == 1 {
            b.emit_prim(cb, PrimOp::StrLen, &[got], fi(), SP)?.1
        } else {
            got
        };
        let (_, an) = b.emit_prim(cb, PrimOp::Add, &[cp[2], addend], fi(), SP)?;
        let (_, jn) = b.emit_prim(cb, PrimOp::Add, &[cp[0], c1c], fi(), SP)?;
        let (_, cc) = b.emit_prim(cb, PrimOp::Lt, &[jn, cp[3]], fb(), SP)?;
        b.set_region_results(cb, &[cc, jn, cp[1], an, cp[3]])?;
        let (_, co) = b.emit_theta(
            root,
            cb,
            &[c0, c_val, c0, clen],
            &[fi(), c_fact, fi(), fi()],
            SP,
        )?;
        b.set_region_results(root, &[co[2]])?;
        let mut m = b.finish();
        let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::release())?;
        if mode >= 4 {
            assert!(!rep.stats.changed());
            assert!(
                rep.skipped
                    .iter()
                    .any(|s| s.reason == SkipReason::Utf8BoundaryUnsafe)
            );
        } else {
            assert!(rep.stats.changed(), "mode {mode} should fuse");
        }
    }

    // 3. Impure PortCall inside producer prevents fusion (fail-closed)
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let port = interner.intern("io");
    let st_f = EdgeFact::typed(ZirType::State(port));
    let (fid, root, ps) = b.begin_function(
        interner.intern("impure_prod"),
        &[ParamSpec::new(fi()), ParamSpec::new(st_f.clone())],
        true,
        SP,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, empty_a) = b.emit_prim(root, PrimOp::ArrayMake, &[], farr(), SP)?;
    let pspecs = [
        ParamSpec::new(fi()),
        ParamSpec::new(farr()),
        ParamSpec::new(fi()),
        ParamSpec::new(st_f.clone()),
    ];
    let (pb, pp) = b.create_region(RegionKind::ThetaBody, &pspecs)?;
    let (_, c1) = b.emit_const(pb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let st_s = std::slice::from_ref(&st_f);
    let (_, po_st) = b.emit_port_call(pb, port, PortOp::Sync, &[pp[3]], st_s, SP)?;
    let (_, na) = b.emit_prim(pb, PrimOp::ArrayPush, &[pp[1], pp[0]], farr(), SP)?;
    let (_, i_n) = b.emit_prim(pb, PrimOp::Add, &[pp[0], c1], fi(), SP)?;
    let (_, pc) = b.emit_prim(pb, PrimOp::Lt, &[i_n, pp[2]], fb(), SP)?;
    b.set_region_results(pb, &[pc, i_n, na, pp[2], po_st[0]])?;
    let rf = [fi(), farr(), fi(), st_f];
    let (_, po) = b.emit_theta(root, pb, &[c0, empty_a, ps[0], ps[1]], &rf, SP)?;
    b.set_region_results(root, &[po[0]])?;
    let mut m = b.finish();
    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::release())?;
    assert!(!rep.stats.changed());
    Ok(())
}
