//! Unit tests for multi-stage UMP `codec_fuse` extensions:
//! - 3-stage `BytesSlice` -> multi-byte `BytesMake` / `ConstVal::Bytes` -> `ArrayConcat(ArrayMake)`
//!   with `RecordMake`/`RecordGet` SROA handoff and `ElseHandle`-wrapped `Get(buf, idx)`
//! - `ElseHandle` (`else #truncated -> ...`) inside both producer and consumer loops
//! - `CarrierKind::Str` `SeqConcat(buf, ConstVal::Str)` text-decoder fusion
//! - Index-dependent consumer bodies (`keep_idx_state = true`) and multi-node consumer `Gamma`
//!   branches with `t_br`-local initializers
//! - Fail-closed negative controls (shared RHS `BytesMake`, oversized batch `> 16`, direct
//!   `ElseHandle` tracked-buffer input).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirModule, ZirType, validate_module,
};

use crate::codec_fuse::cert::{CarrierKind, verify_codec_fuse_cert};
use crate::codec_fuse::{CodecFuseConfig, fuse_codec_pipelines};

const SP: Span = Span::synthetic();

fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64) -> ValueId {
    b.emit_const(r, ConstVal::Int(Int::from(v)), ef(ZirType::Int), SP)
        .unwrap_or_else(|_| unreachable!())
        .1
}

fn pr(b: &mut ModuleBuilder, r: RegionId, op: PrimOp, ins: &[ValueId], ty: ZirType) -> ValueId {
    b.emit_prim(r, op, ins, ef(ty), SP)
        .unwrap_or_else(|_| unreachable!())
        .1
}

fn emit_else_get(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    target: (ValueId, ValueId),
    oob_sym: zed_intern::SymId,
    fallback: ValueId,
    elem_ty: ZirType,
) -> ValueId {
    let (buf, idx) = target;
    let (eb, _) = b
        .create_region(RegionKind::ElseBody, &[])
        .unwrap_or_else(|_| unreachable!());
    let loaded = pr(b, eb, op, &[buf, idx], elem_ty.clone());
    let _ = b.set_region_results(eb, &[loaded]);
    let (eh, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(ef(ZirType::Unknown))],
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(eh, &[fallback]);
    let arm = ElseArm {
        atom: oob_sym,
        handler: eh,
    };
    b.emit_else_handle(r, eb, &[arm], None, &[], &[ef(elem_ty)], SP)
        .unwrap_or_else(|_| unreachable!())
        .1[0]
}

fn build_3stage_bytes_record_fold(interner: &mut Interner) -> ZirModule {
    let f_main = interner.intern("main");
    let oob = interner.intern("outOfBounds");
    let f_tag = interner.intern("tag");
    let f_val = interner.intern("val");
    let rec_ty = ZirType::Record(vec![(f_tag, ZirType::Int), (f_val, ZirType::Int)]);
    let arr_rec_ty = ZirType::Array(Box::new(rec_ty.clone()));

    let mut b = ModuleBuilder::new();
    let (mr, mp) = b
        .create_region(RegionKind::Function, &[ParamSpec::new(ef(ZirType::Bytes))])
        .unwrap_or_else(|_| unreachable!());
    let c0 = ci(&mut b, mr, 0);
    let c1 = ci(&mut b, mr, 1);
    let raw_len = pr(&mut b, mr, PrimOp::BytesLen, &[mp[0]], ZirType::Int);
    let sliced = pr(
        &mut b,
        mr,
        PrimOp::BytesSlice,
        &[mp[0], c0, raw_len],
        ZirType::Bytes,
    );
    let sl_len = pr(&mut b, mr, PrimOp::BytesLen, &[sliced], ZirType::Int);
    let empty_b = pr(&mut b, mr, PrimOp::BytesMake, &[], ZirType::Bytes);
    let empty_recs = pr(&mut b, mr, PrimOp::ArrayMake, &[], arr_rec_ty.clone());
    let (_, tag_atom) = b
        .emit_const(
            mr,
            ConstVal::Atom(f_tag),
            ef(ZirType::Atom(Some(f_tag))),
            SP,
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, val_atom) = b
        .emit_const(
            mr,
            ConstVal::Atom(f_val),
            ef(ZirType::Atom(Some(f_val))),
            SP,
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, const_tail) = b
        .emit_const(mr, ConstVal::Bytes(vec![7]), ef(ZirType::Bytes), SP)
        .unwrap_or_else(|_| unreachable!());

    // Stage 1: BytesSlice -> multi-byte BytesMake([b0, b1]) + ConstVal::Bytes([7]) -> Bytes.
    let (p1_b, p1p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(ef(ZirType::Int)),
                ParamSpec::new(ef(ZirType::Bytes)),
            ],
        )
        .unwrap_or_else(|_| unreachable!());
    let b0 = pr(
        &mut b,
        p1_b,
        PrimOp::BytesGet,
        &[sliced, p1p[0]],
        ZirType::Int,
    );
    let b1 = pr(&mut b, p1_b, PrimOp::Add, &[b0, c1], ZirType::Int);
    let mk2 = pr(&mut b, p1_b, PrimOp::BytesMake, &[b0, b1], ZirType::Bytes);
    let nb1 = pr(
        &mut b,
        p1_b,
        PrimOp::BytesConcat,
        &[p1p[1], mk2],
        ZirType::Bytes,
    );
    let nb2 = pr(
        &mut b,
        p1_b,
        PrimOp::BytesConcat,
        &[nb1, const_tail],
        ZirType::Bytes,
    );
    let ni1 = pr(&mut b, p1_b, PrimOp::Add, &[p1p[0], c1], ZirType::Int);
    let pc1 = pr(&mut b, p1_b, PrimOp::Lt, &[ni1, sl_len], ZirType::Bool);
    let _ = b.set_region_results(p1_b, &[pc1, ni1, nb2]);
    let g1_cond = pr(&mut b, mr, PrimOp::Gt, &[sl_len, c0], ZirType::Bool);
    let (g1f, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(g1f, &[empty_b]);
    let (g1t, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (_, th1_o) = b
        .emit_node(
            g1t,
            NodeKind::Theta { body: p1_b },
            &[c0, empty_b],
            &[ef(ZirType::Int), ef(ZirType::Bytes)],
            SP,
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(g1t, &[th1_o[1]]);
    let buf1 = b
        .emit_gamma(mr, g1_cond, &[], &[g1f, g1t], &[ef(ZirType::Bytes)], SP)
        .unwrap_or_else(|_| unreachable!())
        .1[0];

    // Stage 2: Bytes -> ElseHandle-wrapped BytesGet -> ArrayConcat(ArrayMake([RecordMake])) -> [Record].
    let len1 = pr(&mut b, mr, PrimOp::BytesLen, &[buf1], ZirType::Int);
    let g2_cond = pr(&mut b, mr, PrimOp::Gt, &[len1, c0], ZirType::Bool);
    let (p2_b, p2p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(ef(ZirType::Int)),
                ParamSpec::new(ef(arr_rec_ty.clone())),
            ],
        )
        .unwrap_or_else(|_| unreachable!());
    let elem1 = emit_else_get(
        &mut b,
        p2_b,
        PrimOp::BytesGet,
        (buf1, p2p[0]),
        oob,
        c0,
        ZirType::Int,
    );
    let rec = pr(
        &mut b,
        p2_b,
        PrimOp::RecordMake,
        &[tag_atom, elem1, val_atom, elem1],
        rec_ty.clone(),
    );
    let mk_arr = pr(&mut b, p2_b, PrimOp::ArrayMake, &[rec], arr_rec_ty.clone());
    let next_recs = pr(
        &mut b,
        p2_b,
        PrimOp::ArrayConcat,
        &[p2p[1], mk_arr],
        arr_rec_ty.clone(),
    );
    let ni2 = pr(&mut b, p2_b, PrimOp::Add, &[p2p[0], c1], ZirType::Int);
    let pc2 = pr(&mut b, p2_b, PrimOp::Lt, &[ni2, len1], ZirType::Bool);
    let _ = b.set_region_results(p2_b, &[pc2, ni2, next_recs]);
    let (g2f, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(g2f, &[empty_recs]);
    let (g2t, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (_, th2_o) = b
        .emit_node(
            g2t,
            NodeKind::Theta { body: p2_b },
            &[c0, empty_recs],
            &[ef(ZirType::Int), ef(arr_rec_ty.clone())],
            SP,
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(g2t, &[th2_o[1]]);
    let buf2 = b
        .emit_gamma(mr, g2_cond, &[], &[g2f, g2t], &[ef(arr_rec_ty)], SP)
        .unwrap_or_else(|_| unreachable!())
        .1[0];

    // Stage 3: [Record] -> ElseHandle-wrapped ArrayGet + RecordGet + idx-dependent fold -> int.
    let len2 = pr(&mut b, mr, PrimOp::ArrayLen, &[buf2], ZirType::Int);
    let g3_cond = pr(&mut b, mr, PrimOp::Gt, &[len2, c0], ZirType::Bool);
    let fallback_rec = pr(
        &mut b,
        mr,
        PrimOp::RecordMake,
        &[tag_atom, c0, val_atom, c0],
        rec_ty.clone(),
    );
    let (p3_b, p3p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(ef(ZirType::Int)),
                ParamSpec::new(ef(ZirType::Int)),
            ],
        )
        .unwrap_or_else(|_| unreachable!());
    let elem2 = emit_else_get(
        &mut b,
        p3_b,
        PrimOp::ArrayGet,
        (buf2, p3p[0]),
        oob,
        fallback_rec,
        rec_ty,
    );
    let rv = pr(
        &mut b,
        p3_b,
        PrimOp::RecordGet(f_val),
        &[elem2],
        ZirType::Int,
    );
    let with_idx = pr(&mut b, p3_b, PrimOp::Add, &[rv, p3p[0]], ZirType::Int);
    let next_acc = pr(&mut b, p3_b, PrimOp::Add, &[p3p[1], with_idx], ZirType::Int);
    let ni3 = pr(&mut b, p3_b, PrimOp::Add, &[p3p[0], c1], ZirType::Int);
    let pc3 = pr(&mut b, p3_b, PrimOp::Lt, &[ni3, len2], ZirType::Bool);
    let _ = b.set_region_results(p3_b, &[pc3, ni3, next_acc]);
    let (g3f, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let c0_f = ci(&mut b, g3f, 0);
    let _ = b.set_region_results(g3f, &[c0_f]);
    let (g3t, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let c0_t_idx = ci(&mut b, g3t, 0);
    let c0_t_acc = ci(&mut b, g3t, 0);
    let (_, th3_o) = b
        .emit_node(
            g3t,
            NodeKind::Theta { body: p3_b },
            &[c0_t_idx, c0_t_acc],
            &[ef(ZirType::Int), ef(ZirType::Int)],
            SP,
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(g3t, &[th3_o[1]]);
    let out = b
        .emit_gamma(mr, g3_cond, &[], &[g3f, g3t], &[ef(ZirType::Int)], SP)
        .unwrap_or_else(|_| unreachable!())
        .1[0];
    let _ = b.set_region_results(mr, &[out]);
    let fid = b
        .add_function(f_main, mr, true, SP)
        .unwrap_or_else(|_| unreachable!());
    b.set_entry(fid);
    b.finish()
}

#[test]
fn fuse_3stage_bytes_header_record_fold_with_sroa_and_idx() {
    let mut interner = Interner::new();
    let mut m = build_3stage_bytes_record_fold(&mut interner);
    assert!(validate_module(&m).is_ok());
    let before = m.clone();
    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::release())
        .expect("3-stage fusion failed");
    assert_eq!(res.report.stages_fused, 2);
    assert_eq!(res.report.buffers_eliminated, 2);
    assert!(res.report.sroa_records_eliminated >= 1);
    let cert = res.cert.expect("cert expected");
    assert_eq!(cert.stages.len(), 2);
    assert!(verify_codec_fuse_cert(&before, &m, &interner, &cert).is_ok());
}

#[test]
fn fuse_else_handle_in_producer_and_consumer_and_str_carrier() {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let trunc = interner.intern("truncated");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b
        .create_region(RegionKind::Function, &[ParamSpec::new(ef(ZirType::Bytes))])
        .unwrap_or_else(|_| unreachable!());
    let c0 = ci(&mut b, mr, 0);
    let c1 = ci(&mut b, mr, 1);
    let n = pr(&mut b, mr, PrimOp::BytesLen, &[mp[0]], ZirType::Int);
    let (_, empty_s) = b
        .emit_const(mr, ConstVal::Str(String::new()), ef(ZirType::Str), SP)
        .unwrap_or_else(|_| unreachable!());
    let (_, tok_s) = b
        .emit_const(mr, ConstVal::Str("ok".to_owned()), ef(ZirType::Str), SP)
        .unwrap_or_else(|_| unreachable!());

    // Producer: Bytes -> ElseHandle (normal SeqConcat("ok"), #truncated + default return buf) -> Str.
    let (pb, pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(ef(ZirType::Int)),
                ParamSpec::new(ef(ZirType::Str)),
            ],
        )
        .unwrap_or_else(|_| unreachable!());
    let (eb, _) = b
        .create_region(RegionKind::ElseBody, &[])
        .unwrap_or_else(|_| unreachable!());
    let _bv = pr(&mut b, eb, PrimOp::BytesGet, &[mp[0], pp[0]], ZirType::Int);
    let cat = pr(&mut b, eb, PrimOp::SeqConcat, &[pp[1], tok_s], ZirType::Str);
    let _ = b.set_region_results(eb, &[cat]);
    let (eh, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(ef(ZirType::Unknown))],
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(eh, &[pp[1]]);
    let (ed, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(ef(ZirType::Unknown))],
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(ed, &[pp[1]]);
    let arm = ElseArm {
        atom: trunc,
        handler: eh,
    };
    let next_s = b
        .emit_else_handle(pb, eb, &[arm], Some(ed), &[], &[ef(ZirType::Str)], SP)
        .unwrap_or_else(|_| unreachable!())
        .1[0];
    let ni = pr(&mut b, pb, PrimOp::Add, &[pp[0], c1], ZirType::Int);
    let pc = pr(&mut b, pb, PrimOp::Lt, &[ni, n], ZirType::Bool);
    let _ = b.set_region_results(pb, &[pc, ni, next_s]);
    let (_, p_outs) = b
        .emit_node(
            mr,
            NodeKind::Theta { body: pb },
            &[c0, empty_s],
            &[ef(ZirType::Int), ef(ZirType::Str)],
            SP,
        )
        .unwrap_or_else(|_| unreachable!());
    let sbuf = p_outs[1];

    // Consumer: StrByteLen / StrByteAt + inner ElseHandle(#truncated + default) -> sum.
    let slen = pr(&mut b, mr, PrimOp::StrByteLen, &[sbuf], ZirType::Int);
    let ccond = pr(&mut b, mr, PrimOp::Gt, &[slen, c0], ZirType::Bool);
    let (cb, cp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(ef(ZirType::Int)),
                ParamSpec::new(ef(ZirType::Int)),
            ],
        )
        .unwrap_or_else(|_| unreachable!());
    let ch = pr(&mut b, cb, PrimOp::StrByteAt, &[sbuf, cp[0]], ZirType::Int);
    let (ceb, _) = b
        .create_region(RegionKind::ElseBody, &[])
        .unwrap_or_else(|_| unreachable!());
    let s1 = pr(&mut b, ceb, PrimOp::Add, &[cp[1], ch], ZirType::Int);
    let _ = b.set_region_results(ceb, &[s1]);
    let (ceh, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(ef(ZirType::Unknown))],
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(ceh, &[cp[1]]);
    let (ced, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(ef(ZirType::Unknown))],
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(ced, &[cp[1]]);
    let carm = ElseArm {
        atom: trunc,
        handler: ceh,
    };
    let next_acc = b
        .emit_else_handle(cb, ceb, &[carm], Some(ced), &[], &[ef(ZirType::Int)], SP)
        .unwrap_or_else(|_| unreachable!())
        .1[0];
    let cni = pr(&mut b, cb, PrimOp::Add, &[cp[0], c1], ZirType::Int);
    let cpc = pr(&mut b, cb, PrimOp::Lt, &[cni, slen], ZirType::Bool);
    let _ = b.set_region_results(cb, &[cpc, cni, next_acc]);
    let (cf, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(cf, &[c0]);
    let (ct, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable!());
    let (_, cth_o) = b
        .emit_node(
            ct,
            NodeKind::Theta { body: cb },
            &[c0, c0],
            &[ef(ZirType::Int), ef(ZirType::Int)],
            SP,
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(ct, &[cth_o[1]]);
    let out = b
        .emit_gamma(mr, ccond, &[], &[cf, ct], &[ef(ZirType::Int)], SP)
        .unwrap_or_else(|_| unreachable!())
        .1[0];
    let _ = b.set_region_results(mr, &[out]);
    let fid = b
        .add_function(f_main, mr, true, SP)
        .unwrap_or_else(|_| unreachable!());
    b.set_entry(fid);
    let mut m = b.finish();

    let before = m.clone();
    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::release())
        .expect("str+else fusion failed");
    assert_eq!(res.report.stages_fused, 1);
    let cert = res.cert.expect("cert expected");
    assert_eq!(cert.stages[0].carrier, CarrierKind::Str);
    assert!(verify_codec_fuse_cert(&before, &m, &interner, &cert).is_ok());
}
