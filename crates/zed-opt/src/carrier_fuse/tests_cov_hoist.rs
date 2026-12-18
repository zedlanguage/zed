//! Additional branch-closure unit tests for UMP-8A `carrier_fuse`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ZirModule, ZirType,
};

use super::analysis::{UseDefIndex, bounded_int_range, is_ascii_known, is_pure_region};
use super::rewrite::ZirEmit;
use super::tests_cov::emit_valid_bytes_producer;
use super::{CarrierFuseConfig, fuse_carriers, verify_carrier_fuse_cert};

type Res = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();

fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn fbytes() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}
fn fstr() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}

#[test]
fn close_remaining_mod_analysis_and_hoist_branches() -> Res {
    let mut interner = Interner::new();
    // 1. Cover CarrierFuseError::fmt (Display)
    let mut em = ZirModule::default();
    let mut ee = ZirEmit::from_module(&mut em);
    let _ = ee.c_const(RegionId::from_u32(7), ConstVal::Unit, fi(), SP);
    if let Err(ze) = ee.finish_into(&mut em) {
        let err = super::CarrierFuseError::from(ze);
        assert!(format!("{err}").contains("carrier_fuse invalid ZIR"));
    }

    // 2. Cover analysis.rs: is_pure_region with Gamma child, is_ascii_known `_ => false`, Mod non-const
    let mut b = ModuleBuilder::new();
    let n1 = interner.intern("pure_with_gamma");
    let (r1, p1) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(fb()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
        ],
    )?;
    let (gf, pf) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    b.set_region_results(gf, &[pf[0]])?;
    let (gt, pt) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    b.set_region_results(gt, &[pt[0]])?;
    let (_, g_out) = b.emit_gamma(r1, p1[0], &[p1[1]], &[gf, gt], &[fi()], SP)?;
    let (_, s_unk) = b.emit_prim(r1, PrimOp::StrFromBytes, &[p1[2]], fstr(), SP)?;
    let (_, m_dyn) = b.emit_prim(r1, PrimOp::Mod, &[p1[1], p1[1]], fi(), SP)?;
    let (_, sl) = b.emit_prim(r1, PrimOp::StrLen, &[s_unk], fi(), SP)?;
    let (_, s_a) = b.emit_prim(r1, PrimOp::Add, &[g_out[0], m_dyn], fi(), SP)?;
    let (_, s_b) = b.emit_prim(r1, PrimOp::Add, &[s_a, sl], fi(), SP)?;
    b.set_region_results(r1, &[s_b])?;
    b.add_function(n1, r1, true, SP)?;
    let m1 = b.finish();
    let idx1 = UseDefIndex::build(&m1, r1);
    assert!(is_pure_region(&m1, r1));
    assert!(!is_ascii_known(&m1, &idx1, s_unk));
    assert_eq!(bounded_int_range(&m1, &idx1, m_dyn), None);

    // 3. Cover hoist.rs remaining rejection branches:
    //    - outer-value bound (resolve_invariant_in_theta -> Some(val))
    //    - producer with 1-input op (Neg) + non-carrier 2-input op (Add)
    //    - BytesConcat(buf, BytesSlice(..)) (extract_singleton_elem != make_op)
    //    - Add_Str(buf, StrSlice(..)) (extract_str_unit_elem `_ => None`)
    //    - consumer with 2 uses of buf (match_consumer_get len != 1)
    //    - consumer with Gamma using buf (match_consumer_get not Prim)
    let mut b2 = ModuleBuilder::new();
    let n2 = interner.intern("hoist_more_neg");
    let (r2, p2) = b2.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fstr()),
        ],
    )?;
    let (_, c0) = b2.emit_const(r2, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b2.emit_const(r2, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c4) = b2.emit_const(r2, ConstVal::Int(Int::from(4)), fi(), SP)?;
    let (_, eb) = b2.emit_const(r2, ConstVal::Bytes(vec![]), fbytes(), SP)?;
    let (_, es) = b2.emit_const(r2, ConstVal::Str(String::new()), fstr(), SP)?;

    // Theta with outer-constant bound `c4`, Neg slot (1-input), Add slot (non-carrier),
    // BytesConcat with BytesSlice RHS, Add_Str with StrSlice RHS.
    let (tb, tp) = b2.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fstr()),
        ],
    )?;
    let (_, t1) = b2.emit_const(tb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, tiv) = b2.emit_prim(tb, PrimOp::Add, &[tp[0], t1], fi(), SP)?;
    let (_, tlt) = b2.emit_prim(tb, PrimOp::Lt, &[tiv, c4], fb(), SP)?;
    let (_, tneg) = b2.emit_prim(tb, PrimOp::Neg, &[tp[1]], fi(), SP)?;
    let (_, tadd) = b2.emit_prim(tb, PrimOp::Add, &[tp[2], t1], fi(), SP)?;
    let (_, bsl) = b2.emit_prim(tb, PrimOp::BytesSlice, &[p2[1], c0, c1], fbytes(), SP)?;
    let (_, bc) = b2.emit_prim(tb, PrimOp::BytesConcat, &[tp[3], bsl], fbytes(), SP)?;
    let (_, ssl) = b2.emit_prim(tb, PrimOp::StrSlice, &[p2[2], c0, c1], fstr(), SP)?;
    let (_, sc) = b2.emit_prim(tb, PrimOp::Add, &[tp[4], ssl], fstr(), SP)?;
    b2.set_region_results(tb, &[tlt, tiv, tneg, tadd, bc, sc])?;
    let (_, th_a) = b2.emit_theta(
        r2,
        tb,
        &[c0, c1, c0, eb, es],
        &[fi(), fi(), fi(), fbytes(), fstr()],
        SP,
    )?;

    // Valid producer -> consumer with 2 uses of buf in body (len != 1)
    let buf_a = emit_valid_bytes_producer(&mut b2, r2, c0, p2[0], eb)?;
    let (_, len_a) = b2.emit_prim(r2, PrimOp::BytesLen, &[buf_a], fi(), SP)?;
    let (ca, cpa) = b2.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, ca1) = b2.emit_const(ca, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, ca_iv) = b2.emit_prim(ca, PrimOp::Add, &[cpa[0], ca1], fi(), SP)?;
    let (_, ca_lt) = b2.emit_prim(ca, PrimOp::Lt, &[ca_iv, cpa[1]], fb(), SP)?;
    let (_, g1) = b2.emit_prim(ca, PrimOp::BytesGet, &[cpa[2], cpa[0]], fi(), SP)?;
    let (_, g2) = b2.emit_prim(ca, PrimOp::BytesGet, &[cpa[2], cpa[0]], fi(), SP)?;
    let (_, gs) = b2.emit_prim(ca, PrimOp::Add, &[g1, g2], fi(), SP)?;
    let (_, acc_a) = b2.emit_prim(ca, PrimOp::Add, &[cpa[3], gs], fi(), SP)?;
    b2.set_region_results(ca, &[ca_lt, ca_iv, cpa[1], cpa[2], acc_a])?;
    let (_, out_a) = b2.emit_theta(
        r2,
        ca,
        &[c0, len_a, buf_a, c0],
        &[fi(), fi(), fbytes(), fi()],
        SP,
    )?;

    // Valid producer -> consumer where buf is passed to a Gamma (not Prim)
    let buf_b = emit_valid_bytes_producer(&mut b2, r2, c0, p2[0], eb)?;
    let (_, len_b) = b2.emit_prim(r2, PrimOp::BytesLen, &[buf_b], fi(), SP)?;
    let (cb, cpb) = b2.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, cb1) = b2.emit_const(cb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, cb_iv) = b2.emit_prim(cb, PrimOp::Add, &[cpb[0], cb1], fi(), SP)?;
    let (_, cb_lt) = b2.emit_prim(cb, PrimOp::Lt, &[cb_iv, cpb[1]], fb(), SP)?;
    let (gbf, gpf) = b2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fbytes())])?;
    let (_, lbf) = b2.emit_prim(gbf, PrimOp::BytesLen, &[gpf[0]], fi(), SP)?;
    b2.set_region_results(gbf, &[lbf])?;
    let (gbt, gpt) = b2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fbytes())])?;
    let (_, lbt) = b2.emit_prim(gbt, PrimOp::BytesLen, &[gpt[0]], fi(), SP)?;
    b2.set_region_results(gbt, &[lbt])?;
    let (_, gb_v) = b2.emit_gamma(cb, cb_lt, &[cpb[2]], &[gbf, gbt], &[fi()], SP)?;
    let (_, acc_b) = b2.emit_prim(cb, PrimOp::Add, &[cpb[3], gb_v[0]], fi(), SP)?;
    b2.set_region_results(cb, &[cb_lt, cb_iv, cpb[1], cpb[2], acc_b])?;
    let (_, out_b) = b2.emit_theta(
        r2,
        cb,
        &[c0, len_b, buf_b, c0],
        &[fi(), fi(), fbytes(), fi()],
        SP,
    )?;

    let (_, s1) = b2.emit_prim(r2, PrimOp::Add, &[th_a[0], out_a[3]], fi(), SP)?;
    let (_, s2) = b2.emit_prim(r2, PrimOp::Add, &[s1, out_b[3]], fi(), SP)?;
    b2.set_region_results(r2, &[s2])?;
    b2.add_function(n2, r2, true, SP)?;
    let mut m2 = b2.finish();
    let rep = fuse_carriers(&mut m2, &mut interner, CarrierFuseConfig::default())?;
    assert_eq!(rep.stats.bytes_streams_fused, 0);
    Ok(())
}

#[test]
fn hoist_extra_edge_cases_for_full_branch_closure() -> Res {
    let mut b = ModuleBuilder::new();
    let mut interner = Interner::new();
    let name = interner.intern("hoist_extra");
    let farr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (root, ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fb()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fstr()),
            ParamSpec::new(farr.clone()),
        ],
    )?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, eb) = b.emit_const(root, ConstVal::Bytes(vec![]), fbytes(), SP)?;
    let (_, es) = b.emit_const(root, ConstVal::Str(String::new()), fstr(), SP)?;
    let (_, ea) = b.emit_prim(root, PrimOp::ArrayMake, &[], farr.clone(), SP)?;
    let (_, eq) = b.emit_prim(root, PrimOp::SeqMake, &[], farr.clone(), SP)?;

    // 1. Theta whose condition is a param (idx.def_of(cond) == None -> L164).
    let (tb0, tp0) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fb())])?;
    b.set_region_results(tb0, &[tp0[0], tp0[0]])?;
    let (_, th0) = b.emit_theta(root, tb0, &[ps[1]], &[fb()], SP)?;

    // 2. Theta with: invariant empty Bytes slot (L212 continue), BytesSlice-updated slot (L215 continue),
    //    StrLower(StrSlice), ArrayConcat(non-singleton), SeqConcat(non-singleton).
    let (tb1, tp1) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fstr()),
            ParamSpec::new(farr.clone()),
            ParamSpec::new(farr.clone()),
        ],
    )?;
    let (_, one) = b.emit_const(tb1, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, iv) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], one], fi(), SP)?;
    let (_, lt) = b.emit_prim(tb1, PrimOp::Lt, &[iv, tp1[1]], fb(), SP)?;
    let (_, bsl) = b.emit_prim(tb1, PrimOp::BytesSlice, &[tp1[3], c0, c1], fbytes(), SP)?;
    let (_, ssl) = b.emit_prim(tb1, PrimOp::StrSlice, &[ps[3], c0, c1], fstr(), SP)?;
    let (_, slow) = b.emit_prim(tb1, PrimOp::StrLower, &[ssl], fstr(), SP)?;
    let (_, sadd) = b.emit_prim(tb1, PrimOp::Add, &[tp1[4], slow], fstr(), SP)?;
    let (_, ac) = b.emit_prim(tb1, PrimOp::ArrayConcat, &[tp1[5], ps[4]], farr.clone(), SP)?;
    let (_, qc) = b.emit_prim(tb1, PrimOp::SeqConcat, &[tp1[6], ps[4]], farr.clone(), SP)?;
    b.set_region_results(tb1, &[lt, iv, tp1[1], tp1[2], bsl, sadd, ac, qc])?;
    let (_, th1) = b.emit_theta(
        root,
        tb1,
        &[c0, ps[0], eb, eb, es, ea, eq],
        &[fi(), fi(), fbytes(), fbytes(), fstr(), farr.clone(), farr],
        SP,
    )?;

    // 3. Valid Bytes producer with extra BytesSlice use (L375) + consumer Theta bounded by `c1` (L322)
    //    and another valid Bytes producer feeding non-counted consumer Theta (Le -> L319).
    let buf1 = emit_valid_bytes_producer(&mut b, root, c0, ps[0], eb)?;
    let (_, len1) = b.emit_prim(root, PrimOp::BytesLen, &[buf1], fi(), SP)?;
    let (_, sl1) = b.emit_prim(root, PrimOp::BytesSlice, &[buf1, c0, c1], fbytes(), SP)?;
    let (_, sl1_len) = b.emit_prim(root, PrimOp::BytesLen, &[sl1], fi(), SP)?;
    let (cb1, cp1) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, cb1_1) = b.emit_const(cb1, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, cb1_iv) = b.emit_prim(cb1, PrimOp::Add, &[cp1[0], cb1_1], fi(), SP)?;
    let (_, cb1_lt) = b.emit_prim(cb1, PrimOp::Lt, &[cb1_iv, cp1[1]], fb(), SP)?;
    let (_, cb1_g) = b.emit_prim(cb1, PrimOp::BytesGet, &[cp1[2], cp1[0]], fi(), SP)?;
    let (_, cb1_acc) = b.emit_prim(cb1, PrimOp::Add, &[cp1[3], cb1_g], fi(), SP)?;
    b.set_region_results(cb1, &[cb1_lt, cb1_iv, cp1[1], cp1[2], cb1_acc])?;
    let (_, out1) = b.emit_theta(
        root,
        cb1,
        &[c0, c1, buf1, c0],
        &[fi(), fi(), fbytes(), fi()],
        SP,
    )?;

    let buf2 = emit_valid_bytes_producer(&mut b, root, c0, ps[0], eb)?;
    let (_, len2) = b.emit_prim(root, PrimOp::BytesLen, &[buf2], fi(), SP)?;
    let (cb2, cp2) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, cb2_1) = b.emit_const(cb2, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, cb2_iv) = b.emit_prim(cb2, PrimOp::Add, &[cp2[0], cb2_1], fi(), SP)?;
    let (_, cb2_le) = b.emit_prim(cb2, PrimOp::Le, &[cb2_iv, cp2[1]], fb(), SP)?;
    let (_, cb2_g) = b.emit_prim(cb2, PrimOp::BytesGet, &[cp2[2], cp2[0]], fi(), SP)?;
    let (_, cb2_acc) = b.emit_prim(cb2, PrimOp::Add, &[cp2[3], cb2_g], fi(), SP)?;
    b.set_region_results(cb2, &[cb2_le, cb2_iv, cp2[1], cp2[2], cb2_acc])?;
    let (_, out2) = b.emit_theta(
        root,
        cb2,
        &[c0, len2, buf2, c0],
        &[fi(), fi(), fbytes(), fi()],
        SP,
    )?;

    let (_, s1) = b.emit_prim(root, PrimOp::Add, &[th1[0], len1], fi(), SP)?;
    let (_, s2) = b.emit_prim(root, PrimOp::Add, &[s1, sl1_len], fi(), SP)?;
    let (_, s3) = b.emit_prim(root, PrimOp::Add, &[s2, out1[3]], fi(), SP)?;
    let (_, s4) = b.emit_prim(root, PrimOp::Add, &[s3, out2[3]], fi(), SP)?;
    let _ = th0;
    b.set_region_results(root, &[s4])?;
    b.add_function(name, root, true, SP)?;
    let mut m = b.finish();
    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::default())?;
    assert_eq!(rep.stats.bytes_streams_fused, 0);
    Ok(())
}

fn farr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn horizontal_fanout_fuses_sum_and_gamma_max_into_single_theta() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("fanout_sum_max");
    let (root, rparams) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, empty_arr) = b.emit_prim(root, PrimOp::ArrayMake, &[], farr_int(), SP)?;

    // Producer: build [0..n) via ArrayPush
    let (pb, pp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(farr_int()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, p1) = b.emit_const(pb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, piv) = b.emit_prim(pb, PrimOp::Add, &[pp[0], p1], fi(), SP)?;
    let (_, plt) = b.emit_prim(pb, PrimOp::Lt, &[piv, pp[2]], fb(), SP)?;
    let (_, ppush) = b.emit_prim(pb, PrimOp::ArrayPush, &[pp[1], pp[0]], farr_int(), SP)?;
    b.set_region_results(pb, &[plt, piv, ppush, pp[2]])?;
    let (_, p_outs) = b.emit_theta(
        root,
        pb,
        &[c0, empty_arr, rparams[0]],
        &[fi(), farr_int(), fi()],
        SP,
    )?;
    let arr_v = p_outs[1];
    let (_, len_v) = b.emit_prim(root, PrimOp::ArrayLen, &[arr_v], fi(), SP)?;

    // Consumer 1: sum(arr)
    let (c1b, c1p) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(farr_int()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, k1) = b.emit_const(c1b, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, i1) = b.emit_prim(c1b, PrimOp::Add, &[c1p[0], k1], fi(), SP)?;
    let (_, lt1) = b.emit_prim(c1b, PrimOp::Lt, &[i1, c1p[2]], fb(), SP)?;
    let (_, g1) = b.emit_prim(c1b, PrimOp::ArrayGet, &[c1p[1], c1p[0]], fi(), SP)?;
    let (_, s1) = b.emit_prim(c1b, PrimOp::Add, &[c1p[3], g1], fi(), SP)?;
    b.set_region_results(c1b, &[lt1, i1, c1p[1], c1p[2], s1])?;
    let (_, c1_outs) = b.emit_theta(
        root,
        c1b,
        &[c0, arr_v, len_v, c0],
        &[fi(), farr_int(), fi(), fi()],
        SP,
    )?;

    // Consumer 2: max(arr) via Gamma branch inside Theta body
    let (c2b, c2p) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(farr_int()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, k2) = b.emit_const(c2b, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, i2) = b.emit_prim(c2b, PrimOp::Add, &[c2p[0], k2], fi(), SP)?;
    let (_, lt2) = b.emit_prim(c2b, PrimOp::Lt, &[i2, c2p[2]], fb(), SP)?;
    let (_, g2) = b.emit_prim(c2b, PrimOp::ArrayGet, &[c2p[1], c2p[0]], fi(), SP)?;
    let (_, gt2) = b.emit_prim(c2b, PrimOp::Gt, &[g2, c2p[3]], fb(), SP)?;
    let g_specs = [ParamSpec::new(fi()), ParamSpec::new(fi())];
    let (bf, bpf) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    b.set_region_results(bf, &[bpf[1]])?;
    let (bt, bpt) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    b.set_region_results(bt, &[bpt[0]])?;
    let (_, mx2) = b.emit_gamma(c2b, gt2, &[g2, c2p[3]], &[bf, bt], &[fi()], SP)?;
    b.set_region_results(c2b, &[lt2, i2, c2p[1], c2p[2], mx2[0]])?;
    let (_, c2_outs) = b.emit_theta(
        root,
        c2b,
        &[c0, arr_v, len_v, c0],
        &[fi(), farr_int(), fi(), fi()],
        SP,
    )?;

    let (_, total) = b.emit_prim(root, PrimOp::Add, &[c1_outs[3], c2_outs[3]], fi(), SP)?;
    b.set_region_results(root, &[total])?;
    b.add_function(fname, root, true, SP)?;
    let mut m = b.finish();

    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::release())?;
    assert_eq!(rep.stats.array_seq_streams_fused, 2);
    assert_eq!(rep.certs.len(), 2);
    assert!(rep.certs.iter().all(verify_carrier_fuse_cert));
    Ok(())
}
