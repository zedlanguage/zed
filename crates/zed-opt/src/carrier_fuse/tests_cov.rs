//! Targeted branch-closure unit tests for UMP-8A `carrier_fuse`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PortOp, PrimOp,
    RegionId, RegionKind, ValueId, ZirError, ZirModule, ZirType,
};

use super::analysis::{
    EscapeVerdict, UseDefIndex, bounded_int_range, check_non_escaping, const_int_of,
    is_ascii_known, is_pure_region,
};
use super::rewrite::ZirEmit;
use super::{CarrierFuseConfig, SkipReason, fuse_carriers};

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
fn mod_fixed_point_break_and_zir_emit_error_path() -> Res {
    let mut b = ModuleBuilder::new();
    let mut interner = Interner::new();
    let name = interner.intern("noop");
    let (root, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    b.set_region_results(root, &[ps[0]])?;
    b.add_function(name, root, true, SP)?;
    let mut m = b.finish();

    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::default())?;
    assert!(!rep.stats.changed());

    let mut e = ZirEmit::from_module(&mut m);
    let _ = e.c_const(RegionId::from_u32(999), ConstVal::Unit, fi(), SP);
    assert!(e.finish_into(&mut m).is_err());
    Ok(())
}

#[test]
fn analysis_escape_purity_ascii_and_bounded_int_branches() -> Res {
    let mut b = ModuleBuilder::new();
    let mut interner = Interner::new();
    let port = interner.intern("sink_port");
    let main_name = interner.intern("analysis_edges");
    let interval_fact = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(0), Int::from(127))),
            ..DomainSummary::default()
        }),
        ..EdgeFact::default()
    };
    let (root, ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(fstr()),
            ParamSpec::new(interval_fact),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, b_true) = b.emit_const(root, ConstVal::Bool(true), fb(), SP)?;
    let (_, c_200) = b.emit_const(root, ConstVal::Int(Int::from(200)), fi(), SP)?;
    let (_, c_64) = b.emit_const(root, ConstVal::Int(Int::from(64)), fi(), SP)?;
    let (_, s_non_ascii) = b.emit_prim(root, PrimOp::StrFromCodepoint, &[c_200], fstr(), SP)?;
    let (_, s_mod_pos) = b.emit_prim(root, PrimOp::Mod, &[ps[1], c_64], fi(), SP)?;
    let (_, s_mod_unk) = b.emit_prim(root, PrimOp::Mod, &[ps[2], c_64], fi(), SP)?;
    let (_, buf_ret) = b.emit_const(root, ConstVal::Bytes(vec![]), fbytes(), SP)?;
    let (_, buf_call) = b.emit_const(root, ConstVal::Bytes(vec![]), fbytes(), SP)?;
    let _ = b.emit_port_call(root, port, PortOp::Sync, &[buf_call], &[fbytes()], SP)?;

    let (gf, pf) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    b.set_region_results(gf, &[pf[0]])?;
    let (gt, pt) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    b.set_region_results(gt, &[pt[0]])?;
    let _ = b.emit_gamma(root, b_true, &[c_64], &[gf, gt], &[fi()], SP)?;
    b.set_region_results(root, &[buf_ret])?;
    b.add_function(main_name, root, true, SP)?;
    let m = b.finish();
    let idx = UseDefIndex::build(&m, root);

    assert_eq!(const_int_of(&m, &idx, b_true), None);
    assert!(!is_ascii_known(&m, &idx, ps[0]));
    assert!(!is_ascii_known(&m, &idx, s_non_ascii));
    assert!(!is_ascii_known(&m, &idx, b_true));
    assert_eq!(bounded_int_range(&m, &idx, ps[1]), Some((0, 127)));
    assert_eq!(bounded_int_range(&m, &idx, s_mod_pos), Some((0, 63)));
    assert_eq!(bounded_int_range(&m, &idx, s_mod_unk), None);
    assert_eq!(
        check_non_escaping(&m, &idx, buf_ret, &[]),
        EscapeVerdict::Escapes(SkipReason::CarrierEscapes)
    );
    assert_eq!(
        check_non_escaping(&m, &idx, buf_call, &[]),
        EscapeVerdict::Escapes(SkipReason::ImpureOrUnknownUse)
    );
    assert!(!is_pure_region(&m, root));
    assert!(is_pure_region(&m, gf));
    Ok(())
}

#[test]
fn algebraic_inverted_bounds_and_mismatched_ops() -> Res {
    let mut b = ModuleBuilder::new();
    let mut interner = Interner::new();
    let name = interner.intern("alg_edges");
    let (root, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(fbytes()), ParamSpec::new(fb())],
    )?;
    let (_, c5) = b.emit_const(root, ConstVal::Int(Int::from(5)), fi(), SP)?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), fi(), SP)?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, bs1) = b.emit_prim(root, PrimOp::BytesSlice, &[ps[0], c5, c2], fbytes(), SP)?;
    let (_, bs2) = b.emit_prim(root, PrimOp::BytesSlice, &[bs1, c0, c2], fbytes(), SP)?;
    let (_, bg) = b.emit_prim(root, PrimOp::BytesGet, &[bs1, c0], fi(), SP)?;
    let (_, bad_sl) = b.emit_prim(root, PrimOp::BytesSlice, &[bs1, ps[1], c2], fbytes(), SP)?;
    let (_, bad_get1) = b.emit_prim(root, PrimOp::ArrayGet, &[bs1, c0], fi(), SP)?;
    let (_, bad_get2) = b.emit_prim(root, PrimOp::BytesGet, &[bs1, ps[1]], fi(), SP)?;
    let (_, len_bs2) = b.emit_prim(root, PrimOp::BytesLen, &[bs2], fi(), SP)?;
    let (_, len_bad) = b.emit_prim(root, PrimOp::BytesLen, &[bad_sl], fi(), SP)?;
    let (_, s1) = b.emit_prim(root, PrimOp::Add, &[len_bs2, len_bad], fi(), SP)?;
    let (_, s2) = b.emit_prim(root, PrimOp::Add, &[s1, bg], fi(), SP)?;
    let (_, s3) = b.emit_prim(root, PrimOp::Add, &[s2, bad_get1], fi(), SP)?;
    let (_, s4) = b.emit_prim(root, PrimOp::Add, &[s3, bad_get2], fi(), SP)?;
    b.set_region_results(root, &[s4])?;
    b.add_function(name, root, true, SP)?;
    let mut m = b.finish();

    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::default())?;
    assert!(rep.stats.nested_slices_collapsed >= 1);
    assert!(rep.stats.indexed_slices_projected >= 1);
    Ok(())
}

#[test]
fn hoist_negative_pattern_rejections_cover_all_guards() -> Res {
    let mut b = ModuleBuilder::new();
    let mut interner = Interner::new();
    let port = interner.intern("impure_port");
    let main_n = interner.intern("hoist_negatives");
    let fst = EdgeFact::typed(ZirType::State(port));
    let (root, ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fstr()),
            ParamSpec::new(fst.clone()),
        ],
    )?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), fi(), SP)?;
    let (_, eb) = b.emit_const(root, ConstVal::Bytes(vec![]), fbytes(), SP)?;
    let (_, es) = b.emit_const(root, ConstVal::Str(String::new()), fstr(), SP)?;

    // 1. Theta with non-Lt condition (Le).
    let (tb1, tp1) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, t1_one) = b.emit_const(tb1, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, t1_iv) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], t1_one], fi(), SP)?;
    let (_, t1_le) = b.emit_prim(tb1, PrimOp::Le, &[t1_iv, tp1[1]], fb(), SP)?;
    b.set_region_results(tb1, &[t1_le, t1_iv, tp1[1]])?;
    let (_, th1) = b.emit_theta(root, tb1, &[c0, ps[0]], &[fi(), fi()], SP)?;

    // 2. Theta with non-zero initial slot before IV + step +2 (not +1).
    let (tb2, tp2) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, t2_two) = b.emit_const(tb2, ConstVal::Int(Int::from(2)), fi(), SP)?;
    let (_, t2_iv) = b.emit_prim(tb2, PrimOp::Add, &[tp2[1], t2_two], fi(), SP)?;
    let (_, t2_lt) = b.emit_prim(tb2, PrimOp::Lt, &[t2_iv, tp2[2]], fb(), SP)?;
    b.set_region_results(tb2, &[t2_lt, tp2[0], t2_iv, tp2[2]])?;
    let (_, th2) = b.emit_theta(root, tb2, &[c1, c0, ps[0]], &[fi(), fi(), fi()], SP)?;

    // 3. Producer with BytesConcat(buf, param_bytes) + Add_Str(buf, param_str).
    let (tb3, tp3) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fstr()),
            ParamSpec::new(fstr()),
        ],
    )?;
    let (_, t3_one) = b.emit_const(tb3, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, t3_iv) = b.emit_prim(tb3, PrimOp::Add, &[tp3[0], t3_one], fi(), SP)?;
    let (_, t3_lt) = b.emit_prim(tb3, PrimOp::Lt, &[t3_iv, tp3[1]], fb(), SP)?;
    let (_, t3_bc) = b.emit_prim(tb3, PrimOp::BytesConcat, &[tp3[2], tp3[3]], fbytes(), SP)?;
    let (_, t3_sc) = b.emit_prim(tb3, PrimOp::Add, &[tp3[4], tp3[5]], fstr(), SP)?;
    b.set_region_results(tb3, &[t3_lt, t3_iv, tp3[1], t3_bc, tp3[3], t3_sc, tp3[5]])?;
    let (_, th3) = b.emit_theta(
        root,
        tb3,
        &[c0, ps[0], eb, ps[1], es, ps[2]],
        &[fi(), fi(), fbytes(), fbytes(), fstr(), fstr()],
        SP,
    )?;

    // 4. Valid Bytes producer feeding an IMPURE consumer Theta (PortCall).
    let prod_buf = emit_valid_bytes_producer(&mut b, root, c0, ps[0], eb)?;
    let (_, p_len) = b.emit_prim(root, PrimOp::BytesLen, &[prod_buf], fi(), SP)?;
    let (cb, cp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fi()),
            ParamSpec::new(fst.clone()),
        ],
    )?;
    let (_, c_one) = b.emit_const(cb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c_iv) = b.emit_prim(cb, PrimOp::Add, &[cp[0], c_one], fi(), SP)?;
    let (_, c_lt) = b.emit_prim(cb, PrimOp::Lt, &[c_iv, cp[1]], fb(), SP)?;
    let (_, c_g) = b.emit_prim(cb, PrimOp::BytesGet, &[cp[2], cp[0]], fi(), SP)?;
    let (_, c_call) = b.emit_port_call(
        cb,
        port,
        PortOp::Sync,
        &[cp[4], c_g],
        &[fst.clone(), fi()],
        SP,
    )?;
    let (_, c_acc) = b.emit_prim(cb, PrimOp::Add, &[cp[3], c_call[1]], fi(), SP)?;
    b.set_region_results(cb, &[c_lt, c_iv, cp[1], cp[2], c_acc, c_call[0]])?;
    let (_, c_out) = b.emit_theta(
        root,
        cb,
        &[c0, p_len, prod_buf, c0, ps[3]],
        &[fi(), fi(), fbytes(), fi(), fst],
        SP,
    )?;

    // 5. Valid Bytes producer whose only use is BytesLen (non-bridge).
    let prod_buf2 = emit_valid_bytes_producer(&mut b, root, c0, ps[0], eb)?;
    let (_, p2_len) = b.emit_prim(root, PrimOp::BytesLen, &[prod_buf2], fi(), SP)?;

    // 6. Valid Bytes producer feeding consumer with wrong index (c2 instead of iv).
    let prod_buf3 = emit_valid_bytes_producer(&mut b, root, c0, ps[0], eb)?;
    let (_, p3_len) = b.emit_prim(root, PrimOp::BytesLen, &[prod_buf3], fi(), SP)?;
    let (cb3, cp3) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, c3_one) = b.emit_const(cb3, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c3_iv) = b.emit_prim(cb3, PrimOp::Add, &[cp3[0], c3_one], fi(), SP)?;
    let (_, c3_lt) = b.emit_prim(cb3, PrimOp::Lt, &[c3_iv, cp3[1]], fb(), SP)?;
    let (_, c3_g) = b.emit_prim(cb3, PrimOp::BytesGet, &[cp3[2], cp3[4]], fi(), SP)?;
    let (_, c3_acc) = b.emit_prim(cb3, PrimOp::Add, &[cp3[3], c3_g], fi(), SP)?;
    b.set_region_results(cb3, &[c3_lt, c3_iv, cp3[1], cp3[2], c3_acc, cp3[4]])?;
    let (_, c3_out) = b.emit_theta(
        root,
        cb3,
        &[c0, p3_len, prod_buf3, c0, c2],
        &[fi(), fi(), fbytes(), fi(), fi()],
        SP,
    )?;

    let (_, r1) = b.emit_prim(root, PrimOp::Add, &[th1[0], th2[1]], fi(), SP)?;
    let (_, r2) = b.emit_prim(root, PrimOp::Add, &[r1, th3[0]], fi(), SP)?;
    let (_, r3) = b.emit_prim(root, PrimOp::Add, &[r2, c_out[3]], fi(), SP)?;
    let (_, r4) = b.emit_prim(root, PrimOp::Add, &[r3, p2_len], fi(), SP)?;
    let (_, r5) = b.emit_prim(root, PrimOp::Add, &[r4, c3_out[3]], fi(), SP)?;
    b.set_region_results(root, &[r5, c_out[4]])?;
    b.add_function(main_n, root, true, SP)?;
    let mut m: ZirModule = b.finish();

    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::default())?;
    assert_eq!(rep.stats.bytes_streams_fused, 0);
    assert_eq!(rep.stats.str_streams_fused, 0);
    Ok(())
}

pub(super) fn emit_valid_bytes_producer(
    b: &mut ModuleBuilder,
    root: RegionId,
    c0: ValueId,
    n: ValueId,
    eb: ValueId,
) -> Result<ValueId, ZirError> {
    let (pb, pp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
        ],
    )?;
    let (_, one) = b.emit_const(pb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, iv) = b.emit_prim(pb, PrimOp::Add, &[pp[0], one], fi(), SP)?;
    let (_, lt) = b.emit_prim(pb, PrimOp::Lt, &[iv, pp[1]], fb(), SP)?;
    let (_, sg) = b.emit_prim(pb, PrimOp::BytesMake, &[pp[0]], fbytes(), SP)?;
    let (_, nb) = b.emit_prim(pb, PrimOp::BytesConcat, &[pp[2], sg], fbytes(), SP)?;
    b.set_region_results(pb, &[lt, iv, pp[1], nb])?;
    let (_, out) = b.emit_theta(root, pb, &[c0, n, eb], &[fi(), fi(), fbytes()], SP)?;
    Ok(out[2])
}
