//! Wide-varint codec truncation and additional replay branch coverage tests
//! for `InlineCert` and `SroaCert`.

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_verify::{
    SroaCheckError, SroaFoldedGet, SroaSiteCert, SroaSiteKind, SroaSlotMap, build_sroa_cert,
    decode_sroa_cert, encode_sroa_cert, verify_sroa_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn inline_and_sroa_extra_replay_and_wide_varint_codec_coverage() -> TestRes {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let fz = interner.intern("z");
    let f_main = interner.intern("main");
    let empty = ZirModule::new();

    // Wide varint SroaCert so inner r.u32v()? truncations trigger past count_min(7).
    let wide_sc = build_sroa_cert(
        &empty,
        &empty,
        vec![SroaSiteCert {
            kind: SroaSiteKind::DirectRecordMake,
            region: RegionId(20_000),
            source_node: NodeId(20_001),
            record_value: ValueId(20_002),
            slots: vec![SroaSlotMap {
                field_sym: SymId(20_003),
                field_index: 20_004,
                orig_value: ValueId(20_005),
                scalar_value: ValueId(20_006),
            }],
            folded_gets: vec![SroaFoldedGet {
                get_node: NodeId(20_007),
                folded_value: ValueId(20_008),
                slot_index: 20_009,
            }],
            preserved_failure_atoms: vec![SymId(20_010)],
        }],
        &interner,
    )?;
    let wbytes = encode_sroa_cert(&wide_sc);
    assert_eq!(decode_sroa_cert(&wbytes)?, wide_sc);
    for l in 0..wbytes.len() {
        assert!(decode_sroa_cert(&wbytes[..l]).is_err());
    }

    // SROA: duplicate folded_get, Gamma field count & symbol mismatch, non-RecordGet node escape.
    let rec_ty = ZirType::Record(vec![(fx, ZirType::Int), (fy, ZirType::Int)]);
    let mut b = ModuleBuilder::new();
    let (fid, reg, params) = b.begin_function(
        f_main,
        &[
            ParamSpec {
                name: Some(fx),
                fact: EdgeFact::typed(ZirType::Bool),
            },
            ParamSpec {
                name: Some(fy),
                fact: EdgeFact::typed(ZirType::Int),
            },
            ParamSpec {
                name: Some(fz),
                fact: EdgeFact::typed(ZirType::Int),
            },
        ],
        true,
        sp(),
    )?;
    let (_, kx) = b.emit_const(
        reg,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp(),
    )?;
    let (_, ky) = b.emit_const(
        reg,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp(),
    )?;
    let (mk_nid, rec) = b.emit_prim(
        reg,
        PrimOp::RecordMake,
        &[kx, params[1], ky, params[2]],
        EdgeFact::typed(rec_ty.clone()),
        sp(),
    )?;
    let (gx_nid, gx_val) = b.emit_prim(
        reg,
        PrimOp::RecordGet(fx),
        &[rec],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, esc_use) = b.emit_prim(
        reg,
        PrimOp::Add,
        &[rec, gx_val],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;

    let (br0, bp0) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: Some(fy),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    let (_, k0x) = b.emit_const(
        br0,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp(),
    )?;
    let (_, k0y) = b.emit_const(
        br0,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp(),
    )?;
    let (_, r0) = b.emit_prim(
        br0,
        PrimOp::RecordMake,
        &[k0x, bp0[0], k0y, bp0[0]],
        EdgeFact::typed(rec_ty.clone()),
        sp(),
    )?;
    b.set_region_results(br0, &[r0])?;
    let (br1, bp1) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: Some(fy),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    let (_, k1x) = b.emit_const(
        br1,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp(),
    )?;
    let (_, k1y) = b.emit_const(
        br1,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp(),
    )?;
    let (_, r1) = b.emit_prim(
        br1,
        PrimOp::RecordMake,
        &[k1x, bp1[0], k1y, bp1[0]],
        EdgeFact::typed(rec_ty.clone()),
        sp(),
    )?;
    b.set_region_results(br1, &[r1])?;
    let (g_nid, g_out) = b.emit_gamma(
        reg,
        params[0],
        &[params[1]],
        &[br0, br1],
        &[EdgeFact::typed(rec_ty)],
        sp(),
    )?;
    b.set_region_results(reg, &[esc_use])?;
    let mut m = b.finish();
    m.entry = Some(fid);

    // Duplicate folded_get -> FoldedGetMismatch.
    let s_dup = SroaSiteCert {
        kind: SroaSiteKind::DirectRecordMake,
        region: reg,
        source_node: mk_nid,
        record_value: rec,
        slots: vec![
            SroaSlotMap {
                field_sym: fx,
                field_index: 0,
                orig_value: params[1],
                scalar_value: params[1],
            },
            SroaSlotMap {
                field_sym: fy,
                field_index: 1,
                orig_value: params[2],
                scalar_value: params[2],
            },
        ],
        folded_gets: vec![
            SroaFoldedGet {
                get_node: gx_nid,
                folded_value: params[1],
                slot_index: 0,
            },
            SroaFoldedGet {
                get_node: gx_nid,
                folded_value: params[1],
                slot_index: 0,
            },
        ],
        preserved_failure_atoms: vec![],
    };
    let c_dup = build_sroa_cert(&m, &m, vec![s_dup.clone()], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&m, &m, &c_dup, &interner),
        Err(SroaCheckError::FoldedGetMismatch { .. })
    ));

    // Non-RecordGet node use (Add on rec) -> EscapingRecordValue.
    let mut s_esc2 = s_dup;
    s_esc2.folded_gets.pop();
    let c_esc2 = build_sroa_cert(&m, &m, vec![s_esc2], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&m, &m, &c_esc2, &interner),
        Err(SroaCheckError::EscapingRecordValue { .. })
    ));

    // GammaRecordSplit: wrong slot count (1 vs 2) -> FieldIndexOrSymbolMismatch.
    let s_gcnt = SroaSiteCert {
        kind: SroaSiteKind::GammaRecordSplit,
        region: reg,
        source_node: g_nid,
        record_value: g_out[0],
        slots: vec![SroaSlotMap {
            field_sym: fx,
            field_index: 0,
            orig_value: params[1],
            scalar_value: params[1],
        }],
        folded_gets: vec![],
        preserved_failure_atoms: vec![],
    };
    let c_gcnt = build_sroa_cert(&m, &m, vec![s_gcnt], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&m, &m, &c_gcnt, &interner),
        Err(SroaCheckError::FieldIndexOrSymbolMismatch { .. })
    ));

    // GammaRecordSplit: wrong field symbol (fz vs fy) -> FieldIndexOrSymbolMismatch.
    let s_gsym = SroaSiteCert {
        kind: SroaSiteKind::GammaRecordSplit,
        region: reg,
        source_node: g_nid,
        record_value: g_out[0],
        slots: vec![
            SroaSlotMap {
                field_sym: fx,
                field_index: 0,
                orig_value: params[1],
                scalar_value: params[1],
            },
            SroaSlotMap {
                field_sym: fz,
                field_index: 1,
                orig_value: params[2],
                scalar_value: params[2],
            },
        ],
        folded_gets: vec![],
        preserved_failure_atoms: vec![],
    };
    let c_gsym = build_sroa_cert(&m, &m, vec![s_gsym], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&m, &m, &c_gsym, &interner),
        Err(SroaCheckError::FieldIndexOrSymbolMismatch { .. })
    ));

    Ok(())
}
