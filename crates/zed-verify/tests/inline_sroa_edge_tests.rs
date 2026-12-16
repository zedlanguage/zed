//! Edge-case, codec-truncation, mutual-recursion SCC, and structural-replay
//! coverage tests for `InlineCert` and `SroaCert`.

use zed_intern::Interner;
use zed_span::Span;
use zed_verify::{
    CertError, InlineSiteCert, SroaCheckError, SroaFoldedGet, SroaSiteCert, SroaSiteKind,
    SroaSlotMap, build_inline_cert, build_sroa_cert, decode_inline_cert, decode_sroa_cert,
    encode_inline_cert, encode_sroa_cert, verify_sroa_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn inline_and_sroa_codec_all_truncations_and_invalid_tags() -> TestRes {
    let mut interner = Interner::new();
    let atom = interner.intern("err_a");
    let fx = interner.intern("x");
    let empty = ZirModule::new();

    // Rich InlineCert with bool=true, Some(fuel), and failure atoms.
    let isite = InlineSiteCert {
        caller_func: FuncId(0),
        callee_func: FuncId(1),
        call_node: NodeId(0),
        caller_region: RegionId(0),
        caller_cryptosafe: true,
        callee_cryptosafe: true,
        caller_fuel: Some(42),
        callee_fuel: Some(7),
        callee_noinline: true,
        arg_values: vec![ValueId(0)],
        return_values: vec![ValueId(1)],
        spliced_nodes: vec![NodeId(1)],
        value_map: vec![(ValueId(0), ValueId(1))],
        region_map: vec![(RegionId(0), RegionId(1))],
        preserved_failure_atoms: vec![atom],
    };
    let icert = build_inline_cert(&empty, &empty, vec![isite], &interner)?;
    let ibytes = encode_inline_cert(&icert);
    assert_eq!(decode_inline_cert(&ibytes)?, icert);
    for len in 0..ibytes.len() {
        assert!(decode_inline_cert(&ibytes[..len]).is_err());
    }
    let mut bad_magic = ibytes.clone();
    bad_magic[0] ^= 0xff;
    assert!(matches!(
        decode_inline_cert(&bad_magic),
        Err(CertError::BadMagic)
    ));
    let mut bad_ver = ibytes.clone();
    bad_ver[8] = 99;
    assert!(matches!(
        decode_inline_cert(&bad_ver),
        Err(CertError::UnsupportedVersion { found: 99 })
    ));
    let mut bad_kind = ibytes.clone();
    bad_kind[10] = 77;
    assert!(matches!(
        decode_inline_cert(&bad_kind),
        Err(CertError::WrongKind { found: 77, .. })
    ));
    let mut trailing = ibytes.clone();
    trailing.push(0);
    assert!(matches!(
        decode_inline_cert(&trailing),
        Err(CertError::TrailingBytes { .. })
    ));
    // Corrupt bool tag (caller_cryptosafe) and Option tag (caller_fuel).
    // Header(6) + 3 digests(96) + 2 u32v(2) + site_count(1) + 4 u32v(4) = 109.
    let mut bad_bool = ibytes.clone();
    bad_bool[83] = 2;
    assert!(matches!(
        decode_inline_cert(&bad_bool),
        Err(CertError::InvalidTag { tag: 2, .. })
    ));
    let mut bad_opt = ibytes.clone();
    bad_opt[85] = 3;
    assert!(matches!(
        decode_inline_cert(&bad_opt),
        Err(CertError::InvalidTag { tag: 3, .. })
    ));

    // Rich SroaCert exercising all 3 SroaSiteKind variants and preserved_failure_atoms.
    let s_sites = vec![
        SroaSiteCert {
            kind: SroaSiteKind::DirectRecordMake,
            region: RegionId(0),
            source_node: NodeId(0),
            record_value: ValueId(0),
            slots: vec![SroaSlotMap {
                field_sym: fx,
                field_index: 0,
                orig_value: ValueId(0),
                scalar_value: ValueId(0),
            }],
            folded_gets: vec![SroaFoldedGet {
                get_node: NodeId(0),
                folded_value: ValueId(0),
                slot_index: 0,
            }],
            preserved_failure_atoms: vec![atom],
        },
        SroaSiteCert {
            kind: SroaSiteKind::GammaRecordSplit,
            region: RegionId(0),
            source_node: NodeId(1),
            record_value: ValueId(1),
            slots: vec![],
            folded_gets: vec![],
            preserved_failure_atoms: vec![],
        },
        SroaSiteCert {
            kind: SroaSiteKind::ThetaRecordState,
            region: RegionId(0),
            source_node: NodeId(2),
            record_value: ValueId(2),
            slots: vec![],
            folded_gets: vec![],
            preserved_failure_atoms: vec![],
        },
    ];
    let scert = build_sroa_cert(&empty, &empty, s_sites, &interner)?;
    let sbytes = encode_sroa_cert(&scert);
    assert_eq!(decode_sroa_cert(&sbytes)?, scert);
    for len in 0..sbytes.len() {
        assert!(decode_sroa_cert(&sbytes[..len]).is_err());
    }
    let mut sm = sbytes.clone();
    sm[0] ^= 0xff;
    assert!(matches!(decode_sroa_cert(&sm), Err(CertError::BadMagic)));
    let mut sv = sbytes.clone();
    sv[8] = 88;
    assert!(matches!(
        decode_sroa_cert(&sv),
        Err(CertError::UnsupportedVersion { found: 88 })
    ));
    let mut sk = sbytes.clone();
    sk[10] = 66;
    assert!(matches!(
        decode_sroa_cert(&sk),
        Err(CertError::WrongKind { found: 66, .. })
    ));
    let mut st = sbytes.clone();
    st.push(1);
    assert!(matches!(
        decode_sroa_cert(&st),
        Err(CertError::TrailingBytes { .. })
    ));
    // First site kind byte is at Header(6) + 3 digests(96) + site_count(1) = 103.
    let mut stag = sbytes.clone();
    stag[76] = 9;
    assert!(matches!(
        decode_sroa_cert(&stag),
        Err(CertError::InvalidTag { tag: 9, .. })
    ));
    Ok(())
}

#[test]
fn sroa_cert_theta_gamma_and_negative_replay_branches() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let px = interner.intern("x");
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let rec_ty = ZirType::Record(vec![(fx, ZirType::Int), (fy, ZirType::Int)]);

    // ThetaRecordState happy path + FieldIndexOrSymbolMismatch + SourceKindMismatch.
    let mut b = ModuleBuilder::new();
    let (fid, reg, params) = b.begin_function(
        f_main,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(rec_ty.clone()),
        }],
        true,
        sp(),
    )?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(rec_ty.clone()),
        }],
    )?;
    let (_, tcond) = b.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    b.set_region_results(tb, &[tcond, tp[0]])?;
    let (theta_nid, t_outs) = b.emit_theta(
        reg,
        tb,
        &[params[0]],
        &[EdgeFact::typed(rec_ty.clone())],
        sp(),
    )?;
    let (get_x, gx) = b.emit_prim(
        reg,
        PrimOp::RecordGet(fx),
        &[t_outs[0]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (get_y, gy) = b.emit_prim(
        reg,
        PrimOp::RecordGet(fy),
        &[t_outs[0]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(
        reg,
        PrimOp::Add,
        &[gx, gy],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(reg, &[sum])?;
    let mut before = b.finish();
    before.entry = Some(fid);

    let mut ba = ModuleBuilder::new();
    let (afid, areg, aparams) = ba.begin_function(
        f_main,
        &[
            ParamSpec {
                name: Some(fx),
                fact: EdgeFact::typed(ZirType::Unknown),
            },
            ParamSpec {
                name: Some(fy),
                fact: EdgeFact::typed(ZirType::Int),
            },
        ],
        true,
        sp(),
    )?;
    let (_, asum) = ba.emit_prim(
        areg,
        PrimOp::Add,
        &[aparams[0], aparams[1]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    ba.set_region_results(areg, &[asum])?;
    let mut after = ba.finish();
    after.entry = Some(afid);

    let theta_site = SroaSiteCert {
        kind: SroaSiteKind::ThetaRecordState,
        region: reg,
        source_node: theta_nid,
        record_value: t_outs[0],
        slots: vec![
            SroaSlotMap {
                field_sym: fx,
                field_index: 0,
                orig_value: gx,
                scalar_value: aparams[0],
            },
            SroaSlotMap {
                field_sym: fy,
                field_index: 1,
                orig_value: gy,
                scalar_value: aparams[1],
            },
        ],
        folded_gets: vec![
            SroaFoldedGet {
                get_node: get_x,
                folded_value: aparams[0],
                slot_index: 0,
            },
            SroaFoldedGet {
                get_node: get_y,
                folded_value: aparams[1],
                slot_index: 1,
            },
        ],
        preserved_failure_atoms: vec![],
    };
    let cert = build_sroa_cert(&before, &after, vec![theta_site.clone()], &interner)?;
    verify_sroa_cert(&before, &after, &cert, &interner)?;

    // Wrong field symbol on ThetaRecordState -> FieldIndexOrSymbolMismatch.
    let mut s = theta_site.clone();
    s.slots[0].field_sym = fy;
    s.slots[1].field_sym = fx;
    let c = build_sroa_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::FieldIndexOrSymbolMismatch { .. })
    ));

    // Wrong SroaSiteKind on Theta node -> SourceKindMismatch (both Direct and Gamma).
    let mut s = theta_site.clone();
    s.kind = SroaSiteKind::DirectRecordMake;
    let c = build_sroa_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::SourceKindMismatch { .. })
    ));

    let mut s = theta_site.clone();
    s.kind = SroaSiteKind::GammaRecordSplit;
    let c = build_sroa_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::SourceKindMismatch { .. })
    ));

    // ThetaRecordState on non-Theta node -> SourceKindMismatch.
    let mut s = theta_site.clone();
    s.source_node = get_x;
    let c = build_sroa_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::SourceKindMismatch { .. })
    ));

    // Folded get pointing to non-RecordGet node -> FoldedGetMismatch.
    let mut s = theta_site;
    s.folded_gets[0].get_node = theta_nid;
    let c = build_sroa_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::FoldedGetMismatch { .. })
    ));
    Ok(())
}
