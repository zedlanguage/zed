#![forbid(unsafe_code)]
//! Comprehensive unit, codec, and fail-closed negative-control tests for `SroaCert`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::Span;
use zed_verify::{
    CertError, Grade, KIND_SROA_CERT, SROA_CERT_HASH_TAG, SroaCert, SroaCheckError, SroaFoldedGet,
    SroaSiteCert, SroaSiteKind, SroaSlotMap, build_sroa_cert, compute_sroa_cert_digest,
    decode_sroa_cert, encode_sroa_cert, verify_sroa_cert,
};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, ZirModule, ZirType};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

/// Builds a valid `(before, after, site)` pair for `DirectRecordMake` SROA:
/// `r = { a: x, b: y }; r.a + r.b` -> `x + y`.
fn build_valid_sroa_pair(
    interner: &mut Interner,
    cryptosafe: bool,
    escape_record: bool,
) -> Result<(ZirModule, ZirModule, SroaSiteCert), Box<dyn Error>> {
    let f_main = interner.intern("main");
    let p_x = interner.intern("x");
    let p_y = interner.intern("y");
    let sym_a = interner.intern("a");
    let sym_b = interner.intern("b");
    let rec_ty = ZirType::Record(vec![(sym_a, ZirType::Int), (sym_b, ZirType::Int)]);

    let mut mb = ModuleBuilder::new();
    let (fid, reg, params) = mb.begin_function(
        f_main,
        &[
            ParamSpec {
                name: Some(p_x),
                fact: f_int(),
            },
            ParamSpec {
                name: Some(p_y),
                fact: f_int(),
            },
        ],
        true,
        sp(),
    )?;
    let (_, ka) = mb.emit_const(
        reg,
        ConstVal::Atom(sym_a),
        EdgeFact::typed(ZirType::Atom(Some(sym_a))),
        sp(),
    )?;
    let (_, kb) = mb.emit_const(
        reg,
        ConstVal::Atom(sym_b),
        EdgeFact::typed(ZirType::Atom(Some(sym_b))),
        sp(),
    )?;
    let (make_node, rec_val) = mb.emit_prim(
        reg,
        PrimOp::RecordMake,
        &[ka, params[0], kb, params[1]],
        EdgeFact::typed(rec_ty),
        sp(),
    )?;
    let (ga_node, ga) = mb.emit_prim(reg, PrimOp::RecordGet(sym_a), &[rec_val], f_int(), sp())?;
    let (gb_node, gb) = mb.emit_prim(reg, PrimOp::RecordGet(sym_b), &[rec_val], f_int(), sp())?;
    let (_, sum) = mb.emit_prim(reg, PrimOp::Add, &[ga, gb], f_int(), sp())?;
    if escape_record {
        mb.set_region_results(reg, &[rec_val])?;
    } else {
        mb.set_region_results(reg, &[sum])?;
    }
    if cryptosafe {
        mb.record_cryptosafe(fid);
    }
    let before = mb.finish();

    let mut ma = ModuleBuilder::new();
    let (afid, areg, aparams) = ma.begin_function(
        f_main,
        &[
            ParamSpec {
                name: Some(p_x),
                fact: f_int(),
            },
            ParamSpec {
                name: Some(p_y),
                fact: f_int(),
            },
        ],
        true,
        sp(),
    )?;
    let (_, asum) = ma.emit_prim(areg, PrimOp::Add, &[aparams[0], aparams[1]], f_int(), sp())?;
    ma.set_region_results(areg, &[asum])?;
    if cryptosafe {
        ma.record_cryptosafe(afid);
    }
    let after = ma.finish();

    let site = SroaSiteCert {
        source_node: make_node,
        region: reg,
        record_value: rec_val,
        kind: SroaSiteKind::DirectRecordMake,
        slots: vec![
            SroaSlotMap {
                field_sym: sym_a,
                field_index: 0,
                orig_value: params[0],
                scalar_value: aparams[0],
            },
            SroaSlotMap {
                field_sym: sym_b,
                field_index: 1,
                orig_value: params[1],
                scalar_value: aparams[1],
            },
        ],
        folded_gets: vec![
            SroaFoldedGet {
                get_node: ga_node,
                folded_value: aparams[0],
                slot_index: 0,
            },
            SroaFoldedGet {
                get_node: gb_node,
                folded_value: aparams[1],
                slot_index: 1,
            },
        ],
        preserved_failure_atoms: Vec::new(),
    };
    Ok((before, after, site))
}

fn rebuild_digest(cert: &mut SroaCert) {
    cert.cert_digest = compute_sroa_cert_digest(cert.before_hash, cert.after_hash, &cert.sites);
}

#[test]
fn sroa_cert_happy_path_and_codec_roundtrip() -> TestRes {
    assert_eq!(SROA_CERT_HASH_TAG, "zed.verify.sroa_cert.v1");
    assert_eq!(KIND_SROA_CERT, 14);

    let mut interner = Interner::new();
    let (before, after, site) = build_valid_sroa_pair(&mut interner, false, false)?;
    let cert = build_sroa_cert(&before, &after, vec![site], &interner)?;
    let report = verify_sroa_cert(&before, &after, &cert, &interner)?;
    assert_eq!(report.grade, Grade::Proved);
    assert_eq!(report.sites_verified, 1);
    assert_eq!(report.slots_verified, 2);

    let encoded = encode_sroa_cert(&cert);
    let decoded = decode_sroa_cert(&encoded)?;
    assert_eq!(decoded, cert);

    assert!(matches!(
        decode_sroa_cert(&encoded[..4]),
        Err(CertError::Truncated { .. })
    ));
    let mut bad_kind = encoded.clone();
    bad_kind[10] = 99;
    assert!(matches!(
        decode_sroa_cert(&bad_kind),
        Err(CertError::WrongKind {
            expected: KIND_SROA_CERT,
            found: 99
        })
    ));
    let mut trailing = encoded.clone();
    trailing.push(0x55);
    assert!(matches!(
        decode_sroa_cert(&trailing),
        Err(CertError::TrailingBytes { .. })
    ));
    Ok(())
}

#[test]
fn sroa_cert_rejects_digest_hash_duplicate_and_module_errors() -> TestRes {
    let mut interner = Interner::new();
    let (before, after, site) = build_valid_sroa_pair(&mut interner, false, false)?;
    let base = build_sroa_cert(&before, &after, vec![site.clone()], &interner)?;

    let mut c = base.clone();
    c.cert_digest = Digest::from_bytes([0u8; 32]);
    let err = verify_sroa_cert(&before, &after, &c, &interner)
        .err()
        .ok_or("expected digest mismatch")?;
    assert!(matches!(err, SroaCheckError::CertDigestMismatch));
    assert!(!err.to_string().is_empty());

    let mut c = base.clone();
    c.before_hash = Digest::from_bytes([3u8; 32]);
    rebuild_digest(&mut c);
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::BeforeHashMismatch)
    ));

    let mut c = base.clone();
    c.after_hash = Digest::from_bytes([4u8; 32]);
    rebuild_digest(&mut c);
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::AfterHashMismatch)
    ));

    let dup = build_sroa_cert(&before, &after, vec![site.clone(), site], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &dup, &interner),
        Err(SroaCheckError::DuplicateSourceSite { .. })
    ));

    let mut bad = before.clone();
    bad.entry = Some(zed_zir::FuncId(999));
    assert!(matches!(
        verify_sroa_cert(&bad, &after, &base, &interner),
        Err(SroaCheckError::InvalidBeforeModule(_))
    ));
    assert!(matches!(
        verify_sroa_cert(&before, &bad, &base, &interner),
        Err(SroaCheckError::InvalidAfterModule(_))
    ));
    Ok(())
}

#[test]
fn sroa_cert_rejects_escape_field_swap_type_mismatch_and_cryptosafe() -> TestRes {
    let mut interner = Interner::new();
    let (before, after, site) = build_valid_sroa_pair(&mut interner, false, false)?;

    let mut s = site.clone();
    s.region = RegionId(99);
    let c = build_sroa_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::InvalidSiteId { site_index: 0 })
    ));

    let (b_cs, a_cs, s_cs) = build_valid_sroa_pair(&mut interner, true, false)?;
    let c_cs = build_sroa_cert(&b_cs, &a_cs, vec![s_cs], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&b_cs, &a_cs, &c_cs, &interner),
        Err(SroaCheckError::CryptosafeRegionViolation { .. })
    ));

    let mut s = site.clone();
    s.slots.clear();
    s.folded_gets.clear();
    let c = build_sroa_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::EmptySlotMapping { .. })
    ));

    let mut s = site.clone();
    s.slots[1].scalar_value = s.slots[0].scalar_value;
    let c = build_sroa_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::NonBijectiveSlotMapping { .. })
    ));

    let mut s = site.clone();
    s.kind = SroaSiteKind::GammaRecordSplit;
    let c = build_sroa_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::SourceKindMismatch { .. })
    ));

    let mut s = site.clone();
    let tmp = s.slots[0].field_sym;
    s.slots[0].field_sym = s.slots[1].field_sym;
    s.slots[1].field_sym = tmp;
    let c = build_sroa_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::FieldIndexOrSymbolMismatch { .. })
    ));

    let mut after_bad_ty = after.clone();
    after_bad_ty.edge_facts[site.slots[0].scalar_value.0 as usize] = EdgeFact::typed(ZirType::Bool);
    let c = build_sroa_cert(&before, &after_bad_ty, vec![site.clone()], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after_bad_ty, &c, &interner),
        Err(SroaCheckError::FieldTypeMismatch { .. })
    ));

    let (b_esc, a_esc, s_esc) = build_valid_sroa_pair(&mut interner, false, true)?;
    let c_esc = build_sroa_cert(&b_esc, &a_esc, vec![s_esc], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&b_esc, &a_esc, &c_esc, &interner),
        Err(SroaCheckError::EscapingRecordValue { .. })
    ));

    let mut s = site.clone();
    s.folded_gets[0].folded_value = s.slots[1].scalar_value;
    let c = build_sroa_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::FoldedGetMismatch { .. })
    ));

    let mut s = site;
    let atom = interner.intern("overflow");
    s.preserved_failure_atoms.push(atom);
    let c = build_sroa_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &after, &c, &interner),
        Err(SroaCheckError::FailureAtomDropped { .. })
    ));
    Ok(())
}

#[test]
fn sroa_cert_preserves_failure_atom_on_union_scalar_slot() -> TestRes {
    let mut interner = Interner::new();
    let atom = interner.intern("badField");
    let (mut before, mut after, mut site) = build_valid_sroa_pair(&mut interner, false, false)?;
    let union_ty = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(atom))]);
    before.edge_facts[site.slots[0].orig_value.0 as usize] = EdgeFact::typed(union_ty.clone());
    after.edge_facts[site.slots[0].scalar_value.0 as usize] = EdgeFact::typed(union_ty);
    site.preserved_failure_atoms.push(atom);
    let cert = build_sroa_cert(&before, &after, vec![site], &interner)?;
    let report = verify_sroa_cert(&before, &after, &cert, &interner)?;
    assert_eq!(report.grade, Grade::Proved);
    Ok(())
}
