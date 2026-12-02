//! Negative validation, structural certificate invariant, and anti-OOM codec
//! tests for ZIR remap metadata (`R3-02a`).

use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_zir::{
    CodecError, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId,
    NodeRemapInfo, ParamSpec, PrimOp, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirError,
    ZirInjectivityCert, ZirProofGrade, ZirRemapOp, ZirType, ZirWitnessDetail, decode_binary,
    decode_text, encode_binary, encode_text, validate_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sample_digest(tag: u8) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_tag(tag);
    h.finish()
}

fn make_cert(detail: ZirWitnessDetail) -> ZirInjectivityCert {
    ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: sample_digest(1),
        detail,
        sub_witnesses: Vec::new(),
    }
}

fn emit_id_lambda(b: &mut ModuleBuilder, parent: zed_zir::RegionId) -> Result<ValueId, ZirError> {
    let (rid, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    b.set_region_results(rid, &[ps[0]])?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    Ok(b.emit_lambda(
        parent,
        rid,
        1,
        1,
        &[],
        EdgeFact::typed(fn_ty),
        Span::synthetic(),
    )?
    .1)
}

#[test]
fn catalog_helpers_and_negative_validation_and_codec_errors() -> TestResult {
    for n in 1..=10 {
        let e = ZirCatalogEntry::from_number(n).ok_or("valid catalog number")?;
        assert_eq!(e.number(), n);
    }
    assert!(ZirCatalogEntry::from_number(0).is_none());
    assert!(ZirCatalogEntry::from_number(11).is_none());
    assert!(ZirProofGrade::Axiom.is_proof_grade());
    assert!(ZirProofGrade::CheckedExhaustive.is_proof_grade());
    assert!(ZirProofGrade::Proved.is_proof_grade());
    assert!(!ZirProofGrade::Bounded.is_proof_grade());
    assert!(!ZirProofGrade::Obligated.is_proof_grade());
    assert!(!ZirProofGrade::Assumed.is_proof_grade());
    assert!(!ZirProofGrade::Unknown.is_proof_grade());

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (rid, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let kf = emit_id_lambda(&mut b, rid)?;
    let (nid, out) = b.emit_prim(
        rid,
        PrimOp::Reindex,
        &[ps[0], kf],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;

    let bad_details: Vec<(ZirCatalogEntry, ZirWitnessDetail)> = vec![
        (
            ZirCatalogEntry::TuplePermute,
            ZirWitnessDetail::Permutation(vec![0, 0]),
        ),
        (
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::zero(),
                offset: Int::zero(),
            },
        ),
        (
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneRatAffine {
                slope: Rat::zero(),
                offset: Rat::zero(),
            },
        ),
        (
            ZirCatalogEntry::ContiguousMod,
            ZirWitnessDetail::ContiguousMod {
                modulus: Int::zero(),
            },
        ),
        (
            ZirCatalogEntry::EuclideanPackUnpack,
            ZirWitnessDetail::EuclideanStride {
                stride: Int::from(-1),
            },
        ),
        (
            ZirCatalogEntry::EuclideanPackUnpack,
            ZirWitnessDetail::EuclideanUnpack {
                divisor: Int::zero(),
            },
        ),
        (
            ZirCatalogEntry::FullColumnRankAffine,
            ZirWitnessDetail::AffineRank { rank: 3, rows: 2 },
        ),
        (
            ZirCatalogEntry::VerifiedFacet,
            ZirWitnessDetail::VerifiedCall {
                target_id: 1,
                grade: ZirProofGrade::Assumed,
            },
        ),
        (
            ZirCatalogEntry::VerifiedFacet,
            ZirWitnessDetail::UniqueField {
                field: SymId(0),
                grade: ZirProofGrade::Unknown,
                transactional: false,
            },
        ),
        // Mismatched entry vs detail must fail verify_structure.
        (
            ZirCatalogEntry::Identity,
            ZirWitnessDetail::Residue { output_arity: 2 },
        ),
        // Non-proof-grade transactional UniqueField without requires_collision_atom must fail.
        (
            ZirCatalogEntry::VerifiedFacet,
            ZirWitnessDetail::UniqueField {
                field: SymId(0),
                grade: ZirProofGrade::Obligated,
                transactional: true,
            },
        ),
    ];
    for (entry, det) in bad_details {
        let mut c = make_cert(det);
        c.entry = entry;
        assert!(!c.verify_structure());
        let bad_info = NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(c),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        };
        assert!(matches!(
            b.attach_remap(bad_info),
            Err(ZirError::InvalidRemap { .. })
        ));
    }

    let good_cert = make_cert(ZirWitnessDetail::Identity);
    let mut bad_ver = good_cert.clone();
    bad_ver.catalog_version = 99;
    assert!(!bad_ver.verify_structure());

    let bad_entries = [
        NodeRemapInfo {
            node: NodeId(999),
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Widen,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        },
        NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Widen,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        },
        NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        },
        NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: true,
            },
            cert: Some(good_cert.clone()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        },
        NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(good_cert.clone()),
            lineage: LineageTransform::Repack(vec![0, 0]),
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        },
    ];
    for entry in bad_entries {
        assert!(b.attach_remap(entry).is_err());
    }

    let valid_info = NodeRemapInfo {
        node: nid,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(good_cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    };
    b.attach_remap(valid_info.clone())?;
    assert!(matches!(
        b.attach_remap(valid_info),
        Err(ZirError::InvalidRemap { .. })
    ));
    b.set_region_results(rid, &[out])?;
    let fname = interner.intern("f");
    b.add_function(fname, rid, true, Span::synthetic())?;
    let m = b.finish();
    validate_module(&m)?;

    // Duplicate remap pushed directly fails `validate_module`.
    let mut dup_m = m.clone();
    dup_m.remaps.push(dup_m.remaps[0].clone());
    assert!(matches!(
        validate_module(&dup_m),
        Err(ZirError::InvalidRemap { .. })
    ));

    // Wrong Reindex arity (4 inputs) rejected by `validate_module`.
    let mut b2 = ModuleBuilder::new();
    let (r2, p2) = b2.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let (_, c) = b2.emit_const(
        r2,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, r4) = b2.emit_prim(
        r2,
        PrimOp::Reindex,
        &[p2[0], c, c, c],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    b2.set_region_results(r2, &[r4])?;
    b2.add_function(fname, r2, true, Span::synthetic())?;
    assert!(matches!(
        validate_module(&b2.finish()),
        Err(ZirError::ArityMismatch { .. })
    ));

    // Binary & text codec error paths.
    let bin = encode_binary(&m, &interner)?;
    let mut bad_flags = bin.clone();
    bad_flags[6] = 0x10;
    assert!(matches!(
        decode_binary(&bad_flags, &mut Interner::new()),
        Err(CodecError::UnsupportedFlags { flags: 0x10 })
    ));
    assert!(decode_binary(&bin[..bin.len() - 4], &mut Interner::new()).is_err());

    let txt = encode_text(&m, &interner)?;
    assert!(
        decode_text(
            &txt.replace("(op reindex ", "(op bogus-op "),
            &mut Interner::new()
        )
        .is_err()
    );
    assert!(
        decode_text(
            &txt.replace("preserve-empty", "bad-policy"),
            &mut Interner::new()
        )
        .is_err()
    );
    assert!(decode_text(&txt.replace("bijective", "bad-tier"), &mut Interner::new()).is_err());
    assert!(decode_text(&txt.replace("repack", "bad-move"), &mut Interner::new()).is_err());
    let cert_v = format!("(cert {ZIR_INJECTIVITY_CATALOG_VERSION} ");
    let cert_v1 = format!("(cert {ZIR_INJECTIVITY_CATALOG_VERSION} 1 ");
    let cert_v99 = format!("(cert {ZIR_INJECTIVITY_CATALOG_VERSION} 99 ");
    assert!(decode_text(&txt.replace(&cert_v, "(cert badver "), &mut Interner::new()).is_err());
    assert!(decode_text(&txt.replace(&cert_v1, &cert_v99), &mut Interner::new()).is_err());
    assert!(
        decode_text(
            &txt.replace("identity)", "bogus-detail)"),
            &mut Interner::new()
        )
        .is_err()
    );
    assert!(decode_text(&txt.replace("(remaps", "(remaps\n  (remap n0 (op group) (lineage widen) (empty preserve-empty) (collide false) (cert 1 9 bijective false \"0000000000000000000000000000000000000000000000000000000000000000\" (verified-call 1 bad-grade)))"), &mut Interner::new()).is_err());
    assert!(
        decode_text(
            &txt.replace("(op reindex repack false)", "(op classes bogus)"),
            &mut Interner::new()
        )
        .is_err()
    );

    // Non-bijective Entry 2 `Permutation([1, 0, 0])` with `Injective` is valid, empty is invalid,
    // and `requires_collision_atom => may_collide` is enforced by `validate_module`.
    let mut non_bij_perm = make_cert(ZirWitnessDetail::Permutation(vec![1, 0, 0]));
    non_bij_perm.entry = ZirCatalogEntry::TuplePermute;
    non_bij_perm.invertibility = ZirEdgeInvertibility::Injective;
    assert!(non_bij_perm.verify_structure());
    let mut empty_perm = non_bij_perm;
    empty_perm.detail = ZirWitnessDetail::Permutation(Vec::new());
    assert!(!empty_perm.verify_structure());

    let mut tx_cert = make_cert(ZirWitnessDetail::UniqueField {
        field: SymId(0),
        grade: ZirProofGrade::Obligated,
        transactional: true,
    });
    tx_cert.entry = ZirCatalogEntry::VerifiedFacet;
    tx_cert.invertibility = ZirEdgeInvertibility::FinitelyInvertible;
    tx_cert.requires_collision_atom = true;
    assert!(tx_cert.verify_structure());
    let mut m_col = m.clone();
    m_col.remaps[0].cert = Some(tx_cert);
    m_col.remaps[0].may_collide = false;
    assert!(matches!(
        validate_module(&m_col),
        Err(ZirError::InvalidRemap { .. })
    ));
    Ok(())
}
