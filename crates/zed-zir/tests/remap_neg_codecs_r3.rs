//! Negative binary/text codec tag, proof-grade, depth-overflow, and
//! `ModuleBuilder` error tests for ZIR remap metadata (`R3-02a`).

use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    CodecError, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
    ParamSpec, PrimOp, RegionKind, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirError, ZirInjectivityCert, ZirProofGrade, ZirRemapOp,
    ZirType, ZirWitnessDetail, decode_binary, decode_text, encode_binary, encode_text,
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
fn remap_codec_all_grades_unknown_tags_depth_overflow_and_builder_errors() -> TestResult {
    let mut interner = Interner::new();
    let fname = interner.intern("g");
    let bad_rid = zed_zir::RegionId(999);
    let mut b_err = ModuleBuilder::new();
    let good_cert = make_cert(ZirWitnessDetail::Identity);
    assert!(
        b_err
            .emit_reindex(
                bad_rid,
                ValueId(0),
                ValueId(0),
                None,
                zed_zir::ReindexEmitSpec {
                    move_kind: RemapMoveKind::Repack,
                    cert: good_cert.clone(),
                    lineage: LineageTransform::Preserve,
                    empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                    may_collide: false,
                    keypath: None,
                },
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .is_err()
    );
    assert!(
        b_err
            .emit_group(
                bad_rid,
                ValueId(0),
                ValueId(0),
                good_cert.clone(),
                None,
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .is_err()
    );
    assert!(
        b_err
            .emit_discard(
                bad_rid,
                ValueId(0),
                ValueId(0),
                false,
                EmptyLevelPolicy::PreserveEmpty,
                None,
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .is_err()
    );
    assert!(
        b_err
            .emit_unary_remap(
                bad_rid,
                ZirRemapOp::Image,
                ValueId(0),
                None,
                false,
                None,
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .is_err()
    );

    // Roundtrip all 7 ZirProofGrade variants through binary and text codecs.
    let mut b = ModuleBuilder::new();
    let (rid, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let mut cur = ps[0];
    let mut nids = Vec::new();
    for _ in 0..7 {
        let (nid, out) = b.emit_prim(
            rid,
            PrimOp::MapInverse,
            &[cur],
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?;
        nids.push(nid);
        cur = out;
    }
    b.set_region_results(rid, &[cur])?;
    b.add_function(fname, rid, true, Span::synthetic())?;
    let mut m = b.finish();
    let grades = [
        ZirProofGrade::Axiom,
        ZirProofGrade::CheckedExhaustive,
        ZirProofGrade::Proved,
        ZirProofGrade::Bounded,
        ZirProofGrade::Obligated,
        ZirProofGrade::Assumed,
        ZirProofGrade::Unknown,
    ];
    for (nid, grade) in nids.into_iter().zip(grades) {
        let mut c = make_cert(ZirWitnessDetail::VerifiedCall {
            target_id: 1,
            grade,
        });
        c.entry = ZirCatalogEntry::VerifiedFacet;
        m.remaps.push(NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Inverse,
            cert: Some(c),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let bin = encode_binary(&m, &interner)?;
    assert!(matches!(
        decode_binary(&bin, &mut Interner::new()),
        Err(CodecError::Validation(_))
    ));
    let txt = encode_text(&m, &interner)?;
    assert!(matches!(
        decode_text(&txt, &mut Interner::new()),
        Err(CodecError::Validation(_))
    ));

    // Deeply nested cert (depth 260) decodes iteratively past the old depth 256 boundary
    // and reaches structural validation; truncated deep payloads fail cleanly without OOM.
    let mut deep = make_cert(ZirWitnessDetail::Identity);
    for _ in 0..260 {
        let mut parent = make_cert(ZirWitnessDetail::ComponentProduct { groups: 1 });
        parent.sub_witnesses = vec![deep];
        deep = parent;
    }
    let mut m_deep = m.clone();
    m_deep.remaps.truncate(1);
    m_deep.remaps[0].cert = Some(deep);
    let bin_deep = encode_binary(&m_deep, &interner)?;
    assert!(matches!(
        decode_binary(&bin_deep, &mut Interner::new()),
        Err(CodecError::Validation(_))
    ));
    assert!(matches!(
        decode_binary(&bin_deep[..bin_deep.len() - 48], &mut Interner::new()),
        Err(CodecError::Truncated { .. })
    ));
    let txt_deep = encode_text(&m_deep, &interner)?;
    assert!(matches!(
        decode_text(&txt_deep, &mut Interner::new()),
        Err(CodecError::Validation(_))
    ));
    assert!(matches!(
        decode_text(&txt_deep[..txt_deep.len() - 64], &mut Interner::new()),
        Err(CodecError::Text { .. })
    ));

    // Binary unknown tags for remap_op, remap_move_kind, empty_level_policy, invertibility, detail, proof_grade.
    let mut b_plain = ModuleBuilder::new();
    let (pr, pp) = b_plain.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let kf = emit_id_lambda(&mut b_plain, pr)?;
    let (_, pout) = b_plain.emit_prim(
        pr,
        PrimOp::Reindex,
        &[pp[0], kf],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    b_plain.set_region_results(pr, &[pout])?;
    b_plain.add_function(fname, pr, true, Span::synthetic())?;
    let plain = encode_binary(&b_plain.finish(), &interner)?;
    let with_remaps = |payload: &[u8]| {
        let mut buf = plain.clone();
        buf[6] = (zed_zir::BINARY_FLAGS_REMAPS & 0xff) as u8;
        buf[7] = 0;
        buf.extend_from_slice(payload);
        buf.extend_from_slice(&[0u8; 48]);
        buf
    };
    assert!(matches!(
        decode_binary(
            &with_remaps(&[1, 0, 0, 0, 0, 0, 0, 0, 0x99]),
            &mut Interner::new()
        ),
        Err(CodecError::UnknownTag {
            what: "remap_op",
            ..
        })
    ));
    assert!(matches!(
        decode_binary(
            &with_remaps(&[1, 0, 0, 0, 0, 0, 0, 0, 0, 0x99]),
            &mut Interner::new()
        ),
        Err(CodecError::UnknownTag {
            what: "remap_move_kind",
            ..
        })
    ));
    assert!(matches!(
        decode_binary(
            &with_remaps(&[1, 0, 0, 0, 0, 0, 0, 0, 5, 0x99]),
            &mut Interner::new()
        ),
        Err(CodecError::UnknownTag {
            what: "classes_mode",
            ..
        })
    ));
    assert!(matches!(
        decode_binary(
            &with_remaps(&[1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0x99]),
            &mut Interner::new()
        ),
        Err(CodecError::UnknownTag {
            what: "empty_level_policy",
            ..
        })
    ));
    assert!(matches!(
        decode_binary(
            &with_remaps(&[1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0x99]),
            &mut Interner::new()
        ),
        Err(CodecError::UnknownTag {
            what: "edge_invertibility",
            ..
        })
    ));
    let mut bad_det = vec![1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0];
    bad_det.extend_from_slice(&[0u8; 32]);
    bad_det.push(0x99);
    assert!(matches!(
        decode_binary(&with_remaps(&bad_det), &mut Interner::new()),
        Err(CodecError::UnknownTag {
            what: "witness_detail",
            ..
        })
    ));
    let mut bad_grade = vec![1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 9, 1, 0];
    bad_grade.extend_from_slice(&[0u8; 32]);
    bad_grade.extend_from_slice(&[14, 1, 0, 0, 0, 0x99]);
    assert!(matches!(
        decode_binary(&with_remaps(&bad_grade), &mut Interner::new()),
        Err(CodecError::UnknownTag {
            what: "proof_grade",
            ..
        })
    ));
    Ok(())
}
