//! Exhaustive prefix-truncation, zero-denominator rational, invalid-text-token,
//! and emitter error-path tests for `zed-zir` remap codecs and emitters (`R3-02a`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_zir::{
    BINARY_FLAGS_REMAPS, CodecError, EdgeFact, EmptyLevelPolicy, KeyPath, LineageTransform,
    ModuleBuilder, OriginDescriptor, ParamSpec, PrimOp, RegionKind, ReindexEmitSpec, RemapMoveKind,
    ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirProofGrade, ZirRemapOp, ZirType, ZirWitnessDetail, decode_binary,
    decode_text, encode_binary, encode_text,
};

type TestResult = Result<(), Box<dyn Error>>;

fn mk_cert(entry: ZirCatalogEntry, detail: ZirWitnessDetail) -> ZirInjectivityCert {
    let mut h = Hasher::new(Domain::Cert);
    h.write_tag(entry.number());
    let (invertibility, requires_collision_atom) = match detail {
        ZirWitnessDetail::UniqueField {
            grade,
            transactional: true,
            ..
        } if !grade.is_proof_grade() => (ZirEdgeInvertibility::FinitelyInvertible, true),
        ZirWitnessDetail::MonotonePower { exp } if exp > 1 => {
            (ZirEdgeInvertibility::Injective, false)
        }
        _ => (ZirEdgeInvertibility::Bijective, false),
    };
    ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility,
        requires_collision_atom,
        digest: h.finish(),
        detail,
        sub_witnesses: Vec::new(),
    }
}

fn emit_lam(b: &mut ModuleBuilder, parent: zed_zir::RegionId) -> Result<ValueId, Box<dyn Error>> {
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
fn binary_and_text_prefix_truncations_rat_zero_den_and_emit_attach_errors() -> TestResult {
    let mut interner = Interner::new();
    let tag_sym = interner.intern("ok");
    let email_sym = interner.intern("email");
    let fname = interner.intern("f");
    let span = Span::synthetic();

    // 1. Build module with all 16 detail variants + group/discard/unary for full truncation sweep.
    let mut b = ModuleBuilder::new();
    let (rid, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let details = vec![
        (ZirCatalogEntry::Identity, ZirWitnessDetail::Identity),
        (ZirCatalogEntry::Identity, ZirWitnessDetail::Tagged(tag_sym)),
        (
            ZirCatalogEntry::TuplePermute,
            ZirWitnessDetail::Permutation(vec![1, 0]),
        ),
        (
            ZirCatalogEntry::ComponentProduct,
            ZirWitnessDetail::ComponentProduct { groups: 1 },
        ),
        (
            ZirCatalogEntry::WideningResidue,
            ZirWitnessDetail::Residue { output_arity: 2 },
        ),
        (
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(2),
                offset: Int::from(1),
            },
        ),
        (
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneRatAffine {
                slope: Rat::new(Int::from(3), Int::from(2)).unwrap_or_else(|_| Rat::one()),
                offset: Rat::new(Int::from(1), Int::from(4)).unwrap_or_else(|_| Rat::zero()),
            },
        ),
        (
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotonePower { exp: 3 },
        ),
        (
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::PiecewiseMonotone { branch_count: 2 },
        ),
        (
            ZirCatalogEntry::ContiguousMod,
            ZirWitnessDetail::ContiguousMod {
                modulus: Int::from(4),
            },
        ),
        (
            ZirCatalogEntry::EuclideanPackUnpack,
            ZirWitnessDetail::EuclideanStride {
                stride: Int::from(8),
            },
        ),
        (
            ZirCatalogEntry::EuclideanPackUnpack,
            ZirWitnessDetail::EuclideanUnpack {
                divisor: Int::from(8),
            },
        ),
        (
            ZirCatalogEntry::FullColumnRankAffine,
            ZirWitnessDetail::AffineRank { rank: 2, rows: 2 },
        ),
        (
            ZirCatalogEntry::VerifiedFacet,
            ZirWitnessDetail::VerifiedCall {
                target_id: 1,
                grade: ZirProofGrade::Proved,
            },
        ),
        (
            ZirCatalogEntry::VerifiedFacet,
            ZirWitnessDetail::UniqueField {
                field: email_sym,
                grade: ZirProofGrade::Obligated,
                transactional: true,
            },
        ),
        (
            ZirCatalogEntry::VerifiedFacet,
            ZirWitnessDetail::ExhaustiveLiteral { entry_count: 2 },
        ),
    ];
    let mut cur = ps[0];
    for (entry, det) in details {
        let kf = emit_lam(&mut b, rid)?;
        let mut cert = mk_cert(entry, det);
        if entry == ZirCatalogEntry::ComponentProduct {
            cert.sub_witnesses.push(mk_cert(
                ZirCatalogEntry::Identity,
                ZirWitnessDetail::Identity,
            ));
        }
        let may_collide = cert.requires_collision_atom;
        let (_, out) = b.emit_reindex(
            rid,
            cur,
            kf,
            None,
            ReindexEmitSpec {
                move_kind: RemapMoveKind::Repack,
                cert,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide,
                keypath: None,
            },
            EdgeFact::typed(ZirType::Int),
            span,
        )?;
        cur = out;
    }
    let gk = emit_lam(&mut b, rid)?;
    let (_, cur) = b.emit_group(
        rid,
        cur,
        gk,
        mk_cert(
            ZirCatalogEntry::WideningResidue,
            ZirWitnessDetail::Residue { output_arity: 2 },
        ),
        None,
        EdgeFact::typed(ZirType::Int),
        span,
    )?;
    let pk = emit_lam(&mut b, rid)?;
    let (_, cur) = b.emit_discard(
        rid,
        cur,
        pk,
        true,
        EmptyLevelPolicy::DropExplicit,
        None,
        EdgeFact::typed(ZirType::Int),
        span,
    )?;
    let (_, cur) = b.emit_unary_remap(
        rid,
        ZirRemapOp::Inverse,
        cur,
        None,
        true,
        None,
        EdgeFact::typed(ZirType::Int),
        span,
    )?;
    b.set_region_results(rid, &[cur])?;
    b.add_function(fname, rid, true, span)?;
    let m = b.finish();

    let bin = encode_binary(&m, &interner)?;
    let mut plain_m = m.clone();
    plain_m.remaps.clear();
    let plain_len = encode_binary(&plain_m, &interner)?.len();
    // Every single byte truncation across the remaps section must cleanly return `Err`.
    for cut in plain_len..bin.len() {
        assert!(decode_binary(&bin[..cut], &mut Interner::new()).is_err());
    }

    // Every token-boundary truncation inside `(remaps ...)` text must cleanly return `Err`.
    let txt = encode_text(&m, &interner)?;
    if let Some(pos) = txt.find("(remaps") {
        let bytes = txt.as_bytes();
        for i in (pos + 1)..bytes.len().saturating_sub(2) {
            if matches!(bytes[i], b' ' | b')' | b'\n') {
                assert!(decode_text(&txt[..i], &mut Interner::new()).is_err());
                let mut closed = txt[..i].to_string();
                closed.push_str(")))");
                let _ = decode_text(&closed, &mut Interner::new());
            }
        }
    }

    // Specific malformed text fields: bad rat zero den, bad hex digest, bad u32, bad bool, bad int.
    assert!(
        decode_text(
            &txt.replace("rat-affine 3 2 1 4", "rat-affine 3 0 1 4"),
            &mut Interner::new()
        )
        .is_err()
    );
    assert!(
        decode_text(
            &txt.replace("rat-affine 3 2 1 4", "rat-affine 3 2 1 0"),
            &mut Interner::new()
        )
        .is_err()
    );
    assert!(decode_text(&txt.replace("power 3", "power nope"), &mut Interner::new()).is_err());
    assert!(
        decode_text(
            &txt.replace("(collide false)", "(collide maybe)"),
            &mut Interner::new()
        )
        .is_err()
    );
    let cert_prefix = format!("(cert {ZIR_INJECTIVITY_CATALOG_VERSION} 1 bijective false \"");
    let cert_bad_hex = format!("(cert {ZIR_INJECTIVITY_CATALOG_VERSION} 1 bijective false \"zzzz");
    assert!(
        decode_text(
            &txt.replace(&cert_prefix, &cert_bad_hex),
            &mut Interner::new()
        )
        .is_err()
    );
    assert!(
        decode_text(
            &txt.replace("int-affine 2 1", "int-affine nope 1"),
            &mut Interner::new()
        )
        .is_err()
    );

    // Zero-denominator MonotoneRatAffine (tag 7) in binary codec hits both `read_rat_affine_detail` error arms.
    let mut b_min = ModuleBuilder::new();
    let (mr, mp) = b_min.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let (_, mout) = b_min.emit_prim(
        mr,
        PrimOp::MapInverse,
        &[mp[0]],
        EdgeFact::typed(ZirType::Int),
        span,
    )?;
    b_min.set_region_results(mr, &[mout])?;
    b_min.add_function(fname, mr, true, span)?;
    let base_plain = encode_binary(&b_min.finish(), &interner)?;
    let make_rat_payload = |s_den: i64, o_den: i64| {
        let mut buf = base_plain.clone();
        buf[6] = (BINARY_FLAGS_REMAPS & 0xff) as u8;
        buf[7] = 0;
        buf.extend_from_slice(&[1, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 5, 1, 0]);
        buf.extend_from_slice(&[0u8; 32]);
        buf.push(7);
        for v in [1i64, s_den, 0i64, o_den] {
            buf.push(0);
            buf.extend_from_slice(&v.to_le_bytes());
        }
        buf.extend_from_slice(&[0, 0, 0, 0]);
        buf
    };
    assert!(matches!(
        decode_binary(&make_rat_payload(0, 1), &mut Interner::new()),
        Err(CodecError::InvalidRatDenominator { .. })
    ));
    assert!(matches!(
        decode_binary(&make_rat_payload(1, 0), &mut Interner::new()),
        Err(CodecError::InvalidRatDenominator { .. })
    ));

    // Emitter `attach_remap` & `attach_keypath` failure paths on valid region (`remap_emit.rs`).
    let mut b_em = ModuleBuilder::new();
    let (er, ep) = b_em.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let bad_cert = mk_cert(
        ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::zero(),
            offset: Int::zero(),
        },
    );
    let bad_kp = ValueKeyPath::derived(
        ValueId(0),
        ValueId(999),
        LineageTransform::Preserve,
        KeyPath::root(),
        OriginDescriptor::with_span(span),
    );
    let el = emit_lam(&mut b_em, er)?;
    assert!(
        b_em.emit_reindex(
            er,
            ep[0],
            el,
            None,
            ReindexEmitSpec {
                move_kind: RemapMoveKind::Repack,
                cert: bad_cert.clone(),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
                keypath: None,
            },
            EdgeFact::typed(ZirType::Int),
            span,
        )
        .is_err()
    );
    assert!(
        b_em.emit_reindex(
            er,
            ep[0],
            el,
            None,
            ReindexEmitSpec {
                move_kind: RemapMoveKind::Repack,
                cert: mk_cert(ZirCatalogEntry::Identity, ZirWitnessDetail::Identity),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
                keypath: Some(bad_kp.clone()),
            },
            EdgeFact::typed(ZirType::Int),
            span,
        )
        .is_err()
    );
    assert!(
        b_em.emit_group(
            er,
            ep[0],
            el,
            bad_cert.clone(),
            None,
            EdgeFact::typed(ZirType::Int),
            span,
        )
        .is_err()
    );
    assert!(
        b_em.emit_group(
            er,
            ep[0],
            el,
            mk_cert(ZirCatalogEntry::Identity, ZirWitnessDetail::Identity),
            Some(bad_kp.clone()),
            EdgeFact::typed(ZirType::Int),
            span,
        )
        .is_err()
    );
    assert!(
        b_em.emit_discard(
            er,
            ep[0],
            el,
            false,
            EmptyLevelPolicy::PreserveEmpty,
            Some(bad_kp.clone()),
            EdgeFact::typed(ZirType::Int),
            span,
        )
        .is_err()
    );
    assert!(
        b_em.emit_unary_remap(
            er,
            ZirRemapOp::Inverse,
            ep[0],
            Some(bad_cert),
            false,
            None,
            EdgeFact::typed(ZirType::Int),
            span,
        )
        .is_err()
    );
    assert!(
        b_em.emit_unary_remap(
            er,
            ZirRemapOp::Image,
            ep[0],
            None,
            false,
            Some(bad_kp),
            EdgeFact::typed(ZirType::Int),
            span,
        )
        .is_err()
    );
    Ok(())
}
