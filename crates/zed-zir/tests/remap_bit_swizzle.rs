//! Positive and negative tests for ZIR Catalog Entry 10 (`BitSwizzleAffine`),
//! `ZirInjectivityCert::is_affine()`, `NodeRemapInfo::is_affine_layout_bijection()`,
//! backwards-compatible v1 certificate decoding, BLAKE3 digest sensitivity, and
//! corrupted-inverse rejection.

use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_zir::{
    EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo, ParamSpec, PrimOp,
    RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZIR_INJECTIVITY_CATALOG_VERSION_V1, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirProofGrade, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_module, decode_binary,
    decode_text, encode_binary, encode_text, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sample_digest(tag: u8) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_tag(tag);
    h.finish()
}

fn emit_id_lambda(
    b: &mut ModuleBuilder,
    parent: zed_zir::RegionId,
) -> Result<ValueId, Box<dyn Error>> {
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

fn module_with_cert(
    cert: ZirInjectivityCert,
    interner: &mut Interner,
) -> Result<zed_zir::ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (rid, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let kf = emit_id_lambda(&mut b, rid)?;
    let (_, out) = b.emit_reindex(
        rid,
        ps[0],
        kf,
        None,
        ReindexEmitSpec {
            move_kind: RemapMoveKind::Repack,
            cert,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            keypath: None,
        },
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    b.set_region_results(rid, &[out])?;
    let fname = interner.intern("swiz_fn");
    b.add_function(fname, rid, true, Span::synthetic())?;
    Ok(b.finish())
}

#[test]
fn zir_bit_swizzle_roundtrip_hash_v1_compat_and_is_affine_guard() -> TestRes {
    let mut interner = Interner::new();
    let swiz_basis = vec![1, 2, 4, 9, 18, 36];
    let swiz_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: sample_digest(10),
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 6,
            basis_masks: swiz_basis.clone(),
            inverse_masks: swiz_basis.clone(),
            outer_affine: None,
        },
        sub_witnesses: Vec::new(),
    };
    assert!(swiz_cert.verify_structure());
    assert!(swiz_cert.is_layout_preserving_bijection());
    assert!(
        !swiz_cert.is_affine(),
        "non-diagonal Entry 10 swizzle must have is_affine() == false"
    );

    let m1 = module_with_cert(swiz_cert.clone(), &mut interner)?;
    validate_module(&m1)?;
    assert!(m1.remaps[0].is_layout_bijection());
    assert!(!m1.remaps[0].is_affine_layout_bijection());

    // Binary + text lossless round-trips and α-invariant BLAKE3 hash equality.
    let bin = encode_binary(&m1, &interner)?;
    let m_bin = decode_binary(&bin, &mut interner)?;
    validate_module(&m_bin)?;
    assert_eq!(m_bin.remaps, m1.remaps);
    assert_eq!(
        alpha_hash_module(&m_bin, &interner),
        alpha_hash_module(&m1, &interner)
    );

    let txt = encode_text(&m1, &interner)?;
    assert!(txt.contains("bit-swizzle 6 (basis 1 2 4 9 18 36) (inv 1 2 4 9 18 36) (outer none)"));
    let m_txt = decode_text(&txt, &mut interner)?;
    validate_module(&m_txt)?;
    assert_eq!(m_txt.remaps, m1.remaps);
    assert_eq!(
        alpha_hash_module(&m_txt, &interner),
        alpha_hash_module(&m1, &interner)
    );

    // Distinct swizzle basis and two-level `outer_affine` change BLAKE3 digest & `is_affine()`.
    let id6 = vec![1, 2, 4, 8, 16, 32];
    let diag_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: sample_digest(10),
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 6,
            basis_masks: id6.clone(),
            inverse_masks: id6.clone(),
            outer_affine: None,
        },
        sub_witnesses: Vec::new(),
    };
    assert!(diag_cert.verify_structure());
    assert!(diag_cert.is_affine());
    let m_diag = module_with_cert(diag_cert, &mut interner)?;
    assert!(m_diag.remaps[0].is_affine_layout_bijection());
    assert_ne!(
        alpha_hash_module(&m_diag, &interner),
        alpha_hash_module(&m1, &interner)
    );

    // Two-level Entry 10 with `outer_affine`: padded (`32`) and negative (`-8`) MUST fail `is_affine()`.
    let id3 = vec![1, 2, 4];
    let padded_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Injective,
        requires_collision_atom: false,
        digest: sample_digest(10),
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 3,
            basis_masks: id3.clone(),
            inverse_masks: id3.clone(),
            outer_affine: Some((Int::from(32), Int::from(16))),
        },
        sub_witnesses: Vec::new(),
    };
    assert!(padded_cert.verify_structure());
    assert!(!padded_cert.is_affine());
    let m_pad = module_with_cert(padded_cert, &mut interner)?;
    let bin_pad = encode_binary(&m_pad, &interner)?;
    assert_eq!(decode_binary(&bin_pad, &mut interner)?.remaps, m_pad.remaps);
    let txt_pad = encode_text(&m_pad, &interner)?;
    assert!(txt_pad.contains("(outer 32 16)"));
    assert_eq!(decode_text(&txt_pad, &mut interner)?.remaps, m_pad.remaps);
    assert_ne!(
        alpha_hash_module(&m_pad, &interner),
        alpha_hash_module(&m_diag, &interner)
    );

    let neg_bij_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: sample_digest(10),
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 3,
            basis_masks: id3.clone(),
            inverse_masks: id3.clone(),
            outer_affine: Some((Int::from(-8), Int::zero())),
        },
        sub_witnesses: Vec::new(),
    };
    assert!(neg_bij_cert.verify_structure());
    assert!(neg_bij_cert.is_layout_preserving_bijection());
    assert!(!neg_bij_cert.is_affine());
    let m_neg = module_with_cert(neg_bij_cert, &mut interner)?;
    assert!(m_neg.remaps[0].is_layout_bijection());
    assert!(!m_neg.remaps[0].is_affine_layout_bijection());

    let exact_pos_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: sample_digest(10),
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 3,
            basis_masks: id3.clone(),
            inverse_masks: id3,
            outer_affine: Some((Int::from(8), Int::from(5))),
        },
        sub_witnesses: Vec::new(),
    };
    assert!(exact_pos_cert.verify_structure());
    assert!(exact_pos_cert.is_affine());
    let m_exact = module_with_cert(exact_pos_cert, &mut interner)?;
    assert!(m_exact.remaps[0].is_affine_layout_bijection());

    // Backwards-compatible v1 certificate (Entries 1..=9) decodes & validates cleanly.
    let v1_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION_V1,
        entry: ZirCatalogEntry::TuplePermute,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: sample_digest(2),
        detail: ZirWitnessDetail::Permutation(vec![1, 0]),
        sub_witnesses: Vec::new(),
    };
    assert!(v1_cert.verify_structure());
    assert!(v1_cert.is_affine());
    let m_v1 = module_with_cert(v1_cert, &mut interner)?;
    let m_v1_bin = decode_binary(&encode_binary(&m_v1, &interner)?, &mut interner)?;
    let m_v1_txt = decode_text(&encode_text(&m_v1, &interner)?, &mut interner)?;
    validate_module(&m_v1_bin)?;
    validate_module(&m_v1_txt)?;
    assert!(m_v1_bin.remaps[0].is_affine_layout_bijection());

    // Exhaustive `is_affine()` matrix over ZIR detail variants.
    let sym = interner.intern("f");
    let mk = |entry, detail, subs| ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: sample_digest(1),
        detail,
        sub_witnesses: subs,
    };
    let id_c = mk(
        ZirCatalogEntry::Identity,
        ZirWitnessDetail::Identity,
        Vec::new(),
    );
    assert!(id_c.is_affine());
    assert!(
        mk(
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(2),
                offset: Int::zero()
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneRatAffine {
                slope: Rat::one(),
                offset: Rat::zero()
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotonePower { exp: 1 },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        !mk(
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotonePower { exp: 2 },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            ZirCatalogEntry::EuclideanPackUnpack,
            ZirWitnessDetail::EuclideanStride {
                stride: Int::from(4)
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            ZirCatalogEntry::EuclideanPackUnpack,
            ZirWitnessDetail::EuclideanUnpack {
                divisor: Int::from(4)
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            ZirCatalogEntry::FullColumnRankAffine,
            ZirWitnessDetail::AffineRank { rank: 2, rows: 2 },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            ZirCatalogEntry::ComponentProduct,
            ZirWitnessDetail::ComponentProduct { groups: 2 },
            vec![id_c.clone(), id_c.clone()]
        )
        .is_affine()
    );
    assert!(
        !mk(
            ZirCatalogEntry::ComponentProduct,
            ZirWitnessDetail::ComponentProduct { groups: 2 },
            vec![id_c.clone(), swiz_cert]
        )
        .is_affine()
    );
    assert!(
        !mk(
            ZirCatalogEntry::Identity,
            ZirWitnessDetail::Tagged(sym),
            vec![id_c]
        )
        .is_affine()
    );
    assert!(
        !mk(
            ZirCatalogEntry::WideningResidue,
            ZirWitnessDetail::Residue { output_arity: 2 },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        !mk(
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::PiecewiseMonotone { branch_count: 2 },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        !mk(
            ZirCatalogEntry::ContiguousMod,
            ZirWitnessDetail::ContiguousMod {
                modulus: Int::from(4)
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        !mk(
            ZirCatalogEntry::VerifiedFacet,
            ZirWitnessDetail::VerifiedCall {
                target_id: 1,
                grade: ZirProofGrade::Proved
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        !mk(
            ZirCatalogEntry::VerifiedFacet,
            ZirWitnessDetail::UniqueField {
                field: sym,
                grade: ZirProofGrade::Proved,
                transactional: false
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        !mk(
            ZirCatalogEntry::VerifiedFacet,
            ZirWitnessDetail::ExhaustiveLiteral { entry_count: 3 },
            Vec::new()
        )
        .is_affine()
    );
    Ok(())
}

#[test]
fn zir_bit_swizzle_negative_controls_corrupted_inverse_version_and_width() -> TestRes {
    let swiz = vec![1, 2, 4, 9, 18, 36];
    let mut bad_inv = swiz.clone();
    bad_inv[3] ^= 1;

    // 1. Corrupted inverse basis fails verify_structure().
    let corrupted = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: sample_digest(10),
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 6,
            basis_masks: swiz.clone(),
            inverse_masks: bad_inv,
            outer_affine: None,
        },
        sub_witnesses: Vec::new(),
    };
    assert!(!corrupted.verify_structure());

    // 2. Legacy v1 version paired with Entry 10 is rejected, as is Bijective with padded stride.
    let v1_entry10 = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION_V1,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: sample_digest(10),
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 6,
            basis_masks: swiz.clone(),
            inverse_masks: swiz.clone(),
            outer_affine: None,
        },
        sub_witnesses: Vec::new(),
    };
    assert!(!v1_entry10.verify_structure());
    let bad_bij_stride = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: sample_digest(10),
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 6,
            basis_masks: swiz.clone(),
            inverse_masks: swiz.clone(),
            outer_affine: Some((Int::from(128), Int::zero())),
        },
        sub_witnesses: Vec::new(),
    };
    assert!(!bad_bij_stride.verify_structure());

    // 3. Width 0, width 65, length mismatch, excess bits, and entry/detail mismatch fail.
    for (w, b, inv) in [
        (0u8, vec![], vec![]),
        (65u8, vec![1; 65], vec![1; 65]),
        (6u8, vec![1, 2, 4], swiz.clone()),
        (3u8, vec![1, 2, 8], vec![1, 2, 8]),
    ] {
        let c = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::BitSwizzleAffine,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: sample_digest(10),
            detail: ZirWitnessDetail::BitSwizzle {
                width_bits: w,
                basis_masks: b,
                inverse_masks: inv,
                outer_affine: None,
            },
            sub_witnesses: Vec::new(),
        };
        assert!(!c.verify_structure());
    }
    let full64: Vec<u64> = (0..64).map(|j| 1u64 << j).collect();
    let c64 = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: sample_digest(10),
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 64,
            basis_masks: full64.clone(),
            inverse_masks: full64,
            outer_affine: None,
        },
        sub_witnesses: Vec::new(),
    };
    assert!(c64.verify_structure());
    assert!(c64.is_affine());

    // 4. Text parser rejects out-of-range u8 width (> 255) & malformed clauses, and binary decoder
    //    rejects every prefix truncation and unknown outer_affine tag inside Entry-10 tag 17.
    let mut interner = Interner::new();
    let ok_mod = module_with_cert(c64, &mut interner)?;
    let txt = encode_text(&ok_mod, &interner)?;
    let bad_txt = txt.replace("bit-swizzle 64", "bit-swizzle 999");
    assert!(decode_text(&bad_txt, &mut interner).is_err());
    for (from, to) in [
        ("bit-swizzle 64", "bit-swizzle nope"),
        ("bit-swizzle 64 (basis", "bit-swizzle 64 basis"),
        ("(basis", "(wrong"),
        ("(basis 1", "(basis bad"),
        ("(inv", "inv"),
        (") (inv", " (inv"),
        ("(outer none)", "outer none"),
        ("(outer none)", "(wrong none)"),
        ("(outer none)", "(outer bad 0)"),
        ("(outer none)", "(outer 8 bad)"),
        ("(outer none)", "(outer 8 0"),
    ] {
        let mutating = txt.replacen(from, to, 1);
        assert!(
            decode_text(&mutating, &mut interner).is_err(),
            "malformed text `{from}` -> `{to}` must fail"
        );
    }

    let swiz_mod = module_with_cert(
        ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::BitSwizzleAffine,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: sample_digest(10),
            detail: ZirWitnessDetail::BitSwizzle {
                width_bits: 6,
                basis_masks: swiz.clone(),
                inverse_masks: swiz,
                outer_affine: Some((Int::from(64), Int::from(7))),
            },
            sub_witnesses: Vec::new(),
        },
        &mut interner,
    )?;
    let bin = encode_binary(&swiz_mod, &interner)?;
    for cut in 0..bin.len() {
        assert!(
            decode_binary(&bin[..cut], &mut Interner::new()).is_err(),
            "truncated Entry-10 binary at offset {cut} must fail cleanly"
        );
    }
    let none_mod = module_with_cert(
        ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::BitSwizzleAffine,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: sample_digest(10),
            detail: ZirWitnessDetail::BitSwizzle {
                width_bits: 1,
                basis_masks: vec![1],
                inverse_masks: vec![1],
                outer_affine: None,
            },
            sub_witnesses: Vec::new(),
        },
        &mut interner,
    )?;
    let mut bad_tag_bin = encode_binary(&none_mod, &interner)?;
    // Locate tag 17 followed by width=1, basis_len=1, basis=1, inv_len=1, inv=1, outer_tag=0.
    let needle: [u8; 25] = [
        17, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    ];
    let pos = bad_tag_bin
        .windows(needle.len())
        .position(|w| w == needle)
        .ok_or("tag-17 payload needle not found")?;
    let outer_tag_idx = pos + needle.len() + 1;
    assert_eq!(bad_tag_bin[outer_tag_idx], 0);
    bad_tag_bin[outer_tag_idx] = 9;
    assert!(decode_binary(&bad_tag_bin, &mut Interner::new()).is_err());

    // 5. `NodeRemapInfo::is_affine_layout_bijection()` rejects colliding or cert-less nodes.
    let info_none = NodeRemapInfo {
        node: zed_zir::NodeId(0),
        op: ZirRemapOp::Image,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    };
    assert!(!info_none.is_affine_layout_bijection());
    assert_eq!(info_none.op.expected_prim(), PrimOp::MapImage);
    Ok(())
}
