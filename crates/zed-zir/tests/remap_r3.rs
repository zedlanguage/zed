//! Comprehensive positive tests for canonical ZIR remap nodes, all 16
//! [`ZirWitnessDetail`] payloads, layout-abstract bijection invariants,
//! α-invariant BLAKE3 hashing, lossless text/binary codecs, and Perceus RC
//! balance (`R3-02a`).

use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    BINARY_FLAGS_KEYPATHS, BINARY_FLAGS_REMAPS, EdgeFact, EmptyLevelPolicy, KeyPath,
    LineageTransform, ModuleBuilder, OriginDescriptor, ParamSpec, RegionKind, ReindexEmitSpec,
    RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirClassesMode, ZirEdgeInvertibility, ZirError, ZirInjectivityCert, ZirModule, ZirProofGrade,
    ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_module, contify_module, decode_binary,
    decode_text, encode_binary, encode_text, plan_module_rc, validate_module, verify_rc_balance,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sample_digest(tag: u8) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_tag(tag);
    h.finish()
}

fn make_cert(
    entry: ZirCatalogEntry,
    inv: ZirEdgeInvertibility,
    detail: ZirWitnessDetail,
    requires_collision_atom: bool,
    sub_witnesses: Vec<ZirInjectivityCert>,
) -> ZirInjectivityCert {
    ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: inv,
        requires_collision_atom,
        digest: sample_digest(entry.number()),
        detail,
        sub_witnesses,
    }
}

fn emit_id_lambda(
    b: &mut ModuleBuilder,
    parent: zed_zir::RegionId,
    span: Span,
) -> Result<ValueId, ZirError> {
    let (rid, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    b.set_region_results(rid, &[ps[0]])?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    Ok(
        b.emit_lambda(parent, rid, 1, 1, &[], EdgeFact::typed(fn_ty), span)?
            .1,
    )
}

fn all_16_certs(interner: &mut Interner) -> Vec<ZirInjectivityCert> {
    let tag_sym = interner.intern("ok_tag");
    let email_sym = interner.intern("email");
    let leaf = make_cert(
        ZirCatalogEntry::Identity,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::Identity,
        false,
        Vec::new(),
    );
    vec![
        leaf.clone(),
        make_cert(
            ZirCatalogEntry::Identity,
            ZirEdgeInvertibility::Injective,
            ZirWitnessDetail::Tagged(tag_sym),
            false,
            vec![leaf.clone()],
        ),
        make_cert(
            ZirCatalogEntry::TuplePermute,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::Permutation(vec![1, 0]),
            false,
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::ComponentProduct,
            ZirEdgeInvertibility::Injective,
            ZirWitnessDetail::ComponentProduct { groups: 2 },
            false,
            vec![leaf.clone(), leaf],
        ),
        make_cert(
            ZirCatalogEntry::WideningResidue,
            ZirEdgeInvertibility::Backlinked,
            ZirWitnessDetail::Residue { output_arity: 2 },
            false,
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::StrictMonotone,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(2),
                offset: Int::from(-3),
            },
            false,
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::StrictMonotone,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::MonotoneRatAffine {
                slope: Rat::new(Int::from(3), Int::from(2)).unwrap_or_else(|_| Rat::one()),
                offset: Rat::new(Int::from(-1), Int::from(4)).unwrap_or_else(|_| Rat::zero()),
            },
            false,
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::StrictMonotone,
            ZirEdgeInvertibility::Injective,
            ZirWitnessDetail::MonotonePower { exp: 3 },
            false,
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::StrictMonotone,
            ZirEdgeInvertibility::Injective,
            ZirWitnessDetail::PiecewiseMonotone { branch_count: 3 },
            false,
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::ContiguousMod,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::ContiguousMod {
                modulus: Int::from(8),
            },
            false,
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::EuclideanPackUnpack,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::EuclideanStride {
                stride: Int::from(16),
            },
            false,
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::EuclideanPackUnpack,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::EuclideanUnpack {
                divisor: Int::from(16),
            },
            false,
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::FullColumnRankAffine,
            ZirEdgeInvertibility::Injective,
            ZirWitnessDetail::AffineRank { rank: 2, rows: 3 },
            false,
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::VerifiedFacet,
            ZirEdgeInvertibility::Injective,
            ZirWitnessDetail::VerifiedCall {
                target_id: 7,
                grade: ZirProofGrade::Proved,
            },
            false,
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::VerifiedFacet,
            ZirEdgeInvertibility::FinitelyInvertible,
            ZirWitnessDetail::UniqueField {
                field: email_sym,
                grade: ZirProofGrade::Axiom,
                transactional: true,
            },
            true,
            Vec::new(),
        ),
        make_cert(
            ZirCatalogEntry::VerifiedFacet,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::ExhaustiveLiteral { entry_count: 4 },
            false,
            Vec::new(),
        ),
    ]
}

fn build_full_remap_module(interner: &mut Interner, span: Span) -> Result<ZirModule, ZirError> {
    let mut b = ModuleBuilder::new();
    let map_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let (fn_rid, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(map_ty.clone()))],
    )?;
    let mut cur = ps[0];
    for (idx, cert) in all_16_certs(interner).into_iter().enumerate() {
        let kf = emit_id_lambda(&mut b, fn_rid, span)?;
        let vf = if idx % 2 == 0 {
            Some(emit_id_lambda(&mut b, fn_rid, span)?)
        } else {
            None
        };
        let (move_kind, lineage) = match idx % 4 {
            0 => (RemapMoveKind::Repack, LineageTransform::Repack(vec![1, 0])),
            1 => (RemapMoveKind::Widen, LineageTransform::Widen),
            2 => (
                RemapMoveKind::Truncate { reduced: false },
                LineageTransform::Truncate { kept_levels: 1 },
            ),
            _ => (
                RemapMoveKind::Truncate { reduced: true },
                LineageTransform::Preserve,
            ),
        };
        let policy = if idx % 3 == 0 {
            EmptyLevelPolicy::DropExplicit
        } else {
            EmptyLevelPolicy::PreserveEmpty
        };
        let kp = ValueKeyPath::derived(
            ValueId(0),
            cur,
            lineage.clone(),
            KeyPath::root(),
            OriginDescriptor::with_span(span),
        );
        let may_collide = cert.requires_collision_atom;
        let (_, out) = b.emit_reindex(
            fn_rid,
            cur,
            kf,
            vf,
            ReindexEmitSpec {
                move_kind,
                cert,
                lineage,
                empty_level_policy: policy,
                may_collide,
                keypath: Some(kp),
            },
            EdgeFact::typed(map_ty.clone()),
            span,
        )?;
        cur = out;
    }

    let gk = emit_id_lambda(&mut b, fn_rid, span)?;
    let widen_cert = make_cert(
        ZirCatalogEntry::WideningResidue,
        ZirEdgeInvertibility::Backlinked,
        ZirWitnessDetail::Residue { output_arity: 2 },
        false,
        Vec::new(),
    );
    let (_, grouped) = b.emit_group(
        fn_rid,
        cur,
        gk,
        widen_cert,
        None,
        EdgeFact::typed(map_ty.clone()),
        span,
    )?;

    let pred = emit_id_lambda(&mut b, fn_rid, span)?;
    let (_, disc1) = b.emit_discard(
        fn_rid,
        grouped,
        pred,
        false,
        EmptyLevelPolicy::PreserveEmpty,
        None,
        EdgeFact::typed(map_ty.clone()),
        span,
    )?;
    let pred2 = emit_id_lambda(&mut b, fn_rid, span)?;
    let (_, disc2) = b.emit_discard(
        fn_rid,
        disc1,
        pred2,
        true,
        EmptyLevelPolicy::DropExplicit,
        None,
        EdgeFact::typed(map_ty.clone()),
        span,
    )?;

    let inv_cert = make_cert(
        ZirCatalogEntry::VerifiedFacet,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::ExhaustiveLiteral { entry_count: 2 },
        false,
        Vec::new(),
    );
    let (_, inv) = b.emit_unary_remap(
        fn_rid,
        ZirRemapOp::Inverse,
        disc2,
        Some(inv_cert),
        false,
        None,
        EdgeFact::typed(map_ty.clone()),
        span,
    )?;
    let (_, img) = b.emit_unary_remap(
        fn_rid,
        ZirRemapOp::Image,
        inv,
        None,
        false,
        None,
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int))),
        span,
    )?;
    let mut cls = img;
    for mode in [
        ZirClassesMode::PairSeq,
        ZirClassesMode::PairSet,
        ZirClassesMode::LinkMap,
        ZirClassesMode::AdjMap,
    ] {
        let (_, next) = b.emit_unary_remap(
            fn_rid,
            ZirRemapOp::Classes(mode),
            cls,
            None,
            false,
            None,
            EdgeFact::typed(map_ty.clone()),
            span,
        )?;
        cls = next;
    }
    b.set_region_results(fn_rid, &[cls])?;
    let name = interner.intern("remap_pipeline");
    b.add_function(name, fn_rid, true, span)?;
    Ok(b.finish())
}

#[test]
fn all_16_certs_and_6_ops_validate_rc_contify_and_roundtrip_codecs() -> TestResult {
    let mut interner = Interner::new();
    let module = build_full_remap_module(&mut interner, Span::synthetic())?;
    validate_module(&module)?;
    assert_eq!(module.remaps.len(), 25);
    assert_eq!(module.keypaths.len(), 16);

    let perm_info = &module.remaps[2];
    assert!(perm_info.is_layout_bijection());
    assert!(perm_info.is_fusible_logical_op());
    assert!(module.remap_of(perm_info.node).is_some());
    let tx_info = &module.remaps[14];
    assert!(!tx_info.is_layout_bijection());
    assert!(!tx_info.is_fusible_logical_op());

    let rc_plan = plan_module_rc(&module)?;
    verify_rc_balance(&module, &rc_plan)?;
    let (contified, _) = contify_module(&module)?;
    validate_module(&contified)?;

    let bin = encode_binary(&module, &interner)?;
    let flags = u16::from_le_bytes([bin[6], bin[7]]);
    assert_eq!(flags, BINARY_FLAGS_KEYPATHS | BINARY_FLAGS_REMAPS);
    let mut dec_interner = Interner::new();
    let decoded_bin = decode_binary(&bin, &mut dec_interner)?;
    validate_module(&decoded_bin)?;
    assert_eq!(
        alpha_hash_module(&module, &interner),
        alpha_hash_module(&decoded_bin, &dec_interner)
    );

    let txt = encode_text(&module, &interner)?;
    assert!(txt.contains("(remaps"));
    let mut txt_interner = Interner::new();
    let decoded_txt = decode_text(&txt, &mut txt_interner)?;
    validate_module(&decoded_txt)?;
    assert_eq!(
        alpha_hash_module(&module, &interner),
        alpha_hash_module(&decoded_txt, &txt_interner)
    );

    let mut remaps_only = module.clone();
    remaps_only.keypaths.clear();
    let bin_ro = encode_binary(&remaps_only, &interner)?;
    assert_eq!(
        u16::from_le_bytes([bin_ro[6], bin_ro[7]]),
        BINARY_FLAGS_REMAPS
    );
    validate_module(&decode_binary(&bin_ro, &mut Interner::new())?)?;
    Ok(())
}

#[test]
fn alpha_hash_is_invariant_to_renaming_order_and_spans_but_sensitive_to_metadata() -> TestResult {
    let mut i1 = Interner::new();
    let m1 = build_full_remap_module(&mut i1, Span::new(FileId(0), BytePos(1), BytePos(10)))?;

    let mut i2 = Interner::new();
    let _ = i2.intern("filler_a");
    let _ = i2.intern("filler_b");
    let m2 = build_full_remap_module(&mut i2, Span::new(FileId(9), BytePos(100), BytePos(200)))?;
    assert_eq!(alpha_hash_module(&m1, &i1), alpha_hash_module(&m2, &i2));

    let mut m_reordered = m1.clone();
    m_reordered.remaps.reverse();
    assert_eq!(
        alpha_hash_module(&m1, &i1),
        alpha_hash_module(&m_reordered, &i1)
    );

    let h0 = alpha_hash_module(&m1, &i1);
    let mut m_col = m1.clone();
    m_col.remaps[0].may_collide = true;
    assert_ne!(h0, alpha_hash_module(&m_col, &i1));

    let mut m_pol = m1.clone();
    m_pol.remaps[0].empty_level_policy = EmptyLevelPolicy::PreserveEmpty;
    assert_ne!(h0, alpha_hash_module(&m_pol, &i1));

    let mut m_cert = m1;
    if let Some(c) = m_cert.remaps[0].cert.as_mut() {
        c.digest = sample_digest(0xFE);
    }
    assert_ne!(h0, alpha_hash_module(&m_cert, &i1));
    Ok(())
}
