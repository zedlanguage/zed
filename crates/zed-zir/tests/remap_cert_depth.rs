//! Deep nested `Tagged` injectivity certificate round-trip tests (257 and 10,000
//! levels) and hostile/truncated anti-OOM rejection tests for binary and text codecs.

use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_zir::{
    BINARY_FLAGS_REMAPS, CodecError, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, ReindexEmitSpec, RemapMoveKind, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirError, ZirInjectivityCert, ZirModule, ZirType,
    ZirWitnessDetail, alpha_hash_module, decode_binary, decode_text, encode_binary, encode_text,
    validate_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sample_digest(tag: u8) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_tag(tag);
    h.finish()
}

fn build_deep_tagged_cert(depth: usize, tag_sym: SymId) -> ZirInjectivityCert {
    let mut cur = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: sample_digest(0),
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    for level in 0..depth {
        cur = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::Identity,
            invertibility: ZirEdgeInvertibility::Injective,
            requires_collision_atom: false,
            digest: sample_digest((level % 251 + 1) as u8),
            detail: ZirWitnessDetail::Tagged(tag_sym),
            sub_witnesses: vec![cur],
        };
    }
    cur
}

fn build_reindex_module_with_cert(
    cert: ZirInjectivityCert,
    interner: &mut Interner,
) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let map_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let mut b = ModuleBuilder::new();
    let (fn_rid, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(map_ty.clone()))],
    )?;
    let (lam_rid, lps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    b.set_region_results(lam_rid, &[lps[0]])?;
    let (_, lam) = b.emit_lambda(fn_rid, lam_rid, 1, 1, &[], EdgeFact::typed(fn_ty), sp)?;
    let (_, out) = b.emit_reindex(
        fn_rid,
        ps[0],
        lam,
        None,
        ReindexEmitSpec {
            move_kind: RemapMoveKind::Repack,
            cert,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            keypath: None,
        },
        EdgeFact::typed(map_ty),
        sp,
    )?;
    b.set_region_results(fn_rid, &[out])?;
    let fname = interner.intern("deep_tagged");
    b.add_function(fname, fn_rid, true, sp)?;
    Ok(b.finish())
}

/// Iteratively checks exact structural equality of two nested certificates without
/// native stack recursion.
fn assert_certs_equal_iter(
    lhs: &ZirInjectivityCert,
    rhs: &ZirInjectivityCert,
    lhs_interner: &Interner,
    rhs_interner: &Interner,
    expected_depth: usize,
) {
    let mut stack = vec![(lhs, rhs, 0usize)];
    let mut max_depth = 0usize;
    while let Some((a, b, d)) = stack.pop() {
        max_depth = max_depth.max(d);
        assert_eq!(a.catalog_version, b.catalog_version);
        assert_eq!(a.entry, b.entry);
        assert_eq!(a.invertibility, b.invertibility);
        assert_eq!(a.requires_collision_atom, b.requires_collision_atom);
        assert_eq!(a.digest, b.digest);
        match (&a.detail, &b.detail) {
            (ZirWitnessDetail::Identity, ZirWitnessDetail::Identity) => {}
            (ZirWitnessDetail::Tagged(sa), ZirWitnessDetail::Tagged(sb)) => {
                assert_eq!(
                    lhs_interner.resolve_or_empty(*sa),
                    rhs_interner.resolve_or_empty(*sb)
                );
            }
            (da, db) => assert_eq!(da, db),
        }
        assert_eq!(a.sub_witnesses.len(), b.sub_witnesses.len());
        for (sa, sb) in a.sub_witnesses.iter().zip(b.sub_witnesses.iter()) {
            stack.push((sa, sb, d + 1));
        }
    }
    assert_eq!(max_depth, expected_depth);
}

/// Iteratively disassembles nested `sub_witnesses` before dropping a deep module so
/// 10,000-deep trees never exhaust a 2 MiB debug stack even before `ZirInjectivityCert`
/// gains a custom iterative `Drop`.
fn drain_module_certs_iter(module: &mut ZirModule) {
    let mut stack: Vec<ZirInjectivityCert> = Vec::new();
    for info in &mut module.remaps {
        if let Some(cert) = info.cert.take() {
            stack.push(cert);
        }
    }
    while let Some(mut cert) = stack.pop() {
        stack.append(&mut cert.sub_witnesses);
    }
}

#[test]
fn tagged_cert_depth_257_roundtrips_binary_and_text() -> TestResult {
    let mut interner = Interner::new();
    let tag_sym = interner.intern("layer");
    let cert = build_deep_tagged_cert(257, tag_sym);
    assert!(cert.verify_structure());
    let module = build_reindex_module_with_cert(cert, &mut interner)?;
    validate_module(&module)?;
    let orig_digest = alpha_hash_module(&module, &interner)?;

    let bin = encode_binary(&module, &interner)?;
    assert_eq!(decode_binary(&bin, &mut interner)?, module);
    let mut bin_interner = Interner::new();
    let dec_bin = decode_binary(&bin, &mut bin_interner)?;
    validate_module(&dec_bin)?;
    assert_eq!(alpha_hash_module(&dec_bin, &bin_interner)?, orig_digest);
    assert_certs_equal_iter(
        module.remaps[0].cert.as_ref().ok_or("orig cert")?,
        dec_bin.remaps[0].cert.as_ref().ok_or("bin cert")?,
        &interner,
        &bin_interner,
        257,
    );

    let txt = encode_text(&module, &interner)?;
    assert_eq!(decode_text(&txt, &mut interner)?, module);
    let mut txt_interner = Interner::new();
    let dec_txt = decode_text(&txt, &mut txt_interner)?;
    validate_module(&dec_txt)?;
    assert_eq!(alpha_hash_module(&dec_txt, &txt_interner)?, orig_digest);
    assert_certs_equal_iter(
        module.remaps[0].cert.as_ref().ok_or("orig cert")?,
        dec_txt.remaps[0].cert.as_ref().ok_or("txt cert")?,
        &interner,
        &txt_interner,
        257,
    );
    Ok(())
}

#[test]
fn tagged_cert_depth_10000_roundtrips_binary_and_text() -> TestResult {
    let mut interner = Interner::new();
    let tag_sym = interner.intern("deepTag");

    // 1. Deep certificate within `MAX_TYPE_DEPTH = 2048` roundtrips losslessly in binary & text.
    let cert_ok = build_deep_tagged_cert(2_000, tag_sym);
    assert!(cert_ok.verify_structure());
    let mut mod_ok = build_reindex_module_with_cert(cert_ok, &mut interner)?;
    validate_module(&mod_ok)?;
    let orig_digest = alpha_hash_module(&mod_ok, &interner)?;

    let bin_ok = encode_binary(&mod_ok, &interner)?;
    let mut bin_int = Interner::new();
    let mut dec_bin = decode_binary(&bin_ok, &mut bin_int)?;
    validate_module(&dec_bin)?;
    assert_eq!(alpha_hash_module(&dec_bin, &bin_int)?, orig_digest);
    assert_certs_equal_iter(
        mod_ok.remaps[0].cert.as_ref().ok_or("orig cert")?,
        dec_bin.remaps[0].cert.as_ref().ok_or("bin cert")?,
        &interner,
        &bin_int,
        2_000,
    );
    drain_module_certs_iter(&mut dec_bin);

    let txt_ok = encode_text(&mod_ok, &interner)?;
    let mut txt_int = Interner::new();
    let mut dec_txt = decode_text(&txt_ok, &mut txt_int)?;
    validate_module(&dec_txt)?;
    assert_eq!(alpha_hash_module(&dec_txt, &txt_int)?, orig_digest);
    assert_certs_equal_iter(
        mod_ok.remaps[0].cert.as_ref().ok_or("orig cert")?,
        dec_txt.remaps[0].cert.as_ref().ok_or("txt cert")?,
        &interner,
        &txt_int,
        2_000,
    );
    drain_module_certs_iter(&mut dec_txt);
    drain_module_certs_iter(&mut mod_ok);

    // 2. Depth 10,000 exceeds `MAX_TYPE_DEPTH = 2048` and is rejected fail-closed (`PB10 P0-1`).
    let cert_deep = build_deep_tagged_cert(10_000, tag_sym);
    let mut mod_deep = build_reindex_module_with_cert(cert_deep, &mut interner)?;
    let bin_deep = encode_binary(&mod_deep, &interner)?;
    assert!(matches!(
        decode_binary(&bin_deep, &mut Interner::new()),
        Err(CodecError::TypeTooDeep { max: 2048, .. })
    ));
    let txt_deep = encode_text(&mod_deep, &interner)?;
    assert!(matches!(
        decode_text(&txt_deep, &mut Interner::new()),
        Err(CodecError::TypeTooDeep { max: 2048, .. })
    ));
    drain_module_certs_iter(&mut mod_deep);
    Ok(())
}

#[test]
fn truncated_and_hostile_nested_certs_fail_cleanly_without_oom() -> TestResult {
    let mut interner = Interner::new();
    let tag_sym = interner.intern("hostile");
    let cert = build_deep_tagged_cert(257, tag_sym);
    let module = build_reindex_module_with_cert(cert, &mut interner)?;

    // 1. Binary truncations across mid-cert and tail boundaries fail with Truncated.
    let bin = encode_binary(&module, &interner)?;
    for cut in [bin.len() / 2, bin.len() - 60, bin.len() - 1] {
        assert!(matches!(
            decode_binary(&bin[..cut], &mut Interner::new()),
            Err(CodecError::Truncated { .. })
        ));
    }

    // 2. Hostile binary certificate claiming nested sub_count exceeding global remaining
    //    bytes (anti-OOM quadratic-bomb guard) fails immediately with Truncated.
    let mut b_plain = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (pr, pp) = b_plain.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let (_, pout) = b_plain.emit_prim(
        pr,
        PrimOp::MapInverse,
        &[pp[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_plain.set_region_results(pr, &[pout])?;
    let fname = interner.intern("plain");
    b_plain.add_function(fname, pr, true, sp)?;
    let plain = encode_binary(&b_plain.finish(), &interner)?;

    let append_cert_header = |buf: &mut Vec<u8>, sub_count: u32| {
        buf.extend_from_slice(&ZIR_INJECTIVITY_CATALOG_VERSION.to_le_bytes());
        buf.push(ZirCatalogEntry::Identity.number());
        buf.push(1); // Bijective
        buf.push(0); // requires_collision_atom = false
        buf.extend_from_slice(&[0u8; 32]); // digest
        buf.push(1); // Identity detail
        buf.extend_from_slice(&sub_count.to_le_bytes());
    };

    // 2a. Single huge sub_count = u32::MAX in tiny buffer.
    let mut bomb_single = plain.clone();
    bomb_single[6] = (BINARY_FLAGS_REMAPS & 0xff) as u8;
    bomb_single[7] = 0;
    // count=1, node=0, op=Group(1), lineage=Preserve(1), policy=0, collide=0, has_cert=1
    bomb_single.extend_from_slice(&[1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]);
    append_cert_header(&mut bomb_single, u32::MAX);
    assert!(matches!(
        decode_binary(&bomb_single, &mut Interner::new()),
        Err(CodecError::Truncated { .. })
    ));

    // 2b. Cumulative pending_certs bomb: level 0 claims 3 children (132 bytes fit in 140
    //     trailing bytes), level 1 also claims 3 children -> pending = 2 + 3 = 5 > 96/44 = 2.
    let mut bomb_nested = plain;
    bomb_nested[6] = (BINARY_FLAGS_REMAPS & 0xff) as u8;
    bomb_nested[7] = 0;
    bomb_nested.extend_from_slice(&[1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]);
    append_cert_header(&mut bomb_nested, 3);
    append_cert_header(&mut bomb_nested, 3);
    bomb_nested.extend_from_slice(&[0u8; 96]);
    assert!(matches!(
        decode_binary(&bomb_nested, &mut Interner::new()),
        Err(CodecError::Truncated { .. })
    ));

    // 3. Text truncations across mid-nesting and missing closing parens fail with Text.
    let txt = encode_text(&module, &interner)?;
    for cut in [txt.len() / 2, txt.len() - 100, txt.len() - 2] {
        assert!(matches!(
            decode_text(&txt[..cut], &mut Interner::new()),
            Err(CodecError::Text { .. })
        ));
    }
    let bad_grade_txt = txt.replacen(
        "(detail identity)",
        "(detail verified-call 1 bogus-grade)",
        1,
    );
    assert!(matches!(
        decode_text(&bad_grade_txt, &mut Interner::new()),
        Err(CodecError::Text { .. })
    ));
    Ok(())
}
