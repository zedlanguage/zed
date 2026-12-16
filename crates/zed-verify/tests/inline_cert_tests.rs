#![forbid(unsafe_code)]
//! Comprehensive unit, codec, and fail-closed negative-control tests for `InlineCert`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    CertError, Grade, INLINE_CERT_HASH_TAG, InlineCert, InlineCheckError, InlineSiteCert,
    KIND_INLINE_CERT, MAX_INLINE_GROWTH_DEN, MAX_INLINE_GROWTH_NUM, build_inline_cert,
    compute_inline_cert_digest, decode_inline_cert, encode_inline_cert, verify_inline_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId, ValueId,
    ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

/// Builds a valid `(before, after, site)` pair where `caller` inlines `helper(x) = x + 1`.
fn build_valid_inline_pair(
    interner: &mut Interner,
    caller_cs: bool,
    callee_cs: bool,
) -> Result<(ZirModule, ZirModule, InlineSiteCert), Box<dyn Error>> {
    let f_helper = interner.intern("helper");
    let f_caller = interner.intern("caller");
    let p_x = interner.intern("x");
    let p_a = interner.intern("a");

    let mut mb = ModuleBuilder::new();
    let (h_id, h_reg, h_params) = mb.begin_function(
        f_helper,
        &[ParamSpec {
            name: Some(p_x),
            fact: f_int(),
        }],
        false,
        sp(),
    )?;
    let (_, c1) = mb.emit_const(h_reg, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, h_add) = mb.emit_prim(h_reg, PrimOp::Add, &[h_params[0], c1], f_int(), sp())?;
    mb.set_region_results(h_reg, &[h_add])?;

    let (c_id, c_reg, c_params) = mb.begin_function(
        f_caller,
        &[ParamSpec {
            name: Some(p_a),
            fact: f_int(),
        }],
        true,
        sp(),
    )?;
    let (call_node, call_outs) = mb.emit_apply(
        c_reg,
        ApplyTarget::Direct(h_id),
        &[c_params[0]],
        &[f_int()],
        sp(),
    )?;
    mb.set_region_results(c_reg, &[call_outs[0]])?;
    if caller_cs {
        mb.record_cryptosafe(c_id);
    }
    if callee_cs {
        mb.record_cryptosafe(h_id);
    }
    let before = mb.finish();

    let mut ma = ModuleBuilder::new();
    let (ah_id, ah_reg, ah_params) = ma.begin_function(
        f_helper,
        &[ParamSpec {
            name: Some(p_x),
            fact: f_int(),
        }],
        false,
        sp(),
    )?;
    let (_, ac1) = ma.emit_const(ah_reg, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, ah_add) = ma.emit_prim(ah_reg, PrimOp::Add, &[ah_params[0], ac1], f_int(), sp())?;
    ma.set_region_results(ah_reg, &[ah_add])?;

    let (ac_id, ac_reg, ac_params) = ma.begin_function(
        f_caller,
        &[ParamSpec {
            name: Some(p_a),
            fact: f_int(),
        }],
        true,
        sp(),
    )?;
    let (sc1_node, sc1) = ma.emit_const(ac_reg, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (sadd_node, sadd) =
        ma.emit_prim(ac_reg, PrimOp::Add, &[ac_params[0], sc1], f_int(), sp())?;
    ma.set_region_results(ac_reg, &[sadd])?;
    if caller_cs {
        ma.record_cryptosafe(ac_id);
    }
    if callee_cs {
        ma.record_cryptosafe(ah_id);
    }
    let after = ma.finish();

    let site = InlineSiteCert {
        caller_func: c_id,
        callee_func: h_id,
        call_node,
        caller_region: c_reg,
        caller_cryptosafe: caller_cs,
        callee_cryptosafe: callee_cs,
        callee_noinline: false,
        caller_fuel: Some(500),
        callee_fuel: Some(100),
        arg_values: vec![c_params[0]],
        return_values: vec![sadd],
        spliced_nodes: vec![sc1_node, sadd_node],
        value_map: vec![(h_params[0], ac_params[0]), (c1, sc1), (h_add, sadd)],
        region_map: vec![(h_reg, ac_reg)],
        preserved_failure_atoms: Vec::new(),
    };
    Ok((before, after, site))
}

fn rebuild_digest(cert: &mut InlineCert) {
    cert.cert_digest = compute_inline_cert_digest(
        cert.before_hash,
        cert.after_hash,
        cert.max_growth_num,
        cert.max_growth_den,
        &cert.sites,
    );
}

#[test]
fn inline_cert_happy_path_and_codec_roundtrip() -> TestRes {
    assert_eq!(INLINE_CERT_HASH_TAG, "zed.verify.inline_cert.v1");
    assert_eq!(KIND_INLINE_CERT, 13);
    assert_eq!((MAX_INLINE_GROWTH_NUM, MAX_INLINE_GROWTH_DEN), (135, 100));

    let mut interner = Interner::new();
    let (before, after, site) = build_valid_inline_pair(&mut interner, false, false)?;
    let cert = build_inline_cert(&before, &after, vec![site], &interner)?;
    let report = verify_inline_cert(&before, &after, &cert, &interner)?;
    assert_eq!(report.grade, Grade::Proved);
    assert_eq!(report.sites_verified, 1);
    assert_eq!(report.before_hash, cert.before_hash);
    assert_eq!(report.after_hash, cert.after_hash);

    let encoded = encode_inline_cert(&cert);
    let decoded = decode_inline_cert(&encoded)?;
    assert_eq!(decoded, cert);

    assert!(matches!(
        decode_inline_cert(&encoded[..4]),
        Err(CertError::Truncated { .. })
    ));
    let mut bad_magic = encoded.clone();
    bad_magic[0] ^= 0xff;
    assert!(matches!(
        decode_inline_cert(&bad_magic),
        Err(CertError::BadMagic)
    ));
    let mut bad_ver = encoded.clone();
    bad_ver[8] = 99;
    assert!(matches!(
        decode_inline_cert(&bad_ver),
        Err(CertError::UnsupportedVersion { found: 99 })
    ));
    let mut bad_kind = encoded.clone();
    bad_kind[10] = 99;
    assert!(matches!(
        decode_inline_cert(&bad_kind),
        Err(CertError::WrongKind {
            expected: KIND_INLINE_CERT,
            found: 99
        })
    ));
    let mut trailing = encoded.clone();
    trailing.push(0xaa);
    assert!(matches!(
        decode_inline_cert(&trailing),
        Err(CertError::TrailingBytes { .. })
    ));
    Ok(())
}

#[test]
fn inline_cert_rejects_digest_hash_growth_and_duplicate_site() -> TestRes {
    let mut interner = Interner::new();
    let (before, after, site) = build_valid_inline_pair(&mut interner, false, false)?;
    let base = build_inline_cert(&before, &after, vec![site.clone()], &interner)?;

    let mut c = base.clone();
    c.cert_digest = Digest::from_bytes([0u8; 32]);
    let err = verify_inline_cert(&before, &after, &c, &interner)
        .err()
        .ok_or("expected digest mismatch")?;
    assert!(matches!(err, InlineCheckError::CertDigestMismatch));
    assert!(!err.to_string().is_empty());

    let mut c = base.clone();
    c.before_hash = Digest::from_bytes([1u8; 32]);
    rebuild_digest(&mut c);
    let err = verify_inline_cert(&before, &after, &c, &interner)
        .err()
        .ok_or("expected before hash mismatch")?;
    assert!(matches!(err, InlineCheckError::BeforeHashMismatch));
    assert!(!err.to_string().is_empty());

    let mut c = base.clone();
    c.after_hash = Digest::from_bytes([2u8; 32]);
    rebuild_digest(&mut c);
    let err = verify_inline_cert(&before, &after, &c, &interner)
        .err()
        .ok_or("expected after hash mismatch")?;
    assert!(matches!(err, InlineCheckError::AfterHashMismatch));
    assert!(!err.to_string().is_empty());

    let mut c = base.clone();
    c.max_growth_den = 0;
    rebuild_digest(&mut c);
    let err = verify_inline_cert(&before, &after, &c, &interner)
        .err()
        .ok_or("expected invalid growth cap")?;
    assert!(matches!(err, InlineCheckError::InvalidGrowthCap { .. }));
    assert!(!err.to_string().is_empty());

    let mut c = base.clone();
    c.max_growth_num = 100;
    c.max_growth_den = 100;
    rebuild_digest(&mut c);
    let err = verify_inline_cert(&before, &after, &c, &interner)
        .err()
        .ok_or("expected growth cap exceeded")?;
    assert!(matches!(err, InlineCheckError::GrowthCapExceeded { .. }));
    assert!(!err.to_string().is_empty());

    let mut c = build_inline_cert(&before, &after, vec![site.clone(), site], &interner)?;
    c.max_growth_num = MAX_INLINE_GROWTH_NUM;
    rebuild_digest(&mut c);
    let err = verify_inline_cert(&before, &after, &c, &interner)
        .err()
        .ok_or("expected duplicate call site")?;
    assert!(matches!(err, InlineCheckError::DuplicateCallSite { .. }));
    assert!(!err.to_string().is_empty());

    let mut bad = before.clone();
    bad.entry = Some(zed_zir::FuncId(999));
    let err_b = verify_inline_cert(&bad, &after, &base, &interner)
        .err()
        .ok_or("expected invalid before module")?;
    assert!(matches!(err_b, InlineCheckError::InvalidBeforeModule(_)));
    let err_a = verify_inline_cert(&before, &bad, &base, &interner)
        .err()
        .ok_or("expected invalid after module")?;
    assert!(matches!(err_a, InlineCheckError::InvalidAfterModule(_)));
    Ok(())
}

#[test]
fn inline_cert_rejects_isolation_recursion_and_wiring_tampering() -> TestRes {
    let mut interner = Interner::new();
    let (before, after, site) = build_valid_inline_pair(&mut interner, false, false)?;

    let mut s = site.clone();
    s.caller_func = FuncId(99);
    let c = build_inline_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c, &interner),
        Err(InlineCheckError::InvalidSiteId { site_index: 0 })
    ));

    let mut s = site.clone();
    s.callee_noinline = true;
    let c = build_inline_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c, &interner),
        Err(InlineCheckError::NoinlineCallee { .. })
    ));

    let (b_cs, a_cs, s_cs) = build_valid_inline_pair(&mut interner, true, false)?;
    let c_cs = build_inline_cert(&b_cs, &a_cs, vec![s_cs], &interner)?;
    assert!(matches!(
        verify_inline_cert(&b_cs, &a_cs, &c_cs, &interner),
        Err(InlineCheckError::CryptosafeBoundaryViolation { .. })
    ));

    let mut s = site.clone();
    s.caller_fuel = Some(10);
    s.callee_fuel = Some(50);
    let c = build_inline_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c, &interner),
        Err(InlineCheckError::FuelBoundaryViolation { .. })
    ));

    let mut s = site.clone();
    s.caller_fuel = None;
    s.callee_fuel = Some(50);
    let c = build_inline_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c, &interner),
        Err(InlineCheckError::FuelBoundaryViolation { .. })
    ));

    let mut s = site.clone();
    s.caller_region = RegionId(0);
    let c = build_inline_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c, &interner),
        Err(InlineCheckError::CallSiteTargetMismatch { .. })
    ));

    let mut s = site.clone();
    s.arg_values.clear();
    let c = build_inline_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c, &interner),
        Err(InlineCheckError::ArgWiringMismatch { .. })
    ));

    let mut s = site.clone();
    s.return_values = vec![ValueId(0)];
    let c = build_inline_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c, &interner),
        Err(InlineCheckError::ReturnWiringMismatch { .. })
    ));

    let mut s = site.clone();
    s.value_map.push(s.value_map[0]);
    let c = build_inline_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c, &interner),
        Err(InlineCheckError::UnboundSplicedValue { .. })
    ));

    let mut s = site.clone();
    s.spliced_nodes.pop();
    let c = build_inline_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c, &interner),
        Err(InlineCheckError::StructuralBodyMismatch { .. })
    ));

    let mut s = site;
    let atom = interner.intern("divByZero");
    s.preserved_failure_atoms.push(atom);
    let c = build_inline_cert(&before, &after, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&before, &after, &c, &interner),
        Err(InlineCheckError::FailureAtomDropped { .. })
    ));
    Ok(())
}

#[test]
fn inline_cert_rejects_recursive_callee_and_checks_failure_atom_preservation() -> TestRes {
    let mut interner = Interner::new();
    let f_rec = interner.intern("rec");
    let p_x = interner.intern("x");
    let atom = interner.intern("boom");

    let mut mb = ModuleBuilder::new();
    let (r_id, r_reg, r_params) = mb.begin_function(
        f_rec,
        &[ParamSpec {
            name: Some(p_x),
            fact: f_int(),
        }],
        true,
        sp(),
    )?;
    let (call_node, r_call) = mb.emit_apply(
        r_reg,
        ApplyTarget::Direct(r_id),
        &[r_params[0]],
        &[f_int()],
        sp(),
    )?;
    mb.set_region_results(r_reg, &[r_call[0]])?;
    let rec_mod = mb.finish();

    let rec_site = InlineSiteCert {
        caller_func: r_id,
        callee_func: r_id,
        call_node,
        caller_region: r_reg,
        caller_cryptosafe: false,
        callee_cryptosafe: false,
        callee_noinline: false,
        caller_fuel: None,
        callee_fuel: None,
        arg_values: vec![r_params[0]],
        return_values: vec![r_call[0]],
        spliced_nodes: vec![call_node],
        value_map: vec![(r_params[0], r_params[0]), (r_call[0], r_call[0])],
        region_map: vec![(r_reg, r_reg)],
        preserved_failure_atoms: Vec::new(),
    };
    let cert = build_inline_cert(&rec_mod, &rec_mod, vec![rec_site], &interner)?;
    assert!(matches!(
        verify_inline_cert(&rec_mod, &rec_mod, &cert, &interner),
        Err(InlineCheckError::RecursiveCallee { .. })
    ));

    let (mut before, mut after, mut site) = build_valid_inline_pair(&mut interner, false, false)?;
    let ret_ty = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(atom))]);
    let ret_val = site.return_values[0];
    after.edge_facts[ret_val.0 as usize] = EdgeFact::typed(ret_ty.clone());
    if let Some(reg) = before.regions.get(site.caller_region) {
        let b_ret = reg.results[0];
        before.edge_facts[b_ret.0 as usize] = EdgeFact::typed(ret_ty);
    }
    site.preserved_failure_atoms.push(atom);
    let ok_cert = build_inline_cert(&before, &after, vec![site], &interner)?;
    let rep = verify_inline_cert(&before, &after, &ok_cert, &interner)?;
    assert_eq!(rep.grade, Grade::Proved);
    Ok(())
}
