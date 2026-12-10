//! Rust-to-Zed differential parity for `fuse_check` and `rec_fuse_check` in `zed/selfhost/verify/`,
//! plus a second real `.zed`-source mutation negative control.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/helpers.rs"]
mod helpers;

use corpus::{Oracle, bytes_val, hex, wrap_glue};
use helpers::{StagedWorkspace, TestRes};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    BuilderKind, FuseCheckContext, FusionCert, RecFuseCert, RewriteStep, StepJustification,
    VerifyCert, compute_rec_fuse_cert_digest, decode_rec_fuse_cert, encode_rec_fuse_cert,
    find_multi_use_unique_values, verify_fusion_cert, verify_rec_fuse_cert,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType,
    alpha_hash_module, encode_binary,
};

fn build_unique_use_module(
    multi_use: bool,
) -> Result<(ZirModule, Interner, Vec<u8>), Box<dyn std::error::Error>> {
    let sp = Span::synthetic();
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let mut uf = EdgeFact::typed(arr_t.clone());
    uf.alias = AliasClass::Unique;
    let afact = EdgeFact::typed(arr_t);
    let ifact = EdgeFact::typed(ZirType::Int);
    let mut int = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (_, body, p) = mb.begin_function(int.intern("f"), &[ParamSpec::new(uf)], true, sp)?;
    let (_, one) = mb.emit_const(body, ConstVal::Int(Int::from(1)), ifact.clone(), sp)?;
    let (_, a1) = mb.emit_prim(body, PrimOp::ArrayPush, &[p[0], one], afact.clone(), sp)?;
    let out = if multi_use {
        let (_, a2) = mb.emit_prim(body, PrimOp::ArrayPush, &[p[0], one], afact.clone(), sp)?;
        let (_, l1) = mb.emit_prim(body, PrimOp::ArrayLen, &[a1], ifact.clone(), sp)?;
        let (_, l2) = mb.emit_prim(body, PrimOp::ArrayLen, &[a2], ifact.clone(), sp)?;
        mb.emit_prim(body, PrimOp::Add, &[l1, l2], ifact, sp)?.1
    } else {
        mb.emit_prim(body, PrimOp::ArrayLen, &[a1], ifact, sp)?.1
    };
    mb.set_region_results(body, &[out])?;
    let m = mb.finish();
    let bin = encode_binary(&m, &int)?;
    Ok((m, int, bin))
}

#[test]
fn fuse_check_differential_parity() -> TestRes {
    let (m_ok, int_ok, bin_ok) = build_unique_use_module(false)?;
    let (m_dup, _int_dup, bin_dup) = build_unique_use_module(true)?;
    assert!(find_multi_use_unique_values(&m_ok).is_empty());
    assert_eq!(find_multi_use_unique_values(&m_dup).len(), 1);

    let h_ok = alpha_hash_module(&m_ok, &int_ok)?;
    let id_cert = VerifyCert {
        initial: h_ok,
        final_addr: h_ok,
        steps: vec![],
    };
    assert!(
        verify_fusion_cert(&m_ok, &m_ok, &id_cert, &int_ok, &FuseCheckContext::strict()).is_ok()
    );
    let bad_f_cert = VerifyCert {
        initial: h_ok,
        final_addr: h_ok,
        steps: vec![RewriteStep {
            before: h_ok,
            after: h_ok,
            matched: vec![0],
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Appender,
                producers: vec![0],
                consumers: vec![0],
                fused: 0,
            }),
        }],
    };
    assert!(
        verify_fusion_cert(
            &m_ok,
            &m_ok,
            &bad_f_cert,
            &int_ok,
            &FuseCheckContext::strict()
        )
        .is_err()
    );

    let glue = wrap_glue(
        "import hash.digest.{digest_zero};\n\
         import intern.interner.{interner_new};\n\
         import num.error.{int_dec_str};\n\
         import verify.cert.{FusionCert, RewriteStep, VerifyCert};\n\
         import verify.fuse_check.{verify_fusion_cert};\n\
         import verify.fuse_check.error.{fuse_check_context_strict};\n\
         import verify.fuse_check.unique_alias.{find_multi_use_unique_values};\n\
         import zir.codec_bin.{decode_binary};\n\
         import zir.hash.{alpha_hash_module};\n",
        r#"
/// Checks `find_multi_use_unique_values` and `verify_fusion_cert` (valid + tampered).
probe_fuse(m_bs: [int]) -> Utf8String = match decode_binary(m_bs, interner_new()) {
  #err(_) -> "dec_err",
  fx -> {
    m = fx[1];
    it = fx[0];
    mu = find_multi_use_unique_values(m).len;
    mh = match alpha_hash_module(m, it) { #err(_) -> digest_zero(), d -> d };
    id_c = VerifyCert(initial_addr: mh, final_addr: mh, steps: []);
    bad_c = VerifyCert(
      initial_addr: mh,
      final_addr: mh,
      steps: [RewriteStep(
        before: mh,
        after: mh,
        matched: [0],
        justification: #justFusion(FusionCert(builder: #appender, producers: [0], consumers: [0], fused: 0)),
      )],
    );
    g = match verify_fusion_cert(m, m, id_c, it, fuse_check_context_strict()) { #ok(_) -> "ok", #err(_) -> "err" };
    b = match verify_fusion_cert(m, m, bad_c, it, fuse_check_context_strict()) { #err(_) -> "rej", #ok(_) -> "acc" };
    int_dec_str(mu) ++ "|" ++ g ++ "|" ++ b
  },
};
"#,
    );
    let oracle = Oracle::compile("fusion_diff", &glue, &["probe_fuse"])?;
    assert_eq!(
        oracle.call_str("probe_fuse", &[bytes_val(&bin_ok)])?,
        "0|ok|rej"
    );
    assert_eq!(
        oracle.call_str("probe_fuse", &[bytes_val(&bin_dup)])?,
        "1|err|rej"
    );
    Ok(())
}

#[test]
fn rec_fuse_check_differential_parity() -> TestRes {
    let (m_ok, int_ok, bin_ok) = build_unique_use_module(false)?;
    let h_ok = alpha_hash_module(&m_ok, &int_ok)?;
    let mut rf_cert = RecFuseCert {
        before_digest: h_ok,
        after_digest: h_ok,
        steps: vec![],
        cert_digest: Digest::ZERO,
    };
    rf_cert.cert_digest = compute_rec_fuse_cert_digest(&rf_cert);
    let rf_wire = encode_rec_fuse_cert(&rf_cert);
    assert_eq!(decode_rec_fuse_cert(&rf_wire)?, rf_cert);
    assert!(verify_rec_fuse_cert(&m_ok, &m_ok, &rf_cert, &int_ok).is_ok());
    let mut bad_rf = rf_cert.clone();
    bad_rf.cert_digest = Digest::ZERO;
    let bad_rf_wire = encode_rec_fuse_cert(&bad_rf);
    assert!(verify_rec_fuse_cert(&m_ok, &m_ok, &bad_rf, &int_ok).is_err());

    let glue = wrap_glue(
        "import intern.interner.{interner_new};\n\
         import num.error.{int_dec_str};\n\
         import verify.rec_fuse_check.{compute_rec_fuse_cert_digest, decode_rec_fuse_cert, \
           encode_rec_fuse_cert, verify_rec_fuse_cert};\n\
         import zir.codec_bin.{decode_binary};\n",
        r#"
/// Decodes and verifies a `RecFuseCert` against a decoded ZIR module.
probe_rec_fuse(m_bs: [int], c_bs: [int]) -> Utf8String = match decode_binary(m_bs, interner_new()) {
  #err(_) -> "m_err",
  fx -> match decode_rec_fuse_cert(c_bs) {
    #err(_) -> "c_err",
    #ok(c) -> {
      rt_len = encode_rec_fuse_cert(c).len;
      dig = compute_rec_fuse_cert_digest(c).to_hex;
      match verify_rec_fuse_cert(fx[1], fx[1], c, fx[0]) {
        #ok(_) -> "ok:" ++ int_dec_str(rt_len) ++ ":" ++ dig,
        #err(_) -> "err",
      }
    },
  },
};
"#,
    );
    let oracle = Oracle::compile("rec_fusion_diff", &glue, &["probe_rec_fuse"])?;
    assert_eq!(
        oracle.call_str("probe_rec_fuse", &[bytes_val(&bin_ok), bytes_val(&rf_wire)])?,
        format!("ok:{}:{}", rf_wire.len(), rf_cert.cert_digest.to_hex())
    );
    assert_eq!(
        oracle.call_str(
            "probe_rec_fuse",
            &[bytes_val(&bin_ok), bytes_val(&bad_rf_wire)]
        )?,
        "err"
    );
    let _ = hex(&rf_wire);
    Ok(())
}

#[test]
fn mutation_negative_control_cert_validate_rejects_tampered_verifier() -> TestRes {
    let d1 = zed_hash::Hasher::hash_str(zed_hash::Domain::Cert, "s0");
    let d2 = zed_hash::Hasher::hash_str(zed_hash::Domain::Cert, "s1");
    let broken = VerifyCert {
        initial: d1,
        final_addr: d2,
        steps: vec![],
    };
    let wire = zed_verify::encode_verify_cert(&broken);
    let probe = wrap_glue(
        "import verify.cert_codec.{decode_verify_cert};\n\
         import verify.cert_validate.{validate_verify_cert};\n",
        "/// Returns `1` when rejected (expected for mismatched final hash), `0` if wrongly accepted.\n\
         probe(bs: [int]) -> int = match decode_verify_cert(bs) {\n\
           #err(_) -> -1,\n\
           #ok(c) -> match validate_verify_cert(c) { #err(#finalHashMismatch) -> 1, _ -> 0 },\n\
         };\n",
    );
    let clean = Oracle::compile("cert_mut_clean", &probe, &["probe"])?;
    assert_eq!(clean.call_int("probe", &[bytes_val(&wire)])?, 1);

    let ws_mut = StagedWorkspace::new("cert_mut_bad")?;
    ws_mut.mutate(
        "cert_validate.zed",
        "if digest_eq(st.cursor, cert.final_addr) then #ok else #err(#finalHashMismatch)",
        "if !digest_eq(st.cursor, cert.final_addr) then #ok else #err(#finalHashMismatch)",
    )?;
    let mutated = Oracle::compile_with_ws("cert_mut_bad", ws_mut, &probe, &["probe"])?;
    assert_eq!(mutated.call_int("probe", &[bytes_val(&wire)])?, 0);
    Ok(())
}
