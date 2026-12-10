//! Rust-to-Zed differential parity for `cert*`, `domain_fact*`, `law_replay`, and `cert_replay`
//! in `zed/selfhost/verify/`.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/helpers.rs"]
mod helpers;

use corpus::{Oracle, bytes_val, wrap_glue};
use helpers::TestRes;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, CombinedReplayContext, Grade, LawReplayContext, RewriteStep, StepJustification,
    VerifyCert, encode_verify_cert, proved_nonzero_int_value, proved_positive_int_value,
    replay_law_cert, sound_int_bounds, validate_verify_cert, verify_cert_digest,
    verify_combined_cert,
};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, ZirModule,
    ZirType, alpha_hash_module, encode_binary,
};

fn build_bounded_int_module() -> Result<(ZirModule, Interner, Vec<u8>), Box<dyn std::error::Error>>
{
    let sp = Span::synthetic();
    let mut fact_pos = EdgeFact::typed(ZirType::Int);
    fact_pos.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(1), Int::from(10))),
        congruence: None,
        finite_set: None,
        is_bottom: false,
    });
    let mut int = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (_, body, p) =
        mb.begin_function(int.intern("pos"), &[ParamSpec::new(fact_pos)], true, sp)?;
    let (_, c) = mb.emit_const(
        body,
        ConstVal::Int(Int::from(5)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, out) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[p[0], c],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mb.set_region_results(body, &[out])?;
    let m = mb.finish();
    let bin = encode_binary(&m, &int)?;
    Ok((m, int, bin))
}

#[test]
fn domain_fact_cert_validate_and_law_replay_differential_parity() -> TestRes {
    let (m, int, bin) = build_bounded_int_module()?;
    let m_hash = alpha_hash_module(&m, &int)?;
    assert_eq!(
        sound_int_bounds(&m, zed_zir::ValueId(0)),
        Some((Some(Int::from(1)), Some(Int::from(10))))
    );
    assert!(proved_positive_int_value(&m, zed_zir::ValueId(0)));
    assert_eq!(
        proved_nonzero_int_value(&m, zed_zir::ValueId(1)),
        Some(Int::from(5))
    );

    let id_cert = VerifyCert {
        initial: m_hash,
        final_addr: m_hash,
        steps: vec![],
    };
    let id_wire = encode_verify_cert(&id_cert);
    assert!(validate_verify_cert(&id_cert).is_ok());
    assert_eq!(
        replay_law_cert(&m, &m, &id_cert, &int, &LawReplayContext::strict())?,
        Grade::Proved
    );

    let bad_cert = VerifyCert {
        initial: m_hash,
        final_addr: m_hash,
        steps: vec![RewriteStep {
            before: Digest::ZERO,
            after: m_hash,
            matched: vec![0],
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        }],
    };
    let bad_wire = encode_verify_cert(&bad_cert);
    assert!(validate_verify_cert(&bad_cert).is_err());
    assert!(replay_law_cert(&m, &m, &bad_cert, &int, &LawReplayContext::strict()).is_err());

    let glue = wrap_glue(
        "import intern.interner.{interner_new};\n\
         import num.error.{int_dec_str};\n\
         import verify.cert_codec.{decode_verify_cert};\n\
         import verify.cert_codec_enc.{verify_cert_digest};\n\
         import verify.cert_validate.{validate_verify_cert};\n\
         import verify.domain_fact.{proved_nonzero_int_value, proved_positive_int_value, sound_int_bounds};\n\
         import verify.law_replay.{replay_law_cert};\n\
         import verify.law_replay.error.{law_replay_context_strict};\n\
         import zir.codec_bin.{decode_binary};\n",
        r#"
/// Checks `domain_fact`, `cert_validate`, and `law_replay` on live ZIR + cert bytes.
probe_law(m_bs: [int], c_bs: [int]) -> Utf8String = match decode_binary(m_bs, interner_new()) {
  #err(_) -> "m_err",
  fx -> match decode_verify_cert(c_bs) {
    #err(_) -> "c_err",
    #ok(c) -> {
      m = fx[1];
      it = fx[0];
      pos0 = if proved_positive_int_value(m, 0) then "1" else "0";
      nz1 = match proved_nonzero_int_value(m, 1) { #some(v) -> int_dec_str(v), #none -> "none" };
      bnd = match sound_int_bounds(m, 0) {
        #some(b) -> match b.lo { #some(lo) -> int_dec_str(lo), #none -> "-" },
        #none -> "none",
      };
      vc = match validate_verify_cert(c) { #ok -> "ok", #err(_) -> "err" };
      lr = match replay_law_cert(m, m, c, it, law_replay_context_strict()) { #ok(_) -> "ok", #err(_) -> "err" };
      pos0 ++ ":" ++ nz1 ++ ":" ++ bnd ++ "|" ++ vc ++ ":" ++ lr ++ "|" ++ verify_cert_digest(c).to_hex
    },
  },
};
"#,
    );
    let oracle = Oracle::compile("laws_domain_validate", &glue, &["probe_law"])?;
    assert_eq!(
        oracle.call_str("probe_law", &[bytes_val(&bin), bytes_val(&id_wire)])?,
        format!("1:5:1|ok:ok|{}", verify_cert_digest(&id_cert).to_hex())
    );
    assert_eq!(
        oracle.call_str("probe_law", &[bytes_val(&bin), bytes_val(&bad_wire)])?,
        format!("1:5:1|err:err|{}", verify_cert_digest(&bad_cert).to_hex())
    );
    Ok(())
}

#[test]
fn cert_replay_differential_parity() -> TestRes {
    let (m, int, bin) = build_bounded_int_module()?;
    let m_hash = alpha_hash_module(&m, &int)?;
    let id_cert = VerifyCert {
        initial: m_hash,
        final_addr: m_hash,
        steps: vec![],
    };
    let id_wire = encode_verify_cert(&id_cert);
    assert_eq!(
        verify_combined_cert(&m, &m, &id_cert, &int, &CombinedReplayContext::strict())?.grade,
        Grade::Proved
    );
    let bad_cert = VerifyCert {
        initial: m_hash,
        final_addr: m_hash,
        steps: vec![RewriteStep {
            before: Digest::ZERO,
            after: m_hash,
            matched: vec![0],
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        }],
    };
    let bad_wire = encode_verify_cert(&bad_cert);
    assert!(
        verify_combined_cert(&m, &m, &bad_cert, &int, &CombinedReplayContext::strict()).is_err()
    );

    let glue = wrap_glue(
        "import intern.interner.{interner_new};\n\
         import verify.cert_codec.{decode_verify_cert};\n\
         import verify.cert_codec_enc.{verify_cert_digest};\n\
         import verify.cert_replay.{combined_context_strict, verify_combined_cert};\n\
         import zir.codec_bin.{decode_binary};\n",
        r#"
/// Checks combined `cert_replay` dispatch (law + fusion) on live ZIR + cert bytes.
probe_combined(m_bs: [int], c_bs: [int]) -> Utf8String = match decode_binary(m_bs, interner_new()) {
  #err(_) -> "m_err",
  fx -> match decode_verify_cert(c_bs) {
    #err(_) -> "c_err",
    #ok(c) -> {
      cr = match verify_combined_cert(fx[1], fx[1], c, fx[0], combined_context_strict()) {
        #ok(_) -> "ok",
        #err(_) -> "err",
      };
      cr ++ "|" ++ verify_cert_digest(c).to_hex
    },
  },
};
"#,
    );
    let oracle = Oracle::compile("laws_cert_replay", &glue, &["probe_combined"])?;
    assert_eq!(
        oracle.call_str("probe_combined", &[bytes_val(&bin), bytes_val(&id_wire)])?,
        format!("ok|{}", verify_cert_digest(&id_cert).to_hex())
    );
    assert_eq!(
        oracle.call_str("probe_combined", &[bytes_val(&bin), bytes_val(&bad_wire)])?,
        format!("err|{}", verify_cert_digest(&bad_cert).to_hex())
    );
    Ok(())
}
