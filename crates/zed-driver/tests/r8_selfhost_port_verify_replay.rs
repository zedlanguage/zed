//! Rust-to-Zed differential parity for `par_fork_verify`, `reuse_check`, and `proof_replay`
//! (`codec`, `text_codec`, `pin`, and 8-kind dispatch) in `zed/selfhost/verify/`.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/helpers.rs"]
mod helpers;

use corpus::{Oracle, bytes_val, hex, wrap_glue};
use helpers::TestRes;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    BilinearCert, FactorEntry, Grade, ProofCacheKey, ReuseOptCert, TensorEntry, WitnessBlock,
    WitnessKind, ZedProofArtifact, bilinear_cert_digest, compute_reuse_opt_cert_digest,
    encode_bilinear_cert, encode_proof_artifact, encode_proof_artifact_text, format_proof_pin,
    parse_proof_pin, proof_artifact_digest, verify_par_fork_module,
    verify_proof_artifact_replay_only, verify_proof_pin, verify_reuse_opt_cert,
};
use zed_zir::{
    DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ShareRoots, ValueDdgRank, VersionRank,
    ZirModule, ZirType, alpha_hash_module, encode_binary, plan_reuse_loop_with_trmc,
};

fn simple_add_module() -> Result<(ZirModule, Interner, Vec<u8>), Box<dyn std::error::Error>> {
    let sp = Span::synthetic();
    let fact = EdgeFact::typed(ZirType::Int);
    let mut int = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (_, body, p) = mb.begin_function(
        int.intern("add2"),
        &[ParamSpec::new(fact.clone()), ParamSpec::new(fact.clone())],
        true,
        sp,
    )?;
    let (_, out) = mb.emit_prim(body, PrimOp::Add, &[p[0], p[1]], fact, sp)?;
    mb.set_region_results(body, &[out])?;
    let mut m = mb.finish();
    m.ddg_ranks = vec![
        ValueDdgRank::new(p[0], None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(p[1], None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(out, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
    ];
    let bin = encode_binary(&m, &int)?;
    Ok((m, int, bin))
}

#[test]
fn par_fork_verify_differential_parity() -> TestRes {
    let (m, _int, m_bin) = simple_add_module()?;
    let pf_rep = verify_par_fork_module(&m, &ShareRoots::default())?;
    assert_eq!(pf_rep.par_fork_count, 0);

    let glue = wrap_glue(
        "import intern.interner.{interner_new};\n\
         import verify.par_fork_verify.{verify_par_fork_module};\n\
         import zir.codec_bin.{decode_binary};\n\
         import zir.share.{share_roots_new};\n",
        r#"
/// Verifies `par_fork_verify` on a live decoded `ZirModule`.
probe_pf(m_bs: [int]) -> Utf8String = match decode_binary(m_bs, interner_new()) {
  #err(_) -> "dec_err",
  fx -> match verify_par_fork_module(fx[1], share_roots_new()) {
    #ok(_) -> "pf_ok",
    #err(_) -> "pf_err",
  },
};
"#,
    );
    let oracle = Oracle::compile("certs_pf", &glue, &["probe_pf"])?;
    assert_eq!(oracle.call_str("probe_pf", &[bytes_val(&m_bin)])?, "pf_ok");
    Ok(())
}

#[test]
fn reuse_check_differential_parity() -> TestRes {
    let (m, int, m_bin) = simple_add_module()?;
    let m_hash = alpha_hash_module(&m, &int)?;
    let (plan, rc_plan) = plan_reuse_loop_with_trmc(&m, Vec::new(), &int)?;
    let reuse_cert = ReuseOptCert {
        before_digest: m_hash,
        after_digest: m_hash,
        plan_digest: plan.digest,
        plan_bytes: None,
        cert_digest: compute_reuse_opt_cert_digest(m_hash, m_hash, plan.digest),
    };
    let r_rep = verify_reuse_opt_cert(&m, &m, &rc_plan, &plan, &reuse_cert, &int)?;
    assert_eq!(r_rep.grade, Grade::Proved);

    let glue = wrap_glue(
        "import hash.digest.{digest_zero};\n\
         import intern.interner.{interner_new};\n\
         import verify.reuse_check.{ReuseOptCert, compute_reuse_opt_cert_digest, verify_reuse_opt_cert};\n\
         import zir.codec_bin.{decode_binary};\n\
         import zir.hash.{alpha_hash_module};\n\
         import zir.reuse_loop_plan.{plan_reuse_loop_with_trmc};\n",
        r#"
/// Verifies `reuse_check` (valid + tampered) on a live decoded `ZirModule`.
probe_reuse(m_bs: [int]) -> Utf8String = match decode_binary(m_bs, interner_new()) {
  #err(_) -> "dec_err",
  fx -> {
    m = fx[1];
    it = fx[0];
    mh = match alpha_hash_module(m, it) { #err(_) -> digest_zero(), d -> d };
    match plan_reuse_loop_with_trmc(m, [], it) {
      #err(_) -> "plan_err",
      (plan, rcp) -> {
        pd = plan.digest;
        good = ReuseOptCert(
          before_digest: mh,
          after_digest: mh,
          plan_digest: pd,
          plan_bytes: #none,
          cert_digest: compute_reuse_opt_cert_digest(mh, mh, pd),
        );
        bad = good with { cert_digest = digest_zero() };
        g = match verify_reuse_opt_cert(m, m, rcp, plan, good, it) { #ok(_) -> "ok", #err(_) -> "err" };
        b = match verify_reuse_opt_cert(m, m, rcp, plan, bad, it) { #err(_) -> "rej", #ok(_) -> "acc" };
        g ++ ":" ++ b
      },
    }
  },
};
"#,
    );
    let oracle = Oracle::compile("certs_reuse", &glue, &["probe_reuse"])?;
    assert_eq!(
        oracle.call_str("probe_reuse", &[bytes_val(&m_bin)])?,
        "ok:rej"
    );
    Ok(())
}

struct SampleArtifact {
    artifact: ZedProofArtifact,
    bi_dig: Digest,
    art_dig: Digest,
    art_bin: Vec<u8>,
    pin: String,
    bad_pin: String,
}

fn sample_proof_artifact() -> Result<SampleArtifact, Box<dyn std::error::Error>> {
    let bi = BilinearCert {
        dim_a: 1,
        dim_b: 1,
        dim_c: 1,
        rank_count: 1,
        scale: Int::from(1),
        target: vec![TensorEntry::new(0, 0, 0, 1)],
        u: vec![FactorEntry::new(0, 0, 1)],
        v: vec![FactorEntry::new(0, 0, 1)],
        w: vec![FactorEntry::new(0, 0, 1)],
    };
    let bi_dig = bilinear_cert_digest(&bi);
    let bi_bytes = encode_bilinear_cert(&bi);
    let key = ProofCacheKey::new(bi_dig, 1, vec![], vec![]);
    let block = WitnessBlock::new(WitnessKind::BilinearCert, bi_bytes);
    let artifact = ZedProofArtifact::build(1, vec![(bi_dig, key, block)])?;
    let art_dig = proof_artifact_digest(&artifact);
    let art_bin = encode_proof_artifact(&artifact);
    let pin = format_proof_pin(art_dig, "zed.verify.test")?;
    let bad_pin = format_proof_pin(Digest::ZERO, "zed.verify.test")?;
    Ok(SampleArtifact {
        artifact,
        bi_dig,
        art_dig,
        art_bin,
        pin,
        bad_pin,
    })
}

#[test]
fn proof_replay_codec_text_and_pin_differential_parity() -> TestRes {
    let sample = sample_proof_artifact()?;
    let art_text = encode_proof_artifact_text(&sample.artifact);
    assert!(art_text.starts_with("zed.proof v1"));
    assert_eq!(parse_proof_pin(&sample.pin)?.digest, sample.art_dig);
    assert_eq!(
        verify_proof_pin(&sample.artifact, &sample.pin)?.package,
        "zed.verify.test"
    );
    assert!(verify_proof_pin(&sample.artifact, &sample.bad_pin).is_err());

    let glue = wrap_glue(
        "import verify.proof_replay.codec.{decode_proof_artifact, proof_artifact_digest};\n\
         import verify.proof_replay.pin.{verify_proof_pin};\n\
         import verify.proof_replay.text_codec.{decode_proof_artifact_text, encode_proof_artifact_text};\n",
        r#"
/// Round-trips binary + text `ZedProofArtifact` and verifies valid + tampered pins natively via JIT.
probe_codec_pin(bin: [int], pin: Utf8String, bad_pin: Utf8String) -> Utf8String =
  match decode_proof_artifact(bin) {
    #err(_) -> "dec_err",
    #ok(art) -> {
      txt = encode_proof_artifact_text(art);
      rt_ok = match decode_proof_artifact_text(txt) { #ok(_) -> "txt_ok", #err(_) -> "txt_err" };
      p_ok = match verify_proof_pin(art, pin) { #ok(_) -> "pin_ok", #err(_) -> "pin_err" };
      p_bad = match verify_proof_pin(art, bad_pin) { #err(_) -> "bad_rej", #ok(_) -> "bad_acc" };
      proof_artifact_digest(art).to_hex ++ "|" ++ rt_ok ++ "|" ++ p_ok ++ "|" ++ p_bad
    },
  };
"#,
    );
    let oracle = Oracle::compile("certs_replay_codec_pin", &glue, &["probe_codec_pin"])?;
    assert_eq!(
        oracle.call_str(
            "probe_codec_pin",
            &[
                bytes_val(&sample.art_bin),
                Value::Str(sample.pin),
                Value::Str(sample.bad_pin),
            ],
        )?,
        format!("{}|txt_ok|pin_ok|bad_rej", sample.art_dig.to_hex())
    );
    let _ = hex(&sample.art_bin);
    Ok(())
}

#[test]
fn proof_replay_dispatch_differential_parity() -> TestRes {
    let sample = sample_proof_artifact()?;
    let ctx = zed_verify::ReplayContext::new()
        .with_expected_subject(sample.bi_dig)
        .with_required_pin(&sample.pin);
    let rep = verify_proof_artifact_replay_only(&sample.artifact, &ctx)?;
    assert_eq!(rep.grade, Grade::Proved);

    let glue = wrap_glue(
        "import verify.proof_replay.{replay_artifact_digest, replay_decode_artifact, \
           replay_decode_text, replay_encode_text, replay_new_context, replay_verify_only, \
           replay_verify_pin};\n\
         import verify.proof_replay.context.{replay_context_with_required_pin};\n",
        r#"
/// Replays a content-addressed `ZedProofArtifact` through full 8-kind `proof_replay` dispatch.
probe_replay(bin: [int], pin: Utf8String, bad_pin: Utf8String) -> Utf8String = match replay_decode_artifact(bin) {
  #err(_) -> "dec_err",
  #ok(art) -> {
    txt = replay_encode_text(art);
    rt_ok = match replay_decode_text(txt) { #ok(_) -> "txt_ok", #err(_) -> "txt_err" };
    p_ok = match replay_verify_pin(art, pin) { #ok(_) -> "pin_ok", #err(_) -> "pin_err" };
    p_bad = match replay_verify_pin(art, bad_pin) { #err(_) -> "bad_rej", #ok(_) -> "bad_acc" };
    ctx = replay_context_with_required_pin(replay_new_context(), pin);
    v_ok = match replay_verify_only(art, ctx) { #ok(_) -> "rep_ok", #err(_) -> "rep_err" };
    replay_artifact_digest(art).to_hex ++ "|" ++ rt_ok ++ "|" ++ p_ok ++ "|" ++ p_bad ++ "|" ++ v_ok
  },
};
"#,
    );
    let oracle = Oracle::compile("certs_proof_replay", &glue, &["probe_replay"])?;
    assert_eq!(
        oracle.call_str(
            "probe_replay",
            &[
                bytes_val(&sample.art_bin),
                Value::Str(sample.pin),
                Value::Str(sample.bad_pin),
            ],
        )?,
        format!("{}|txt_ok|pin_ok|bad_rej|rep_ok", sample.art_dig.to_hex())
    );
    Ok(())
}
