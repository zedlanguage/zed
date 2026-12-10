//! Rust-to-Zed differential parity for certificate verifiers in `zed/selfhost/verify/`:
//! `egraph_verify`, `trace_order`, `stream_fuse_check`, `termination`, and `termination_builders`,
//! plus a second 4-way stripped AOT ELF (< 1 MB) audit.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/helpers.rs"]
mod helpers;

use corpus::{Oracle, bytes_val, wrap_glue};
use helpers::{TestRes, assert_4way_and_elf};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertAcOp, CertJustification, CertNode, CertRewriteSafety, CertStep, CertTermId, EGraphCert,
    VerifyPolicy, compute_egraph_cert_digest, encode_egraph_cert, verify_egraph_cert,
};
use zed_verify::{
    Grade, ProofTerm, StreamFuseCert, TerminationCert, TerminationMemberSpec,
    TerminationProofWitness, TerminationSccCert, TraceOrderCert, build_linear_decrease_witness,
    compute_stream_fuse_cert_digest, compute_trace_order_cert_digest, encode_proof_term,
    encode_stream_fuse_cert, encode_termination_cert, encode_trace_order_cert, format_proof_pin,
    verify_stream_fuse_cert, verify_termination_cert, verify_trace_order_cert,
};
use zed_zir::{
    DdgEdgeRank, EdgeFact, ModuleBuilder, OrderTag, ParamSpec, PrimOp, StreamEffect, StreamMapOp,
    StreamPlan, StreamStage, StreamStageId, StreamStageKind, ValueDdgRank, VersionRank,
    WaveScopeDepth, ZirEdgeInvertibility, ZirModule, ZirType, alpha_hash_module,
    compute_stream_plan_digest, encode_binary, encode_stream_plan,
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
fn egraph_verify_differential_parity() -> TestRes {
    let eg_cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::from(0)),
            CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(0), CertTermId(1)]),
        ],
        CertTermId(2),
        CertTermId(0),
        vec![CertStep {
            lhs: CertTermId(2),
            rhs: CertTermId(0),
            justification: CertJustification::Rule {
                rule_id: 1,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    );
    let eg_wire = encode_egraph_cert(&eg_cert);
    let eg_dig = compute_egraph_cert_digest(&eg_cert).to_hex();
    assert!(verify_egraph_cert(&eg_cert, &VerifyPolicy::strict_default()).is_ok());

    let mut bad_eg = eg_cert.clone();
    bad_eg.final_root = CertTermId(1);
    bad_eg.restamp_digest();
    let bad_eg_wire = encode_egraph_cert(&bad_eg);
    assert!(verify_egraph_cert(&bad_eg, &VerifyPolicy::strict_default()).is_err());

    let glue = wrap_glue(
        "import verify.egraph_verify.{egraph_compute_cert_digest, egraph_decode_cert, \
           egraph_strict_policy, egraph_verify_cert};\n",
        r#"
/// Decodes and verifies an `EGraphCert`.
probe_eg(bs: [int]) -> Utf8String = match egraph_decode_cert(bs) {
  #err(_) -> "dec_err",
  #ok(c) -> match egraph_verify_cert(c, egraph_strict_policy()) {
    #ok(_) -> "ok:" ++ egraph_compute_cert_digest(c).to_hex,
    #err(_) -> "err",
  },
};
"#,
    );
    let oracle = Oracle::compile("certs_eg", &glue, &["probe_eg"])?;
    assert_eq!(
        oracle.call_str("probe_eg", &[bytes_val(&eg_wire)])?,
        format!("ok:{eg_dig}")
    );
    assert_eq!(
        oracle.call_str("probe_eg", &[bytes_val(&bad_eg_wire)])?,
        "err"
    );
    Ok(())
}

#[test]
fn trace_order_differential_parity() -> TestRes {
    let (m, int, m_bin) = simple_add_module()?;
    let m_hash = alpha_hash_module(&m, &int)?;
    let mut to_cert = TraceOrderCert {
        module_alpha_hash: m_hash,
        disjoint_witnesses: vec![],
        hyperplane_witnesses: vec![],
        gen_lag_witnesses: vec![],
        wave_delay_witnesses: vec![],
        termination_certs: vec![],
        cert_digest: Digest::ZERO,
    };
    to_cert.cert_digest = compute_trace_order_cert_digest(&to_cert);
    let to_wire = encode_trace_order_cert(&to_cert);
    let to_dig = to_cert.cert_digest.to_hex();
    assert_eq!(
        verify_trace_order_cert(&m, &to_cert, &int)?.grade,
        Grade::Proved
    );

    let mut bad_to = to_cert.clone();
    bad_to.module_alpha_hash = Digest::ZERO;
    bad_to.cert_digest = compute_trace_order_cert_digest(&bad_to);
    let bad_to_wire = encode_trace_order_cert(&bad_to);
    assert!(verify_trace_order_cert(&m, &bad_to, &int).is_err());

    let glue = wrap_glue(
        "import intern.interner.{interner_new};\n\
         import verify.trace_order.{verify_trace_order_cert};\n\
         import verify.trace_order_codec.{compute_trace_order_cert_digest, decode_trace_order_cert};\n\
         import zir.codec_bin.{decode_binary};\n",
        r#"
/// Decodes a ZIR module and `TraceOrderCert` and verifies them together.
probe_to(m_bs: [int], c_bs: [int]) -> Utf8String = match decode_binary(m_bs, interner_new()) {
  #err(_) -> "m_err",
  fx -> match decode_trace_order_cert(c_bs) {
    #err(_) -> "dec_err",
    #ok(c) -> match verify_trace_order_cert(fx[1], c, fx[0]) {
      #ok(_) -> "ok:" ++ compute_trace_order_cert_digest(c).to_hex,
      #err(_) -> "err",
    },
  },
};
"#,
    );
    let oracle = Oracle::compile("certs_to", &glue, &["probe_to"])?;
    assert_eq!(
        oracle.call_str("probe_to", &[bytes_val(&m_bin), bytes_val(&to_wire)])?,
        format!("ok:{to_dig}")
    );
    assert_eq!(
        oracle.call_str("probe_to", &[bytes_val(&m_bin), bytes_val(&bad_to_wire)])?,
        "err"
    );
    Ok(())
}

#[test]
fn stream_fuse_check_differential_parity() -> TestRes {
    let plan = StreamPlan {
        stages: vec![
            StreamStage {
                id: StreamStageId(0),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            },
            StreamStage {
                id: StreamStageId(1),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(1),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            },
        ],
        outputs: vec![StreamStageId(1)],
    };
    let p_dig = compute_stream_plan_digest(&plan);
    let mut sf_cert = StreamFuseCert {
        before_digest: p_dig,
        after_digest: p_dig,
        final_chain_digest: p_dig,
        steps: vec![],
        cert_digest: Digest::ZERO,
    };
    sf_cert.cert_digest = compute_stream_fuse_cert_digest(&sf_cert);
    let sf_wire = encode_stream_fuse_cert(&sf_cert);
    let p_wire = encode_stream_plan(&plan);
    assert!(verify_stream_fuse_cert(&plan, &plan, &sf_cert).is_ok());
    let mut bad_sf = sf_cert.clone();
    bad_sf.after_digest = Digest::ZERO;
    bad_sf.cert_digest = compute_stream_fuse_cert_digest(&bad_sf);
    let bad_sf_wire = encode_stream_fuse_cert(&bad_sf);
    assert!(verify_stream_fuse_cert(&plan, &plan, &bad_sf).is_err());

    let glue = wrap_glue(
        "import verify.stream_fuse_check.{sf_compute_cert_digest, sf_decode_cert, sf_verify_cert};\n\
         import zir.stream_ir_codec.{decode_stream_plan};\n",
        r#"
/// Decodes a `StreamPlan` and `StreamFuseCert` and verifies them together.
probe_sf(p_bs: [int], c_bs: [int]) -> Utf8String = match decode_stream_plan(p_bs) {
  #err(_) -> "p_err",
  #ok(pl) -> match sf_decode_cert(c_bs) {
    #err(_) -> "dec_err",
    #ok(c) -> match sf_verify_cert(pl, pl, c) {
      #ok(_) -> "ok:" ++ sf_compute_cert_digest(c).to_hex,
      #err(_) -> "err",
    },
  },
};
"#,
    );
    let oracle = Oracle::compile("certs_sf", &glue, &["probe_sf"])?;
    assert_eq!(
        oracle.call_str("probe_sf", &[bytes_val(&p_wire), bytes_val(&sf_wire)])?,
        format!("ok:{}", sf_cert.cert_digest.to_hex())
    );
    assert_eq!(
        oracle.call_str("probe_sf", &[bytes_val(&p_wire), bytes_val(&bad_sf_wire)])?,
        "err"
    );
    Ok(())
}

#[test]
fn termination_and_builders_differential_parity() -> TestRes {
    let scc = TerminationSccCert {
        scc_id: 0,
        members: vec![TerminationMemberSpec {
            name: "f".to_owned(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: vec![],
        }],
        call_edges: vec![],
        proof: TerminationProofWitness::FuelBounded {
            fuel: 10,
            exhaust_atom: "fuelExhausted".to_owned(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    };
    let t_cert = TerminationCert::new(scc);
    let t_wire = encode_termination_cert(&t_cert);
    assert_eq!(verify_termination_cert(&t_cert)?.grade, Grade::Checked);
    let mut bad_t = t_cert.clone();
    bad_t.digest = Digest::ZERO;
    let bad_t_wire = encode_termination_cert(&bad_t);
    assert!(verify_termination_cert(&bad_t).is_err());
    let _ = build_linear_decrease_witness(&Int::from(0), &Int::from(1));

    let glue = wrap_glue(
        "import verify.termination_builders.{build_linear_decrease_witness};\n\
         import verify.termination_check.{verify_termination_cert};\n\
         import verify.termination_decode.{decode_termination_cert};\n",
        r#"
/// Decodes and verifies a `TerminationCert` and exercises `termination_builders`.
probe_term(bs: [int]) -> Utf8String = {
  _w = build_linear_decrease_witness(0, 1);
  match decode_termination_cert(bs) {
    #err(_) -> "dec_err",
    #ok(c) -> match verify_termination_cert(c) {
      #ok(rep) -> if rep.grade is #checked then "checked:" ++ c.digest.to_hex else "proved",
      #err(_) -> "err",
    },
  }
};
"#,
    );
    let oracle = Oracle::compile("certs_term", &glue, &["probe_term"])?;
    assert_eq!(
        oracle.call_str("probe_term", &[bytes_val(&t_wire)])?,
        format!("checked:{}", t_cert.digest.to_hex())
    );
    assert_eq!(
        oracle.call_str("probe_term", &[bytes_val(&bad_t_wire)])?,
        "err"
    );
    Ok(())
}

#[test]
fn four_way_elf_certs_differential_parity() -> TestRes {
    let _ = encode_proof_term(&ProofTerm::Eval {
        domains: vec![],
        max_points: 1,
    });
    let expected_pin = format_proof_pin(
        Hasher::hash_str(Domain::Cert, "elf2-pin"),
        "zed.verify.elf2",
    )?;
    let entry_4way = r#"//! 4-way differential entry for `proof_replay` pin codec and `cert_validate`.
import hash.hasher.{hasher_hash_str};
import verify.cert.{VerifyCert};
import verify.cert_validate.{validate_verify_cert};
import verify.proof_replay.pin.{format_proof_pin, parse_proof_pin};

/// Validates an empty identity `VerifyCert` and round-trips a `zed.pins` line across all 4 backends.
main() -> Utf8String = {
  d = hasher_hash_str(#cert, "elf2-pin");
  vc = VerifyCert(initial_addr: d, final_addr: d, steps: []);
  vc_ok = match validate_verify_cert(vc) { #ok -> "ok", #err(_) -> "err" };
  pin = match format_proof_pin(d, "zed.verify.elf2") { #ok(s) -> s, #err(_) -> "fmt_err" };
  chk = match parse_proof_pin(pin) { #ok(p) -> p.package, #err(_) -> "parse_err" };
  vc_ok ++ "|" ++ pin ++ "|" ++ chk
};
"#;
    assert_4way_and_elf(
        "r8_selfhost_port_verify_4way_certs",
        entry_4way,
        &format!("\"ok|{expected_pin}|zed.verify.elf2\""),
    )?;
    Ok(())
}
