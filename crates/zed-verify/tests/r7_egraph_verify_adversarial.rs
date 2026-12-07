//! Canonical binary codec, malformed stream, adversarial replay, `@cryptosafe`
//! isolation, and `TraceOrderCert` exact-version preservation tests for
//! `zed_verify::egraph_verify` (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertAcOp, CertBinOp, CertJustification, CertLawFlags, CertNode, CertRewriteSafety, CertStep,
    CertTermId, CertUnaryOp, EGraphCert, EGraphVerifyError, KIND_EGRAPH_CERT, MAX_CERT_STEPS,
    MAX_CERT_TERMS, SELF_EQUAL_STEP, TraceOrderPreservationWitness, VerifyPolicy,
    VersionPreservationEntry, compute_egraph_cert_digest, compute_term_dag_digest,
    decode_egraph_cert, encode_egraph_cert, verify_egraph_cert,
    verify_egraph_cert_with_trace_order,
};
use zed_verify::{
    CertError, Grade, KIND_TRACE_ORDER_CERT, TermCallEdge, TerminationCert, TerminationMemberSpec,
    TerminationProofWitness, TerminationSccCert, TraceOrderCert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank,
    ValueId, VersionRank, ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn t(id: u32) -> CertTermId {
    CertTermId(id)
}

fn single_rule_cert(
    terms: Vec<CertNode>,
    lhs: u32,
    rhs: u32,
    rule_id: u32,
    safety: CertRewriteSafety,
) -> EGraphCert {
    EGraphCert::new(
        terms,
        t(lhs),
        t(rhs),
        vec![CertStep {
            lhs: t(lhs),
            rhs: t(rhs),
            justification: CertJustification::Rule {
                rule_id,
                forward: true,
                safety,
            },
        }],
    )
}

#[test]
fn canonical_codec_roundtrip_and_malformed_stream_rejections() -> TestRes {
    let rat = Rat::new(Int::from(3), Int::from(4))?;
    let terms = vec![
        CertNode::ConstInt(Int::from(42)),
        CertNode::ConstRat(rat),
        CertNode::ConstF64(CanonF64::new(2.5)),
        CertNode::ConstF32(CanonF32::new(-1.25)),
        CertNode::ConstBool(true),
        CertNode::Var(0),
        CertNode::Unary(CertUnaryOp::Neg, t(5)),
        CertNode::Binary(CertBinOp::Sub, t(5), t(0)),
        CertNode::AcMulti(CertAcOp::Add, vec![t(5), t(0)]),
        CertNode::CtSelect {
            cond: t(4),
            then_val: t(5),
            else_val: t(0),
        },
        CertNode::Op {
            tag: 99,
            args: vec![t(5), t(1), t(2), t(3)],
        },
    ];
    let witness = TraceOrderPreservationWitness {
        before_module_alpha_hash: Digest::from_bytes([1u8; 32]),
        before_trace_cert_digest: Digest::from_bytes([2u8; 32]),
        after_module_alpha_hash: Digest::from_bytes([3u8; 32]),
        after_trace_cert_digest: Digest::from_bytes([4u8; 32]),
        preserved_versions: vec![VersionPreservationEntry {
            after_value: ValueId(0),
            before_value: ValueId(0),
            expected_rank: VersionRank::new(1, 2),
        }],
    };
    let cert = EGraphCert::new(
        terms,
        t(5),
        t(5),
        vec![
            CertStep {
                lhs: t(5),
                rhs: t(5),
                justification: CertJustification::Reflexivity,
            },
            CertStep {
                lhs: t(5),
                rhs: t(5),
                justification: CertJustification::Rule {
                    rule_id: 1,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(5),
                rhs: t(5),
                justification: CertJustification::ConstantFold {
                    forward: false,
                    safety: CertRewriteSafety::PublicOnly,
                },
            },
            CertStep {
                lhs: t(5),
                rhs: t(5),
                justification: CertJustification::AcCanonicalize { forward: true },
            },
            CertStep {
                lhs: t(6),
                rhs: t(6),
                justification: CertJustification::Congruence {
                    child_proofs: vec![SELF_EQUAL_STEP],
                },
            },
            CertStep {
                lhs: t(5),
                rhs: t(5),
                justification: CertJustification::Chain {
                    step_ids: vec![0, 0],
                },
            },
        ],
    )
    .with_secrets(vec![0], vec![t(10)])
    .with_trace_preservation(Some(witness));

    let bytes = encode_egraph_cert(&cert);
    let decoded = decode_egraph_cert(&bytes)?;
    assert_eq!(decoded, cert);
    assert_eq!(encode_egraph_cert(&decoded), bytes);
    assert_eq!(compute_egraph_cert_digest(&decoded), cert.cert_digest);
    assert!(compute_term_dag_digest(&cert.terms, t(10)).is_some());
    assert!(compute_term_dag_digest(&cert.terms, t(99)).is_none());

    // Header / trailing / digest failures.
    let mut bad_magic = bytes.clone();
    bad_magic[0] ^= 0xff;
    assert!(matches!(
        decode_egraph_cert(&bad_magic),
        Err(EGraphVerifyError::Codec(CertError::BadMagic))
    ));

    let mut bad_ver = bytes.clone();
    bad_ver[8] ^= 0x01;
    assert!(matches!(
        decode_egraph_cert(&bad_ver),
        Err(EGraphVerifyError::Codec(
            CertError::UnsupportedVersion { .. }
        ))
    ));

    let mut bad_kind = bytes.clone();
    bad_kind[10] = KIND_TRACE_ORDER_CERT;
    assert!(matches!(
        decode_egraph_cert(&bad_kind),
        Err(EGraphVerifyError::Codec(CertError::WrongKind {
            expected: KIND_EGRAPH_CERT,
            found: KIND_TRACE_ORDER_CERT,
        }))
    ));

    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(matches!(
        decode_egraph_cert(&trailing),
        Err(EGraphVerifyError::Codec(CertError::TrailingBytes { .. }))
    ));

    let mut bad_digest = bytes;
    let last = bad_digest.len() - 1;
    bad_digest[last] ^= 0x01;
    assert!(matches!(
        decode_egraph_cert(&bad_digest),
        Err(EGraphVerifyError::DigestMismatch)
    ));

    // Non-canonical rational (unreduced 2/4 and zero den), non-canonical NaN f64/f32, invalid tags.
    let rat_cert = EGraphCert::new(
        vec![CertNode::ConstRat(Rat::new(Int::from(1), Int::from(2))?)],
        t(0),
        t(0),
        vec![],
    );
    let mut raw_rat = encode_egraph_cert(&rat_cert);
    raw_rat[14] = 2;
    raw_rat[16] = 4;
    assert!(matches!(
        decode_egraph_cert(&raw_rat),
        Err(EGraphVerifyError::NonCanonicalRat { .. })
    ));
    let mut neg_den = encode_egraph_cert(&rat_cert);
    neg_den[16] = 0xfe; // two's-complement -2
    assert!(matches!(
        decode_egraph_cert(&neg_den),
        Err(EGraphVerifyError::NonCanonicalRat { .. })
    ));

    let nan64 = EGraphCert::new(
        vec![CertNode::ConstF64(CanonF64::new(f64::NAN))],
        t(0),
        t(0),
        vec![],
    );
    let mut raw_f64 = encode_egraph_cert(&nan64);
    raw_f64[13] ^= 0x01;
    assert!(matches!(
        decode_egraph_cert(&raw_f64),
        Err(EGraphVerifyError::NonCanonicalFloat { .. })
    ));

    let nan32 = EGraphCert::new(
        vec![CertNode::ConstF32(CanonF32::new(f32::NAN))],
        t(0),
        t(0),
        vec![],
    );
    let mut raw_f32 = encode_egraph_cert(&nan32);
    raw_f32[13] ^= 0x01;
    assert!(matches!(
        decode_egraph_cert(&raw_f32),
        Err(EGraphVerifyError::NonCanonicalFloat { .. })
    ));

    // Invalid tags on CertNode, CertUnaryOp, CertBinOp, CertAcOp, bool, CertLawFlags,
    // CertJustification, CertRewriteSafety, and trace presence.
    let assert_bad_tag = |c: &EGraphCert, off: usize, val: u8| {
        let mut raw = encode_egraph_cert(c);
        raw[off] = val;
        assert!(matches!(
            decode_egraph_cert(&raw),
            Err(EGraphVerifyError::Codec(CertError::InvalidTag { .. }))
        ));
    };
    let var_cert = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![]);
    assert_bad_tag(&var_cert, 12, 0);
    assert_bad_tag(&var_cert, 12, 99);
    assert_bad_tag(&var_cert, 18, 0x80);
    assert_bad_tag(&var_cert, 20, 2);

    let u_cert = EGraphCert::new(
        vec![CertNode::Var(0), CertNode::Unary(CertUnaryOp::Neg, t(0))],
        t(1),
        t(1),
        vec![],
    );
    assert_bad_tag(&u_cert, 15, 99);

    let b_cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Binary(CertBinOp::Sub, t(0), t(0)),
        ],
        t(1),
        t(1),
        vec![],
    );
    assert_bad_tag(&b_cert, 15, 99);

    let ac_cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0)]),
        ],
        t(1),
        t(1),
        vec![],
    );
    assert_bad_tag(&ac_cert, 15, 99);

    let bool_cert = EGraphCert::new(vec![CertNode::ConstBool(true)], t(0), t(0), vec![]);
    assert_bad_tag(&bool_cert, 13, 2);

    let rule_cert = single_rule_cert(
        vec![CertNode::Var(0)],
        0,
        0,
        1,
        CertRewriteSafety::SecretSafe,
    );
    assert_bad_tag(&rule_cert, 22, 99);
    assert_bad_tag(&rule_cert, 25, 9);
    Ok(())
}

#[test]
fn adversarial_replay_congruence_chain_secret_and_wipe_attacks() -> TestRes {
    let policy = VerifyPolicy::strict_default();

    let mut tampered = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![]);
    tampered.cert_digest = Digest::ZERO;
    assert_eq!(
        verify_egraph_cert(&tampered, &policy),
        Err(EGraphVerifyError::DigestMismatch)
    );

    let empty = EGraphCert::new(vec![], t(0), t(0), vec![]);
    assert!(matches!(
        verify_egraph_cert(&empty, &policy),
        Err(EGraphVerifyError::InvalidTermId { .. })
    ));

    let cyclic = EGraphCert::new(
        vec![CertNode::Unary(CertUnaryOp::Neg, t(0))],
        t(0),
        t(0),
        vec![],
    );
    assert!(matches!(
        verify_egraph_cert(&cyclic, &policy),
        Err(EGraphVerifyError::MalformedTermArena { .. })
    ));

    let empty_ac = EGraphCert::new(
        vec![CertNode::AcMulti(CertAcOp::Add, vec![])],
        t(0),
        t(0),
        vec![],
    );
    assert!(matches!(
        verify_egraph_cert(&empty_ac, &policy),
        Err(EGraphVerifyError::MalformedTermArena { .. })
    ));

    let bad_sv = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![])
        .with_secrets(vec![2, 1], vec![]);
    assert!(matches!(
        verify_egraph_cert(&bad_sv, &policy),
        Err(EGraphVerifyError::NonCanonicalSecretTable {
            table: "secret_vars"
        })
    ));

    let bad_sr = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![])
        .with_secrets(vec![], vec![t(0), t(0)]);
    assert!(matches!(
        verify_egraph_cert(&bad_sr, &policy),
        Err(EGraphVerifyError::NonCanonicalSecretTable {
            table: "secret_roots"
        })
    ));

    let bad_flags = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![]).with_active_flags(
        CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::APPROX_OR_REALS_BIT),
    );
    assert!(matches!(
        verify_egraph_cert(&bad_flags, &policy),
        Err(EGraphVerifyError::UnauthorizedLawFlags { .. })
    ));

    let bad_ep = EGraphCert::new(vec![CertNode::Var(0), CertNode::Var(1)], t(0), t(1), vec![]);
    assert!(matches!(
        verify_egraph_cert(&bad_ep, &policy),
        Err(EGraphVerifyError::EndpointMismatch { .. })
    ));

    let wrong_ep = EGraphCert::new(
        vec![CertNode::Var(0), CertNode::Var(1)],
        t(0),
        t(1),
        vec![CertStep {
            lhs: t(0),
            rhs: t(0),
            justification: CertJustification::Reflexivity,
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&wrong_ep, &policy),
        Err(EGraphVerifyError::EndpointMismatch { .. })
    ));

    let bad_refl = EGraphCert::new(
        vec![CertNode::Var(0), CertNode::Var(1)],
        t(0),
        t(1),
        vec![CertStep {
            lhs: t(0),
            rhs: t(1),
            justification: CertJustification::Reflexivity,
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&bad_refl, &policy),
        Err(EGraphVerifyError::InvalidReflexivity { .. })
    ));

    // Congruence failure modes: head mismatch, SELF_EQUAL on unequal, circular step, wrong child endpoints.
    let head_mismatch = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::Neg, t(0)),
            CertNode::Unary(CertUnaryOp::Abs, t(0)),
        ],
        t(1),
        t(2),
        vec![CertStep {
            lhs: t(1),
            rhs: t(2),
            justification: CertJustification::Congruence {
                child_proofs: vec![SELF_EQUAL_STEP],
            },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&head_mismatch, &policy),
        Err(EGraphVerifyError::InvalidCongruence { .. })
    ));

    let bad_self_eq = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Unary(CertUnaryOp::Neg, t(0)),
            CertNode::Unary(CertUnaryOp::Neg, t(1)),
        ],
        t(2),
        t(3),
        vec![CertStep {
            lhs: t(2),
            rhs: t(3),
            justification: CertJustification::Congruence {
                child_proofs: vec![SELF_EQUAL_STEP],
            },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&bad_self_eq, &policy),
        Err(EGraphVerifyError::InvalidCongruence { .. })
    ));

    let circ_cong = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Unary(CertUnaryOp::Neg, t(0)),
            CertNode::Unary(CertUnaryOp::Neg, t(1)),
        ],
        t(2),
        t(3),
        vec![CertStep {
            lhs: t(2),
            rhs: t(3),
            justification: CertJustification::Congruence {
                child_proofs: vec![0],
            },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&circ_cong, &policy),
        Err(EGraphVerifyError::InvalidCongruence { .. })
    ));

    // Valid congruence across Binary, CtSelect, Op + Chain failures (short, circular, disconnected).
    let valid_ops = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
            CertNode::Binary(CertBinOp::Sub, t(2), t(0)),
            CertNode::Binary(CertBinOp::Sub, t(0), t(0)),
            CertNode::Var(1),
            CertNode::CtSelect {
                cond: t(5),
                then_val: t(3),
                else_val: t(0),
            },
            CertNode::CtSelect {
                cond: t(5),
                then_val: t(4),
                else_val: t(0),
            },
            CertNode::Op {
                tag: 5,
                args: vec![t(6)],
            },
            CertNode::Op {
                tag: 5,
                args: vec![t(7)],
            },
        ],
        t(8),
        t(9),
        vec![
            CertStep {
                lhs: t(2),
                rhs: t(0),
                justification: CertJustification::Rule {
                    rule_id: 1,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(3),
                rhs: t(4),
                justification: CertJustification::Congruence {
                    child_proofs: vec![0, SELF_EQUAL_STEP],
                },
            },
            CertStep {
                lhs: t(6),
                rhs: t(7),
                justification: CertJustification::Congruence {
                    child_proofs: vec![SELF_EQUAL_STEP, 1, SELF_EQUAL_STEP],
                },
            },
            CertStep {
                lhs: t(8),
                rhs: t(9),
                justification: CertJustification::Congruence {
                    child_proofs: vec![2],
                },
            },
        ],
    );
    assert_eq!(
        verify_egraph_cert(&valid_ops, &policy)?.grade,
        Grade::Proved
    );

    let short_chain = EGraphCert::new(
        vec![CertNode::Var(0)],
        t(0),
        t(0),
        vec![
            CertStep {
                lhs: t(0),
                rhs: t(0),
                justification: CertJustification::Reflexivity,
            },
            CertStep {
                lhs: t(0),
                rhs: t(0),
                justification: CertJustification::Chain { step_ids: vec![0] },
            },
        ],
    );
    assert!(matches!(
        verify_egraph_cert(&short_chain, &policy),
        Err(EGraphVerifyError::InvalidChain { .. })
    ));

    let circ_chain = EGraphCert::new(
        vec![CertNode::Var(0)],
        t(0),
        t(0),
        vec![CertStep {
            lhs: t(0),
            rhs: t(0),
            justification: CertJustification::Chain {
                step_ids: vec![0, 0],
            },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&circ_chain, &policy),
        Err(EGraphVerifyError::InvalidChain { .. })
    ));

    let bad_chain = EGraphCert::new(
        vec![CertNode::Var(0), CertNode::Var(1)],
        t(0),
        t(1),
        vec![
            CertStep {
                lhs: t(0),
                rhs: t(0),
                justification: CertJustification::Reflexivity,
            },
            CertStep {
                lhs: t(0),
                rhs: t(1),
                justification: CertJustification::Chain {
                    step_ids: vec![0, 0],
                },
            },
        ],
    );
    assert!(matches!(
        verify_egraph_cert(&bad_chain, &policy),
        Err(EGraphVerifyError::InvalidChain { .. })
    ));

    // @cryptosafe PublicOnly secret violation (even when cert falsely claims SecretSafe) & Wipe elision.
    let secret_forged = single_rule_cert(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(1)]),
        ],
        2,
        1,
        3,
        CertRewriteSafety::SecretSafe,
    )
    .with_secrets(vec![0], vec![]);
    assert!(matches!(
        verify_egraph_cert(&secret_forged, &policy),
        Err(EGraphVerifyError::SecretViolation { .. })
    ));

    let wipe_elide = single_rule_cert(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::Wipe, t(0)),
            CertNode::ConstInt(Int::zero()),
            CertNode::Binary(CertBinOp::Sub, t(1), t(1)),
        ],
        3,
        2,
        4,
        CertRewriteSafety::SecretSafe,
    );
    assert!(matches!(
        verify_egraph_cert(&wipe_elide, &policy),
        Err(EGraphVerifyError::WipeElisionViolation { .. })
    ));

    let elim_wipe_secret = single_rule_cert(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        ],
        2,
        0,
        1,
        CertRewriteSafety::EliminatesWipe,
    )
    .with_secrets(vec![0], vec![]);
    assert!(matches!(
        verify_egraph_cert(&elim_wipe_secret, &policy),
        Err(EGraphVerifyError::WipeElisionViolation { .. })
    ));

    const {
        assert!(MAX_CERT_TERMS >= 100_000 && MAX_CERT_STEPS >= 100_000);
    }
    Ok(())
}

fn build_simple_zir_module(
    interner: &mut Interner,
    add_zero: bool,
    fuel_bounded: bool,
) -> Result<(ZirModule, TraceOrderCert, Vec<ValueId>), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    let (fid, body, params) = b.begin_function(
        interner.intern("rewrite_fn"),
        &[ParamSpec::new(int_f.clone())],
        fuel_bounded,
        sp,
    )?;
    let (_, v_zero) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let v_res = if add_zero {
        b.emit_prim(body, PrimOp::Add, &[params[0], v_zero], int_f.clone(), sp)?
            .1
    } else {
        params[0]
    };
    let mut ranked = vec![params[0], v_zero];
    let mut ddg = vec![
        ValueDdgRank::new(
            params[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ),
        ValueDdgRank::new(
            v_zero,
            Some(params[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
    ];
    if add_zero {
        ranked.push(v_res);
        ddg.push(ValueDdgRank::new(
            v_res,
            Some(v_zero),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ));
    }
    let mut term_certs = Vec::new();
    let out_v = if fuel_bounded {
        let (_, v_call) = b.emit_apply(
            body,
            ApplyTarget::Direct(fid),
            &[v_res],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        ranked.push(v_call[0]);
        ddg.push(ValueDdgRank::new(
            v_call[0],
            Some(v_res),
            DdgEdgeRank::Tier3RecCall { scc_id: 7 },
            VersionRank::new(1, 0),
        ));
        term_certs.push(TerminationCert::new(TerminationSccCert {
            scc_id: 7,
            members: vec![TerminationMemberSpec {
                name: "rewrite_fn".to_owned(),
                param_count: 1,
                own_frame_bytes: 16,
                has_heap_alloc: false,
                has_combinator_alloc: false,
                has_negative_mu_call: false,
                has_indirect_call: false,
                external_callees: Vec::new(),
            }],
            call_edges: vec![TermCallEdge {
                caller: 0,
                callee: 0,
                edges: Vec::new(),
                is_tail_call: false,
                numeric_witnesses: Vec::new(),
            }],
            proof: TerminationProofWitness::FuelBounded {
                fuel: 8,
                exhaust_atom: "fuelExhausted".to_owned(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        }));
        v_call[0]
    } else {
        v_res
    };
    b.set_region_results(body, &[out_v])?;
    let mut module = b.finish();
    module.ddg_ranks = ddg;
    let alpha = alpha_hash_module(&module, interner)?;
    let trace = TraceOrderCert::new(alpha, vec![], vec![], term_certs);
    Ok((module, trace, ranked))
}

#[test]
fn trace_order_preservation_passes_and_rejects_all_tamper_modes() -> TestRes {
    let mut interner = Interner::new();
    let (before_mod, before_trace, b_vals) = build_simple_zir_module(&mut interner, true, false)?;
    let (after_mod, after_trace, a_vals) = build_simple_zir_module(&mut interner, false, false)?;

    let witness = TraceOrderPreservationWitness {
        before_module_alpha_hash: before_trace.module_alpha_hash,
        before_trace_cert_digest: before_trace.cert_digest,
        after_module_alpha_hash: after_trace.module_alpha_hash,
        after_trace_cert_digest: after_trace.cert_digest,
        preserved_versions: vec![
            VersionPreservationEntry {
                after_value: a_vals[0],
                before_value: b_vals[0],
                expected_rank: VersionRank::new(0, 0),
            },
            VersionPreservationEntry {
                after_value: a_vals[1],
                before_value: b_vals[1],
                expected_rank: VersionRank::new(0, 1),
            },
        ],
    };
    let cert = single_rule_cert(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        ],
        2,
        0,
        1,
        CertRewriteSafety::SecretSafe,
    )
    .with_trace_preservation(Some(witness.clone()));
    let policy = VerifyPolicy::strict_default();

    let rep = verify_egraph_cert_with_trace_order(
        &cert,
        &policy,
        &before_mod,
        &before_trace,
        &after_mod,
        &after_trace,
        &interner,
    )?;
    assert_eq!(rep.grade, Grade::Proved);
    assert_eq!(rep.preserved_version_count, 2);

    // Fuel-bounded TraceOrderCert downgrades combined grade to Grade::Checked.
    let (bf_mod, bf_trace, bf_vals) = build_simple_zir_module(&mut interner, true, true)?;
    let (af_mod, af_trace, af_vals) = build_simple_zir_module(&mut interner, false, true)?;
    let fuel_witness = TraceOrderPreservationWitness {
        before_module_alpha_hash: bf_trace.module_alpha_hash,
        before_trace_cert_digest: bf_trace.cert_digest,
        after_module_alpha_hash: af_trace.module_alpha_hash,
        after_trace_cert_digest: af_trace.cert_digest,
        preserved_versions: vec![
            VersionPreservationEntry {
                after_value: af_vals[0],
                before_value: bf_vals[0],
                expected_rank: VersionRank::new(0, 0),
            },
            VersionPreservationEntry {
                after_value: af_vals[1],
                before_value: bf_vals[1],
                expected_rank: VersionRank::new(0, 1),
            },
            VersionPreservationEntry {
                after_value: af_vals[2],
                before_value: bf_vals[3],
                expected_rank: VersionRank::new(1, 0),
            },
        ],
    };
    let fuel_cert = cert.clone().with_trace_preservation(Some(fuel_witness));
    let fuel_rep = verify_egraph_cert_with_trace_order(
        &fuel_cert, &policy, &bf_mod, &bf_trace, &af_mod, &af_trace, &interner,
    )?;
    assert_eq!(fuel_rep.grade, Grade::Checked);

    // Missing witness & tampered before/after trace certs.
    let no_wit = cert.clone().with_trace_preservation(None);
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &no_wit,
            &policy,
            &before_mod,
            &before_trace,
            &after_mod,
            &after_trace,
            &interner
        ),
        Err(EGraphVerifyError::MissingTraceWitness)
    ));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &cert,
            &policy,
            &before_mod,
            &after_trace,
            &after_mod,
            &after_trace,
            &interner
        ),
        Err(EGraphVerifyError::TraceOrderFailed { side: "before", .. })
    ));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &cert,
            &policy,
            &before_mod,
            &before_trace,
            &after_mod,
            &before_trace,
            &interner
        ),
        Err(EGraphVerifyError::TraceOrderFailed { side: "after", .. })
    ));

    // All 4 TraceDigestMismatch fields.
    for field_idx in 0..4 {
        let mut w = witness.clone();
        let zero = Digest::ZERO;
        let expected_field = match field_idx {
            0 => {
                w.before_module_alpha_hash = zero;
                "before_module_alpha_hash"
            }
            1 => {
                w.before_trace_cert_digest = zero;
                "before_trace_cert_digest"
            }
            2 => {
                w.after_module_alpha_hash = zero;
                "after_module_alpha_hash"
            }
            _ => {
                w.after_trace_cert_digest = zero;
                "after_trace_cert_digest"
            }
        };
        let c = cert.clone().with_trace_preservation(Some(w));
        assert!(matches!(
            verify_egraph_cert_with_trace_order(&c, &policy, &before_mod, &before_trace, &after_mod, &after_trace, &interner),
            Err(EGraphVerifyError::TraceDigestMismatch { field }) if field == expected_field
        ));
    }

    // Unsorted, out-of-bounds, forged rank, and incomplete preserved_versions rejected.
    let mut unsorted_w = witness.clone();
    unsorted_w.preserved_versions.reverse();
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &cert.clone().with_trace_preservation(Some(unsorted_w)),
            &policy,
            &before_mod,
            &before_trace,
            &after_mod,
            &after_trace,
            &interner
        ),
        Err(EGraphVerifyError::InvalidPreservedVersions { .. })
    ));

    let mut oob_w = witness.clone();
    oob_w.preserved_versions[1].before_value = ValueId(999);
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &cert.clone().with_trace_preservation(Some(oob_w)),
            &policy,
            &before_mod,
            &before_trace,
            &after_mod,
            &after_trace,
            &interner
        ),
        Err(EGraphVerifyError::InvalidPreservedVersions { .. })
    ));

    let mut bad_rank_w = witness.clone();
    bad_rank_w.preserved_versions[1].expected_rank = VersionRank::new(9, 9);
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &cert.clone().with_trace_preservation(Some(bad_rank_w)),
            &policy,
            &before_mod,
            &before_trace,
            &after_mod,
            &after_trace,
            &interner
        ),
        Err(EGraphVerifyError::VersionRankMismatch { .. })
    ));

    let mut incomplete_w = witness;
    incomplete_w.preserved_versions.pop();
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &cert.with_trace_preservation(Some(incomplete_w)),
            &policy,
            &before_mod,
            &before_trace,
            &after_mod,
            &after_trace,
            &interner
        ),
        Err(EGraphVerifyError::InvalidPreservedVersions { .. })
    ));
    Ok(())
}
