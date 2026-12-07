//! Targeted adversarial regression tests for soundness findings `P0-1` (exponential
//! `AcMulti` DAG leaf-unroll DoS), `P0-2` (`@cryptosafe` `Wipe` elision via
//! Rules 13–15 and custom rules), and `P0-3` (`VerifyPolicy::with_secret_vars`
//! preventing untrusted cert secret stripping), plus exhaustive codec, replay,
//! rule, fold/AC, and trace-preservation branch coverage (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertAcOp, CertBinOp, CertJustification, CertLawFlags, CertNode, CertPat, CertPatNode,
    CertRewriteSafety, CertRuleGuard, CertStep, CertTermId, CertUnaryOp, EGraphCert,
    EGraphVerifyError, KIND_EGRAPH_CERT, MAX_CERT_ARITY, MAX_CERT_PRESERVED_VERSIONS,
    MAX_CERT_STEPS, MAX_CERT_TERMS, SELF_EQUAL_STEP, TraceOrderPreservationWitness,
    VerifiedCustomRule, VerifyPolicy, VersionPreservationEntry, decode_egraph_cert,
    encode_egraph_cert, verify_egraph_cert, verify_egraph_cert_with_trace_order,
};
use zed_verify::{CERT_FORMAT_VERSION, CERT_MAGIC, CertError, Grade, TraceOrderCert};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, ValueDdgRank, ValueId, VersionRank,
    ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

const fn t(id: u32) -> CertTermId {
    CertTermId(id)
}

fn step_cert(
    terms: Vec<CertNode>,
    lhs: CertTermId,
    rhs: CertTermId,
    justification: CertJustification,
) -> EGraphCert {
    EGraphCert::new(
        terms,
        lhs,
        rhs,
        vec![CertStep {
            lhs,
            rhs,
            justification,
        }],
    )
}

fn rule_cert(
    terms: Vec<CertNode>,
    lhs: CertTermId,
    rhs: CertTermId,
    rule_id: u32,
    forward: bool,
    safety: CertRewriteSafety,
) -> EGraphCert {
    step_cert(
        terms,
        lhs,
        rhs,
        CertJustification::Rule {
            rule_id,
            forward,
            safety,
        },
    )
}

fn build_minimal_zir(
    interner: &mut Interner,
) -> Result<(ZirModule, TraceOrderCert, Vec<ValueId>), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_fid, body, params) = b.begin_function(
        interner.intern("f"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, v_zero) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f, sp)?;
    b.set_region_results(body, &[params[0]])?;
    let mut module = b.finish();
    module.ddg_ranks = vec![ValueDdgRank::new(
        params[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    let alpha = alpha_hash_module(&module, interner)?;
    let trace = TraceOrderCert::new(alpha, vec![], vec![], vec![]);
    Ok((module, trace, vec![params[0], v_zero]))
}

#[test]
fn p0_1_ac_multi_exponential_dag_blowup_rejected_fail_closed() {
    let mut terms = Vec::with_capacity(41);
    terms.push(CertNode::Var(0));
    for k in 1..=40u32 {
        let prev = t(k - 1);
        terms.push(CertNode::AcMulti(CertAcOp::Add, vec![prev, prev]));
    }
    let root = t(40);
    let cert = step_cert(
        terms,
        root,
        root,
        CertJustification::AcCanonicalize { forward: true },
    );
    let err = verify_egraph_cert(&cert, &VerifyPolicy::strict_default())
        .expect_err("2^40 AC leaf blowup must be rejected");
    assert!(matches!(
        err,
        EGraphVerifyError::LimitExceeded {
            field: "ac_leaves",
            ..
        }
    ));
}

#[test]
fn p0_2_wipe_barrier_elision_rejected_on_ctselect_and_custom_rules() -> TestRes {
    let policy = VerifyPolicy::strict_default();

    // Rule 13 (ctselect_same): ctselect(Wipe(s0), Wipe(s1), Wipe(s1)) -> Wipe(s1) elides Wipe(s0)!
    let r13_terms = vec![
        CertNode::Var(0),
        CertNode::Var(1),
        CertNode::Unary(CertUnaryOp::Wipe, t(0)),
        CertNode::Unary(CertUnaryOp::Wipe, t(1)),
        CertNode::CtSelect {
            cond: t(2),
            then_val: t(3),
            else_val: t(3),
        },
    ];
    for forward in [true, false] {
        let (lhs, rhs) = if forward { (t(4), t(3)) } else { (t(3), t(4)) };
        let cert = rule_cert(
            r13_terms.clone(),
            lhs,
            rhs,
            13,
            forward,
            CertRewriteSafety::SecretSafe,
        )
        .with_secrets(vec![0, 1], vec![]);
        assert!(matches!(
            verify_egraph_cert(&cert, &policy),
            Err(EGraphVerifyError::WipeElisionViolation { .. })
        ));
    }

    // Rule 14 (ctselect_true) and Rule 15 (ctselect_false) discarding a Wipe branch.
    for (cond_val, rule_id, kept) in [(true, 14u32, t(3)), (false, 15u32, t(4))] {
        let terms = vec![
            CertNode::ConstBool(cond_val),
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Unary(CertUnaryOp::Wipe, t(1)),
            CertNode::Unary(CertUnaryOp::Wipe, t(2)),
            CertNode::CtSelect {
                cond: t(0),
                then_val: t(3),
                else_val: t(4),
            },
        ];
        let cert = rule_cert(
            terms,
            t(5),
            kept,
            rule_id,
            true,
            CertRewriteSafety::PublicOnly,
        );
        assert!(matches!(
            verify_egraph_cert(&cert, &policy),
            Err(EGraphVerifyError::WipeElisionViolation { .. })
        ));
    }

    // Custom rule dropping a bound variable carrying Wipe: Op(90, [a, b]) -> a.
    let custom_drop = VerifiedCustomRule {
        rule_id: 300,
        lhs: CertPat {
            nodes: vec![
                CertPatNode::Var(0),
                CertPatNode::Var(1),
                CertPatNode::Op {
                    tag: 90,
                    args: vec![0, 1],
                },
            ],
            root: 2,
        },
        rhs: CertPat {
            nodes: vec![CertPatNode::Var(0)],
            root: 0,
        },
        safety: CertRewriteSafety::SecretSafe,
        guard: CertRuleGuard::Always,
        required_flag_bit: None,
    };
    let custom_policy = VerifyPolicy::strict_default().with_custom_rules(vec![custom_drop]);
    let custom_cert = rule_cert(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Unary(CertUnaryOp::Wipe, t(0)),
            CertNode::Unary(CertUnaryOp::Wipe, t(1)),
            CertNode::Op {
                tag: 90,
                args: vec![t(2), t(3)],
            },
        ],
        t(4),
        t(2),
        300,
        true,
        CertRewriteSafety::SecretSafe,
    );
    assert!(matches!(
        verify_egraph_cert(&custom_cert, &custom_policy),
        Err(EGraphVerifyError::WipeElisionViolation { .. })
    ));

    // Non-wipe discarded variable in custom rule still passes cleanly.
    let clean_cert = rule_cert(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Unary(CertUnaryOp::Wipe, t(0)),
            CertNode::Op {
                tag: 90,
                args: vec![t(2), t(1)],
            },
        ],
        t(3),
        t(2),
        300,
        true,
        CertRewriteSafety::SecretSafe,
    );
    assert_eq!(
        verify_egraph_cert(&clean_cert, &custom_policy)?.grade,
        Grade::Proved
    );

    // Custom rule with empty AcMulti pattern rejected fail-closed.
    let bad_ac_policy =
        VerifyPolicy::strict_default().with_custom_rules(vec![VerifiedCustomRule {
            rule_id: 301,
            lhs: CertPat {
                nodes: vec![CertPatNode::AcMulti(CertAcOp::Add, vec![])],
                root: 0,
            },
            rhs: CertPat {
                nodes: vec![CertPatNode::ConstInt(Int::zero())],
                root: 0,
            },
            safety: CertRewriteSafety::SecretSafe,
            guard: CertRuleGuard::Always,
            required_flag_bit: None,
        }]);
    let bad_ac_cert = rule_cert(
        vec![CertNode::ConstInt(Int::zero())],
        t(0),
        t(0),
        301,
        true,
        CertRewriteSafety::SecretSafe,
    );
    assert!(matches!(
        verify_egraph_cert(&bad_ac_cert, &bad_ac_policy),
        Err(EGraphVerifyError::RuleMismatch { rule_id: 301, .. })
    ));
    Ok(())
}

#[test]
fn p0_3_policy_required_secret_vars_prevents_untrusted_secret_stripping() -> TestRes {
    let forged = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(2)]),
            CertNode::AcMulti(CertAcOp::Add, vec![t(3), t(1)]),
            CertNode::AcMulti(CertAcOp::Add, vec![t(2), t(1)]),
        ],
        t(4),
        t(5),
        vec![
            CertStep {
                lhs: t(3),
                rhs: t(2),
                justification: CertJustification::Rule {
                    rule_id: 3,
                    forward: true,
                    safety: CertRewriteSafety::PublicOnly,
                },
            },
            CertStep {
                lhs: t(4),
                rhs: t(5),
                justification: CertJustification::Congruence {
                    child_proofs: vec![0, SELF_EQUAL_STEP],
                },
            },
        ],
    )
    .with_secrets(vec![1], vec![])
    .with_active_flags(CertLawFlags::EXACT_DEFAULT);

    let policy_enforced = VerifyPolicy::strict_default().with_secret_vars(vec![0, 1]);
    assert!(matches!(
        verify_egraph_cert(&forged, &policy_enforced),
        Err(EGraphVerifyError::SecretViolation { step: 0, .. })
    ));

    let safe_cert = rule_cert(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        ],
        t(2),
        t(0),
        1,
        true,
        CertRewriteSafety::SecretSafe,
    );
    let rep = verify_egraph_cert(&safe_cert, &policy_enforced)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert!(rep.root_is_secret);
    Ok(())
}

#[test]
fn decode_truncated_prefixes_invalid_safety_and_limit_exceeded() -> TestRes {
    let rat = Rat::new(Int::from(100_003), Int::from(99_991))?;
    let terms = vec![
        CertNode::ConstInt(Int::from(1_000_007)),
        CertNode::ConstRat(rat),
        CertNode::ConstF64(CanonF64::new(1.5)),
        CertNode::ConstF32(CanonF32::new(2.5)),
        CertNode::ConstBool(true),
        CertNode::Var(200),
        CertNode::Unary(CertUnaryOp::Neg, t(0)),
        CertNode::Binary(CertBinOp::Sub, t(5), t(0)),
        CertNode::AcMulti(CertAcOp::Add, vec![t(5), t(0)]),
        CertNode::CtSelect {
            cond: t(4),
            then_val: t(5),
            else_val: t(0),
        },
        CertNode::Op {
            tag: 200,
            args: vec![t(5), t(0)],
        },
    ];
    let steps = vec![
        CertStep {
            lhs: t(5),
            rhs: t(5),
            justification: CertJustification::Reflexivity,
        },
        CertStep {
            lhs: t(8),
            rhs: t(5),
            justification: CertJustification::Rule {
                rule_id: 200,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        },
        CertStep {
            lhs: t(6),
            rhs: t(0),
            justification: CertJustification::ConstantFold {
                forward: true,
                safety: CertRewriteSafety::PublicOnly,
            },
        },
        CertStep {
            lhs: t(8),
            rhs: t(8),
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
    ];
    let witness = TraceOrderPreservationWitness {
        before_module_alpha_hash: Digest::ZERO,
        before_trace_cert_digest: Digest::ZERO,
        after_module_alpha_hash: Digest::ZERO,
        after_trace_cert_digest: Digest::ZERO,
        preserved_versions: vec![VersionPreservationEntry {
            after_value: ValueId(200),
            before_value: ValueId(200),
            expected_rank: VersionRank::new(200, 200),
        }],
    };
    let cert = EGraphCert::new(terms, t(5), t(5), steps)
        .with_secrets(vec![200], vec![t(200)])
        .with_trace_preservation(Some(witness));
    let bytes = encode_egraph_cert(&cert);
    assert_eq!(decode_egraph_cert(&bytes)?, cert);

    for cut in 0..bytes.len() {
        assert!(decode_egraph_cert(&bytes[..cut]).is_err());
    }
    // Single-item certs truncated right inside the final field bypass count_min(1..=4) to hit inner `?`.
    for single in [
        EGraphCert::new(
            vec![CertNode::ConstInt(Int::from(1_000_007))],
            t(0),
            t(0),
            vec![],
        ),
        EGraphCert::new(
            vec![CertNode::ConstRat(Rat::new(
                Int::from(100_003),
                Int::from(99_991),
            )?)],
            t(0),
            t(0),
            vec![],
        ),
        EGraphCert::new(
            vec![CertNode::ConstF64(CanonF64::new(1.5))],
            t(0),
            t(0),
            vec![],
        ),
        EGraphCert::new(
            vec![CertNode::ConstF32(CanonF32::new(2.5))],
            t(0),
            t(0),
            vec![],
        ),
        EGraphCert::new(
            vec![CertNode::AcMulti(CertAcOp::Add, vec![t(200)])],
            t(0),
            t(0),
            vec![],
        ),
        EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![])
            .with_secrets(vec![200], vec![t(200)]),
        step_cert(
            vec![CertNode::Var(0)],
            t(0),
            t(0),
            CertJustification::Rule {
                rule_id: 200,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        ),
        step_cert(
            vec![CertNode::Var(0)],
            t(0),
            t(0),
            CertJustification::ConstantFold {
                forward: true,
                safety: CertRewriteSafety::PublicOnly,
            },
        ),
        step_cert(
            vec![CertNode::Var(0)],
            t(0),
            t(0),
            CertJustification::AcCanonicalize { forward: true },
        ),
    ] {
        let sb = encode_egraph_cert(&single);
        for cut in 0..sb.len() {
            assert!(decode_egraph_cert(&sb[..cut]).is_err());
        }
    }

    let mut bad_safety = Vec::new();
    bad_safety.extend_from_slice(&CERT_MAGIC);
    bad_safety.extend_from_slice(&CERT_FORMAT_VERSION.to_le_bytes());
    bad_safety.push(KIND_EGRAPH_CERT);
    bad_safety.extend_from_slice(&[1, 6, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 99, 0]);
    bad_safety.extend_from_slice(&[0u8; 32]);
    assert!(matches!(
        decode_egraph_cert(&bad_safety),
        Err(EGraphVerifyError::Codec(CertError::InvalidTag {
            tag: 99,
            ..
        }))
    ));

    let mut over_arity = Vec::new();
    over_arity.extend_from_slice(&CERT_MAGIC);
    over_arity.extend_from_slice(&CERT_FORMAT_VERSION.to_le_bytes());
    over_arity.push(KIND_EGRAPH_CERT);
    over_arity.extend_from_slice(&[1, 9, 1]);
    let over = MAX_CERT_ARITY + 1;
    over_arity.push(((over & 0x7f) as u8) | 0x80);
    over_arity.push((over >> 7) as u8);
    over_arity.resize(over_arity.len() + over + 64, 0);
    assert!(matches!(
        decode_egraph_cert(&over_arity),
        Err(EGraphVerifyError::LimitExceeded {
            field: "ac_args",
            ..
        })
    ));
    Ok(())
}

#[test]
fn replay_and_trace_preserve_all_error_and_limit_paths() -> TestRes {
    let policy = VerifyPolicy::strict_default();
    let v0 = vec![CertNode::Var(0)];

    for bad in [
        EGraphCert::new(v0.clone(), t(9), t(0), vec![]),
        EGraphCert::new(v0.clone(), t(0), t(9), vec![]),
        EGraphCert::new(v0.clone(), t(0), t(0), vec![]).with_secrets(vec![], vec![t(9)]),
        step_cert(v0.clone(), t(9), t(0), CertJustification::Reflexivity),
        step_cert(v0.clone(), t(0), t(9), CertJustification::Reflexivity),
    ] {
        assert!(matches!(
            verify_egraph_cert(&bad, &policy),
            Err(EGraphVerifyError::InvalidTermId { .. })
        ));
    }

    let over_terms = EGraphCert::new(
        vec![CertNode::Var(0); MAX_CERT_TERMS + 1],
        t(0),
        t(0),
        vec![],
    );
    assert!(matches!(
        verify_egraph_cert(&over_terms, &policy),
        Err(EGraphVerifyError::LimitExceeded { field: "terms", .. })
    ));
    let refl = CertStep {
        lhs: t(0),
        rhs: t(0),
        justification: CertJustification::Reflexivity,
    };
    let over_steps = EGraphCert::new(
        v0.clone(),
        t(0),
        t(0),
        vec![refl.clone(); MAX_CERT_STEPS + 1],
    );
    assert!(matches!(
        verify_egraph_cert(&over_steps, &policy),
        Err(EGraphVerifyError::LimitExceeded { field: "steps", .. })
    ));

    // InvalidCongruence: wrong child proof endpoints and leaf head mismatch.
    let bad_cong = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Unary(CertUnaryOp::Neg, t(0)),
            CertNode::Unary(CertUnaryOp::Neg, t(1)),
        ],
        t(2),
        t(3),
        vec![
            refl.clone(),
            CertStep {
                lhs: t(2),
                rhs: t(3),
                justification: CertJustification::Congruence {
                    child_proofs: vec![0],
                },
            },
        ],
    );
    assert!(matches!(
        verify_egraph_cert(&bad_cong, &policy),
        Err(EGraphVerifyError::InvalidCongruence { step: 1, .. })
    ));
    let leaf_cong = step_cert(
        vec![
            CertNode::ConstInt(Int::zero()),
            CertNode::ConstInt(Int::one()),
        ],
        t(0),
        t(1),
        CertJustification::Congruence {
            child_proofs: vec![],
        },
    );
    assert!(matches!(
        verify_egraph_cert(&leaf_cong, &policy),
        Err(EGraphVerifyError::InvalidCongruence { step: 0, .. })
    ));

    // Disconnected Chain step.
    let bad_chain = EGraphCert::new(
        vec![CertNode::Var(0), CertNode::Var(1)],
        t(0),
        t(1),
        vec![
            refl,
            CertStep {
                lhs: t(1),
                rhs: t(1),
                justification: CertJustification::Reflexivity,
            },
            CertStep {
                lhs: t(0),
                rhs: t(1),
                justification: CertJustification::Chain {
                    step_ids: vec![0, 1],
                },
            },
        ],
    );
    assert!(matches!(
        verify_egraph_cert(&bad_chain, &policy),
        Err(EGraphVerifyError::InvalidChain { step: 2, .. })
    ));

    // trace_preserve.rs: bad cert digest, preserved_versions limit, unranked before/after values.
    let mut interner = Interner::new();
    let (b_mod, b_trace, b_vals) = build_minimal_zir(&mut interner)?;
    let (a_mod, a_trace, a_vals) = build_minimal_zir(&mut interner)?;

    let mut bad_digest = EGraphCert::new(v0.clone(), t(0), t(0), vec![]);
    bad_digest.cert_digest = Digest::ZERO;
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &bad_digest,
            &policy,
            &b_mod,
            &b_trace,
            &a_mod,
            &a_trace,
            &interner
        ),
        Err(EGraphVerifyError::DigestMismatch)
    ));

    let make_wit = |preserved_versions| TraceOrderPreservationWitness {
        before_module_alpha_hash: b_trace.module_alpha_hash,
        before_trace_cert_digest: b_trace.cert_digest,
        after_module_alpha_hash: a_trace.module_alpha_hash,
        after_trace_cert_digest: a_trace.cert_digest,
        preserved_versions,
    };
    let entry = VersionPreservationEntry {
        after_value: a_vals[0],
        before_value: b_vals[0],
        expected_rank: VersionRank::new(0, 0),
    };
    let over_wit = EGraphCert::new(v0.clone(), t(0), t(0), vec![])
        .with_trace_preservation(Some(make_wit(vec![entry; MAX_CERT_PRESERVED_VERSIONS + 1])));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &over_wit, &policy, &b_mod, &b_trace, &a_mod, &a_trace, &interner
        ),
        Err(EGraphVerifyError::LimitExceeded {
            field: "preserved_versions",
            ..
        })
    ));

    for (av, bv) in [(a_vals[0], b_vals[1]), (a_vals[1], b_vals[0])] {
        let cert = EGraphCert::new(v0.clone(), t(0), t(0), vec![]).with_trace_preservation(Some(
            make_wit(vec![VersionPreservationEntry {
                after_value: av,
                before_value: bv,
                expected_rank: VersionRank::new(0, 0),
            }]),
        ));
        assert!(matches!(
            verify_egraph_cert_with_trace_order(
                &cert, &policy, &b_mod, &b_trace, &a_mod, &a_trace, &interner
            ),
            Err(EGraphVerifyError::VersionRankMismatch { .. })
        ));
    }
    Ok(())
}

#[test]
fn rules_and_eval_all_mismatch_and_guard_branches() -> TestRes {
    let policy_all = VerifyPolicy::strict_default()
        .allow_float_approx()
        .allow_distributive();
    let policy_strict = VerifyPolicy::strict_default();

    // Non-root Rule step with wipe asymmetry hits rules.rs WipeElisionViolation directly.
    let wipe_asym = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::Wipe, t(0)),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(1), t(2)]),
        ],
        t(0),
        t(0),
        vec![
            CertStep {
                lhs: t(3),
                rhs: t(0),
                justification: CertJustification::Rule {
                    rule_id: 1,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(0),
                rhs: t(0),
                justification: CertJustification::Reflexivity,
            },
        ],
    );
    assert!(matches!(
        verify_egraph_cert(&wipe_asym, &policy_strict),
        Err(EGraphVerifyError::WipeElisionViolation { step: 0, .. })
    ));

    let rule_terms = vec![
        CertNode::Var(0),                                         // 0: x
        CertNode::Var(1),                                         // 1: y
        CertNode::ConstInt(Int::zero()),                          // 2: 0
        CertNode::ConstInt(Int::from(2)),                         // 3: 2
        CertNode::Unary(CertUnaryOp::BitNot, t(0)),               // 4: ~x
        CertNode::Unary(CertUnaryOp::Neg, t(0)),                  // 5: -x
        CertNode::Unary(CertUnaryOp::Neg, t(4)),                  // 6: -(~x)
        CertNode::Unary(CertUnaryOp::Abs, t(0)),                  // 7: abs(x)
        CertNode::Unary(CertUnaryOp::Abs, t(7)),                  // 8: abs(abs(x))
        CertNode::Unary(CertUnaryOp::Abs, t(0)),                  // 9: dup abs(x)
        CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(0)]),       // 10: x + x
        CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),       // 11: x + y
        CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(3)]),       // 12: x * 2
        CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(1)]),       // 13: x * y
        CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(1), t(2)]), // 14: x * y * 0
        CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1), t(2)]), // 15: x + y + 0
        CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(15)]),      // 16: x * (x + y + 0)
        CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(11)]),      // 17: x * (x + y)
    ];

    for (rid, lhs, rhs) in [(6u32, t(8), t(9)), (7u32, t(10), t(12))] {
        let ok = rule_cert(
            rule_terms.clone(),
            lhs,
            rhs,
            rid,
            true,
            CertRewriteSafety::SecretSafe,
        )
        .with_active_flags(CertLawFlags::ALL);
        assert_eq!(verify_egraph_cert(&ok, &policy_all)?.grade, Grade::Proved);
    }

    for &(rid, lhs, rhs) in &[
        (1u32, t(0), t(0)),
        (3, t(0), t(2)),
        (8, t(0), t(0)),
        (5, t(0), t(0)),
        (5, t(4), t(0)),
        (5, t(5), t(0)),
        (5, t(6), t(0)),
        (7, t(0), t(12)),
        (7, t(11), t(12)),
        (7, t(10), t(0)),
        (100, t(0), t(11)),
        (100, t(13), t(0)),
        (100, t(14), t(11)),
        (100, t(13), t(11)),
        (100, t(16), t(11)),
        (100, t(17), t(11)),
    ] {
        let bad = rule_cert(
            rule_terms.clone(),
            lhs,
            rhs,
            rid,
            true,
            CertRewriteSafety::SecretSafe,
        )
        .with_active_flags(CertLawFlags::ALL);
        assert!(matches!(
            verify_egraph_cert(&bad, &policy_all),
            Err(EGraphVerifyError::RuleMismatch { rule_id, .. }) if rule_id == rid
        ));
    }

    // ConstantFold claimed_safety = EliminatesWipe passes on clean fold; rejected on Wipe term.
    let fold_ok = step_cert(
        vec![
            CertNode::ConstInt(Int::one()),
            CertNode::ConstInt(Int::from(2)),
            CertNode::ConstInt(Int::from(3)),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        ],
        t(3),
        t(2),
        CertJustification::ConstantFold {
            forward: true,
            safety: CertRewriteSafety::EliminatesWipe,
        },
    );
    assert_eq!(
        verify_egraph_cert(&fold_ok, &policy_strict)?.grade,
        Grade::Proved
    );

    let wipe_elim = rule_cert(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::Wipe, t(0)),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(1), t(2)]),
        ],
        t(3),
        t(1),
        1,
        true,
        CertRewriteSafety::EliminatesWipe,
    );
    assert!(matches!(
        verify_egraph_cert(&wipe_elim, &policy_strict),
        Err(EGraphVerifyError::WipeElisionViolation { .. })
    ));

    let inv_fold_terms = vec![
        CertNode::Var(0),                                      // 0: x (Int)
        CertNode::ConstInt(Int::from(2)),                      // 1: 2
        CertNode::ConstBool(true),                             // 2: true
        CertNode::ConstBool(false),                            // 3: false
        CertNode::Var(1),                                      // 4: b (Bool)
        CertNode::Unary(CertUnaryOp::Neg, t(0)),               // 5: -x
        CertNode::Unary(CertUnaryOp::Abs, t(0)),               // 6: abs(x)
        CertNode::Unary(CertUnaryOp::Not, t(4)),               // 7: !b
        CertNode::Binary(CertBinOp::Sub, t(0), t(1)),          // 8: x - 2
        CertNode::Binary(CertBinOp::Sub, t(1), t(0)),          // 9: 2 - x
        CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),    // 10: x + 2
        CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(1)]),    // 11: x * 2
        CertNode::AcMulti(CertAcOp::And, vec![t(4), t(2)]),    // 12: b && true
        CertNode::AcMulti(CertAcOp::Or, vec![t(4), t(3)]),     // 13: b || false
        CertNode::AcMulti(CertAcOp::BitAnd, vec![t(1), t(1)]), // 14: 2 & 2
    ];
    for src in 5..=14u32 {
        let rhs = if matches!(src, 7 | 12 | 13) {
            t(2)
        } else {
            t(1)
        };
        let inv = step_cert(
            inv_fold_terms.clone(),
            t(src),
            rhs,
            CertJustification::ConstantFold {
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        );
        assert!(matches!(
            verify_egraph_cert(&inv, &policy_strict),
            Err(EGraphVerifyError::InvalidConstantFold { .. })
        ));
    }

    // AcCanonicalize edge cases: reverse, wipe mismatch, non-AcMulti, float checks, dst blowup, visits cap.
    let ac_terms = vec![
        CertNode::Var(0),
        CertNode::Var(1),
        CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        CertNode::AcMulti(CertAcOp::Add, vec![t(1), t(0)]),
        CertNode::Unary(CertUnaryOp::Wipe, t(0)),
        CertNode::ConstF64(CanonF64::new(1.0)),
        CertNode::ConstF64(CanonF64::new(0.0)),
        CertNode::AcMulti(CertAcOp::Add, vec![t(5), t(6)]),
        CertNode::AcMulti(CertAcOp::Add, vec![t(5), t(6)]),
    ];
    let ac_step = |terms, l, r, fwd| {
        step_cert(
            terms,
            l,
            r,
            CertJustification::AcCanonicalize { forward: fwd },
        )
    };
    let rev_c = ac_step(ac_terms.clone(), t(2), t(3), false);
    assert_eq!(
        verify_egraph_cert(&rev_c, &policy_strict)?.grade,
        Grade::Proved
    );
    let wipe_ac = EGraphCert::new(
        ac_terms.clone(),
        t(0),
        t(0),
        vec![
            CertStep {
                lhs: t(4),
                rhs: t(0),
                justification: CertJustification::AcCanonicalize { forward: true },
            },
            CertStep {
                lhs: t(0),
                rhs: t(0),
                justification: CertJustification::Reflexivity,
            },
        ],
    );
    assert!(matches!(
        verify_egraph_cert(&wipe_ac, &policy_strict),
        Err(EGraphVerifyError::WipeElisionViolation { step: 0, .. })
    ));
    let non_ac = ac_step(ac_terms.clone(), t(0), t(1), true);
    assert!(matches!(
        verify_egraph_cert(&non_ac, &policy_strict),
        Err(EGraphVerifyError::InvalidAcCanonicalize { .. })
    ));
    let flt_same = ac_step(ac_terms.clone(), t(7), t(8), true);
    assert_eq!(
        verify_egraph_cert(&flt_same, &policy_strict)?.grade,
        Grade::Proved
    );
    let flt_bad = ac_step(ac_terms, t(7), t(5), true);
    assert!(matches!(
        verify_egraph_cert(&flt_bad, &policy_strict),
        Err(EGraphVerifyError::FloatTaintViolation { .. })
    ));
    let flt_approx = flt_bad.with_active_flags(CertLawFlags::ALL);
    assert!(matches!(
        verify_egraph_cert(&flt_approx, &policy_all),
        Err(EGraphVerifyError::FloatTaintViolation { .. })
    ));

    let mut dst_boom = vec![
        CertNode::Var(0),
        CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(0)]),
    ];
    for k in 2..=41u32 {
        dst_boom.push(CertNode::AcMulti(CertAcOp::Add, vec![t(k - 1), t(k - 1)]));
    }
    let dst_c = ac_step(dst_boom, t(1), t(41), true);
    assert!(matches!(
        verify_egraph_cert(&dst_c, &policy_strict),
        Err(EGraphVerifyError::LimitExceeded {
            field: "ac_leaves",
            ..
        })
    ));

    let depth = (MAX_CERT_ARITY * 2 + 2) as u32;
    let mut unary_chain = vec![CertNode::Var(0)];
    for k in 1..=depth {
        unary_chain.push(CertNode::AcMulti(CertAcOp::Add, vec![t(k - 1)]));
    }
    let vis_c = ac_step(unary_chain, t(depth), t(0), true);
    assert!(matches!(
        verify_egraph_cert(&vis_c, &policy_strict),
        Err(EGraphVerifyError::LimitExceeded {
            field: "ac_leaves",
            ..
        })
    ));
    Ok(())
}
