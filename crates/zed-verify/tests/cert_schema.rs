//! Round-trip binary codec, canonical BLAKE3 digest, anti-OOM decoding, and
//! structural validation tests for `VerifyCert` and `LinearWitness`.

use zed_hash::{ContentAddress, Domain, Hasher};
use zed_num::Int;
use zed_verify::{
    AlgebraLawId, BuilderKind, CertError, Combine, DomainFactKind, FarkasCert, FarkasError,
    FarkasStep, FusionCert, LinearIneq, LinearProblem, LinearTerm, LinearWitness, RewriteRule,
    RewriteStep, StepJustification, VarDomain, VerifyCert, decode_linear_witness,
    decode_verify_cert, encode_linear_witness, encode_verify_cert, linear_witness_digest,
    replay_linear_witnesses, validate_verify_cert, verify_cert_digest,
};

fn addr(label: &str) -> ContentAddress {
    Hasher::hash_str(Domain::Zir, label)
}

fn sample_linear_witness() -> LinearWitness {
    let big = Int::from(2).pow(256);
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Rat],
            premises: vec![
                LinearIneq {
                    terms: vec![
                        LinearTerm {
                            var: 0,
                            coeff: big.clone(),
                        },
                        LinearTerm {
                            var: 1,
                            coeff: Int::from(1),
                        },
                    ],
                    bound: Int::from(-1),
                },
                LinearIneq {
                    terms: vec![
                        LinearTerm {
                            var: 0,
                            coeff: big.neg(),
                        },
                        LinearTerm {
                            var: 1,
                            coeff: Int::from(-1),
                        },
                    ],
                    bound: Int::zero(),
                },
            ],
            goal: None,
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::Premise(1),
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    }
}

fn sample_goal_witness() -> LinearWitness {
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[(0, 2)], 1)],
            goal: Some(LinearIneq::from_pairs(&[(0, 1)], 0)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::gomory_cut(0, Int::from(2)),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 1, Int::one(), 2),
            ],
        },
    }
}

#[test]
fn round_trip_all_28_laws_builders_facts_and_exact_integers() {
    assert_eq!(AlgebraLawId::ALL.len(), 28);
    assert_eq!(AlgebraLawId::from_number(0), None);
    assert_eq!(AlgebraLawId::from_number(29), None);
    for (idx, &law) in AlgebraLawId::ALL.iter().enumerate() {
        let num = (idx + 1) as u8;
        assert_eq!(law.number(), num);
        assert_eq!(AlgebraLawId::from_number(num), Some(law));
    }

    let mut steps = Vec::new();
    let mut cur = addr("h0");
    let mut seq = 1u32;
    for &law in &AlgebraLawId::ALL {
        let next = addr(&format!("h{seq}"));
        seq += 1;
        let side = if law == AlgebraLawId::OrderPreservingReindex {
            Some(sample_goal_witness())
        } else {
            None
        };
        let just = StepJustification::Law { law, side };
        assert_eq!(just.rule(), RewriteRule::Law(law));
        steps.push(RewriteStep {
            before: cur,
            after: next,
            matched: vec![seq, seq + 10],
            justification: just,
        });
        cur = next;
    }
    for kind in [
        DomainFactKind::BoundsCheck,
        DomainFactKind::OverflowCheck,
        DomainFactKind::DivByZeroCheck,
        DomainFactKind::CongruenceElision,
    ] {
        let next = addr(&format!("h{seq}"));
        seq += 1;
        let just = StepJustification::DomainFact {
            kind,
            witness: sample_linear_witness(),
        };
        assert_eq!(just.rule(), RewriteRule::DomainFact(kind));
        assert!(just.linear_witness().is_some());
        steps.push(RewriteStep {
            before: cur,
            after: next,
            matched: vec![0, 5],
            justification: just,
        });
        cur = next;
    }
    for builder in [
        BuilderKind::Appender,
        BuilderKind::Merger,
        BuilderKind::DictMerger,
        BuilderKind::GroupMerger,
        BuilderKind::VecMerger,
    ] {
        let next = addr(&format!("h{seq}"));
        seq += 1;
        let just = StepJustification::Fusion(FusionCert {
            builder,
            producers: vec![1, 3],
            consumers: vec![2, 4],
            fused: 99,
        });
        assert_eq!(just.rule(), RewriteRule::Fusion(builder));
        assert!(just.linear_witness().is_none());
        steps.push(RewriteStep {
            before: cur,
            after: next,
            matched: vec![1, 2, 3, 4],
            justification: just,
        });
        cur = next;
    }

    let cert = VerifyCert {
        initial: addr("h0"),
        final_addr: cur,
        steps,
    };
    assert_eq!(replay_linear_witnesses(&cert), Ok(5));

    let bytes = encode_verify_cert(&cert);
    let decoded = decode_verify_cert(&bytes).expect("decode VerifyCert");
    assert_eq!(decoded, cert);
    assert_eq!(encode_verify_cert(&decoded), bytes);
    assert_eq!(verify_cert_digest(&decoded), verify_cert_digest(&cert));

    // Empty certificate with matching initial == final_addr is valid.
    let empty = VerifyCert {
        initial: addr("same"),
        final_addr: addr("same"),
        steps: Vec::new(),
    };
    assert_eq!(replay_linear_witnesses(&empty), Ok(0));
    assert_ne!(verify_cert_digest(&empty), verify_cert_digest(&cert));

    // Standalone LinearWitness round-trip with boundary small + large signed ints.
    let edge_vals = [
        Int::zero(),
        Int::one(),
        Int::from(-1),
        Int::from(127),
        Int::from(-128),
        Int::from(128),
        Int::from(-129),
        Int::from(i64::MAX),
        Int::from(i64::MIN),
        Int::from(2).pow(128),
        Int::from(2).pow(128).neg(),
        Int::from(2).pow(1024),
        Int::from(2).pow(1024).neg(),
    ];
    let terms: Vec<LinearTerm> = edge_vals
        .iter()
        .enumerate()
        .map(|(i, v)| LinearTerm {
            var: i as u32,
            coeff: v.clone(),
        })
        .collect();
    let lw = LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int; terms.len()],
            premises: vec![LinearIneq {
                terms,
                bound: Int::from(i64::MIN),
            }],
            goal: Some(LinearIneq::from_pairs(&[(0, 1)], 10)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    w1: Int::from(300),
                    r1: 0,
                    w2: Int::from(1),
                    r2: 1,
                    divisor: Some(Int::from(2).pow(70)),
                }),
            ],
        },
    };
    let lw_bytes = encode_linear_witness(&lw);
    let lw_dec = decode_linear_witness(&lw_bytes).expect("decode LinearWitness");
    assert_eq!(lw_dec, lw);
    assert_eq!(linear_witness_digest(&lw_dec), linear_witness_digest(&lw));
}

#[test]
fn validation_rejects_chain_matched_fusion_and_linear_defects() {
    let a = addr("a");
    let b = addr("b");
    let c = addr("c");
    let step_ab = RewriteStep {
        before: a,
        after: b,
        matched: vec![1, 2],
        justification: StepJustification::Law {
            law: AlgebraLawId::IdentityReindex,
            side: None,
        },
    };

    assert_eq!(
        validate_verify_cert(&VerifyCert {
            initial: c,
            final_addr: b,
            steps: vec![step_ab.clone()],
        }),
        Err(CertError::InitialHashMismatch)
    );
    assert_eq!(
        validate_verify_cert(&VerifyCert {
            initial: a,
            final_addr: c,
            steps: vec![step_ab.clone()],
        }),
        Err(CertError::FinalHashMismatch)
    );
    assert_eq!(
        validate_verify_cert(&VerifyCert {
            initial: a,
            final_addr: c,
            steps: vec![
                step_ab.clone(),
                RewriteStep {
                    before: c,
                    after: c,
                    matched: vec![],
                    justification: StepJustification::Law {
                        law: AlgebraLawId::EmptyFold,
                        side: None,
                    },
                },
            ],
        }),
        Err(CertError::BrokenChain { index: 1 })
    );
    assert_eq!(
        validate_verify_cert(&VerifyCert {
            initial: a,
            final_addr: b,
            steps: vec![RewriteStep {
                matched: vec![2, 2],
                ..step_ab.clone()
            }],
        }),
        Err(CertError::UnsortedMatchedNodes { step: 0 })
    );

    // Fusion validation: empty, unsorted, overlapping (both p < c and c < p merge paths).
    for (producers, consumers, expected) in [
        (vec![], vec![1], CertError::EmptyFusionSet { step: 0 }),
        (vec![1], vec![], CertError::EmptyFusionSet { step: 0 }),
        (
            vec![2, 1],
            vec![3],
            CertError::UnsortedFusionSet { step: 0 },
        ),
        (
            vec![1],
            vec![4, 4],
            CertError::UnsortedFusionSet { step: 0 },
        ),
        (
            vec![1, 5],
            vec![2, 5],
            CertError::OverlappingFusionSets { step: 0, node: 5 },
        ),
    ] {
        let cert = VerifyCert {
            initial: a,
            final_addr: b,
            steps: vec![RewriteStep {
                before: a,
                after: b,
                matched: vec![],
                justification: StepJustification::Fusion(FusionCert {
                    builder: BuilderKind::Appender,
                    producers,
                    consumers,
                    fused: 9,
                }),
            }],
        };
        assert_eq!(validate_verify_cert(&cert), Err(expected));
    }

    // Embedded linear witness structural error and replay error.
    let bad_struct = VerifyCert {
        initial: a,
        final_addr: b,
        steps: vec![RewriteStep {
            before: a,
            after: b,
            matched: vec![],
            justification: StepJustification::DomainFact {
                kind: DomainFactKind::BoundsCheck,
                witness: LinearWitness::default(),
            },
        }],
    };
    assert_eq!(
        validate_verify_cert(&bad_struct),
        Err(CertError::Linear {
            step: 0,
            source: FarkasError::EmptyCertificate,
        })
    );

    let bad_replay = VerifyCert {
        initial: a,
        final_addr: b,
        steps: vec![RewriteStep {
            before: a,
            after: b,
            matched: vec![],
            justification: StepJustification::DomainFact {
                kind: DomainFactKind::BoundsCheck,
                witness: LinearWitness {
                    problem: LinearProblem {
                        domains: vec![VarDomain::Int],
                        premises: vec![LinearIneq::from_pairs(&[(0, 1)], 0)],
                        goal: None,
                    },
                    cert: FarkasCert {
                        steps: vec![FarkasStep::Premise(0)],
                    },
                },
            },
        }],
    };
    assert!(validate_verify_cert(&bad_replay).is_ok());
    assert_eq!(
        replay_linear_witnesses(&bad_replay),
        Err(CertError::Linear {
            step: 0,
            source: FarkasError::NotContradiction,
        })
    );
}
