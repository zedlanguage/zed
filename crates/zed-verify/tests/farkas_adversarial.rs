//! Soundness and adversarial negative-control suite for the 3-opcode Farkas /
//! Gomory–Chvátal linear contradiction verifier.

use zed_num::{Int, Rat};
use zed_verify::{
    Combine, FarkasCert, FarkasConclusion, FarkasError, FarkasStep, LinearIneq, LinearProblem,
    LinearTerm, LinearWitness, RowDefect, VarDomain, verify_farkas, verify_linear_witness,
};

#[test]
fn accepts_diff_utvpi_rational_goal_bigint_and_dag_reuse_proofs() {
    // 1. Difference-constraint negative cycle: x0 - x1 <= 2, x1 - x2 <= -1, x2 - x0 <= -2.
    let diff = LinearProblem {
        domains: vec![VarDomain::Int; 3],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 1), (1, -1)], 2),
            LinearIneq::from_pairs(&[(1, 1), (2, -1)], -1),
            LinearIneq::from_pairs(&[(0, -1), (2, 1)], -2),
        ],
        goal: None,
    };
    let diff_cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            FarkasStep::Premise(2),
            FarkasStep::add_scaled(Int::one(), 2, Int::one(), 3),
        ],
    };
    assert_eq!(
        verify_farkas(&diff, &diff_cert),
        Ok(FarkasConclusion::Infeasible)
    );

    // 2. UTVPI parity tightening: 2x <= 1 => x <= 0; -2x <= -1 => -x <= -1; sum => 0 <= -1.
    let utvpi = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2)], 1),
            LinearIneq::from_pairs(&[(0, -2)], -1),
        ],
        goal: None,
    };
    let utvpi_cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::gomory_cut(0, Int::from(2)),
            FarkasStep::Premise(1),
            FarkasStep::gomory_cut(2, Int::from(2)),
            FarkasStep::add_scaled(Int::one(), 1, Int::one(), 3),
        ],
    };
    assert_eq!(
        verify_farkas(&utvpi, &utvpi_cert),
        Ok(FarkasConclusion::Infeasible)
    );

    // 3. Rational system via exact denominator clearing (no cuts on Rat vars).
    let half = Rat::new(Int::from(1), Int::from(2)).expect("1/2");
    let third = Rat::new(Int::from(1), Int::from(3)).expect("1/3");
    let five_sixths = Rat::new(Int::from(5), Int::from(6)).expect("5/6");
    let rat_prob = LinearProblem {
        domains: vec![VarDomain::Rat, VarDomain::Rat],
        premises: vec![
            LinearIneq::from_rat_pairs(&[(0, half.clone()), (1, third.clone())], &five_sixths),
            LinearIneq::from_rat_pairs(&[(0, half.neg())], &Rat::from_int(Int::from(-1))),
            LinearIneq::from_rat_pairs(&[(1, third.neg())], &Rat::zero()),
        ],
        goal: None,
    };
    // Scaled rows: 3x + 2y <= 5, -x <= -2 (so -3x <= -6), -y <= 0 (so -2y <= 0) => 0 <= -1.
    let rat_cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            FarkasStep::add_scaled(Int::one(), 0, Int::from(3), 1),
            FarkasStep::Premise(2),
            FarkasStep::add_scaled(Int::one(), 2, Int::from(2), 3),
        ],
    };
    assert_eq!(
        verify_farkas(&rat_prob, &rat_cert),
        Ok(FarkasConclusion::Infeasible)
    );

    // 4. Goal entailment + unused dead step (tests eager release of unreferenced steps)
    //    + shared step DAG reuse + mixed sparse merge order (b.var < a.var and a.var < b.var).
    let entail = LinearProblem {
        domains: vec![VarDomain::Int; 3],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 1)], 3),
            LinearIneq::from_pairs(&[(2, 1)], 4),
            LinearIneq::from_pairs(&[(1, 1)], 2),
        ],
        goal: Some(LinearIneq::from_pairs(&[(0, 1), (1, 1), (2, 1)], 9)),
    };
    let entail_cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(2), // step 0: unused dead premise
            FarkasStep::Premise(1), // step 1: x2 <= 4
            FarkasStep::Premise(0), // step 2: x0 <= 3
            FarkasStep::add_scaled(Int::one(), 1, Int::one(), 2), // step 3: x0 + x2 <= 7
            FarkasStep::Premise(2), // step 4: x1 <= 2
            FarkasStep::add_scaled(Int::one(), 3, Int::one(), 4), // step 5: x0 + x1 + x2 <= 9
            FarkasStep::NegatedGoal, // step 6: -x0 - x1 - x2 <= -10
            FarkasStep::add_scaled(Int::one(), 5, Int::one(), 6), // step 7: 0 <= -1
        ],
    };
    assert_eq!(
        verify_linear_witness(&LinearWitness {
            problem: entail,
            cert: entail_cert,
        }),
        Ok(FarkasConclusion::EntailsGoal)
    );

    // 5. BigInt exact Gomory–Chvátal cut: (2^100)*x <= 2^100 - 1 => x <= 0; -x <= -1 => 0 <= -1.
    let big = Int::from(2).pow(100);
    let big_prob = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: big.clone(),
                }],
                bound: big.sub(&Int::one()),
            },
            LinearIneq::from_pairs(&[(0, -1)], -1),
        ],
        goal: None,
    };
    let big_cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::gomory_cut(0, big),
            FarkasStep::Premise(1),
            FarkasStep::add_scaled(Int::one(), 1, Int::one(), 2),
        ],
    };
    assert_eq!(
        verify_farkas(&big_prob, &big_cert),
        Ok(FarkasConclusion::Infeasible)
    );

    // 6. Direct contradiction premise (single-step certificate).
    let trivial = LinearProblem {
        domains: vec![],
        premises: vec![LinearIneq::from_pairs(&[], -3)],
        goal: None,
    };
    assert_eq!(
        verify_farkas(
            &trivial,
            &FarkasCert {
                steps: vec![FarkasStep::Premise(0)]
            }
        ),
        Ok(FarkasConclusion::Infeasible)
    );
}

#[test]
fn rejects_all_adversarial_mutations_and_malformed_inputs() {
    let base_prob = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Rat],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2)], 1),
            LinearIneq::from_pairs(&[(0, -2)], -1),
            LinearIneq::from_pairs(&[(1, 2)], 1),
        ],
        goal: None,
    };

    // Empty certificate.
    assert_eq!(
        verify_farkas(&base_prob, &FarkasCert { steps: vec![] }),
        Err(FarkasError::EmptyCertificate)
    );

    // Malformed premises & goals: unsorted, duplicate, zero coeff, var out of range.
    for (row, defect) in [
        (
            LinearIneq::from_pairs(&[(1, 1), (0, 1)], 0),
            RowDefect::UnsortedOrDuplicateVar { position: 1 },
        ),
        (
            LinearIneq::from_pairs(&[(0, 1), (0, 2)], 0),
            RowDefect::UnsortedOrDuplicateVar { position: 1 },
        ),
        (
            LinearIneq::from_pairs(&[(0, 0)], 0),
            RowDefect::ZeroCoefficient { position: 0 },
        ),
        (
            LinearIneq::from_pairs(&[(2, 1)], 0),
            RowDefect::VarOutOfRange { var: 2 },
        ),
    ] {
        let p_bad = LinearProblem {
            domains: vec![VarDomain::Int; 2],
            premises: vec![row.clone()],
            goal: None,
        };
        assert_eq!(
            verify_farkas(
                &p_bad,
                &FarkasCert {
                    steps: vec![FarkasStep::Premise(0)]
                }
            ),
            Err(FarkasError::MalformedPremise { index: 0, defect })
        );
        let g_bad = LinearProblem {
            domains: vec![VarDomain::Int; 2],
            premises: vec![],
            goal: Some(row),
        };
        assert_eq!(
            verify_farkas(
                &g_bad,
                &FarkasCert {
                    steps: vec![FarkasStep::NegatedGoal]
                }
            ),
            Err(FarkasError::MalformedGoal { defect })
        );
    }

    // Out-of-bounds premise index.
    assert_eq!(
        verify_farkas(
            &base_prob,
            &FarkasCert {
                steps: vec![FarkasStep::Premise(99)]
            }
        ),
        Err(FarkasError::PremiseOutOfRange {
            step: 0,
            premise: 99
        })
    );

    // Self-reference and forward-reference step indices.
    assert_eq!(
        verify_farkas(
            &base_prob,
            &FarkasCert {
                steps: vec![FarkasStep::add_scaled(Int::one(), 0, Int::one(), 0)]
            }
        ),
        Err(FarkasError::StepRefOutOfRange {
            step: 0,
            reference: 0
        })
    );
    assert_eq!(
        verify_farkas(
            &base_prob,
            &FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::add_scaled(Int::one(), 0, Int::one(), 2),
                    FarkasStep::Premise(1),
                ]
            }
        ),
        Err(FarkasError::StepRefOutOfRange {
            step: 1,
            reference: 2
        })
    );

    // Tampered multipliers: zero and negative on both w1 and w2.
    for (w1, w2) in [(0, 1), (-1, 1), (1, 0), (1, -3)] {
        assert_eq!(
            verify_farkas(
                &base_prob,
                &FarkasCert {
                    steps: vec![
                        FarkasStep::Premise(0),
                        FarkasStep::Premise(1),
                        FarkasStep::add_scaled(Int::from(w1), 0, Int::from(w2), 1),
                    ]
                }
            ),
            Err(FarkasError::NonPositiveWeight { step: 2 })
        );
    }

    // Tampered tightening divisor: zero and negative.
    for div in [0, -2] {
        assert_eq!(
            verify_farkas(
                &base_prob,
                &FarkasCert {
                    steps: vec![
                        FarkasStep::Premise(0),
                        FarkasStep::gomory_cut(0, Int::from(div)),
                    ]
                }
            ),
            Err(FarkasError::NonPositiveDivisor { step: 1 })
        );
    }

    // Forged Gomory cut on a rational-domain variable (var 1 is VarDomain::Rat).
    assert_eq!(
        verify_farkas(
            &base_prob,
            &FarkasCert {
                steps: vec![
                    FarkasStep::Premise(2),
                    FarkasStep::gomory_cut(0, Int::from(2)),
                ]
            }
        ),
        Err(FarkasError::CutOnRationalVar { step: 1, var: 1 })
    );

    // Forged Gomory cut on non-divisible integer coefficient (4x not divisible by 3).
    assert_eq!(
        verify_farkas(
            &base_prob,
            &FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::Combine(Combine {
                        w1: Int::one(),
                        r1: 0,
                        w2: Int::one(),
                        r2: 0,
                        divisor: Some(Int::from(3)),
                    }),
                ]
            }
        ),
        Err(FarkasError::CutNotDivisible { step: 1, var: 0 })
    );

    // NegatedGoal with missing goal, and with a rational-domain variable in goal.
    assert_eq!(
        verify_farkas(
            &base_prob,
            &FarkasCert {
                steps: vec![FarkasStep::NegatedGoal]
            }
        ),
        Err(FarkasError::MissingGoal { step: 0 })
    );
    let rat_goal_prob = LinearProblem {
        domains: vec![VarDomain::Rat],
        premises: vec![LinearIneq::from_pairs(&[(0, 1)], 0)],
        goal: Some(LinearIneq::from_pairs(&[(0, 1)], 0)),
    };
    assert_eq!(
        verify_farkas(
            &rat_goal_prob,
            &FarkasCert {
                steps: vec![FarkasStep::NegatedGoal]
            }
        ),
        Err(FarkasError::NonIntegerGoal { step: 0, var: 0 })
    );

    // Non-contradiction final rows: `0 <= 0`, `0 <= 5`, and non-constant `x <= -1`.
    let zero_sum = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 1)], 0),
            LinearIneq::from_pairs(&[(0, -1)], 0),
            LinearIneq::from_pairs(&[(0, 1)], -1),
            LinearIneq::from_pairs(&[], 5),
        ],
        goal: None,
    };
    assert_eq!(
        verify_farkas(
            &zero_sum,
            &FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::Premise(1),
                    FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                ]
            }
        ),
        Err(FarkasError::NotContradiction)
    );
    assert_eq!(
        verify_farkas(
            &zero_sum,
            &FarkasCert {
                steps: vec![FarkasStep::Premise(2)]
            }
        ),
        Err(FarkasError::NotContradiction)
    );
    assert_eq!(
        verify_farkas(
            &zero_sum,
            &FarkasCert {
                steps: vec![FarkasStep::Premise(3)]
            }
        ),
        Err(FarkasError::NotContradiction)
    );
}
