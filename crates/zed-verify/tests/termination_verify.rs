#![forbid(unsafe_code)]
//! Comprehensive verification & adversarial mutation test suite for
//! `zed_verify::termination` (`design/05-02 §4.1–§4.4`, `R4-02a/term-verify`).

use zed_num::Int;
use zed_verify::termination::{
    build_guarded_halving_witness, build_guarded_linear_decrease_witness,
    build_weak_non_increase_witness,
};
use zed_verify::{
    AffineMeasure, CombinatorSiteWitness, ExternalCalleeObligation, FarkasCert, FarkasStep,
    FixHeightWitness, Grade, LexLevelSpec, LinearIneq, LinearObligationWitness, LinearProblem,
    LoopWitnessKind, MeasureCallWitness, SlotNumericWitness, TermCallEdge, TermEdgeOrigin,
    TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, VarDomain, decode_termination_cert, encode_termination_cert,
    verify_termination_cert,
};

fn base_member(name: &str, param_count: u32) -> TerminationMemberSpec {
    TerminationMemberSpec {
        name: name.to_owned(),
        param_count,
        own_frame_bytes: 32,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: Vec::new(),
    }
}

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn roundtrip_and_verify(
    scc: TerminationSccCert,
) -> Result<zed_verify::VerifiedTerminationReport, Box<dyn std::error::Error>> {
    let cert = TerminationCert::new(scc);
    assert!(cert.verify_digest());
    let bytes = encode_termination_cert(&cert);
    let decoded = decode_termination_cert(&bytes)?;
    assert_eq!(decoded, cert);
    assert_eq!(encode_termination_cert(&decoded), bytes);
    Ok(verify_termination_cert(&decoded)?)
}

#[test]
fn positive_acyclic_and_preallocated_static_bytes() -> TestRes {
    let mut m = base_member("add_fast", 2);
    m.own_frame_bytes = 48;
    m.external_callees.push(ExternalCalleeObligation {
        name: "helper".to_owned(),
        is_proved_total: true,
        static_bytes: Some(64),
    });
    let rep = roundtrip_and_verify(TerminationSccCert {
        scc_id: 1,
        members: vec![m],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: true,
        claimed_static_bytes: Some(112),
    })?;
    assert_eq!(rep.grade, Grade::Proved);
    assert!(rep.verified_always_ends);
    assert!(rep.verified_preallocated);
    assert_eq!(rep.verified_static_bytes, Some(112));
    Ok(())
}

#[test]
fn positive_structural_and_numeric_descent_linear_and_halving() -> TestRes {
    // Structural tail recursion with @preallocated.
    let rep_struct = roundtrip_and_verify(TerminationSccCert {
        scc_id: 2,
        members: vec![base_member("list_len", 2)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::StructuralSubterm,
            }],
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::StructuralDescent { member_param: 0 },
        claim_preallocated: true,
        claimed_static_bytes: None,
    })?;
    assert!(rep_struct.verified_always_ends);
    assert!(rep_struct.verified_preallocated);
    assert_eq!(rep_struct.verified_static_bytes, Some(32));

    // Numeric linear decrease with negative lower bound -5 (guard >= -4) and step 2.
    let lb = Int::from(-5);
    let rep_num = roundtrip_and_verify(TerminationSccCert {
        scc_id: 3,
        members: vec![base_member("countdown_neg", 1)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiff,
            }],
            is_tail_call: false,
            numeric_witnesses: vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: build_guarded_linear_decrease_witness(&lb, &Int::from(-4), &Int::from(2)),
            }],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: lb,
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    })?;
    assert!(rep_num.verified_always_ends);
    assert!(!rep_num.verified_preallocated);

    // Numeric constant halving (divisor = 2, floor = 1, guard >= 2).
    let rep_half = roundtrip_and_verify(TerminationSccCert {
        scc_id: 4,
        members: vec![base_member("log2_rec", 1)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiv(2),
            }],
            is_tail_call: true,
            numeric_witnesses: vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: build_guarded_halving_witness(2, &Int::one(), &Int::from(2)),
            }],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::one(),
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    })?;
    assert!(rep_half.verified_always_ends);
    assert!(rep_half.verified_preallocated);
    Ok(())
}

#[test]
fn positive_combinators_loops_and_fuel() -> TestRes {
    let rep_comb = roundtrip_and_verify(TerminationSccCert {
        scc_id: 5,
        members: vec![base_member("map_sum", 1)],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::FiniteCombinator {
            sites: vec![CombinatorSiteWitness {
                is_finite_receiver: true,
                body_is_total: true,
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    })?;
    assert!(rep_comb.verified_always_ends);

    let rep_loop = roundtrip_and_verify(TerminationSccCert {
        scc_id: 6,
        members: vec![base_member("all_loops", 2)],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::BoundedLoop {
            loops: vec![
                LoopWitnessKind::FiniteFor {
                    domain_is_finite: true,
                },
                LoopWitnessKind::NumericVariant {
                    initialized: true,
                    not_shadowed: true,
                    floor_bound: Int::zero(),
                    witness: Box::new(build_guarded_linear_decrease_witness(
                        &Int::zero(),
                        &Int::one(),
                        &Int::one(),
                    )),
                },
                LoopWitnessKind::NumericVariant {
                    initialized: true,
                    not_shadowed: true,
                    floor_bound: Int::one(),
                    witness: Box::new(build_guarded_halving_witness(2, &Int::one(), &Int::from(2))),
                },
                LoopWitnessKind::FiniteFix {
                    height: FixHeightWitness::FiniteDomain { max_height: 8 },
                },
                LoopWitnessKind::FiniteFix {
                    height: FixHeightWitness::InvariantJoin {
                        invariant_operands: 3,
                    },
                },
            ],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    })?;
    assert!(rep_loop.verified_always_ends);

    // Clean FuelBounded (no uninstrumented negative-Mu/indirect/external calls)
    // verifies with Grade::Checked (verified_always_ends == false).
    let rep_fuel = roundtrip_and_verify(TerminationSccCert {
        scc_id: 7,
        members: vec![base_member("driver_fuel", 1)],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::FuelBounded {
            fuel: 100,
            exhaust_atom: "fuelExhausted".to_owned(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    })?;
    assert_eq!(rep_fuel.grade, Grade::Checked);
    assert!(!rep_fuel.verified_always_ends);
    assert!(!rep_fuel.verified_preallocated);

    // Clean FuelBounded (no indirect/negative-Mu/heap calls) CAN verify @preallocated.
    let rep_fuel_pre = roundtrip_and_verify(TerminationSccCert {
        scc_id: 17,
        members: vec![base_member("driver_fuel_pre", 1)],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::FuelBounded {
            fuel: 16,
            exhaust_atom: "fuelExhausted".to_owned(),
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    })?;
    assert_eq!(rep_fuel_pre.grade, Grade::Checked);
    assert!(rep_fuel_pre.verified_preallocated);
    Ok(())
}

#[test]
fn positive_lexicographic_ackermann_mutual_and_swapsum() -> TestRes {
    // 1. Ackermann ack(m, n): call1 (m-1, 1), call2 (m, n-1)
    let w_dec = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());
    let w_weak = build_weak_non_increase_witness(&Int::zero(), &Int::one(), &Int::zero());
    let rep_ack = roundtrip_and_verify(TerminationSccCert {
        scc_id: 8,
        members: vec![base_member("ack", 2)],
        call_edges: vec![
            TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Strict,
                    origin: TermEdgeOrigin::NumericDiff,
                }],
                is_tail_call: false,
                numeric_witnesses: vec![SlotNumericWitness {
                    src_param: 0,
                    dst_param: 0,
                    witness: w_dec.clone(),
                }],
            },
            TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![
                    TermSizeEdge {
                        src_param: 0,
                        dst_param: 0,
                        rel: TermSizeRel::Weak,
                        origin: TermEdgeOrigin::NumericDiff,
                    },
                    TermSizeEdge {
                        src_param: 1,
                        dst_param: 1,
                        rel: TermSizeRel::Strict,
                        origin: TermEdgeOrigin::NumericDiff,
                    },
                ],
                is_tail_call: false,
                numeric_witnesses: vec![
                    SlotNumericWitness {
                        src_param: 0,
                        dst_param: 0,
                        witness: w_weak.clone(),
                    },
                    SlotNumericWitness {
                        src_param: 1,
                        dst_param: 1,
                        witness: w_dec.clone(),
                    },
                ],
            },
        ],
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![
                LexLevelSpec::ParamTuple {
                    slots: vec![Some(0)],
                },
                LexLevelSpec::ParamTuple {
                    slots: vec![Some(1)],
                },
            ],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    })?;
    assert!(rep_ack.verified_always_ends);

    // 2. Mutual 3-member SCC where member 2 is eliminated on level 0 (arity 0 on level 1: None)
    // and level 1 uses halving numeric witness.
    let rep_mut = roundtrip_and_verify(TerminationSccCert {
        scc_id: 9,
        members: vec![
            base_member("even_a", 2),
            base_member("odd_b", 2),
            base_member("entry_c", 1),
        ],
        call_edges: vec![
            TermCallEdge {
                caller: 0,
                callee: 1,
                edges: vec![
                    TermSizeEdge {
                        src_param: 0,
                        dst_param: 0,
                        rel: TermSizeRel::Weak,
                        origin: TermEdgeOrigin::StructuralSubterm,
                    },
                    TermSizeEdge {
                        src_param: 1,
                        dst_param: 1,
                        rel: TermSizeRel::Strict,
                        origin: TermEdgeOrigin::NumericDiv(2),
                    },
                ],
                is_tail_call: true,
                numeric_witnesses: vec![SlotNumericWitness {
                    src_param: 1,
                    dst_param: 1,
                    witness: build_guarded_halving_witness(2, &Int::one(), &Int::from(2)),
                }],
            },
            TermCallEdge {
                caller: 1,
                callee: 0,
                edges: vec![
                    TermSizeEdge {
                        src_param: 0,
                        dst_param: 0,
                        rel: TermSizeRel::Weak,
                        origin: TermEdgeOrigin::StructuralSubterm,
                    },
                    TermSizeEdge {
                        src_param: 1,
                        dst_param: 1,
                        rel: TermSizeRel::Weak,
                        origin: TermEdgeOrigin::NumericDiff,
                    },
                ],
                is_tail_call: true,
                numeric_witnesses: vec![SlotNumericWitness {
                    src_param: 1,
                    dst_param: 1,
                    witness: build_weak_non_increase_witness(
                        &Int::one(),
                        &Int::from(2),
                        &Int::zero(),
                    ),
                }],
            },
            TermCallEdge {
                caller: 1,
                callee: 2,
                edges: vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Strict,
                    origin: TermEdgeOrigin::StructuralSubterm,
                }],
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            },
            TermCallEdge {
                caller: 2,
                callee: 0,
                edges: vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Weak,
                    origin: TermEdgeOrigin::StructuralSubterm,
                }],
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            },
        ],
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![
                LexLevelSpec::ParamTuple {
                    slots: vec![Some(0), Some(0), Some(0)],
                },
                LexLevelSpec::ParamTuple {
                    slots: vec![Some(1), Some(1), None],
                },
                // Redundant extra level after cycles already eliminated exercises early exit!
                LexLevelSpec::ParamTuple {
                    slots: vec![Some(0), Some(0), None],
                },
            ],
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    })?;
    assert!(rep_mut.verified_always_ends);
    assert!(rep_mut.verified_preallocated);

    // 3. SwapSum: f(a, b) -> f(b, a - 1) and f(a, b) -> f(a, b - 1) (plus structural stay/swap).
    let rep_swap = roundtrip_and_verify(TerminationSccCert {
        scc_id: 10,
        members: vec![base_member("swap_rec", 2)],
        call_edges: vec![
            TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![
                    TermSizeEdge {
                        src_param: 0,
                        dst_param: 1,
                        rel: TermSizeRel::Strict,
                        origin: TermEdgeOrigin::NumericDiff,
                    },
                    TermSizeEdge {
                        src_param: 1,
                        dst_param: 0,
                        rel: TermSizeRel::Weak,
                        origin: TermEdgeOrigin::NumericDiff,
                    },
                ],
                is_tail_call: true,
                numeric_witnesses: vec![
                    SlotNumericWitness {
                        src_param: 0,
                        dst_param: 1,
                        witness: w_dec.clone(),
                    },
                    SlotNumericWitness {
                        src_param: 1,
                        dst_param: 0,
                        witness: w_weak.clone(),
                    },
                ],
            },
            TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![
                    TermSizeEdge {
                        src_param: 0,
                        dst_param: 0,
                        rel: TermSizeRel::Weak,
                        origin: TermEdgeOrigin::NumericDiff,
                    },
                    TermSizeEdge {
                        src_param: 1,
                        dst_param: 1,
                        rel: TermSizeRel::Strict,
                        origin: TermEdgeOrigin::NumericDiff,
                    },
                ],
                is_tail_call: true,
                numeric_witnesses: vec![
                    SlotNumericWitness {
                        src_param: 0,
                        dst_param: 0,
                        witness: w_weak,
                    },
                    SlotNumericWitness {
                        src_param: 1,
                        dst_param: 1,
                        witness: w_dec,
                    },
                ],
            },
        ],
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::SwapSum {
                member_idx: 0,
                param_a: 0,
                param_b: 1,
            }],
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    })?;
    assert!(rep_swap.verified_always_ends);
    Ok(())
}

#[test]
fn positive_explicit_measure_mutual_scc_with_gomory_cut() -> TestRes {
    let m_f = AffineMeasure {
        terms: vec![(0, Int::from(2))],
        constant: Int::zero(),
    };
    let m_g = AffineMeasure {
        terms: vec![(0, Int::from(2))],
        constant: Int::one(),
    };
    let floor_f = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[(0, -1)], -1)],
            goal: Some(LinearIneq::from_pairs(&[(0, -2)], 0)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::from(2), 0, Int::one(), 1),
            ],
        },
    };
    // f(x) -> g(x - 1): y = x - 1 gives -x + y <= -1 and x - y <= 1.
    // Goal: (2y + 1) - 2x <= -1 => -2x + 2y <= -2.
    let dec_fg = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Int],
            premises: vec![
                LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
                LinearIneq::from_pairs(&[(0, 1), (1, -1)], 1),
            ],
            goal: Some(LinearIneq::from_pairs(&[(0, -2), (1, 2)], -2)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::from(2), 0, Int::one(), 1),
            ],
        },
    };

    // Non-trivial Gomory-Chvátal cut witness for g's floor: 2*m + 1 >= 0 => -2*m <= 1
    // Premise -4*m <= 3 => cut /2 => -2*m <= 1!
    let floor_g = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[(0, -4)], 3)],
            goal: Some(LinearIneq::from_pairs(&[(0, -2)], 1)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::gomory_cut(0, Int::from(2)),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 1, Int::one(), 2),
            ],
        },
    };
    // g(x) -> f(x): y = x gives -x + y <= 0 and x - y <= 0.
    // Goal: 2y - (2x + 1) <= -1 => -2x + 2y <= 0.
    let dec_gf = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Int],
            premises: vec![
                LinearIneq::from_pairs(&[(0, -1), (1, 1)], 0),
                LinearIneq::from_pairs(&[(0, 1), (1, -1)], 0),
            ],
            goal: Some(LinearIneq::from_pairs(&[(0, -2), (1, 2)], 0)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::from(2), 0, Int::one(), 1),
            ],
        },
    };

    let rep = roundtrip_and_verify(TerminationSccCert {
        scc_id: 11,
        members: vec![base_member("f_even", 1), base_member("g_odd", 1)],
        call_edges: vec![
            TermCallEdge {
                caller: 0,
                callee: 1,
                edges: Vec::new(),
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            },
            TermCallEdge {
                caller: 1,
                callee: 0,
                edges: Vec::new(),
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            },
        ],
        proof: TerminationProofWitness::ExplicitMeasure {
            member_measures: vec![m_f, m_g],
            call_witnesses: vec![
                MeasureCallWitness {
                    call_edge_idx: 0,
                    floor: floor_f,
                    decrease: dec_fg,
                },
                MeasureCallWitness {
                    call_edge_idx: 1,
                    floor: floor_g,
                    decrease: dec_gf,
                },
            ],
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    })?;
    assert!(rep.verified_always_ends);
    assert!(rep.verified_preallocated);
    Ok(())
}
