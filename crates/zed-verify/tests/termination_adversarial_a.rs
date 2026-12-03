#![forbid(unsafe_code)]
//! Adversarial structural, member, edge, digest, and Farkas mutation tests.

use zed_hash::Digest;
use zed_num::Int;
use zed_verify::termination::{
    build_guarded_halving_witness, build_guarded_linear_decrease_witness,
};
use zed_verify::{
    AffineMeasure, ExternalCalleeObligation, FarkasCert, FarkasStep, LexLevelSpec, LinearIneq,
    LinearObligationWitness, LinearProblem, NumericEdgeWitness, SlotNumericWitness, TermCallEdge,
    TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec,
    TerminationProofWitness, TerminationSccCert, TerminationVerifyError, VarDomain,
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

#[test]
fn adversarial_structural_member_edge_and_digest_mutations_fail_closed() {
    // 1. DigestMismatch
    let mut cert = TerminationCert::new(TerminationSccCert {
        scc_id: 20,
        members: vec![base_member("ok", 1)],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    cert.digest = Digest::ZERO;
    assert_eq!(
        verify_termination_cert(&cert),
        Err(TerminationVerifyError::DigestMismatch)
    );

    // 2. EmptyScc, InvalidMemberName (empty & dup), ZeroFrameBytes
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 21,
            members: Vec::new(),
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::EmptyScc { scc_id: 21 })
    ));
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 22,
            members: vec![base_member("", 0)],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::InvalidMemberName { .. })
    ));
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 23,
            members: vec![base_member("dup", 0), base_member("dup", 0)],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::InvalidMemberName { .. })
    ));
    let mut zf = base_member("zero_frame", 0);
    zf.own_frame_bytes = 0;
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 24,
            members: vec![zf],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::ZeroFrameBytes { member_idx: 0 })
    ));

    // 3. InvalidMemberIndex, InvalidParamIndex (src & dst), InvalidNumericDivisor
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 25,
            members: vec![base_member("f", 1)],
            call_edges: vec![TermCallEdge {
                caller: 0,
                callee: 9,
                edges: Vec::new(),
                is_tail_call: false,
                numeric_witnesses: Vec::new(),
            }],
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::InvalidMemberIndex { .. })
    ));
    for (src, dst) in [(1, 0), (0, 1)] {
        assert!(matches!(
            verify_termination_cert(&TerminationCert::new(TerminationSccCert {
                scc_id: 26,
                members: vec![base_member("f", 1)],
                call_edges: vec![TermCallEdge {
                    caller: 0,
                    callee: 0,
                    edges: vec![TermSizeEdge {
                        src_param: src,
                        dst_param: dst,
                        rel: TermSizeRel::Strict,
                        origin: TermEdgeOrigin::StructuralSubterm,
                    }],
                    is_tail_call: false,
                    numeric_witnesses: Vec::new(),
                }],
                proof: TerminationProofWitness::StructuralDescent { member_param: 0 },
                claim_preallocated: false,
                claimed_static_bytes: None,
            })),
            Err(TerminationVerifyError::InvalidParamIndex { .. })
        ));
    }
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 27,
            members: vec![base_member("f", 1)],
            call_edges: vec![TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Strict,
                    origin: TermEdgeOrigin::NumericDiv(1),
                }],
                is_tail_call: false,
                numeric_witnesses: Vec::new(),
            }],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::one(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::InvalidNumericDivisor { divisor: 1 })
    ));

    // 4. NegativeMuCallNotTotal, IndirectCallNotTotal, UnprovedExternalCallee, NotAcyclic
    let mut neg_m = base_member("neg", 0);
    neg_m.has_negative_mu_call = true;
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 28,
            members: vec![neg_m],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::NegativeMuCallNotTotal { member_idx: 0 })
    );
    let mut ind_m = base_member("ind", 0);
    ind_m.has_indirect_call = true;
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 29,
            members: vec![ind_m],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::IndirectCallNotTotal { member_idx: 0 })
    );
    let mut ext_m = base_member("ext", 0);
    ext_m.external_callees.push(ExternalCalleeObligation {
        name: "diverge".to_owned(),
        is_proved_total: false,
        static_bytes: None,
    });
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 30,
            members: vec![ext_m],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::UnprovedExternalCallee { .. })
    ));
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 31,
            members: vec![base_member("self_loop", 0)],
            call_edges: vec![TermCallEdge {
                caller: 0,
                callee: 0,
                edges: Vec::new(),
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            }],
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::NotAcyclic)
    );
}

#[test]
fn adversarial_proof_farkas_lex_and_memory_mutations_fail_closed()
-> Result<(), Box<dyn std::error::Error>> {
    // 1. MissingCallEdgesForRecursiveProof across all 4 recursive proof kinds
    for proof in [
        TerminationProofWitness::StructuralDescent { member_param: 0 },
        TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::ParamTuple {
                slots: vec![Some(0)],
            }],
        },
        TerminationProofWitness::ExplicitMeasure {
            member_measures: vec![AffineMeasure::default()],
            call_witnesses: Vec::new(),
        },
    ] {
        assert_eq!(
            verify_termination_cert(&TerminationCert::new(TerminationSccCert {
                scc_id: 40,
                members: vec![base_member("f", 1)],
                call_edges: Vec::new(),
                proof,
                claim_preallocated: false,
                claimed_static_bytes: None,
            })),
            Err(TerminationVerifyError::MissingCallEdgesForRecursiveProof)
        );
    }

    // 2. StructuralDescent invalid param & weak edge masquerading as strict
    let weak_edge = TermCallEdge {
        caller: 0,
        callee: 0,
        edges: vec![TermSizeEdge {
            src_param: 0,
            dst_param: 0,
            rel: TermSizeRel::Weak,
            origin: TermEdgeOrigin::StructuralSubterm,
        }],
        is_tail_call: true,
        numeric_witnesses: Vec::new(),
    };
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 41,
            members: vec![base_member("f", 1)],
            call_edges: vec![weak_edge.clone()],
            proof: TerminationProofWitness::StructuralDescent { member_param: 3 },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::InvalidParamIndex { .. })
    ));
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 42,
            members: vec![base_member("f", 1)],
            call_edges: vec![weak_edge],
            proof: TerminationProofWitness::StructuralDescent { member_param: 0 },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::MissingStrictStructuralEdge { .. })
    ));

    // 3. NumericDescent: invalid param, missing witness, mismatched divisor, bad lower_bound,
    //    halving floor > 1, forged Infeasible Farkas cert, broken Farkas replay
    let num_edge = |origin, nw: Option<NumericEdgeWitness>| TermCallEdge {
        caller: 0,
        callee: 0,
        edges: vec![TermSizeEdge {
            src_param: 0,
            dst_param: 0,
            rel: TermSizeRel::Strict,
            origin,
        }],
        is_tail_call: true,
        numeric_witnesses: nw
            .map(|witness| SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness,
            })
            .into_iter()
            .collect(),
    };
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 43,
            members: vec![base_member("f", 1)],
            call_edges: vec![num_edge(TermEdgeOrigin::NumericDiff, None)],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 5,
                lower_bound: Int::zero(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::InvalidParamIndex { .. })
    ));
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 44,
            members: vec![base_member("f", 1)],
            call_edges: vec![num_edge(TermEdgeOrigin::NumericDiff, None)],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::MissingNumericWitness { edge_idx: 0 })
    ));
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 45,
            members: vec![base_member("f", 1)],
            call_edges: vec![num_edge(
                TermEdgeOrigin::NumericDiv(2),
                Some(build_guarded_halving_witness(3, &Int::one(), &Int::from(2))),
            )],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::one(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::MissingNumericWitness { edge_idx: 0 })
    ));
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 46,
            members: vec![base_member("f", 1)],
            call_edges: vec![num_edge(
                TermEdgeOrigin::NumericDiff,
                Some(build_guarded_linear_decrease_witness(
                    &Int::from(-1),
                    &Int::zero(),
                    &Int::one(),
                )),
            )],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::NumericGoalMismatch { .. })
    ));
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 47,
            members: vec![base_member("f", 1)],
            call_edges: vec![num_edge(
                TermEdgeOrigin::NumericDiv(2),
                Some(build_guarded_halving_witness(2, &Int::one(), &Int::from(2))),
            )],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::from(5),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::NumericGoalMismatch { .. })
    ));
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 47,
            members: vec![base_member("f", 1)],
            call_edges: vec![num_edge(
                TermEdgeOrigin::NumericDiv(2),
                Some(build_guarded_halving_witness(2, &Int::zero(), &Int::one())),
            )],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::NumericGoalMismatch { .. })
    ));

    // Forged Farkas witness deriving Infeasible without citing NegatedGoal!
    let infeasible_floor = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![
                LinearIneq::from_pairs(&[(0, 1)], 0),
                LinearIneq::from_pairs(&[(0, -1)], -1),
            ],
            goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::Premise(1),
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    };
    let good_w = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());
    let NumericEdgeWitness::LinearDecrease { decrease, .. } = good_w else {
        return Err("expected linear witness".into());
    };
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 48,
            members: vec![base_member("f", 1)],
            call_edges: vec![num_edge(
                TermEdgeOrigin::NumericDiff,
                Some(NumericEdgeWitness::LinearDecrease {
                    lower_bound: Int::zero(),
                    floor: infeasible_floor,
                    decrease: decrease.clone(),
                }),
            )],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::NumericGoalMismatch { .. })
    ));

    // Broken Farkas cert fails with LinearReplayFailed
    let bad_floor = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[(0, 1)], 5)],
            goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
        },
        cert: FarkasCert {
            steps: vec![FarkasStep::Premise(0)],
        },
    };
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 49,
            members: vec![base_member("f", 1)],
            call_edges: vec![num_edge(
                TermEdgeOrigin::NumericDiff,
                Some(NumericEdgeWitness::LinearDecrease {
                    lower_bound: Int::zero(),
                    floor: bad_floor,
                    decrease,
                }),
            )],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::LinearReplayFailed(_))
    ));
    Ok(())
}

#[test]
fn adversarial_round2_slot_binding_and_fuel_preallocated_bypasses_fail_closed() {
    let w_dec = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());

    // 1. Out-of-range SlotNumericWitness src_param & dst_param rejected.
    for (src_param, dst_param) in [(2, 0), (0, 2)] {
        assert!(matches!(
            verify_termination_cert(&TerminationCert::new(TerminationSccCert {
                scc_id: 200,
                members: vec![base_member("f", 2)],
                call_edges: vec![TermCallEdge {
                    caller: 0,
                    callee: 0,
                    edges: vec![TermSizeEdge {
                        src_param: 0,
                        dst_param: 0,
                        rel: TermSizeRel::Strict,
                        origin: TermEdgeOrigin::NumericDiff,
                    }],
                    is_tail_call: true,
                    numeric_witnesses: vec![SlotNumericWitness {
                        src_param,
                        dst_param,
                        witness: w_dec.clone(),
                    }],
                }],
                proof: TerminationProofWitness::NumericDescent {
                    member_param: 0,
                    lower_bound: Int::zero(),
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            })),
            Err(TerminationVerifyError::InvalidParamIndex { .. })
        ));
    }

    // 2. Duplicate SlotNumericWitness for same (src_param, dst_param) rejected.
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 201,
            members: vec![base_member("f", 2)],
            call_edges: vec![TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Strict,
                    origin: TermEdgeOrigin::NumericDiff,
                }],
                is_tail_call: true,
                numeric_witnesses: vec![
                    SlotNumericWitness {
                        src_param: 0,
                        dst_param: 0,
                        witness: w_dec.clone(),
                    },
                    SlotNumericWitness {
                        src_param: 0,
                        dst_param: 0,
                        witness: w_dec.clone(),
                    },
                ],
            }],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::DuplicateNumericWitness {
            edge_idx: 0,
            src_param: 0,
            dst_param: 0,
        })
    );

    // 3. Forged wrong-slot witness: genuine witness on (0->0) CANNOT prove strict (1->1)
    //    in either NumericDescent or LexicographicRank!
    let forged_slot_edge = TermCallEdge {
        caller: 0,
        callee: 0,
        edges: vec![
            TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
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
        numeric_witnesses: vec![SlotNumericWitness {
            src_param: 0,
            dst_param: 0,
            witness: w_dec,
        }],
    };
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 202,
            members: vec![base_member("f", 2)],
            call_edges: vec![forged_slot_edge.clone()],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 1,
                lower_bound: Int::zero(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::MissingNumericWitness { edge_idx: 0 })
    );
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 203,
            members: vec![base_member("f", 2)],
            call_edges: vec![forged_slot_edge],
            proof: TerminationProofWitness::LexicographicRank {
                levels: vec![LexLevelSpec::ParamTuple {
                    slots: vec![Some(1)],
                }],
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::MissingNumericWitness { edge_idx: 0 })
    );

    // 4. FuelBounded MUST reject indirect calls & negative-Mu calls (even without @preallocated!).
    let mut fuel_ind = base_member("fuel_ind", 1);
    fuel_ind.has_indirect_call = true;
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 204,
            members: vec![fuel_ind],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::FuelBounded {
                fuel: 16,
                exhaust_atom: "fuelExhausted".to_owned(),
            },
            claim_preallocated: true,
            claimed_static_bytes: Some(32),
        })),
        Err(TerminationVerifyError::IndirectCallNotTotal { member_idx: 0 })
    );

    let mut fuel_neg = base_member("fuel_neg", 1);
    fuel_neg.has_negative_mu_call = true;
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 205,
            members: vec![fuel_neg],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::FuelBounded {
                fuel: 16,
                exhaust_atom: "fuelExhausted".to_owned(),
            },
            claim_preallocated: true,
            claimed_static_bytes: Some(32),
        })),
        Err(TerminationVerifyError::NegativeMuCallNotTotal { member_idx: 0 })
    );

    // 5. u64 static stack overflow (own_frame_bytes + ext_bytes > u64::MAX) rejected.
    let mut ovf = base_member("ovf", 1);
    ovf.own_frame_bytes = u64::MAX - 8;
    ovf.external_callees.push(ExternalCalleeObligation {
        name: "big_ext".to_owned(),
        is_proved_total: true,
        static_bytes: Some(16),
    });
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 206,
            members: vec![ovf],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: true,
            claimed_static_bytes: Some(u64::MAX),
        })),
        Err(TerminationVerifyError::StaticBytesOverflow)
    );
}
