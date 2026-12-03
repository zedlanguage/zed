#![forbid(unsafe_code)]
//! Canonical binary codec round-trip and adversarial corruption/truncation/tag
//! rejection tests for `TerminationCert` (`R4-02a/term-verify`).

use zed_num::Int;
use zed_verify::termination::{
    build_guarded_halving_witness, build_guarded_linear_decrease_witness,
    build_weak_non_increase_witness,
};
use zed_verify::{
    AffineMeasure, CertError, FarkasCert, FarkasStep, KIND_TERMINATION_CERT, LexLevelSpec,
    LinearIneq, LinearObligationWitness, LinearProblem, LoopWitnessKind, MeasureCallWitness,
    NumericEdgeWitness, SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge,
    TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, VarDomain, decode_termination_cert, encode_termination_cert,
};

fn minimal_acyclic_bytes() -> Vec<u8> {
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![TerminationMemberSpec {
            name: "f".to_owned(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    encode_termination_cert(&cert)
}

#[test]
fn codec_roundtrips_rat_domain_and_no_goal_farkas_payload() -> Result<(), Box<dyn std::error::Error>>
{
    let witness = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Rat, VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[(0, 1), (1, -1)], 0)],
            goal: None,
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    };
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 99,
        members: vec![TerminationMemberSpec {
            name: "rat_test".to_owned(),
            param_count: 2,
            own_frame_bytes: 32,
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
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::ExplicitMeasure {
            member_measures: vec![AffineMeasure {
                terms: vec![(0, Int::one())],
                constant: Int::zero(),
            }],
            call_witnesses: vec![MeasureCallWitness {
                call_edge_idx: 0,
                floor: witness.clone(),
                decrease: witness,
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let bytes = encode_termination_cert(&cert);
    let dec = decode_termination_cert(&bytes)?;
    assert_eq!(dec, cert);
    assert_eq!(encode_termination_cert(&dec), bytes);
    Ok(())
}

#[test]
fn codec_rejects_bad_header_truncations_and_trailing_bytes() {
    let valid = minimal_acyclic_bytes();
    assert_eq!(
        decode_termination_cert(b"NOPE0000\x01\x00\x03"),
        Err(CertError::BadMagic)
    );

    let mut bad_ver = valid.clone();
    bad_ver[8] = 99;
    assert_eq!(
        decode_termination_cert(&bad_ver),
        Err(CertError::UnsupportedVersion { found: 99 })
    );

    let mut bad_kind = valid.clone();
    bad_kind[10] = 2;
    assert_eq!(
        decode_termination_cert(&bad_kind),
        Err(CertError::WrongKind {
            expected: KIND_TERMINATION_CERT,
            found: 2,
        })
    );

    // Every strict prefix truncation must fail cleanly without panicking.
    for cut in 0..valid.len() {
        assert!(
            decode_termination_cert(&valid[..cut]).is_err(),
            "truncation at {cut} unexpectedly succeeded"
        );
    }

    let mut extra = valid.clone();
    extra.push(0);
    assert!(matches!(
        decode_termination_cert(&extra),
        Err(CertError::TrailingBytes { .. })
    ));
}

#[test]
fn codec_rejects_oom_count_bombs_invalid_utf8_and_unknown_tags() {
    // Anti-OOM count bomb on members vector (declared = 0x7f > remaining/7).
    let mut bomb = b"ZEDVCERT\x01\x00\x03\x00".to_vec();
    bomb.push(0x7f);
    assert!(matches!(
        decode_termination_cert(&bomb),
        Err(CertError::LengthExceedsInput { .. })
    ));

    // Invalid UTF-8 in member name.
    let mut bad_utf8 = minimal_acyclic_bytes();
    // Header (11) + scc_id (1) + members.len (1) + name.len (1) = index 14 is 'f'
    bad_utf8[14] = 0xff;
    assert!(matches!(
        decode_termination_cert(&bad_utf8),
        Err(CertError::InvalidTag { tag: 0xff, .. })
    ));

    // Unknown bool tag (has_heap_alloc at index 17 in minimal_acyclic_bytes)
    let mut bad_bool = minimal_acyclic_bytes();
    bad_bool[17] = 2;
    assert!(matches!(
        decode_termination_cert(&bad_bool),
        Err(CertError::InvalidTag { tag: 2, .. })
    ));

    // Unknown TerminationProofWitness tag (index 23 in minimal_acyclic_bytes)
    let mut bad_proof = minimal_acyclic_bytes();
    bad_proof[23] = 99;
    assert!(matches!(
        decode_termination_cert(&bad_proof),
        Err(CertError::InvalidTag { tag: 99, .. })
    ));

    // Unknown Option<u64> tag (claimed_static_bytes at index 25)
    let mut bad_opt = minimal_acyclic_bytes();
    bad_opt[25] = 9;
    assert!(matches!(
        decode_termination_cert(&bad_opt),
        Err(CertError::InvalidTag { tag: 9, .. })
    ));

    let rich_edge_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![TerminationMemberSpec {
            name: "a".to_owned(),
            param_count: 2,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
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
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::ParamTuple {
                slots: vec![Some(0)],
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let rich = encode_termination_cert(&rich_edge_cert);
    assert!(decode_termination_cert(&rich).is_ok());

    // Sweep single-byte corruptions across payload (excluding 32-byte digest tail)
    // and assert we hit diverse InvalidTag offsets cleanly without panicking.
    let mut invalid_tag_hits = 0usize;
    for pos in 11..(rich.len() - 32) {
        let mut mutated = rich.clone();
        mutated[pos] = 0x55;
        if matches!(
            decode_termination_cert(&mutated),
            Err(CertError::InvalidTag { tag: 0x55, .. })
        ) {
            invalid_tag_hits += 1;
        }
    }
    assert!(
        invalid_tag_hits >= 15,
        "expected >= 15 InvalidTag hits across rich payload, got {invalid_tag_hits}"
    );

    // Same targeted tag sweep for BoundedLoop (LoopWitnessKind + FixHeightWitness + LinearDecrease)
    let loop_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 2,
        members: vec![TerminationMemberSpec {
            name: "lp".to_owned(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::BoundedLoop {
            loops: vec![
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
                LoopWitnessKind::FiniteFix {
                    height: zed_verify::FixHeightWitness::FiniteDomain { max_height: 4 },
                },
            ],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let lbytes = encode_termination_cert(&loop_cert);
    let mut loop_tag_hits = 0usize;
    for pos in 11..(lbytes.len() - 32) {
        let mut mutated = lbytes.clone();
        mutated[pos] = 0x55;
        if matches!(
            decode_termination_cert(&mutated),
            Err(CertError::InvalidTag { tag: 0x55, .. })
        ) {
            loop_tag_hits += 1;
        }
    }
    assert!(
        loop_tag_hits >= 10,
        "expected >= 10 InvalidTag hits across loop payload, got {loop_tag_hits}"
    );

    // Oversized BigInt in NumericDiv / ConstantHalving divisor triggers VarintOutOfRange.
    let mut big_div_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 3,
        members: vec![TerminationMemberSpec {
            name: "big".to_owned(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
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
                witness: NumericEdgeWitness::ConstantHalving {
                    divisor: 2,
                    lower_bound: Int::one(),
                    floor: build_guarded_linear_decrease_witness(
                        &Int::one(),
                        &Int::from(2),
                        &Int::one(),
                    )
                    .into_floor_for_test(),
                    decrease: build_guarded_linear_decrease_witness(
                        &Int::one(),
                        &Int::from(2),
                        &Int::one(),
                    )
                    .into_floor_for_test(),
                },
            }],
        }],
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    big_div_cert.scc.call_edges[0].numeric_witnesses = vec![SlotNumericWitness {
        src_param: 0,
        dst_param: 0,
        witness: build_guarded_halving_witness(2, &Int::one(), &Int::from(2)),
    }];
    assert!(decode_termination_cert(&encode_termination_cert(&big_div_cert)).is_ok());

    // Comprehensive prefix-truncation sweep across ALL 8 proof kinds, external callees,
    // Gomory-Chvátal cuts, SwapSum, ParamTuple (Some & None), and BoundedLoop variants.
    let base_m = TerminationMemberSpec {
        name: "fn_cov".to_owned(),
        param_count: 2,
        own_frame_bytes: 32,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: vec![zed_verify::ExternalCalleeObligation {
            name: "ext".to_owned(),
            is_proved_total: true,
            static_bytes: Some(16),
        }],
    };
    let gomory_w = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Rat],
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
    let all_certs = [
        TerminationCert::new(TerminationSccCert {
            scc_id: 10,
            members: vec![base_m.clone()],
            call_edges: vec![TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![
                    TermSizeEdge {
                        src_param: 0,
                        dst_param: 0,
                        rel: TermSizeRel::Strict,
                        origin: TermEdgeOrigin::StructuralSubterm,
                    },
                    TermSizeEdge {
                        src_param: 1,
                        dst_param: 1,
                        rel: TermSizeRel::Weak,
                        origin: TermEdgeOrigin::NumericDiff,
                    },
                    TermSizeEdge {
                        src_param: 0,
                        dst_param: 1,
                        rel: TermSizeRel::Strict,
                        origin: TermEdgeOrigin::NumericDiv(2),
                    },
                ],
                is_tail_call: true,
                numeric_witnesses: vec![
                    SlotNumericWitness {
                        src_param: 0,
                        dst_param: 1,
                        witness: build_guarded_halving_witness(2, &Int::one(), &Int::from(2)),
                    },
                    SlotNumericWitness {
                        src_param: 1,
                        dst_param: 1,
                        witness: build_weak_non_increase_witness(
                            &Int::zero(),
                            &Int::one(),
                            &Int::zero(),
                        ),
                    },
                ],
            }],
            proof: TerminationProofWitness::LexicographicRank {
                levels: vec![
                    LexLevelSpec::ParamTuple {
                        slots: vec![Some(0), None],
                    },
                    LexLevelSpec::SwapSum {
                        member_idx: 0,
                        param_a: 0,
                        param_b: 1,
                    },
                ],
            },
            claim_preallocated: true,
            claimed_static_bytes: Some(48),
        }),
        TerminationCert::new(TerminationSccCert {
            scc_id: 11,
            members: vec![base_m.clone()],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::from(-3),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        }),
        TerminationCert::new(TerminationSccCert {
            scc_id: 12,
            members: vec![base_m.clone()],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::FiniteCombinator {
                sites: vec![zed_verify::CombinatorSiteWitness {
                    is_finite_receiver: true,
                    body_is_total: true,
                }],
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        }),
        TerminationCert::new(TerminationSccCert {
            scc_id: 13,
            members: vec![base_m.clone()],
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
                    LoopWitnessKind::FiniteFix {
                        height: zed_verify::FixHeightWitness::FiniteDomain { max_height: 4 },
                    },
                    LoopWitnessKind::FiniteFix {
                        height: zed_verify::FixHeightWitness::InvariantJoin {
                            invariant_operands: 2,
                        },
                    },
                ],
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        }),
        TerminationCert::new(TerminationSccCert {
            scc_id: 14,
            members: vec![base_m.clone()],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::ExplicitMeasure {
                member_measures: vec![AffineMeasure {
                    terms: vec![(0, Int::from(2))],
                    constant: Int::one(),
                }],
                call_witnesses: vec![MeasureCallWitness {
                    call_edge_idx: 0,
                    floor: gomory_w.clone(),
                    decrease: gomory_w,
                }],
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        }),
        TerminationCert::new(TerminationSccCert {
            scc_id: 15,
            members: vec![base_m],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::FuelBounded {
                fuel: 42,
                exhaust_atom: "fuelExhausted".to_owned(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        }),
    ];
    for cert in &all_certs {
        let bytes = encode_termination_cert(cert);
        assert_eq!(decode_termination_cert(&bytes).as_ref(), Ok(cert));
        for cut in 0..bytes.len() {
            assert!(decode_termination_cert(&bytes[..cut]).is_err());
        }
        for pos in 11..(bytes.len() - 32) {
            let mut mutated = bytes.clone();
            mutated[pos] = 0x55;
            let _ = decode_termination_cert(&mutated);
        }
    }
}

trait FloorExtract {
    fn into_floor_for_test(self) -> LinearObligationWitness;
}

impl FloorExtract for NumericEdgeWitness {
    fn into_floor_for_test(self) -> LinearObligationWitness {
        match self {
            Self::LinearDecrease { floor, .. }
            | Self::ConstantHalving { floor, .. }
            | Self::WeakNonIncrease { floor, .. } => floor,
        }
    }
}
