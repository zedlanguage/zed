#![forbid(unsafe_code)]
//! Adversarial combinator, loop, BKN07 lex, SwapSum, measure, fuel, and memory tests.

use zed_num::Int;
use zed_verify::termination::{
    build_guarded_halving_witness, build_guarded_linear_decrease_witness,
    build_weak_non_increase_witness,
};
use zed_verify::{
    AffineMeasure, CombinatorSiteWitness, ExternalCalleeObligation, FixHeightWitness, LexLevelSpec,
    LoopWitnessKind, MeasureCallWitness, NumericEdgeWitness, SlotNumericWitness, TermCallEdge,
    TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec,
    TerminationProofWitness, TerminationSccCert, TerminationVerifyError, decode_termination_cert,
    encode_termination_cert, verify_termination_cert,
};

fn size_edge(
    src_param: u32,
    dst_param: u32,
    rel: TermSizeRel,
    origin: TermEdgeOrigin,
) -> TermSizeEdge {
    TermSizeEdge {
        src_param,
        dst_param,
        rel,
        origin,
    }
}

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

fn assert_err_prefix(scc: TerminationSccCert, expected: &str) -> Result<(), String> {
    match verify_termination_cert(&TerminationCert::new(scc)) {
        Err(err) => {
            assert!(
                format!("{err:?}").starts_with(expected),
                "{err:?} vs {expected}"
            );
            Ok(())
        }
        Ok(rep) => Err(format!("expected {expected}, got Ok({rep:?})")),
    }
}

#[test]
fn adversarial_combinator_loop_lex_measure_fuel_and_memory_errors()
-> Result<(), Box<dyn std::error::Error>> {
    // Combinators & loops
    for (proof, check) in [
        (
            TerminationProofWitness::FiniteCombinator { sites: Vec::new() },
            "EmptyCombinatorSites",
        ),
        (
            TerminationProofWitness::FiniteCombinator {
                sites: vec![CombinatorSiteWitness {
                    is_finite_receiver: false,
                    body_is_total: true,
                }],
            },
            "NonFiniteCombinator",
        ),
        (
            TerminationProofWitness::FiniteCombinator {
                sites: vec![CombinatorSiteWitness {
                    is_finite_receiver: true,
                    body_is_total: false,
                }],
            },
            "NonTotalCombinatorBody",
        ),
        (
            TerminationProofWitness::BoundedLoop { loops: Vec::new() },
            "EmptyLoopObligations",
        ),
        (
            TerminationProofWitness::BoundedLoop {
                loops: vec![LoopWitnessKind::FiniteFor {
                    domain_is_finite: false,
                }],
            },
            "NonFiniteForDomain",
        ),
        (
            TerminationProofWitness::BoundedLoop {
                loops: vec![LoopWitnessKind::NumericVariant {
                    initialized: false,
                    not_shadowed: true,
                    floor_bound: Int::zero(),
                    witness: Box::new(build_guarded_linear_decrease_witness(
                        &Int::zero(),
                        &Int::one(),
                        &Int::one(),
                    )),
                }],
            },
            "ShadowedOrUninitializedLoopVariant",
        ),
        (
            TerminationProofWitness::BoundedLoop {
                loops: vec![LoopWitnessKind::NumericVariant {
                    initialized: true,
                    not_shadowed: true,
                    floor_bound: Int::one(),
                    witness: Box::new(build_guarded_halving_witness(1, &Int::one(), &Int::from(2))),
                }],
            },
            "InvalidNumericDivisor",
        ),
        (
            TerminationProofWitness::BoundedLoop {
                loops: vec![LoopWitnessKind::FiniteFix {
                    height: FixHeightWitness::FiniteDomain { max_height: 0 },
                }],
            },
            "NonFiniteFixHeight",
        ),
        (
            TerminationProofWitness::BoundedLoop {
                loops: vec![LoopWitnessKind::FiniteFix {
                    height: FixHeightWitness::InvariantJoin {
                        invariant_operands: 0,
                    },
                }],
            },
            "NonFiniteFixHeight",
        ),
        (
            TerminationProofWitness::FuelBounded {
                fuel: 0,
                exhaust_atom: "fuelExhausted".to_owned(),
            },
            "ZeroFuelBound",
        ),
        (
            TerminationProofWitness::FuelBounded {
                fuel: 10,
                exhaust_atom: String::new(),
            },
            "EmptyExhaustAtom",
        ),
    ] {
        assert_err_prefix(
            TerminationSccCert {
                scc_id: 50,
                members: vec![base_member("f", 1)],
                call_edges: Vec::new(),
                proof,
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            check,
        )?;
    }

    // Lex errors: EmptyLexLevels, ArityMismatch, InvalidParam, None-on-active, unranked,
    // numeric-without-witness, LexNoProgress, LexCycleSurvives, InvalidSwapSum, SwapSum-bad-member,
    // SwapSum-non-self, SwapSum-unranked, SwapSum-numeric-without-witness.
    let self_weak = TermCallEdge {
        caller: 0,
        callee: 0,
        edges: vec![TermSizeEdge {
            src_param: 0,
            dst_param: 0,
            rel: TermSizeRel::Weak,
            origin: TermEdgeOrigin::NumericDiff,
        }],
        is_tail_call: true,
        numeric_witnesses: vec![SlotNumericWitness {
            src_param: 0,
            dst_param: 0,
            witness: build_weak_non_increase_witness(&Int::zero(), &Int::one(), &Int::zero()),
        }],
    };
    let lex_cases: Vec<(TerminationSccCert, &str)> = vec![
        (
            TerminationSccCert {
                scc_id: 60,
                members: vec![base_member("f", 2)],
                call_edges: vec![self_weak.clone()],
                proof: TerminationProofWitness::LexicographicRank { levels: Vec::new() },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "EmptyLexLevels",
        ),
        (
            TerminationSccCert {
                scc_id: 61,
                members: vec![base_member("f", 2)],
                call_edges: vec![self_weak.clone()],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::ParamTuple {
                        slots: vec![Some(0), Some(1)],
                    }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "LexLevelArityMismatch",
        ),
        (
            TerminationSccCert {
                scc_id: 62,
                members: vec![base_member("f", 2)],
                call_edges: vec![self_weak.clone()],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::ParamTuple {
                        slots: vec![Some(5)],
                    }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "InvalidParamIndex",
        ),
        (
            TerminationSccCert {
                scc_id: 63,
                members: vec![base_member("f", 2)],
                call_edges: vec![self_weak.clone()],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::ParamTuple { slots: vec![None] }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "LexUnrankedEdge",
        ),
        (
            TerminationSccCert {
                scc_id: 64,
                members: vec![base_member("f", 2)],
                call_edges: vec![self_weak.clone()],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::ParamTuple {
                        slots: vec![Some(1)],
                    }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "LexUnrankedEdge",
        ),
        (
            TerminationSccCert {
                scc_id: 65,
                members: vec![base_member("f", 2)],
                call_edges: vec![self_weak],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::ParamTuple {
                        slots: vec![Some(0)],
                    }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "LexNoProgress",
        ),
        (
            TerminationSccCert {
                scc_id: 66,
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
                    numeric_witnesses: Vec::new(),
                }],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::ParamTuple {
                        slots: vec![Some(0)],
                    }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "MissingNumericWitness",
        ),
        (
            TerminationSccCert {
                scc_id: 67,
                members: vec![base_member("f", 2)],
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
                        witness: build_guarded_halving_witness(3, &Int::one(), &Int::from(2)),
                    }],
                }],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::ParamTuple {
                        slots: vec![Some(0)],
                    }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "MissingNumericWitness",
        ),
        (
            TerminationSccCert {
                scc_id: 68,
                members: vec![base_member("f", 2)],
                call_edges: vec![
                    TermCallEdge {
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
                    },
                    TermCallEdge {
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
                    },
                ],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::ParamTuple {
                        slots: vec![Some(0)],
                    }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "LexCycleSurvives",
        ),
        (
            TerminationSccCert {
                scc_id: 69,
                members: vec![base_member("f", 2)],
                call_edges: vec![TermCallEdge {
                    caller: 0,
                    callee: 0,
                    edges: Vec::new(),
                    is_tail_call: true,
                    numeric_witnesses: Vec::new(),
                }],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::SwapSum {
                        member_idx: 2,
                        param_a: 0,
                        param_b: 1,
                    }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "InvalidMemberIndex",
        ),
        (
            TerminationSccCert {
                scc_id: 70,
                members: vec![base_member("f", 2)],
                call_edges: vec![TermCallEdge {
                    caller: 0,
                    callee: 0,
                    edges: Vec::new(),
                    is_tail_call: true,
                    numeric_witnesses: Vec::new(),
                }],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::SwapSum {
                        member_idx: 0,
                        param_a: 0,
                        param_b: 0,
                    }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "InvalidSwapSum",
        ),
        (
            TerminationSccCert {
                scc_id: 71,
                members: vec![base_member("f", 2), base_member("g", 2)],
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
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::SwapSum {
                        member_idx: 0,
                        param_a: 0,
                        param_b: 1,
                    }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "LexUnrankedEdge",
        ),
        (
            TerminationSccCert {
                scc_id: 72,
                members: vec![base_member("f", 2)],
                call_edges: vec![TermCallEdge {
                    caller: 0,
                    callee: 0,
                    edges: Vec::new(),
                    is_tail_call: true,
                    numeric_witnesses: Vec::new(),
                }],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::SwapSum {
                        member_idx: 0,
                        param_a: 0,
                        param_b: 1,
                    }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            "LexUnrankedEdge",
        ),
    ];
    for (scc, expected) in lex_cases {
        assert_err_prefix(scc, expected)?;
    }

    // ExplicitMeasure errors
    let m_ok = AffineMeasure {
        terms: vec![(0, Int::one())],
        constant: Int::zero(),
    };
    let edge0 = TermCallEdge {
        caller: 0,
        callee: 0,
        edges: Vec::new(),
        is_tail_call: true,
        numeric_witnesses: Vec::new(),
    };
    let NumericEdgeWitness::LinearDecrease {
        floor: m_floor,
        decrease: m_dec,
        ..
    } = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one())
    else {
        return Err("expected linear decrease witness".into());
    };
    let meas_cases: Vec<(TerminationProofWitness, &str)> = vec![
        (
            TerminationProofWitness::ExplicitMeasure {
                member_measures: Vec::new(),
                call_witnesses: Vec::new(),
            },
            "MeasureCountMismatch",
        ),
        (
            TerminationProofWitness::ExplicitMeasure {
                member_measures: vec![AffineMeasure {
                    terms: vec![(2, Int::one())],
                    constant: Int::zero(),
                }],
                call_witnesses: Vec::new(),
            },
            "MalformedAffineMeasure",
        ),
        (
            TerminationProofWitness::ExplicitMeasure {
                member_measures: vec![AffineMeasure {
                    terms: vec![(0, Int::one()), (0, Int::one())],
                    constant: Int::zero(),
                }],
                call_witnesses: Vec::new(),
            },
            "MalformedAffineMeasure",
        ),
        (
            TerminationProofWitness::ExplicitMeasure {
                member_measures: vec![AffineMeasure {
                    terms: vec![(0, Int::zero())],
                    constant: Int::zero(),
                }],
                call_witnesses: Vec::new(),
            },
            "MalformedAffineMeasure",
        ),
        (
            TerminationProofWitness::ExplicitMeasure {
                member_measures: vec![m_ok.clone()],
                call_witnesses: Vec::new(),
            },
            "MissingMeasureWitness",
        ),
        (
            TerminationProofWitness::ExplicitMeasure {
                member_measures: vec![m_ok.clone()],
                call_witnesses: vec![
                    MeasureCallWitness {
                        call_edge_idx: 0,
                        floor: m_floor.clone(),
                        decrease: m_dec.clone(),
                    },
                    MeasureCallWitness {
                        call_edge_idx: 0,
                        floor: m_floor,
                        decrease: m_dec,
                    },
                ],
            },
            "MissingMeasureWitness",
        ),
    ];
    for (proof, expected) in meas_cases {
        assert_err_prefix(
            TerminationSccCert {
                scc_id: 75,
                members: vec![base_member("f", 1)],
                call_edges: vec![edge0.clone()],
                proof,
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            expected,
        )?;
    }

    // Whole-SCC @preallocated / StaticBytes errors
    let mut heap_m = base_member("heap", 1);
    heap_m.has_heap_alloc = true;
    let mut comb_m = base_member("comb", 1);
    comb_m.has_combinator_alloc = true;
    let mut ext_unb = base_member("ext_unb", 1);
    ext_unb.external_callees.push(ExternalCalleeObligation {
        name: "alloc_callee".to_owned(),
        is_proved_total: true,
        static_bytes: None,
    });
    for (scc, expected) in [
        (
            TerminationSccCert {
                scc_id: 80,
                members: vec![heap_m],
                call_edges: Vec::new(),
                proof: TerminationProofWitness::Acyclic,
                claim_preallocated: true,
                claimed_static_bytes: Some(32),
            },
            "PreallocatedHeapAlloc",
        ),
        (
            TerminationSccCert {
                scc_id: 81,
                members: vec![comb_m],
                call_edges: Vec::new(),
                proof: TerminationProofWitness::Acyclic,
                claim_preallocated: true,
                claimed_static_bytes: Some(32),
            },
            "PreallocatedCombinatorAlloc",
        ),
        (
            TerminationSccCert {
                scc_id: 82,
                members: vec![base_member("non_tail", 1)],
                call_edges: vec![TermCallEdge {
                    caller: 0,
                    callee: 0,
                    edges: vec![TermSizeEdge {
                        src_param: 0,
                        dst_param: 0,
                        rel: TermSizeRel::Strict,
                        origin: TermEdgeOrigin::StructuralSubterm,
                    }],
                    is_tail_call: false,
                    numeric_witnesses: Vec::new(),
                }],
                proof: TerminationProofWitness::StructuralDescent { member_param: 0 },
                claim_preallocated: true,
                claimed_static_bytes: Some(32),
            },
            "PreallocatedNonTailCall",
        ),
        (
            TerminationSccCert {
                scc_id: 83,
                members: vec![ext_unb],
                call_edges: Vec::new(),
                proof: TerminationProofWitness::Acyclic,
                claim_preallocated: true,
                claimed_static_bytes: Some(32),
            },
            "PreallocatedUnboundedCallee",
        ),
        (
            TerminationSccCert {
                scc_id: 84,
                members: vec![base_member("under", 1)],
                call_edges: Vec::new(),
                proof: TerminationProofWitness::Acyclic,
                claim_preallocated: true,
                claimed_static_bytes: Some(16),
            },
            "StaticBytesUnderclaimed",
        ),
    ] {
        assert_err_prefix(scc, expected)?;
    }

    // Ensure TerminationVerifyError::Codec wraps CertError cleanly.
    let Err(codec_err) = decode_termination_cert(b"BAD") else {
        return Err("expected codec error on BAD".into());
    };
    let err: TerminationVerifyError = codec_err.into();
    assert!(matches!(err, TerminationVerifyError::Codec(_)));

    // SwapSum: pure structural stay-strict + swap-weak, AND pure numeric halving swap-strict!
    let rep_swap_struct = roundtrip_and_verify(TerminationSccCert {
        scc_id: 90,
        members: vec![base_member("swap_struct", 2)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![
                size_edge(0, 0, TermSizeRel::Strict, TermEdgeOrigin::StructuralSubterm),
                size_edge(1, 1, TermSizeRel::Weak, TermEdgeOrigin::StructuralSubterm),
                size_edge(0, 1, TermSizeRel::Weak, TermEdgeOrigin::StructuralSubterm),
                size_edge(1, 0, TermSizeRel::Weak, TermEdgeOrigin::StructuralSubterm),
            ],
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::SwapSum {
                member_idx: 0,
                param_a: 0,
                param_b: 1,
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    })?;
    assert!(rep_swap_struct.verified_always_ends);

    let rep_swap_num = roundtrip_and_verify(TerminationSccCert {
        scc_id: 900,
        members: vec![base_member("swap_num", 2)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![
                size_edge(0, 0, TermSizeRel::Weak, TermEdgeOrigin::NumericDiff),
                size_edge(1, 1, TermSizeRel::Weak, TermEdgeOrigin::NumericDiff),
                size_edge(0, 1, TermSizeRel::Weak, TermEdgeOrigin::NumericDiff),
                size_edge(1, 0, TermSizeRel::Strict, TermEdgeOrigin::NumericDiv(2)),
            ],
            is_tail_call: true,
            numeric_witnesses: vec![
                SlotNumericWitness {
                    src_param: 0,
                    dst_param: 1,
                    witness: build_weak_non_increase_witness(
                        &Int::one(),
                        &Int::from(2),
                        &Int::zero(),
                    ),
                },
                SlotNumericWitness {
                    src_param: 1,
                    dst_param: 0,
                    witness: build_guarded_halving_witness(2, &Int::one(), &Int::from(2)),
                },
            ],
        }],
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::SwapSum {
                member_idx: 0,
                param_a: 0,
                param_b: 1,
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    })?;
    assert!(rep_swap_num.verified_always_ends);

    // SwapSum numeric halving with missing witness fails closed!
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 91,
            members: vec![base_member("swap_missing_w", 2)],
            call_edges: vec![TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![
                    TermSizeEdge {
                        src_param: 0,
                        dst_param: 1,
                        rel: TermSizeRel::Strict,
                        origin: TermEdgeOrigin::NumericDiv(2),
                    },
                    TermSizeEdge {
                        src_param: 1,
                        dst_param: 0,
                        rel: TermSizeRel::Weak,
                        origin: TermEdgeOrigin::NumericDiff,
                    },
                ],
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            }],
            proof: TerminationProofWitness::LexicographicRank {
                levels: vec![LexLevelSpec::SwapSum {
                    member_idx: 0,
                    param_a: 0,
                    param_b: 1,
                }],
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::MissingNumericWitness { edge_idx: 0 })
    ));

    // Round-2 Item 4: acyclic call_edges claiming LexicographicRank rejected.
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 92,
            members: vec![base_member("a", 1), base_member("b", 1)],
            call_edges: vec![TermCallEdge {
                caller: 0,
                callee: 1,
                edges: vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Strict,
                    origin: TermEdgeOrigin::StructuralSubterm,
                }],
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            }],
            proof: TerminationProofWitness::LexicographicRank {
                levels: vec![LexLevelSpec::ParamTuple {
                    slots: vec![Some(0), Some(0)],
                }],
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::MissingCallEdgesForRecursiveProof)
    );

    // Round-2 Item 4: malformed trailing lex level after cycle elimination MUST fail.
    let single_strict_edge = TermCallEdge {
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
    };
    for (bad_trailing, expected) in [
        (
            LexLevelSpec::ParamTuple {
                slots: vec![Some(0), Some(0)],
            },
            "LexLevelArityMismatch",
        ),
        (
            LexLevelSpec::ParamTuple {
                slots: vec![Some(9)],
            },
            "InvalidParamIndex",
        ),
        (
            LexLevelSpec::SwapSum {
                member_idx: 99,
                param_a: 5,
                param_b: 5,
            },
            "InvalidMemberIndex",
        ),
        (
            LexLevelSpec::SwapSum {
                member_idx: 0,
                param_a: 0,
                param_b: 0,
            },
            "InvalidSwapSum",
        ),
    ] {
        assert_err_prefix(
            TerminationSccCert {
                scc_id: 93,
                members: vec![base_member("f", 2)],
                call_edges: vec![single_strict_edge.clone()],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![
                        LexLevelSpec::ParamTuple {
                            slots: vec![Some(0)],
                        },
                        bad_trailing,
                    ],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            },
            expected,
        )?;
    }

    // Round-2 Item 4: cross-domain SwapSum mixing (Strict Numeric + Weak Structural,
    // and Strict Structural + Weak Numeric) MUST fail closed!
    let w_dec = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());
    for (e0_rel, e0_orig, e1_rel, e1_orig, nw) in [
        (
            TermSizeRel::Strict,
            TermEdgeOrigin::NumericDiff,
            TermSizeRel::Weak,
            TermEdgeOrigin::StructuralSubterm,
            vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 1,
                witness: w_dec.clone(),
            }],
        ),
        (
            TermSizeRel::Strict,
            TermEdgeOrigin::StructuralSubterm,
            TermSizeRel::Weak,
            TermEdgeOrigin::NumericDiff,
            Vec::new(),
        ),
    ] {
        assert_eq!(
            verify_termination_cert(&TerminationCert::new(TerminationSccCert {
                scc_id: 94,
                members: vec![base_member("mix_swap", 2)],
                call_edges: vec![TermCallEdge {
                    caller: 0,
                    callee: 0,
                    edges: vec![
                        TermSizeEdge {
                            src_param: 0,
                            dst_param: 1,
                            rel: e0_rel,
                            origin: e0_orig,
                        },
                        TermSizeEdge {
                            src_param: 1,
                            dst_param: 0,
                            rel: e1_rel,
                            origin: e1_orig,
                        },
                    ],
                    is_tail_call: true,
                    numeric_witnesses: nw,
                }],
                proof: TerminationProofWitness::LexicographicRank {
                    levels: vec![LexLevelSpec::SwapSum {
                        member_idx: 0,
                        param_a: 0,
                        param_b: 1,
                    }],
                },
                claim_preallocated: false,
                claimed_static_bytes: None,
            })),
            Err(TerminationVerifyError::LexUnrankedEdge {
                level_idx: 0,
                edge_idx: 0,
            })
        );
    }

    // Round-2 Item 3+4: SwapSum strict numeric on (0->1) with witness only on (1->0) fails closed.
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 95,
            members: vec![base_member("swap_wrong_slot", 2)],
            call_edges: vec![TermCallEdge {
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
                numeric_witnesses: vec![SlotNumericWitness {
                    src_param: 1,
                    dst_param: 0,
                    witness: w_dec,
                }],
            }],
            proof: TerminationProofWitness::LexicographicRank {
                levels: vec![LexLevelSpec::SwapSum {
                    member_idx: 0,
                    param_a: 0,
                    param_b: 1,
                }],
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::MissingNumericWitness { edge_idx: 0 })
    );
    Ok(())
}
