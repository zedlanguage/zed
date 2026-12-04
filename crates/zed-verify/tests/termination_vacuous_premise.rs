#![forbid(unsafe_code)]
//! Audit regression suite: vacuous/tautological Farkas premises, `WeakNumeric`
//! cycle bypasses, mixed structural/numeric lex domains, cross-edge floor
//! mismatches, `FuelBounded` prerequisites, `(false, Some(bytes))` rejection,
//! `u32::MAX` measure overflow, and ZIR-bound `TerminationCert` verification.

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_verify::termination::{
    build_guarded_linear_decrease_witness, build_weak_non_increase_witness,
    verify_termination_cert_against_zir,
};
use zed_verify::{
    AffineMeasure, CombinatorSiteWitness, ExternalCalleeObligation, FarkasCert, FarkasStep,
    LexLevelSpec, LinearIneq, LinearObligationWitness, LinearProblem, LoopWitnessKind,
    MeasureCallWitness, NumericEdgeWitness, SlotNumericWitness, TermCallEdge, TermEdgeOrigin,
    TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, TerminationVerifyError, VarDomain, VerifiedCalleeContext,
    VerifiedCalleeInfo, ZirTerminationContext, build_constant_halving_witness,
    build_constant_halving_witness_with_floor, build_linear_decrease_witness,
    build_measure_decrease_witness, build_measure_floor_witness, verify_termination_cert,
    verify_termination_certs_against_zir,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType,
};

fn member(name: &str, param_count: u32) -> TerminationMemberSpec {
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

fn self_edge(edges: Vec<TermSizeEdge>, numeric: Vec<SlotNumericWitness>) -> TermCallEdge {
    TermCallEdge {
        caller: 0,
        callee: 0,
        edges,
        is_tail_call: true,
        numeric_witnesses: numeric,
    }
}

#[test]
fn constant_zero_measure_on_identity_recursion_is_rejected() {
    let zero = AffineMeasure {
        terms: Vec::new(),
        constant: Int::zero(),
    };
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 900,
        members: vec![member("loop_forever", 1)],
        call_edges: vec![self_edge(Vec::new(), Vec::new())],
        proof: TerminationProofWitness::ExplicitMeasure {
            member_measures: vec![zero.clone()],
            call_witnesses: vec![MeasureCallWitness {
                call_edge_idx: 0,
                floor: build_measure_floor_witness(&zero, 1),
                decrease: build_measure_decrease_witness(&zero, 1, &zero, 1),
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert!(
        verify_termination_cert(&cert).is_err(),
        "verifier accepted a proof that the constant measure 0 strictly decreases"
    );
}

#[test]
fn unguarded_countdown_floor_assumed_as_premise_is_rejected() {
    // `f(x: Int) = f(x - 1)` has no guard, so `x >= 0` is not a fact. The
    // legacy builder emits a floor witness whose only premise is the goal itself.
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 901,
        members: vec![member("count_down_unguarded", 1)],
        call_edges: vec![self_edge(
            vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiff,
            }],
            vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: build_linear_decrease_witness(&Int::zero(), &Int::one()),
            }],
        )],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert!(
        verify_termination_cert(&cert).is_err(),
        "verifier accepted a floor x >= 0 whose only premise is x >= 0"
    );
}

#[test]
fn vacuous_padding_contradiction_empty_premises_and_weak_strict_mismatch_rejected() {
    let valid_step =
        match build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one()) {
            NumericEdgeWitness::LinearDecrease { decrease, .. } => decrease,
            _ => unreachable!(),
        };
    // 1. Padding dummy premise cannot hide sole-cited self-premise `-x <= 0`.
    let padded_floor = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![
                LinearIneq::from_pairs(&[(0, -1)], 0),
                LinearIneq::from_pairs(&[(0, 1)], 100),
            ],
            goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    };
    // 2. Scaled 2x copy `-2x <= 0` of `-x <= 0` also rejected as tautological.
    let scaled_floor = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[(0, -2)], 0)],
            goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::from(2), 1),
            ],
        },
    };
    // 3. Contradictory premise `0 <= -1` rejected.
    let contra_floor = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[], -1)],
            goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
        },
        cert: FarkasCert {
            steps: vec![FarkasStep::Premise(0), FarkasStep::NegatedGoal],
        },
    };
    // 4. Empty premises rejected.
    let empty_floor = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: Vec::new(),
            goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
        },
        cert: FarkasCert {
            steps: vec![FarkasStep::NegatedGoal],
        },
    };
    for floor in [padded_floor, scaled_floor, contra_floor, empty_floor] {
        let cert = TerminationCert::new(TerminationSccCert {
            scc_id: 902,
            members: vec![member("f", 1)],
            call_edges: vec![self_edge(
                vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Strict,
                    origin: TermEdgeOrigin::NumericDiff,
                }],
                vec![SlotNumericWitness {
                    src_param: 0,
                    dst_param: 0,
                    witness: NumericEdgeWitness::LinearDecrease {
                        lower_bound: Int::zero(),
                        floor,
                        decrease: valid_step.clone(),
                    },
                }],
            )],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        });
        assert!(matches!(
            verify_termination_cert(&cert),
            Err(TerminationVerifyError::VacuousLinearPremise { .. })
        ));
    }

    // 5. Strict LoopWitnessKind::NumericVariant rejects WeakNonIncrease.
    let weak_loop_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 903,
        members: vec![member("lp", 1)],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::BoundedLoop {
            loops: vec![LoopWitnessKind::NumericVariant {
                initialized: true,
                not_shadowed: true,
                floor_bound: Int::zero(),
                witness: Box::new(build_weak_non_increase_witness(
                    &Int::zero(),
                    &Int::one(),
                    &Int::zero(),
                )),
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert!(matches!(
        verify_termination_cert(&weak_loop_cert),
        Err(TerminationVerifyError::NumericGoalMismatch { .. })
    ));
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 907,
            members: vec![member("halve_loop", 1)],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::BoundedLoop {
                loops: vec![LoopWitnessKind::NumericVariant {
                    initialized: true,
                    not_shadowed: true,
                    floor_bound: Int::one(),
                    witness: Box::new(build_constant_halving_witness(2)),
                }],
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::VacuousLinearPremise { .. })
    ));
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 908,
            members: vec![member("halve3_loop", 1)],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::BoundedLoop {
                loops: vec![LoopWitnessKind::NumericVariant {
                    initialized: true,
                    not_shadowed: true,
                    floor_bound: Int::one(),
                    witness: Box::new(build_constant_halving_witness_with_floor(3, &Int::one())),
                }],
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::VacuousLinearPremise { .. })
    ));
    let ovf_legacy = build_measure_decrease_witness(
        &AffineMeasure {
            terms: vec![(0, Int::one())],
            constant: Int::zero(),
        },
        1,
        &AffineMeasure {
            terms: vec![(u32::MAX, Int::one())],
            constant: Int::zero(),
        },
        2,
    );
    assert!(
        ovf_legacy
            .problem
            .goal
            .as_ref()
            .is_some_and(|g| g.is_contradiction())
    );
}

#[test]
fn weak_numeric_mixed_domain_floor_mismatch_fuel_unclaimed_and_u32_overflow_rejected() {
    let dec0 = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());
    let weak0 = build_weak_non_increase_witness(&Int::zero(), &Int::one(), &Int::zero());
    let weak5 = build_weak_non_increase_witness(&Int::from(5), &Int::from(6), &Int::zero());

    // 1. WeakNumeric cycle edge `g(y) = f(y + 100)` with empty numeric_witnesses rejected.
    let forged_weak_cycle = TerminationCert::new(TerminationSccCert {
        scc_id: 910,
        members: vec![member("f", 1), member("g", 1)],
        call_edges: vec![
            TermCallEdge {
                caller: 0,
                callee: 1,
                edges: vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Strict,
                    origin: TermEdgeOrigin::NumericDiff,
                }],
                is_tail_call: true,
                numeric_witnesses: vec![SlotNumericWitness {
                    src_param: 0,
                    dst_param: 0,
                    witness: dec0.clone(),
                }],
            },
            TermCallEdge {
                caller: 1,
                callee: 0,
                edges: vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Weak,
                    origin: TermEdgeOrigin::NumericDiff,
                }],
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            },
        ],
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::ParamTuple {
                slots: vec![Some(0), Some(0)],
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert_eq!(
        verify_termination_cert(&forged_weak_cycle),
        Err(TerminationVerifyError::MissingNumericWitness { edge_idx: 1 })
    );

    // Same cycle WITH grounded WeakNonIncrease witness passes!
    let mut valid_weak_cycle = forged_weak_cycle.scc.clone();
    valid_weak_cycle.call_edges[1]
        .numeric_witnesses
        .push(SlotNumericWitness {
            src_param: 0,
            dst_param: 0,
            witness: weak0.clone(),
        });
    assert!(verify_termination_cert(&TerminationCert::new(valid_weak_cycle)).is_ok());

    // 2. Inconsistent cross-edge floors (0 vs 5) on same lex level rejected.
    let mut bad_floor_cycle = forged_weak_cycle.scc;
    bad_floor_cycle.call_edges[1]
        .numeric_witnesses
        .push(SlotNumericWitness {
            src_param: 0,
            dst_param: 0,
            witness: weak5,
        });
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(bad_floor_cycle)),
        Err(TerminationVerifyError::LexFloorMismatch {
            level_idx: 0,
            edge_idx: 1,
        })
    );

    // 3. Mixed Structural + Numeric edges on same ParamTuple level rejected.
    let mixed_param = TerminationCert::new(TerminationSccCert {
        scc_id: 911,
        members: vec![member("f", 1), member("g", 1)],
        call_edges: vec![
            TermCallEdge {
                caller: 0,
                callee: 1,
                edges: vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Weak,
                    origin: TermEdgeOrigin::StructuralSubterm,
                }],
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            },
            TermCallEdge {
                caller: 1,
                callee: 0,
                edges: vec![TermSizeEdge {
                    src_param: 0,
                    dst_param: 0,
                    rel: TermSizeRel::Strict,
                    origin: TermEdgeOrigin::NumericDiff,
                }],
                is_tail_call: true,
                numeric_witnesses: vec![SlotNumericWitness {
                    src_param: 0,
                    dst_param: 0,
                    witness: dec0.clone(),
                }],
            },
        ],
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::ParamTuple {
                slots: vec![Some(0), Some(0)],
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert_eq!(
        verify_termination_cert(&mixed_param),
        Err(TerminationVerifyError::LexDomainMismatch {
            level_idx: 0,
            edge_idx: 1,
        })
    );

    // 4. Mixed Structural + Numeric edges on same SwapSum level rejected.
    let mixed_swap = TerminationCert::new(TerminationSccCert {
        scc_id: 912,
        members: vec![member("swap_mix", 2)],
        call_edges: vec![
            TermCallEdge {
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
                        origin: TermEdgeOrigin::StructuralSubterm,
                    },
                ],
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            },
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
                        witness: dec0,
                    },
                    SlotNumericWitness {
                        src_param: 1,
                        dst_param: 0,
                        witness: weak0,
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
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert_eq!(
        verify_termination_cert(&mixed_swap),
        Err(TerminationVerifyError::LexDomainMismatch {
            level_idx: 0,
            edge_idx: 1,
        })
    );

    // 5. FuelBounded enforces total member prerequisites.
    let mut fuel_ext = member("fuel_ext", 1);
    fuel_ext.external_callees.push(ExternalCalleeObligation {
        name: "inf".to_owned(),
        is_proved_total: false,
        static_bytes: None,
    });
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 913,
            members: vec![fuel_ext],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::FuelBounded {
                fuel: 5,
                exhaust_atom: "fuelExhausted".to_owned(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        })),
        Err(TerminationVerifyError::UnprovedExternalCallee { .. })
    ));

    // 6. (claim_preallocated: false, claimed_static_bytes: Some(32)) fails closed.
    assert_eq!(
        verify_termination_cert(&TerminationCert::new(TerminationSccCert {
            scc_id: 914,
            members: vec![member("unclaimed", 1)],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: Some(32),
        })),
        Err(TerminationVerifyError::UnclaimedStaticBytes { claimed: 32 })
    );

    // 7. u32::MAX parameter offset overflow in ExplicitMeasure fails closed.
    let floor_ok = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[(0, -1)], -1)],
            goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    };
    let ovf_meas = TerminationCert::new(TerminationSccCert {
        scc_id: 915,
        members: vec![member("huge_a", u32::MAX), member("huge_b", 2)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 1,
            edges: Vec::new(),
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::ExplicitMeasure {
            member_measures: vec![
                AffineMeasure {
                    terms: vec![(0, Int::one())],
                    constant: Int::zero(),
                },
                AffineMeasure {
                    terms: vec![(1, Int::one())],
                    constant: Int::zero(),
                },
            ],
            call_witnesses: vec![MeasureCallWitness {
                call_edge_idx: 0,
                floor: floor_ok.clone(),
                decrease: floor_ok,
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert!(matches!(
        verify_termination_cert(&ovf_meas),
        Err(TerminationVerifyError::MalformedAffineMeasure { member_idx: 1, .. })
    ));
}

fn build_countdown_zir(
    interner: &mut Interner,
    guarded: bool,
    step_delta: i64,
    alloc_tuple: bool,
    bounded_above: bool,
) -> Result<ZirModule, Box<dyn std::error::Error>> {
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("countdown");
    let iv = if bounded_above {
        IntInterval::closed(Int::zero(), Int::from(1_000_000))
    } else {
        IntInterval::at_least(Int::zero())
    };
    let x_fact = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(iv)),
        ..EdgeFact::default()
    };
    let (fid, body, params) = b.begin_function(
        f_sym,
        &[ParamSpec::new(x_fact.clone())],
        true,
        Span::synthetic(),
    )?;
    let p_x = params[0];

    if guarded {
        let (_, zero_v) = b.emit_const(
            body,
            ConstVal::Int(Int::zero()),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?;
        let (_, cmp) = b.emit_prim(
            body,
            PrimOp::Eq,
            &[p_x, zero_v],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?;
        let (br_then, _) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(x_fact.clone())])?;
        let (_, z_then) = b.emit_const(
            br_then,
            ConstVal::Int(Int::zero()),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?;
        b.set_region_results(br_then, &[z_then])?;

        let (br_else, else_params) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(x_fact)])?;
        let ex = else_params[0];
        if alloc_tuple {
            let _ = b.emit_prim(
                br_else,
                PrimOp::TupleMake,
                &[ex, ex],
                EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
                Span::synthetic(),
            )?;
        }
        let (_, dv) = b.emit_const(
            br_else,
            ConstVal::Int(Int::from(step_delta)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?;
        let (_, next_x) = b.emit_prim(
            br_else,
            PrimOp::Sub,
            &[ex, dv],
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?;
        let (_, rec) = b.emit_apply(
            br_else,
            ApplyTarget::Direct(fid),
            &[next_x],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )?;
        b.set_region_results(br_else, &rec)?;

        let (_, g_out) = b.emit_gamma(
            body,
            cmp,
            &[p_x],
            &[br_else, br_then],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )?;
        b.set_region_results(body, &g_out)?;
    } else {
        let (_, dv) = b.emit_const(
            body,
            ConstVal::Int(Int::from(step_delta)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?;
        let (_, next_x) = b.emit_prim(
            body,
            PrimOp::Sub,
            &[p_x, dv],
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?;
        let (_, rec) = b.emit_apply(
            body,
            ApplyTarget::Direct(fid),
            &[next_x],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )?;
        b.set_region_results(body, &rec)?;
    }

    Ok(b.finish())
}

#[test]
fn zir_bound_verifier_accepts_grounded_and_rejects_forged_guards_allocs_and_edges()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let good_zir = build_countdown_zir(&mut interner, true, 1, false, true)?;
    let unbounded_zir = build_countdown_zir(&mut interner, true, 1, false, false)?;
    let unguarded_zir = build_countdown_zir(&mut interner, false, 1, false, true)?;
    let wrong_step_zir = build_countdown_zir(&mut interner, true, -1, false, true)?;
    let alloc_zir = build_countdown_zir(&mut interner, true, 1, true, true)?;

    let good_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![member("countdown", 1)],
        call_edges: vec![self_edge(
            vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiff,
            }],
            vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: build_guarded_linear_decrease_witness(
                    &Int::zero(),
                    &Int::one(),
                    &Int::one(),
                ),
            }],
        )],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    });

    // 1. Genuine guarded i64-bounded countdown ZIR verifies cleanly!
    let rep = verify_termination_cert_against_zir(&good_cert, &good_zir, &interner)?;
    assert!(rep.verified_always_ends && rep.verified_preallocated);

    // 1b. Unbounded int[0..] countdown REJECTED under @preallocated (BigInt Sub risk)!
    assert!(matches!(
        verify_termination_cert_against_zir(&good_cert, &unbounded_zir, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 2. Unguarded ZIR (no guard proving x >= 1) REJECTED even with syntactically valid cert!
    assert!(matches!(
        verify_termination_cert_against_zir(&good_cert, &unguarded_zir, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 3. Diverging ZIR (`x - (-1)` = `x + 1`) REJECTED!
    assert!(matches!(
        verify_termination_cert_against_zir(&good_cert, &wrong_step_zir, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 4. ZIR containing hidden TupleMake heap allocation REJECTED when cert claims has_heap_alloc=false!
    assert!(matches!(
        verify_termination_cert_against_zir(&good_cert, &alloc_zir, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 5. Missing member / wrong arity / forged Acyclic / forged StructuralSubterm rejected!
    let mut bad_name = good_cert.scc.clone();
    bad_name.members[0].name = "nonexistent".to_owned();
    assert!(matches!(
        verify_termination_cert_against_zir(&TerminationCert::new(bad_name), &good_zir, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    let mut bad_arity = good_cert.scc.clone();
    bad_arity.members[0].param_count = 2;
    assert!(matches!(
        verify_termination_cert_against_zir(&TerminationCert::new(bad_arity), &good_zir, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    let forged_acyclic = TerminationCert::new(TerminationSccCert {
        scc_id: 2,
        members: vec![member("countdown", 1)],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert!(matches!(
        verify_termination_cert_against_zir(&forged_acyclic, &good_zir, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    let forged_struct = TerminationCert::new(TerminationSccCert {
        scc_id: 3,
        members: vec![member("countdown", 1)],
        call_edges: vec![self_edge(
            vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::StructuralSubterm,
            }],
            Vec::new(),
        )],
        proof: TerminationProofWitness::StructuralDescent { member_param: 0 },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert!(matches!(
        verify_termination_cert_against_zir(&forged_struct, &good_zir, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));

    // 6. FiniteCombinator with RangeMakeOpen in ZIR rejected!
    let mut rb = ModuleBuilder::new();
    let comb_sym = interner.intern("inf_stream");
    let (_, cbody, cparams) = rb.begin_function(
        comb_sym,
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        Span::synthetic(),
    )?;
    let (_, rng) = rb.emit_prim(
        cbody,
        PrimOp::RangeMakeOpen,
        &[cparams[0]],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        Span::synthetic(),
    )?;
    rb.set_region_results(cbody, &[rng])?;
    let open_zir = rb.finish();

    let mut comb_m = member("inf_stream", 1);
    comb_m.has_heap_alloc = true;
    let forged_comb = TerminationCert::new(TerminationSccCert {
        scc_id: 4,
        members: vec![comb_m],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::FiniteCombinator {
            sites: vec![CombinatorSiteWitness {
                is_finite_receiver: true,
                body_is_total: true,
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert!(matches!(
        verify_termination_cert_against_zir(&forged_comb, &open_zir, &interner),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
    Ok(())
}

#[test]
fn duplicate_names_unresolved_symbols_and_verified_callee_context()
-> Result<(), Box<dyn std::error::Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut interner = Interner::new();
    let dup_sym = interner.intern("dup_fn");
    let acyclic = |id, members, prealloc| {
        TerminationCert::new(TerminationSccCert {
            scc_id: id,
            members,
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: prealloc,
            claimed_static_bytes: prealloc.then_some(32),
        })
    };

    // 1. Duplicate function names rejected in BOTH declaration orders.
    let dup_cert = acyclic(40, vec![member("dup_fn", 1)], false);
    for benign_first in [true, false] {
        let mut b = ModuleBuilder::new();
        for is_benign in [benign_first, !benign_first] {
            let (fid, body, ps) =
                b.begin_function(dup_sym, &[ParamSpec::new(int_f.clone())], true, sp)?;
            let res = if is_benign {
                ps
            } else {
                b.emit_apply(
                    body,
                    ApplyTarget::Direct(fid),
                    &[ps[0]],
                    std::slice::from_ref(&int_f),
                    sp,
                )?
                .1
            };
            b.set_region_results(body, &res)?;
        }
        assert!(verify_termination_cert_against_zir(&dup_cert, &b.finish(), &interner).is_err());
    }

    // 2. Unresolved SymId on external callee rejected even if cert lists `name: ""`.
    let mut b_unres = ModuleBuilder::new();
    let (gfid, gbody, gps) =
        b_unres.begin_function(SymId(999_999), &[ParamSpec::new(int_f.clone())], true, sp)?;
    b_unres.set_region_results(gbody, &gps)?;
    let (_, cbody, cps) = b_unres.begin_function(
        interner.intern("calls_ghost"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, cres) = b_unres.emit_apply(
        cbody,
        ApplyTarget::Direct(gfid),
        &[cps[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b_unres.set_region_results(cbody, &cres)?;
    let mut ghost_m = member("calls_ghost", 1);
    ghost_m.external_callees.push(ExternalCalleeObligation {
        name: String::new(),
        is_proved_total: true,
        static_bytes: Some(32),
    });
    assert!(
        verify_termination_cert_against_zir(
            &acyclic(41, vec![ghost_m], false),
            &b_unres.finish(),
            &interner
        )
        .is_err()
    );

    // 3. Cross-SCC VerifiedCalleeContext & batch `verify_termination_certs_against_zir`.
    let mut bc = ModuleBuilder::new();
    let (hfid, hbody, hps) = bc.begin_function(
        interner.intern("helper_fn"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    bc.set_region_results(hbody, &hps)?;
    let (_, tbody, tps) = bc.begin_function(
        interner.intern("caller_fn"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, tres) = bc.emit_apply(
        tbody,
        ApplyTarget::Direct(hfid),
        &[tps[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    bc.set_region_results(tbody, &tres)?;
    let mod_chain = bc.finish();
    let helper_cert = acyclic(42, vec![member("helper_fn", 1)], true);
    let mut cm = member("caller_fn", 1);
    cm.external_callees.push(ExternalCalleeObligation {
        name: "helper_fn".to_owned(),
        is_proved_total: true,
        static_bytes: Some(32),
    });
    let caller_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 43,
        members: vec![cm],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: true,
        claimed_static_bytes: Some(64),
    });
    let reps = verify_termination_certs_against_zir(
        &[helper_cert, caller_cert.clone()],
        &mod_chain,
        &interner,
    )?;
    assert!(reps.len() == 2 && reps[0].verified_preallocated && reps[1].verified_preallocated);
    let ctx = ZirTerminationContext::new(&mod_chain, &interner)?;
    for info_opt in [
        None,
        Some(VerifiedCalleeInfo {
            is_proved_total: false,
            static_bytes: Some(32),
        }),
        Some(VerifiedCalleeInfo {
            is_proved_total: true,
            static_bytes: Some(128),
        }),
    ] {
        let mut c = VerifiedCalleeContext::new();
        if let Some(info) = info_opt {
            c.insert_name("helper_fn", info);
        }
        assert!(ctx.verify_cert_with_callees(&caller_cert, &c).is_err());
    }
    Ok(())
}
