#![forbid(unsafe_code)]
//! Tier-3 (`GenLag`, `Hyperplane`, `RecCall`, `WaveDelay`) and independent scoped
//! `StreamPlan` (`EnterScope`/`LeaveScope`/`Δ(C) > 0`) adversarial tests for
//! `TraceOrderCert` (`R5-03/ddg-trace-cert`).

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    DisjointWriteWitness, GenLagWitness, GenPlanRef, Grade, HyperplaneWitness, LoopWitnessKind,
    TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert,
    TerminationMemberSpec, TerminationProofWitness, TerminationSccCert, TraceOrderCert,
    TraceOrderError, WaveDelayWitness, verify_trace_order_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, EdgeFact, ElseArm, FrameAccessKind, FrameAccessSite,
    FrameBoundsProof, FrameVarWindowSpec, FrameWindowPlan, ModuleBuilder, NodeId, OrderTag,
    ParamSpec, PrimOp, RegionId, RegionKind, StreamEffect, StreamMapOp, StreamPlan, StreamStage,
    StreamStageId, StreamStageKind, ThetaRetentionSpec, ThetaStepCountSpec, ValueDdgRank, ValueId,
    VersionRank, WaveScopeDepth, ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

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

fn scc_cert(
    scc_id: u32,
    members: Vec<TerminationMemberSpec>,
    call_edges: Vec<TermCallEdge>,
    proof: TerminationProofWitness,
) -> TerminationCert {
    TerminationCert::new(TerminationSccCert {
        scc_id,
        members,
        call_edges,
        proof,
        claim_preallocated: false,
        claimed_static_bytes: None,
    })
}

fn emit_finite_for_theta(
    b: &mut ModuleBuilder,
    region: RegionId,
    init: ValueId,
    limit: ValueId,
) -> Result<(NodeId, ValueId, [ValueId; 5]), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], int_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[tp[0], tp[1]], bool_f, sp)?;
    b.set_region_results(tb, &[cont, next_i, tp[1]])?;
    let (nid, outs) = b.emit_theta(region, tb, &[init, limit], &[int_f.clone(), int_f], sp)?;
    Ok((nid, outs[0], [tp[0], tp[1], one, next_i, cont]))
}

fn struct_edge() -> TermCallEdge {
    TermCallEdge {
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
    }
}

fn mk_stage(id: u32, scope: u16, kind: StreamStageKind) -> StreamStage {
    StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: WaveScopeDepth(scope),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    }
}

fn valid_scoped_stream_plan() -> StreamPlan {
    StreamPlan {
        stages: vec![
            mk_stage(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            mk_stage(
                1,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(4),
                    depth: 2,
                },
            ),
            mk_stage(
                2,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(1),
                    inner_scope: 1,
                },
            ),
            mk_stage(
                3,
                1,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(2),
                    step_inc: 1,
                },
            ),
            mk_stage(
                4,
                0,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(3),
                },
            ),
            mk_stage(
                5,
                0,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(1),
                    invertibility: zed_zir::ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            mk_stage(
                6,
                0,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(1),
                    right: StreamStageId(5),
                    one_sided_left_ephemeral: false,
                },
            ),
        ],
        outputs: vec![StreamStageId(6)],
    }
}

fn valid_frame_plan(cap: u32, interner: &Interner) -> Result<FrameWindowPlan, Box<dyn Error>> {
    let sp = Span::synthetic();
    let var = FrameVarWindowSpec {
        slot: 0,
        ty: ZirType::Int,
        local: false,
        max_lookback: cap,
        retention: if cap == 0 {
            ThetaRetentionSpec::InPlaceZero
        } else {
            ThetaRetentionSpec::FixedRing(cap)
        },
        sentinel_depth: cap,
        may_carry_skipped_sentinel: false,
        debug_name: None,
    };
    let sites = if cap >= 1 {
        vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::RelativeLookback { dist: 1 },
            bounds: FrameBoundsProof::StaticallyProved,
            min_step_at_site: 1,
            span: sp,
        }]
    } else {
        Vec::new()
    };
    Ok(FrameWindowPlan::new(
        vec![var],
        ThetaStepCountSpec::ExactConst(4),
        None,
        false,
        sites,
        sp,
        interner,
    )?)
}

struct FullTierFixture {
    module: ZirModule,
    interner: Interner,
    cert: TraceOrderCert,
    hp_val: ValueId,
    body: RegionId,
}

fn build_full_tier_fixture(fuel_bounded: bool) -> Result<FullTierFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // Function 0: recursive function with embedded FiniteFor Theta, Gamma, and ElseHandle
    let (fid, body, p) = b.begin_function(
        interner.intern("all_tiers"),
        &[ParamSpec::new(any_f.clone())],
        true,
        sp,
    )?;
    let (_, v_zero) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, v_ten) = b.emit_const(body, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (theta_nid, v_loop, tvals) = emit_finite_for_theta(&mut b, body, v_zero, v_ten)?;
    let (_, v_add) = b.emit_prim(body, PrimOp::Add, &[v_zero, v_ten], int_f.clone(), sp)?;
    let (_, v_sub) = b.emit_prim(body, PrimOp::ArrayMake, &[v_add, v_zero], any_f.clone(), sp)?;
    let (_, v_mul) = b.emit_prim(body, PrimOp::Mul, &[v_loop, v_ten], int_f.clone(), sp)?;
    let (_, v_flag) = b.emit_const(body, ConstVal::Bool(false), bool_f, sp)?;

    let (br_e, ep) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f.clone())])?;
    let (_, v_subterm) = b.emit_prim(br_e, PrimOp::AtomPayload, &[ep[0]], any_f.clone(), sp)?;
    let (_, v_rec) = b.emit_apply(
        br_e,
        ApplyTarget::Direct(fid),
        &[v_subterm],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(br_e, &v_rec)?;

    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f)])?;
    let (_, v_t0) = b.emit_const(br_t, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(br_t, &[v_t0])?;

    let (_, g_out) = b.emit_gamma(
        body,
        v_flag,
        &[p[0]],
        &[br_e, br_t],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    // ElseHandle producing branch-induced value
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, eb_c) = b.emit_const(eb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    b.set_region_results(eb, &[eb_c])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Unknown))],
    )?;
    let (_, eh_c) = b.emit_const(eh, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(eh, &[eh_c])?;
    let arm = ElseArm {
        atom: interner.intern("err"),
        handler: eh,
    };
    let (_, e_out) = b.emit_else_handle(
        body,
        eb,
        &[arm],
        None,
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, v_fin) = b.emit_prim(body, PrimOp::Add, &[g_out[0], e_out[0]], int_f, sp)?;
    b.set_region_results(body, &[v_fin])?;

    let mut module = b.finish();
    module.frame_plans.push(valid_frame_plan(2, &interner)?);
    module.stream_plans.push(valid_scoped_stream_plan());
    module.ddg_ranks = vec![
        ValueDdgRank::new(
            v_zero,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ),
        ValueDdgRank::new(
            v_ten,
            Some(v_zero),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            v_t0,
            Some(v_ten),
            DdgEdgeRank::Tier2BranchInduced,
            VersionRank::new(0, 2),
        ),
        ValueDdgRank::new(
            v_add,
            Some(v_ten),
            DdgEdgeRank::Tier2VersionedRead { ver_epoch: 0 },
            VersionRank::new(1, 0),
        ),
        ValueDdgRank::new(
            v_sub,
            Some(v_add),
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 7 },
            VersionRank::new(1, 1),
        ),
        ValueDdgRank::new(
            v_loop,
            Some(v_sub),
            DdgEdgeRank::Tier3GenLag {
                min_lag: 1,
                max_window: 2,
            },
            VersionRank::new(2, 0),
        ),
        ValueDdgRank::new(
            v_mul,
            Some(v_loop),
            DdgEdgeRank::Tier3Hyperplane { schedule_id: 11 },
            VersionRank::new(2, 1),
        ),
        ValueDdgRank::new(
            v_rec[0],
            Some(v_mul),
            DdgEdgeRank::Tier3RecCall { scc_id: 42 },
            VersionRank::new(2, 2),
        ),
        ValueDdgRank::new(
            g_out[0],
            Some(v_rec[0]),
            DdgEdgeRank::Tier2BranchInduced,
            VersionRank::new(2, 3),
        ),
        ValueDdgRank::new(
            e_out[0],
            Some(v_ten),
            DdgEdgeRank::Tier2BranchInduced,
            VersionRank::new(2, 4),
        ),
        ValueDdgRank::new(
            v_fin,
            Some(g_out[0]),
            DdgEdgeRank::Tier3WaveDelay {
                delta_scope: 0,
                min_delay: 2,
            },
            VersionRank::new(3, 0),
        ),
    ];
    let (t1, br) = (DdgEdgeRank::Tier1Static, DdgEdgeRank::Tier2BranchInduced);
    let extra = [
        (p[0], None, t1, 0, 0),
        (v_flag, None, t1, 0, 1),
        (tvals[0], Some(v_zero), t1, 1, 2),
        (tvals[1], Some(v_ten), t1, 1, 3),
        (tvals[2], None, t1, 1, 4),
        (tvals[3], Some(tvals[0]), t1, 1, 5),
        (tvals[4], Some(tvals[1]), t1, 1, 6),
        (ep[0], Some(p[0]), br, 1, 7),
        (v_subterm, Some(ep[0]), br, 1, 8),
        (eb_c, None, br, 1, 9),
        (eh_c, None, br, 1, 10),
    ];
    for (v, s, e, ep, st) in extra {
        module
            .ddg_ranks
            .push(ValueDdgRank::new(v, s, e, VersionRank::new(ep, st)));
    }

    let proof = if fuel_bounded {
        TerminationProofWitness::FuelBounded {
            fuel: 16,
            exhaust_atom: "fuelExhausted".to_owned(),
        }
    } else {
        TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::StructuralDescent { member_param: 0 }),
            embedded_loops: vec![LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            }],
        }
    };
    let tc = scc_cert(42, vec![member("all_tiers", 1)], vec![struct_edge()], proof);
    let alpha = alpha_hash_module(&module, &interner)?;
    let cert = TraceOrderCert::new_with_bindings(
        alpha,
        vec![DisjointWriteWitness {
            witness_id: 7,
            target_value: v_sub,
            region: body,
            partition_keys: vec![0, 4, 9],
        }],
        vec![
            HyperplaneWitness {
                schedule_id: 11,
                target_value: v_mul,
                region: body,
                normal: vec![1, 2],
                deps: vec![vec![1, 0], vec![0, 1], vec![-1, 1]],
            },
            HyperplaneWitness {
                schedule_id: 12,
                target_value: v_loop,
                region: body,
                normal: vec![i64::MIN],
                deps: vec![vec![-1]],
            },
        ],
        vec![GenLagWitness {
            target_value: v_loop,
            theta_node: theta_nid,
            plan: GenPlanRef::FramePlan(0),
            var_slot: 0,
        }],
        vec![WaveDelayWitness {
            target_value: v_fin,
            plan_index: 0,
            stage_id: 1,
        }],
        vec![tc],
    );
    Ok(FullTierFixture {
        module,
        interner,
        cert,
        hp_val: v_mul,
        body,
    })
}

fn rehash_cert(
    module: &ZirModule,
    interner: &Interner,
    base: &TraceOrderCert,
) -> Result<TraceOrderCert, Box<dyn Error>> {
    let alpha = alpha_hash_module(module, interner)?;
    Ok(TraceOrderCert::new_with_bindings(
        alpha,
        base.disjoint_witnesses.clone(),
        base.hyperplane_witnesses.clone(),
        base.gen_lag_witnesses.clone(),
        base.wave_delay_witnesses.clone(),
        base.termination_certs.clone(),
    ))
}

#[test]
fn trace_order_cert_rejects_every_tier3_and_stream_adversarial_mutation() -> TestRes {
    let fix = build_full_tier_fixture(false)?;
    let alpha = fix.cert.module_alpha_hash;

    // 1. Tier3GenLag invalid bounds (min_lag == 0, max_window < min_lag) & ungrounded window
    for bad_lag in [
        DdgEdgeRank::Tier3GenLag {
            min_lag: 0,
            max_window: 2,
        },
        DdgEdgeRank::Tier3GenLag {
            min_lag: 3,
            max_window: 2,
        },
    ] {
        let mut m = fix.module.clone();
        m.ddg_ranks[5].edge_rank = bad_lag;
        let c = rehash_cert(&m, &fix.interner, &fix.cert)?;
        assert!(matches!(
            verify_trace_order_cert(&m, &c, &fix.interner),
            Err(TraceOrderError::InvalidGenLag { .. })
        ));
    }
    let mut m_unlag = fix.module.clone();
    m_unlag.frame_plans = vec![valid_frame_plan(0, &fix.interner)?];
    let c_unlag = rehash_cert(&m_unlag, &fix.interner, &fix.cert)?;
    assert!(matches!(
        verify_trace_order_cert(&m_unlag, &c_unlag, &fix.interner),
        Err(TraceOrderError::UngroundedGenLag { .. })
    ));

    // 2. HyperplaneWitness: duplicate, empty normal, empty deps, dim mismatch, i128 overflow, dot<=0, missing
    let c_dup_hp = TraceOrderCert::new_with_bindings(
        alpha,
        fix.cert.disjoint_witnesses.clone(),
        vec![
            HyperplaneWitness {
                schedule_id: 11,
                target_value: fix.hp_val,
                region: fix.body,
                normal: vec![1],
                deps: vec![vec![1]],
            },
            HyperplaneWitness {
                schedule_id: 11,
                target_value: fix.hp_val,
                region: fix.body,
                normal: vec![2],
                deps: vec![vec![1]],
            },
        ],
        fix.cert.gen_lag_witnesses.clone(),
        fix.cert.wave_delay_witnesses.clone(),
        fix.cert.termination_certs.clone(),
    );
    assert_eq!(
        verify_trace_order_cert(&fix.module, &c_dup_hp, &fix.interner),
        Err(TraceOrderError::DuplicateHyperplaneWitness { schedule_id: 11 })
    );

    for bad_hp in [
        HyperplaneWitness {
            schedule_id: 11,
            target_value: fix.hp_val,
            region: fix.body,
            normal: vec![],
            deps: vec![vec![]],
        },
        HyperplaneWitness {
            schedule_id: 11,
            target_value: fix.hp_val,
            region: fix.body,
            normal: vec![1],
            deps: vec![],
        },
        HyperplaneWitness {
            schedule_id: 11,
            target_value: fix.hp_val,
            region: fix.body,
            normal: vec![1, 1],
            deps: vec![vec![1]],
        },
        HyperplaneWitness {
            schedule_id: 11,
            target_value: fix.hp_val,
            region: fix.body,
            normal: vec![i64::MIN, i64::MIN, i64::MIN],
            deps: vec![vec![i64::MIN, i64::MIN, i64::MIN]],
        },
    ] {
        let c = TraceOrderCert::new_with_bindings(
            alpha,
            fix.cert.disjoint_witnesses.clone(),
            vec![bad_hp],
            fix.cert.gen_lag_witnesses.clone(),
            fix.cert.wave_delay_witnesses.clone(),
            fix.cert.termination_certs.clone(),
        );
        assert!(matches!(
            verify_trace_order_cert(&fix.module, &c, &fix.interner),
            Err(TraceOrderError::InvalidHyperplaneWitness {
                schedule_id: 11,
                ..
            })
        ));
    }

    for non_pos_dep in [vec![1, -1], vec![-2, 1]] {
        let c = TraceOrderCert::new_with_bindings(
            alpha,
            fix.cert.disjoint_witnesses.clone(),
            vec![HyperplaneWitness {
                schedule_id: 11,
                target_value: fix.hp_val,
                region: fix.body,
                normal: vec![1, 1],
                deps: vec![non_pos_dep],
            }],
            fix.cert.gen_lag_witnesses.clone(),
            fix.cert.wave_delay_witnesses.clone(),
            fix.cert.termination_certs.clone(),
        );
        assert_eq!(
            verify_trace_order_cert(&fix.module, &c, &fix.interner),
            Err(TraceOrderError::NonPositiveHyperplaneDot {
                schedule_id: 11,
                dep_index: 0,
            })
        );
    }

    let c_miss_hp = TraceOrderCert::new_with_bindings(
        alpha,
        fix.cert.disjoint_witnesses.clone(),
        Vec::new(),
        fix.cert.gen_lag_witnesses.clone(),
        fix.cert.wave_delay_witnesses.clone(),
        fix.cert.termination_certs.clone(),
    );
    assert!(matches!(
        verify_trace_order_cert(&fix.module, &c_miss_hp, &fix.interner),
        Err(TraceOrderError::MissingHyperplaneWitness {
            schedule_id: 11,
            ..
        })
    ));

    // 3. Tier3RecCall: duplicate TerminationCert, missing scc_id, failing TerminationCert
    let tc0 = fix.cert.termination_certs[0].clone();
    let c_dup_tc = TraceOrderCert::new_with_bindings(
        alpha,
        fix.cert.disjoint_witnesses.clone(),
        fix.cert.hyperplane_witnesses.clone(),
        fix.cert.gen_lag_witnesses.clone(),
        fix.cert.wave_delay_witnesses.clone(),
        vec![tc0.clone(), tc0],
    );
    assert_eq!(
        verify_trace_order_cert(&fix.module, &c_dup_tc, &fix.interner),
        Err(TraceOrderError::DuplicateTerminationCert { scc_id: 42 })
    );

    let c_miss_tc = TraceOrderCert::new_with_bindings(
        alpha,
        fix.cert.disjoint_witnesses.clone(),
        fix.cert.hyperplane_witnesses.clone(),
        fix.cert.gen_lag_witnesses.clone(),
        fix.cert.wave_delay_witnesses.clone(),
        Vec::new(),
    );
    assert!(matches!(
        verify_trace_order_cert(&fix.module, &c_miss_tc, &fix.interner),
        Err(TraceOrderError::MissingTerminationCert { scc_id: 42, .. })
    ));

    let bad_tc = scc_cert(
        42,
        vec![member("all_tiers", 1)],
        vec![struct_edge()],
        TerminationProofWitness::StructuralDescent { member_param: 0 }, // misses embedded Theta!
    );
    let c_fail_tc = TraceOrderCert::new_with_bindings(
        alpha,
        fix.cert.disjoint_witnesses.clone(),
        fix.cert.hyperplane_witnesses.clone(),
        fix.cert.gen_lag_witnesses.clone(),
        fix.cert.wave_delay_witnesses.clone(),
        vec![bad_tc],
    );
    assert!(matches!(
        verify_trace_order_cert(&fix.module, &c_fail_tc, &fix.interner),
        Err(TraceOrderError::TerminationVerificationFailed { scc_id: 42, .. })
    ));

    // 4. Tier3WaveDelay: min_delay == 0, ungrounded scope/delay
    let mut m_wd0 = fix.module.clone();
    m_wd0.ddg_ranks[10].edge_rank = DdgEdgeRank::Tier3WaveDelay {
        delta_scope: 0,
        min_delay: 0,
    };
    let c_wd0 = rehash_cert(&m_wd0, &fix.interner, &fix.cert)?;
    assert!(matches!(
        verify_trace_order_cert(&m_wd0, &c_wd0, &fix.interner),
        Err(TraceOrderError::InvalidWaveDelay { min_delay: 0, .. })
    ));

    let mut m_unwd = fix.module.clone();
    m_unwd.ddg_ranks[10].edge_rank = DdgEdgeRank::Tier3WaveDelay {
        delta_scope: 0,
        min_delay: 9,
    };
    let c_unwd = rehash_cert(&m_unwd, &fix.interner, &fix.cert)?;
    assert!(matches!(
        verify_trace_order_cert(&m_unwd, &c_unwd, &fix.interner),
        Err(TraceOrderError::UngroundedWaveDelay { min_delay: 9, .. })
    ));

    // 5. StreamPlan scope & cycle failures
    let src = |id: u32| {
        mk_stage(
            id,
            0,
            StreamStageKind::Source {
                source_id: 1,
                initially_distinct: true,
            },
        )
    };
    let mk_plan = |stages: Vec<StreamStage>, out: u32| StreamPlan {
        stages,
        outputs: vec![StreamStageId(out)],
    };
    let enter1 = |id: u32, inp: u32, scope: u16| {
        mk_stage(
            id,
            scope,
            StreamStageKind::EnterScope {
                input: StreamStageId(inp),
                inner_scope: scope,
            },
        )
    };
    let dist = |id: u32, inp: u32| {
        mk_stage(
            id,
            0,
            StreamStageKind::Distinct {
                input: StreamStageId(inp),
            },
        )
    };
    let leave = |id, sc, inp| {
        mk_stage(
            id,
            sc,
            StreamStageKind::LeaveScope {
                input: StreamStageId(inp),
            },
        )
    };
    let delay = |id, sc, inp, depth| {
        mk_stage(
            id,
            sc,
            StreamStageKind::Delay {
                input: StreamStageId(inp),
                depth,
            },
        )
    };
    let nfix = |id, sc, inp, step_inc| {
        mk_stage(
            id,
            sc,
            StreamStageKind::NestedFixFeedback {
                input: StreamStageId(inp),
                step_inc,
            },
        )
    };
    let join = |id, sc, l, r| {
        mk_stage(
            id,
            sc,
            StreamStageKind::StreamJoin {
                left: StreamStageId(l),
                right: StreamStageId(r),
                one_sided_left_ephemeral: false,
            },
        )
    };
    let bad_scope_plans = vec![
        mk_plan(vec![src(9)], 0),
        mk_plan(vec![dist(0, 5)], 0),
        mk_plan(vec![dist(0, 0)], 0),
        mk_plan(vec![src(0)], 9),
        mk_plan(vec![src(0), enter1(1, 0, 2)], 1),
        mk_plan(vec![src(0), leave(1, 0, 0)], 1),
        mk_plan(vec![src(0), enter1(1, 0, 1), join(2, 0, 0, 1)], 2),
        mk_plan(vec![src(0), delay(1, 0, 0, 0)], 1),
        mk_plan(vec![src(0), nfix(1, 0, 0, 1)], 1),
        mk_plan(vec![src(0), enter1(1, 0, 1), dist(2, 1)], 2),
    ];
    for sp_bad in bad_scope_plans {
        let mut m = fix.module.clone();
        m.stream_plans = vec![sp_bad];
        let c = rehash_cert(&m, &fix.interner, &fix.cert)?;
        assert!(matches!(
            verify_trace_order_cert(&m, &c, &fix.interner),
            Err(TraceOrderError::InvalidStreamScope { plan_index: 0, .. })
        ));
    }

    // Erased-inner-scope cycle: 1(NestedFixFeedback,1<-3) -> 2(LeaveScope,0<-1) -> 3(EnterScope,1<-2).
    // Cycle has m(C)=0 and only inner delay at scope 1 -> Delta(C)=0 -> ZeroDelayStreamCycle!
    let erased_inner_cycle = mk_plan(
        vec![src(0), nfix(1, 1, 3, 1), leave(2, 0, 1), enter1(3, 2, 1)],
        2,
    );
    let mut m_cyc = fix.module.clone();
    m_cyc.stream_plans = vec![erased_inner_cycle];
    let c_cyc = rehash_cert(&m_cyc, &fix.interner, &fix.cert)?;
    assert!(matches!(
        verify_trace_order_cert(&m_cyc, &c_cyc, &fix.interner),
        Err(TraceOrderError::ZeroDelayStreamCycle { plan_index: 0, .. })
    ));

    // Valid nested scope-1 cycle inside an outer scope-0 Delay (multi-level Tarjan peel).
    let nested_two_level_ok = mk_plan(
        vec![
            src(0),
            delay(1, 0, 5, 2),
            enter1(2, 1, 1),
            nfix(3, 1, 4, 1),
            join(4, 1, 2, 3),
            leave(5, 0, 4),
        ],
        5,
    );
    let mut m_ok2 = fix.module.clone();
    m_ok2.stream_plans = vec![nested_two_level_ok];
    let c_ok2 = rehash_cert(&m_ok2, &fix.interner, &fix.cert)?;
    assert_eq!(
        verify_trace_order_cert(&m_ok2, &c_ok2, &fix.interner)?.grade,
        Grade::Proved
    );

    // 6. Invalid underlying ZIR module (node_spans table mismatch), both with and without term_certs
    let mut m_bad_zir = fix.module.clone();
    m_bad_zir.node_spans.pop();
    let c_bad_zir = rehash_cert(&m_bad_zir, &fix.interner, &fix.cert)?;
    assert!(matches!(
        verify_trace_order_cert(&m_bad_zir, &c_bad_zir, &fix.interner),
        Err(TraceOrderError::InvalidZirModule { .. })
    ));

    let mut m_bad_zir2 = m_bad_zir.clone();
    m_bad_zir2.ddg_ranks.truncate(1);
    let c_bad_zir2 = TraceOrderCert::new(
        alpha_hash_module(&m_bad_zir2, &fix.interner)?,
        vec![],
        vec![],
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m_bad_zir2, &c_bad_zir2, &fix.interner),
        Err(TraceOrderError::InvalidZirModule { .. })
    ));

    // Also cover alpha_hash_module error path (out-of-bounds entry FuncId)
    let mut m_bad_entry = ZirModule::new();
    m_bad_entry.entry = Some(zed_zir::FuncId(99));
    let c_bad_entry = TraceOrderCert::new(Digest::ZERO, vec![], vec![], vec![]);
    assert!(matches!(
        verify_trace_order_cert(&m_bad_entry, &c_bad_entry, &fix.interner),
        Err(TraceOrderError::InvalidZirModule { .. })
    ));
    Ok(())
}

#[test]
fn tier3_rec_call_grounding_rejects_divergent_unrelated_non_call_and_indirect() -> TestRes {
    let mut int = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let any_f = EdgeFact::typed(ZirType::Unknown);

    // Function 0: unconditionally diverging `inf(x) = inf(x + 1)`
    let (inf_fid, inf_body, inf_p) = b.begin_function(
        int.intern("inf"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, c1) = b.emit_const(inf_body, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, x_plus_1) = b.emit_prim(inf_body, PrimOp::Add, &[inf_p[0], c1], int_f.clone(), sp)?;
    let (_, v_inf_rec) = b.emit_apply(
        inf_body,
        ApplyTarget::Direct(inf_fid),
        &[x_plus_1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(inf_body, &v_inf_rec)?;

    // Function 1: trivial `ok() = 42` (`Acyclic`, SCC 99)
    let (ok_fid, ok_body, _) = b.begin_function(int.intern("ok"), &[], true, sp)?;
    let (_, c42) = b.emit_const(ok_body, ConstVal::Int(Int::from(42)), int_f.clone(), sp)?;
    b.set_region_results(ok_body, &[c42])?;

    // Function 2: caller with an indirect apply AND a direct entry call to `ok()`
    let (_, caller_body, cp) =
        b.begin_function(int.intern("caller"), &[ParamSpec::new(any_f)], true, sp)?;
    let (_, v_ind) = b.emit_apply(
        caller_body,
        ApplyTarget::Indirect,
        &[cp[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, v_ok_call) = b.emit_apply(
        caller_body,
        ApplyTarget::Direct(ok_fid),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, v_sum) = b.emit_prim(
        caller_body,
        PrimOp::Add,
        &[v_ind[0], v_ok_call[0]],
        int_f,
        sp,
    )?;
    b.set_region_results(caller_body, &[v_sum])?;

    let base_mod = b.finish();
    let ok_cert = scc_cert(
        99,
        vec![member("ok", 0)],
        Vec::new(),
        TerminationProofWitness::Acyclic,
    );

    // 1. Uncertified diverging `inf(x) = inf(x + 1)` in module MUST fail closed with
    //    `UncertifiedRecursiveScc` even when another function `ok()` has a valid cert!
    let mut m_inf = base_mod.clone();
    m_inf.ddg_ranks.push(ValueDdgRank::new(
        v_ok_call[0],
        None,
        DdgEdgeRank::Tier3RecCall { scc_id: 99 },
        VersionRank::new(1, 0),
    ));
    let c_inf = TraceOrderCert::new(
        alpha_hash_module(&m_inf, &int)?,
        Vec::new(),
        Vec::new(),
        vec![ok_cert.clone()],
    );
    assert_eq!(
        verify_trace_order_cert(&m_inf, &c_inf, &int),
        Err(TraceOrderError::UncertifiedRecursiveScc { func: inf_fid })
    );

    // 2. Non-call `Const` (c42), `Prim` (x_plus_1), `ApplyTarget::Indirect` (v_ind[0]), and
    //    unrelated call targeting SCC 99 -> UngroundedRecCall (with `inf` certified via FuelBounded)!
    let fuel_inf = scc_cert(
        100,
        vec![member("inf", 1)],
        vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: Vec::new(),
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        TerminationProofWitness::FuelBounded {
            fuel: 8,
            exhaust_atom: "fuelExhausted".to_owned(),
        },
    );
    let rk_t1 =
        |v, st| ValueDdgRank::new(v, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, st));
    for forged_val in [v_inf_rec[0], c42, x_plus_1, v_ind[0]] {
        let mut m = base_mod.clone();
        m.ddg_ranks = vec![
            rk_t1(inf_p[0], 0),
            rk_t1(c1, 1),
            rk_t1(cp[0], 2),
            ValueDdgRank::new(
                forged_val,
                None,
                DdgEdgeRank::Tier3RecCall { scc_id: 99 },
                VersionRank::new(1, 0),
            ),
        ];
        if forged_val == v_inf_rec[0] {
            m.ddg_ranks.push(rk_t1(x_plus_1, 3));
        }
        let c = TraceOrderCert::new(
            alpha_hash_module(&m, &int)?,
            Vec::new(),
            Vec::new(),
            vec![ok_cert.clone(), fuel_inf.clone()],
        );
        assert_eq!(
            verify_trace_order_cert(&m, &c, &int),
            Err(TraceOrderError::UngroundedRecCall {
                value: forged_val,
                scc_id: 99,
            })
        );
    }

    // 3. Positive control: external entry call `Apply(Direct(ok_fid))` with all recursive SCCs certified!
    let mut m_ok = base_mod;
    m_ok.ddg_ranks.push(ValueDdgRank::new(
        v_ok_call[0],
        None,
        DdgEdgeRank::Tier3RecCall { scc_id: 99 },
        VersionRank::new(1, 0),
    ));
    let c_ok = TraceOrderCert::new(
        alpha_hash_module(&m_ok, &int)?,
        Vec::new(),
        Vec::new(),
        vec![ok_cert, fuel_inf],
    );
    let rep = verify_trace_order_cert(&m_ok, &c_ok, &int)?;
    assert_eq!(rep.grade, Grade::Checked);
    assert_eq!(rep.tier3_count, 1);
    Ok(())
}
