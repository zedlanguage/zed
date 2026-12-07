#![forbid(unsafe_code)]
//! Unified tiny-TCB `TraceOrderCert` positive, Tier 1–2 adversarial, and binary
//! codec tests (`R5-03/ddg-trace-cert`).

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    CertError, DisjointWriteWitness, GenLagWitness, GenPlanRef, Grade, HyperplaneWitness,
    KIND_TERMINATION_CERT, KIND_TRACE_ORDER_CERT, LoopWitnessKind, TermCallEdge, TermEdgeOrigin,
    TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, TraceOrderCert, TraceOrderError, WaveDelayWitness,
    check_version_rank_order, compute_trace_order_cert_digest, decode_trace_order_cert,
    encode_trace_order_cert, verify_trace_order_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, EdgeFact, ElseArm, FrameAccessKind, FrameAccessSite,
    FrameBoundsProof, FrameVarWindowSpec, FrameWindowPlan, ModuleBuilder, NodeId, OrderTag,
    ParamSpec, PrimOp, RegionId, RegionKind, StreamEffect, StreamMapOp, StreamPlan, StreamStage,
    StreamStageId, StreamStageKind, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind,
    ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ValueDdgRank, ValueId, VersionRank,
    WaveScopeDepth, ZirModule, ZirType, alpha_hash_module,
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

fn valid_theta_plan_full_history(interner: &Interner) -> ThetaLoopPlan {
    ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 2,
            retention: ThetaRetentionSpec::FullHistory,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::ExactConst(4),
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        Span::synthetic(),
        interner,
    )
}

struct FullTierFixture {
    module: ZirModule,
    interner: Interner,
    cert: TraceOrderCert,
    plain_val: ValueId,
    ranked_src: ValueId,
    branch_val: ValueId,
    dw_val: ValueId,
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
    let (_, v_k4) = b.emit_const(body, ConstVal::Int(Int::from(4)), int_f.clone(), sp)?;
    let (_, v_k9) = b.emit_const(body, ConstVal::Int(Int::from(9)), int_f.clone(), sp)?;
    let (_, v_m0) = b.emit_prim(body, PrimOp::MapMake, &[], any_f.clone(), sp)?;
    let (_, v_m1) = b.emit_prim(
        body,
        PrimOp::MapSet,
        &[v_m0, v_zero, v_add],
        any_f.clone(),
        sp,
    )?;
    let (_, v_m2) = b.emit_prim(
        body,
        PrimOp::MapSet,
        &[v_m1, v_k4, v_add],
        any_f.clone(),
        sp,
    )?;
    let (_, v_sub) = b.emit_prim(
        body,
        PrimOp::MapSet,
        &[v_m2, v_k9, v_add],
        any_f.clone(),
        sp,
    )?;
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
            Some(v_m2),
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 7 },
            VersionRank::new(1, 3),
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
        ValueDdgRank::new(p[0], None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(
            v_flag,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            tvals[0],
            Some(v_zero),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(1, 2),
        ),
        ValueDdgRank::new(
            tvals[1],
            Some(v_ten),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(1, 3),
        ),
        ValueDdgRank::new(
            tvals[2],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(1, 4),
        ),
        ValueDdgRank::new(
            tvals[3],
            Some(tvals[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(1, 5),
        ),
        ValueDdgRank::new(
            tvals[4],
            Some(tvals[1]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(1, 6),
        ),
        ValueDdgRank::new(
            ep[0],
            Some(p[0]),
            DdgEdgeRank::Tier2BranchInduced,
            VersionRank::new(1, 7),
        ),
        ValueDdgRank::new(
            v_subterm,
            Some(ep[0]),
            DdgEdgeRank::Tier2BranchInduced,
            VersionRank::new(1, 8),
        ),
        ValueDdgRank::new(
            eb_c,
            None,
            DdgEdgeRank::Tier2BranchInduced,
            VersionRank::new(1, 9),
        ),
        ValueDdgRank::new(
            eh_c,
            None,
            DdgEdgeRank::Tier2BranchInduced,
            VersionRank::new(1, 10),
        ),
        ValueDdgRank::new(v_k4, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(v_k9, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(v_m0, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(
            v_m1,
            Some(v_add),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(1, 1),
        ),
        ValueDdgRank::new(
            v_m2,
            Some(v_m1),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(1, 2),
        ),
    ];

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
        plain_val: v_zero,
        ranked_src: v_ten,
        branch_val: v_t0,
        dw_val: v_sub,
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
fn trace_order_cert_full_tiers_1_2_3_and_codec_roundtrip() -> TestRes {
    assert!(check_version_rank_order(
        VersionRank::new(0, 0),
        VersionRank::new(0, 1)
    ));
    assert!(check_version_rank_order(
        VersionRank::new(0, 9),
        VersionRank::new(1, 0)
    ));
    assert!(!check_version_rank_order(
        VersionRank::new(1, 0),
        VersionRank::new(1, 0)
    ));
    assert!(!check_version_rank_order(
        VersionRank::new(2, 0),
        VersionRank::new(1, 9)
    ));

    let fix = build_full_tier_fixture(false)?;
    assert_eq!(
        fix.cert.cert_digest,
        compute_trace_order_cert_digest(&fix.cert)
    );
    let bytes = encode_trace_order_cert(&fix.cert);
    let decoded = decode_trace_order_cert(&bytes)?;
    assert_eq!(decoded, fix.cert);
    let rep = verify_trace_order_cert(&fix.module, &decoded, &fix.interner)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert_eq!(rep.tier1_count, 14);
    assert_eq!(rep.tier2_count, 9);
    assert_eq!(rep.tier3_count, 4);
    assert_eq!(rep.verified_stream_plans, 1);

    // FuelBounded SCC propagates Grade::Checked cleanly.
    let fix_fuel = build_full_tier_fixture(true)?;
    let rep_fuel = verify_trace_order_cert(&fix_fuel.module, &fix_fuel.cert, &fix_fuel.interner)?;
    assert_eq!(rep_fuel.grade, Grade::Checked);

    // ThetaLoopPlan FullHistory covers Tier3GenLag when bound via GenPlanRef::ThetaPlan(0).
    let mut m_theta = fix.module.clone();
    m_theta.frame_plans.clear();
    m_theta
        .theta_plans
        .push(valid_theta_plan_full_history(&fix.interner));
    let mut gl_theta = fix.cert.gen_lag_witnesses.clone();
    gl_theta[0].plan = GenPlanRef::ThetaPlan(0);
    let c_theta = rehash_cert(&m_theta, &fix.interner, &fix.cert)?
        .with_tier3_bindings(gl_theta, fix.cert.wave_delay_witnesses.clone());
    assert_eq!(
        verify_trace_order_cert(&m_theta, &c_theta, &fix.interner)?.grade,
        Grade::Proved
    );

    // Empty termination_certs fast-path (Tier 1 only).
    let mut int1 = Interner::new();
    let mut b1 = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, bd1, _) = b1.begin_function(int1.intern("t1"), &[], true, sp)?;
    let (_, v0) = b1.emit_const(bd1, ConstVal::Int(Int::zero()), int_f, sp)?;
    b1.set_region_results(bd1, &[v0])?;
    let mut m_t1 = b1.finish();
    m_t1.ddg_ranks.push(ValueDdgRank::new(
        v0,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    let c_t1 = TraceOrderCert::new(alpha_hash_module(&m_t1, &int1)?, vec![], vec![], vec![]);
    let r_t1 = verify_trace_order_cert(&m_t1, &c_t1, &int1)?;
    assert_eq!(r_t1.grade, Grade::Proved);
    assert_eq!(r_t1.tier1_count, 1);
    Ok(())
}

#[test]
fn trace_order_cert_rejects_every_tier1_tier2_adversarial_mutation() -> TestRes {
    let fix = build_full_tier_fixture(false)?;

    // 1. Tampered digest
    let mut bad_dig = fix.cert.clone();
    bad_dig.cert_digest = Digest::ZERO;
    assert_eq!(
        verify_trace_order_cert(&fix.module, &bad_dig, &fix.interner),
        Err(TraceOrderError::DigestMismatch)
    );

    // 2. Tampered module_alpha_hash
    let bad_hash = TraceOrderCert::new(
        Digest::ZERO,
        fix.cert.disjoint_witnesses.clone(),
        fix.cert.hyperplane_witnesses.clone(),
        fix.cert.termination_certs.clone(),
    );
    assert!(matches!(
        verify_trace_order_cert(&fix.module, &bad_hash, &fix.interner),
        Err(TraceOrderError::ModuleAlphaHashMismatch { .. })
    ));

    // 3. Out-of-bounds value and source
    let oob_vid = ValueId(999_999);
    let mut m_oob_v = fix.module.clone();
    m_oob_v.ddg_ranks.push(ValueDdgRank::new(
        oob_vid,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(9, 0),
    ));
    let c_oob_v = rehash_cert(&m_oob_v, &fix.interner, &fix.cert)?;
    assert!(matches!(
        verify_trace_order_cert(&m_oob_v, &c_oob_v, &fix.interner),
        Err(TraceOrderError::OutOfBoundsValue { value, .. }) if value == oob_vid
    ));

    let mut m_oob_s = fix.module.clone();
    m_oob_s.ddg_ranks[0].source = Some(oob_vid);
    let c_oob_s = rehash_cert(&m_oob_s, &fix.interner, &fix.cert)?;
    assert!(matches!(
        verify_trace_order_cert(&m_oob_s, &c_oob_s, &fix.interner),
        Err(TraceOrderError::OutOfBoundsValue { value, .. }) if value == oob_vid
    ));

    // 4. Duplicate ValueDdgRank
    let mut m_dup = fix.module.clone();
    m_dup.ddg_ranks.push(m_dup.ddg_ranks[0]);
    let c_dup = rehash_cert(&m_dup, &fix.interner, &fix.cert)?;
    assert!(matches!(
        verify_trace_order_cert(&m_dup, &c_dup, &fix.interner),
        Err(TraceOrderError::DuplicateValueRank { .. })
    ));

    // 5. Self-referential rank
    let mut m_self = fix.module.clone();
    m_self.ddg_ranks[0].source = Some(fix.plain_val);
    let c_self = rehash_cert(&m_self, &fix.interner, &fix.cert)?;
    assert!(matches!(
        verify_trace_order_cert(&m_self, &c_self, &fix.interner),
        Err(TraceOrderError::SelfReferentialRank { .. })
    ));

    // 6. Non-increasing VersionRank (equal & backward)
    let mut m_back = fix.module.clone();
    m_back.ddg_ranks[1].version_rank = VersionRank::new(0, 0);
    let c_back = rehash_cert(&m_back, &fix.interner, &fix.cert)?;
    assert!(matches!(
        verify_trace_order_cert(&m_back, &c_back, &fix.interner),
        Err(TraceOrderError::NonIncreasingVersionRank { value, upstream })
            if value == fix.ranked_src && upstream == fix.plain_val
    ));

    // 7. Ungrounded Tier2BranchInduced on plain straight-line value
    let mut m_unbr = fix.module.clone();
    m_unbr.ddg_ranks[0].edge_rank = DdgEdgeRank::Tier2BranchInduced;
    let c_unbr = rehash_cert(&m_unbr, &fix.interner, &fix.cert)?;
    assert_eq!(
        verify_trace_order_cert(&m_unbr, &c_unbr, &fix.interner),
        Err(TraceOrderError::UngroundedBranchInduced {
            value: fix.plain_val
        })
    );
    let _ = fix.branch_val;

    // 8. Tier2VersionedRead future epoch & source epoch mismatch
    let mut m_fut = fix.module.clone();
    m_fut.ddg_ranks[3].edge_rank = DdgEdgeRank::Tier2VersionedRead { ver_epoch: 5 };
    let c_fut = rehash_cert(&m_fut, &fix.interner, &fix.cert)?;
    assert!(matches!(
        verify_trace_order_cert(&m_fut, &c_fut, &fix.interner),
        Err(TraceOrderError::FutureVersionedRead { ver_epoch: 5, .. })
    ));

    let mut m_epm = fix.module.clone();
    m_epm.ddg_ranks[3].edge_rank = DdgEdgeRank::Tier2VersionedRead { ver_epoch: 1 };
    let c_epm = rehash_cert(&m_epm, &fix.interner, &fix.cert)?;
    assert!(matches!(
        verify_trace_order_cert(&m_epm, &c_epm, &fix.interner),
        Err(TraceOrderError::VersionedReadSourceEpochMismatch {
            ver_epoch: 1,
            source_epoch: 0,
            ..
        })
    ));

    // 9. DisjointWriteWitness: duplicate id, singleton, unsorted/dup keys, missing id
    let alpha = fix.cert.module_alpha_hash;
    let c_dup_dw = TraceOrderCert::new_with_bindings(
        alpha,
        vec![
            DisjointWriteWitness {
                witness_id: 7,
                target_value: fix.dw_val,
                region: fix.body,
                partition_keys: vec![0, 1],
            },
            DisjointWriteWitness {
                witness_id: 7,
                target_value: fix.dw_val,
                region: fix.body,
                partition_keys: vec![2, 3],
            },
        ],
        fix.cert.hyperplane_witnesses.clone(),
        fix.cert.gen_lag_witnesses.clone(),
        fix.cert.wave_delay_witnesses.clone(),
        fix.cert.termination_certs.clone(),
    );
    assert_eq!(
        verify_trace_order_cert(&fix.module, &c_dup_dw, &fix.interner),
        Err(TraceOrderError::DuplicateDisjointWitness { witness_id: 7 })
    );

    for bad_keys in [vec![1], vec![2, 2], vec![3, 1]] {
        let c_bad_dw = TraceOrderCert::new_with_bindings(
            alpha,
            vec![DisjointWriteWitness {
                witness_id: 7,
                target_value: fix.dw_val,
                region: fix.body,
                partition_keys: bad_keys,
            }],
            fix.cert.hyperplane_witnesses.clone(),
            fix.cert.gen_lag_witnesses.clone(),
            fix.cert.wave_delay_witnesses.clone(),
            fix.cert.termination_certs.clone(),
        );
        assert!(matches!(
            verify_trace_order_cert(&fix.module, &c_bad_dw, &fix.interner),
            Err(TraceOrderError::InvalidDisjointWitness { witness_id: 7, .. })
        ));
    }

    let c_miss_dw = TraceOrderCert::new_with_bindings(
        alpha,
        Vec::new(),
        fix.cert.hyperplane_witnesses.clone(),
        fix.cert.gen_lag_witnesses.clone(),
        fix.cert.wave_delay_witnesses.clone(),
        fix.cert.termination_certs.clone(),
    );
    assert!(matches!(
        verify_trace_order_cert(&fix.module, &c_miss_dw, &fix.interner),
        Err(TraceOrderError::MissingDisjointWitness { witness_id: 7, .. })
    ));
    Ok(())
}

#[test]
fn trace_order_cert_codec_rejects_malformed_payloads() -> TestRes {
    let fix = build_full_tier_fixture(false)?;
    let bytes = encode_trace_order_cert(&fix.cert);

    // Bad magic
    let mut bad_magic = bytes.clone();
    bad_magic[0] ^= 0xff;
    assert_eq!(
        decode_trace_order_cert(&bad_magic),
        Err(CertError::BadMagic)
    );

    // Unsupported version
    let mut bad_ver = bytes.clone();
    bad_ver[8] = 99;
    assert!(matches!(
        decode_trace_order_cert(&bad_ver),
        Err(CertError::UnsupportedVersion { found: 99 })
    ));

    // Wrong kind tag
    let mut bad_kind = bytes.clone();
    bad_kind[10] = KIND_TERMINATION_CERT;
    assert_eq!(
        decode_trace_order_cert(&bad_kind),
        Err(CertError::WrongKind {
            expected: KIND_TRACE_ORDER_CERT,
            found: KIND_TERMINATION_CERT,
        })
    );

    // Trailing byte
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(matches!(
        decode_trace_order_cert(&trailing),
        Err(CertError::TrailingBytes { .. })
    ));

    // Byte-by-byte truncation sweep
    for cut in 0..bytes.len() {
        assert!(
            decode_trace_order_cert(&bytes[..cut]).is_err(),
            "truncated trace order cert at {cut} must fail"
        );
    }

    // BigInt (> i64::MAX) inside hyperplane normal rejected with VarintOutOfRange
    let mut big = Vec::new();
    big.extend_from_slice(b"ZEDVCERT");
    big.extend_from_slice(&1u16.to_le_bytes());
    big.push(KIND_TRACE_ORDER_CERT);
    big.extend_from_slice(&[0u8; 32]); // module_alpha_hash
    big.push(0); // 0 disjoint witnesses
    big.push(1); // 1 hyperplane witness
    big.push(1); // schedule_id = 1
    big.push(0); // target_value = 0
    big.push(0); // region = 0
    big.push(1); // normal len = 1
    big.push(9); // 9-byte BigInt (> i64::MAX)
    big.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 1]);
    big.push(0); // 0 deps
    big.push(0); // 0 gen_lag witnesses
    big.push(0); // 0 wave_delay witnesses
    big.push(0); // 0 term certs
    big.extend_from_slice(&[0u8; 32]); // digest
    assert!(matches!(
        decode_trace_order_cert(&big),
        Err(CertError::VarintOutOfRange { .. })
    ));
    Ok(())
}
