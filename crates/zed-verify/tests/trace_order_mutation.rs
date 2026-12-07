#![forbid(unsafe_code)]
//! Deterministic adversarial mutation audit for [`TraceOrderCert`] and
//! [`TerminationCert`] (`R5-03/ddg-strat-audit`).
//!
//! Constructs clean `Grade::Proved` baseline certificates spanning every
//! Tier 1–3 witness kind (`Tier1Static`, `Tier2BranchInduced`,
//! `Tier2VersionedRead`, `Tier2DisjointWrite`, `Tier3GenLag`,
//! `Tier3Hyperplane`, `Tier3RecCall` with `RecursiveWithLoops`, and
//! `Tier3WaveDelay` on scoped `EnterScope`/`LeaveScope` streams), then applies
//! `>= 40` single-point semantic and wire-format adversarial mutators and
//! enforces `false_accepts == 0`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::termination::{
    build_guarded_linear_decrease_witness, verify_termination_cert_against_zir,
};
use zed_verify::{
    DisjointWriteWitness, GenLagWitness, GenPlanRef, Grade, HyperplaneWitness,
    KIND_TERMINATION_CERT, LoopWitnessKind, NumericEdgeWitness, SlotNumericWitness, TermCallEdge,
    TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec,
    TerminationProofWitness, TerminationSccCert, TraceOrderCert, WaveDelayWitness,
    decode_trace_order_cert, encode_trace_order_cert, verify_trace_order_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, DomainSummary, EdgeFact, ElseArm, FrameAccessKind,
    FrameAccessSite, FrameBoundsProof, FrameVarWindowSpec, FrameWindowPlan, IntInterval,
    ModuleBuilder, NodeId, OrderTag, ParamSpec, PrimOp, RegionId, RegionKind, StreamEffect,
    StreamPlan, StreamStage, StreamStageId, StreamStageKind, ThetaRetentionSpec,
    ThetaStepCountSpec, ValueDdgRank, ValueId, VersionRank, WaveScopeDepth, ZirModule, ZirType,
    alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;
type MutantFn = fn(&mut Baseline);

struct Baseline {
    module: ZirModule,
    interner: Interner,
    cert: TraceOrderCert,
    v_const: ValueId,
    v_rec_call: ValueId,
    k9_node: NodeId,
}

fn nat_fact() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::at_least(
            Int::zero(),
        ))),
        ..EdgeFact::default()
    }
}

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

fn valid_scoped_stream() -> StreamPlan {
    use StreamStageKind as K;
    StreamPlan {
        stages: vec![
            mk_stage(
                0,
                0,
                K::Delay {
                    input: StreamStageId(3),
                    depth: 2,
                },
            ),
            mk_stage(
                1,
                1,
                K::EnterScope {
                    input: StreamStageId(0),
                    inner_scope: 1,
                },
            ),
            mk_stage(
                2,
                1,
                K::NestedFixFeedback {
                    input: StreamStageId(1),
                    step_inc: 1,
                },
            ),
            mk_stage(
                3,
                0,
                K::LeaveScope {
                    input: StreamStageId(2),
                },
            ),
        ],
        outputs: vec![StreamStageId(3)],
    }
}

fn valid_frame_plan(cap: u32, interner: &Interner) -> Result<FrameWindowPlan, Box<dyn Error>> {
    let sp = Span::synthetic();
    let var = FrameVarWindowSpec {
        slot: 0,
        ty: ZirType::Int,
        local: false,
        max_lookback: cap,
        retention: ThetaRetentionSpec::FixedRing(cap),
        sentinel_depth: cap,
        may_carry_skipped_sentinel: false,
        debug_name: None,
    };
    let site = FrameAccessSite {
        var_slot: 0,
        kind: FrameAccessKind::RelativeLookback { dist: 1 },
        bounds: FrameBoundsProof::StaticallyProved,
        min_step_at_site: 1,
        span: sp,
    };
    Ok(FrameWindowPlan::new(
        vec![var],
        ThetaStepCountSpec::ExactConst(4),
        None,
        false,
        vec![site],
        sp,
        interner,
    )?)
}

fn num_edge_dec() -> TermCallEdge {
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
            witness: build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one()),
        }],
    }
}

fn build_baseline() -> Result<Baseline, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let nat_f = nat_fact();

    let (fid, body, p) = b.begin_function(
        interner.intern("audit_rec"),
        &[ParamSpec::new(nat_f.clone())],
        true,
        sp,
    )?;
    let (_, v_zero) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, v_ten) = b.emit_const(body, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (theta_nid, v_loop, tvals) = emit_finite_for_theta(&mut b, body, v_zero, v_ten)?;
    let (_, v_add) = b.emit_prim(body, PrimOp::Add, &[v_zero, v_ten], int_f.clone(), sp)?;
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let (_, v_k4) = b.emit_const(body, ConstVal::Int(Int::from(4)), int_f.clone(), sp)?;
    let (k9_node, v_k9) = b.emit_const(body, ConstVal::Int(Int::from(9)), int_f.clone(), sp)?;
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
    let (_, v_sub) = b.emit_prim(body, PrimOp::MapSet, &[v_m2, v_k9, v_add], any_f, sp)?;
    let (_, v_mul) = b.emit_prim(body, PrimOp::Mul, &[v_loop, v_ten], int_f.clone(), sp)?;
    let (_, cond) = b.emit_prim(body, PrimOp::Le, &[p[0], v_zero], bool_f, sp)?;

    let (br_e, ep) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_f.clone())])?;
    let (_, one) = b.emit_const(br_e, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, dec) = b.emit_prim(br_e, PrimOp::Sub, &[ep[0], one], int_f.clone(), sp)?;
    let (_, v_rec) = b.emit_apply(
        br_e,
        ApplyTarget::Direct(fid),
        &[dec],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(br_e, &v_rec)?;

    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_f)])?;
    let (_, c0) = b.emit_const(br_t, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(br_t, &[c0])?;
    let (_, gout) = b.emit_gamma(
        body,
        cond,
        &[p[0]],
        &[br_e, br_t],
        std::slice::from_ref(&int_f),
        sp,
    )?;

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
    let (_, eout) = b.emit_else_handle(
        body,
        eb,
        &[arm],
        None,
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, v_fin) = b.emit_prim(body, PrimOp::Add, &[gout[0], eout[0]], int_f.clone(), sp)?;
    b.set_region_results(body, &[v_fin])?;

    let (other_fid, other_body, _) =
        b.begin_function(interner.intern("unrelated"), &[], false, sp)?;
    let (_, o_c) = b.emit_const(other_body, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    b.set_region_results(other_body, &[o_c])?;
    let (_, caller_body, _) = b.begin_function(interner.intern("caller"), &[], false, sp)?;
    let (_, v_other_call) = b.emit_apply(
        caller_body,
        ApplyTarget::Direct(other_fid),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(caller_body, &v_other_call)?;

    let mut module = b.finish();
    module.frame_plans.push(valid_frame_plan(2, &interner)?);
    module.stream_plans.push(valid_scoped_stream());
    let rk = |v, s, e, ep, st| ValueDdgRank::new(v, s, e, VersionRank::new(ep, st));
    module.ddg_ranks = vec![
        rk(v_zero, None, DdgEdgeRank::Tier1Static, 0, 0),
        rk(v_ten, Some(v_zero), DdgEdgeRank::Tier1Static, 0, 1),
        rk(
            v_add,
            Some(v_ten),
            DdgEdgeRank::Tier2VersionedRead { ver_epoch: 0 },
            1,
            0,
        ),
        rk(
            v_sub,
            Some(v_m2),
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 7 },
            1,
            3,
        ),
        rk(
            v_loop,
            Some(v_sub),
            DdgEdgeRank::Tier3GenLag {
                min_lag: 1,
                max_window: 2,
            },
            2,
            0,
        ),
        rk(
            v_mul,
            Some(v_loop),
            DdgEdgeRank::Tier3Hyperplane { schedule_id: 11 },
            2,
            1,
        ),
        rk(
            v_rec[0],
            Some(v_mul),
            DdgEdgeRank::Tier3RecCall { scc_id: 42 },
            2,
            2,
        ),
        rk(
            gout[0],
            Some(v_rec[0]),
            DdgEdgeRank::Tier2BranchInduced,
            2,
            3,
        ),
        rk(eout[0], Some(v_ten), DdgEdgeRank::Tier2BranchInduced, 2, 4),
        rk(
            v_fin,
            Some(gout[0]),
            DdgEdgeRank::Tier3WaveDelay {
                delta_scope: 0,
                min_delay: 2,
            },
            3,
            0,
        ),
        rk(p[0], None, DdgEdgeRank::Tier1Static, 0, 0),
        rk(cond, Some(p[0]), DdgEdgeRank::Tier1Static, 0, 2),
        rk(tvals[0], Some(v_zero), DdgEdgeRank::Tier1Static, 1, 2),
        rk(tvals[1], Some(v_ten), DdgEdgeRank::Tier1Static, 1, 3),
        rk(tvals[2], None, DdgEdgeRank::Tier1Static, 1, 4),
        rk(tvals[3], Some(tvals[0]), DdgEdgeRank::Tier1Static, 1, 5),
        rk(tvals[4], Some(tvals[1]), DdgEdgeRank::Tier1Static, 1, 6),
        rk(ep[0], Some(p[0]), DdgEdgeRank::Tier2BranchInduced, 1, 7),
        rk(one, None, DdgEdgeRank::Tier2BranchInduced, 1, 8),
        rk(dec, Some(ep[0]), DdgEdgeRank::Tier2BranchInduced, 1, 9),
        rk(c0, None, DdgEdgeRank::Tier2BranchInduced, 1, 10),
        rk(eb_c, None, DdgEdgeRank::Tier2BranchInduced, 1, 11),
        rk(eh_c, None, DdgEdgeRank::Tier2BranchInduced, 1, 12),
        rk(v_k4, None, DdgEdgeRank::Tier1Static, 0, 1),
        rk(v_k9, None, DdgEdgeRank::Tier1Static, 0, 1),
        rk(v_m0, None, DdgEdgeRank::Tier1Static, 0, 1),
        rk(v_m1, Some(v_add), DdgEdgeRank::Tier1Static, 1, 1),
        rk(v_m2, Some(v_m1), DdgEdgeRank::Tier1Static, 1, 2),
    ];

    let tc = TerminationCert::new(TerminationSccCert {
        scc_id: 42,
        members: vec![member("audit_rec", 1)],
        call_edges: vec![num_edge_dec()],
        proof: TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            }),
            embedded_loops: vec![LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let alpha = alpha_hash_module(&module, &interner)?;
    let cert = TraceOrderCert::new_with_bindings(
        alpha,
        vec![DisjointWriteWitness {
            witness_id: 7,
            target_value: v_sub,
            region: body,
            partition_keys: vec![0, 4, 9],
        }],
        vec![HyperplaneWitness {
            schedule_id: 11,
            target_value: v_mul,
            region: body,
            normal: vec![1, 2],
            deps: vec![vec![1, 0], vec![0, 1], vec![-1, 1]],
        }],
        vec![GenLagWitness {
            target_value: v_loop,
            theta_node: theta_nid,
            plan: GenPlanRef::FramePlan(0),
            var_slot: 0,
        }],
        vec![WaveDelayWitness {
            target_value: v_fin,
            plan_index: 0,
            stage_id: 0,
        }],
        vec![tc],
    );
    Ok(Baseline {
        module,
        interner,
        cert,
        v_const: v_zero,
        v_rec_call: v_other_call[0],
        k9_node,
    })
}

fn rehash(
    m: &ZirModule,
    i: &Interner,
    c: &TraceOrderCert,
) -> Result<TraceOrderCert, Box<dyn Error>> {
    let alpha = alpha_hash_module(m, i)?;
    Ok(TraceOrderCert::new_with_bindings(
        alpha,
        c.disjoint_witnesses.clone(),
        c.hyperplane_witnesses.clone(),
        c.gen_lag_witnesses.clone(),
        c.wave_delay_witnesses.clone(),
        c.termination_certs.clone(),
    ))
}

fn check_mutant(name: &str, accepted: bool, tested: &mut usize, false_accepts: &mut Vec<String>) {
    *tested += 1;
    if accepted {
        false_accepts.push(name.to_owned());
    }
}

fn semantic_mutants() -> Vec<(&'static str, bool, MutantFn)> {
    vec![
        // Group A: Hash, Rank, and Tier 1-2 Semantic Mutants (14)
        ("A01_flip_cert_digest", false, |b| {
            let mut raw = *b.cert.cert_digest.as_bytes();
            raw[0] ^= 0xFF;
            b.cert.cert_digest = zed_hash::Digest::from_bytes(raw);
        }),
        ("A02_flip_module_alpha_hash", false, |b| {
            let mut raw = *b.cert.module_alpha_hash.as_bytes();
            raw[31] ^= 0x01;
            b.cert = TraceOrderCert::new(
                zed_hash::Digest::from_bytes(raw),
                b.cert.disjoint_witnesses.clone(),
                b.cert.hyperplane_witnesses.clone(),
                b.cert.termination_certs.clone(),
            );
        }),
        ("A03_backward_version_rank", true, |b| {
            b.module.ddg_ranks[0].version_rank = VersionRank::new(5, 0);
            b.module.ddg_ranks[1].version_rank = VersionRank::new(4, 9);
        }),
        ("A04_equal_version_rank", true, |b| {
            b.module.ddg_ranks[1].version_rank = b.module.ddg_ranks[0].version_rank;
        }),
        ("A05_self_edge_source_eq_target", true, |b| {
            b.module.ddg_ranks[0].source = Some(b.module.ddg_ranks[0].value);
        }),
        ("A06_oob_target_value_id", true, |b| {
            b.module.ddg_ranks[0].value = ValueId(99_999);
        }),
        ("A07_oob_source_value_id", true, |b| {
            b.module.ddg_ranks[1].source = Some(ValueId(88_888));
        }),
        ("A08_duplicate_value_ddg_rank", true, |b| {
            let dup = b.module.ddg_ranks[0];
            b.module.ddg_ranks.push(dup);
        }),
        ("A09_ungrounded_branch_induced_on_const", true, |b| {
            b.module.ddg_ranks[1].edge_rank = DdgEdgeRank::Tier2BranchInduced;
        }),
        ("A10_versioned_read_future_epoch", true, |b| {
            b.module.ddg_ranks[2].edge_rank = DdgEdgeRank::Tier2VersionedRead { ver_epoch: 1 };
        }),
        ("A11_versioned_read_source_epoch_mismatch", true, |b| {
            b.module.ddg_ranks[2].version_rank = VersionRank::new(3, 0);
            b.module.ddg_ranks[2].edge_rank = DdgEdgeRank::Tier2VersionedRead { ver_epoch: 2 };
        }),
        ("A12_disjoint_write_missing_witness_id", true, |b| {
            b.module.ddg_ranks[3].edge_rank = DdgEdgeRank::Tier2DisjointWrite { witness_id: 999 };
        }),
        ("A13_disjoint_write_singleton_partition", true, |b| {
            b.cert.disjoint_witnesses[0].partition_keys = vec![0];
        }),
        ("A14_disjoint_write_duplicate_keys", true, |b| {
            b.cert.disjoint_witnesses[0].partition_keys = vec![0, 4, 4];
        }),
        ("A15_disjoint_keys_collide_in_module", true, |b| {
            if let Some(zed_zir::NodeKind::Const(cid)) =
                b.module.nodes.get(b.k9_node).map(|n| n.kind)
                && let Some(slot) = b.module.consts.get_mut(cid)
            {
                *slot = ConstVal::Int(Int::from(4));
            }
        }),
        // Group B: Tier 3 Generation, Hyperplane, RecCall, and Scoped Wave Mutants (25)
        ("B01_gen_lag_zero_min_lag", true, |b| {
            b.module.ddg_ranks[4].edge_rank = DdgEdgeRank::Tier3GenLag {
                min_lag: 0,
                max_window: 2,
            };
        }),
        ("B02_gen_lag_max_window_lt_min_lag", true, |b| {
            b.module.ddg_ranks[4].edge_rank = DdgEdgeRank::Tier3GenLag {
                min_lag: 2,
                max_window: 1,
            };
        }),
        ("B03_gen_lag_exceeds_frame_retention", true, |b| {
            b.module.ddg_ranks[4].edge_rank = DdgEdgeRank::Tier3GenLag {
                min_lag: 1,
                max_window: 5,
            };
        }),
        ("B04_gen_lag_missing_frame_plan", true, |b| {
            b.module.frame_plans.clear();
        }),
        ("B05_hyperplane_missing_schedule_id", true, |b| {
            b.module.ddg_ranks[5].edge_rank = DdgEdgeRank::Tier3Hyperplane { schedule_id: 404 };
        }),
        ("B06_hyperplane_duplicate_schedule_id", true, |b| {
            let dup = b.cert.hyperplane_witnesses[0].clone();
            b.cert.hyperplane_witnesses.push(dup);
        }),
        ("B07_hyperplane_empty_normal", true, |b| {
            b.cert.hyperplane_witnesses[0].normal.clear();
        }),
        ("B08_hyperplane_empty_deps", true, |b| {
            b.cert.hyperplane_witnesses[0].deps.clear();
        }),
        ("B09_hyperplane_dim_mismatch", true, |b| {
            b.cert.hyperplane_witnesses[0].deps[0] = vec![1, 0, 0];
        }),
        ("B10_hyperplane_zero_dot_product", true, |b| {
            b.cert.hyperplane_witnesses[0].deps.push(vec![-2, 1]);
        }),
        ("B11_hyperplane_negative_dot_product", true, |b| {
            b.cert.hyperplane_witnesses[0].deps.push(vec![-3, 1]);
        }),
        ("B12_hyperplane_i64_min_negative_dot", true, |b| {
            b.cert.hyperplane_witnesses[0].normal = vec![i64::MIN];
            b.cert.hyperplane_witnesses[0].deps = vec![vec![1]];
        }),
        ("B13_rec_call_missing_scc_cert", true, |b| {
            b.module.ddg_ranks[6].edge_rank = DdgEdgeRank::Tier3RecCall { scc_id: 99 };
        }),
        ("B14_rec_call_duplicate_scc_id", true, |b| {
            let dup = b.cert.termination_certs[0].clone();
            b.cert.termination_certs.push(dup);
        }),
        ("B15_rec_call_on_const_value", true, |b| {
            b.module.ddg_ranks[6].value = b.v_const;
            b.module.ddg_ranks.remove(0);
        }),
        ("B16_rec_call_unrelated_callee", true, |b| {
            b.module.ddg_ranks[6].value = b.v_rec_call;
        }),
        ("B17_wave_delay_zero_min_delay", true, |b| {
            b.module.ddg_ranks[9].edge_rank = DdgEdgeRank::Tier3WaveDelay {
                delta_scope: 0,
                min_delay: 0,
            };
        }),
        ("B18_wave_delay_exceeds_plan_delay", true, |b| {
            b.module.ddg_ranks[9].edge_rank = DdgEdgeRank::Tier3WaveDelay {
                delta_scope: 0,
                min_delay: 3,
            };
        }),
        ("B19_wave_unbalanced_enter_leave_scope", true, |b| {
            b.module.stream_plans[0].stages[3].scope = WaveScopeDepth(1);
        }),
        ("B20_wave_zero_delay_erased_inner_advance", true, |b| {
            b.module.stream_plans[0].stages[0].kind = StreamStageKind::Delay {
                input: StreamStageId(3),
                depth: 0,
            };
        }),
        ("B21_r5_u1_missing_term_cert_uncertified_scc", true, |b| {
            b.module.ddg_ranks.remove(6);
            b.module.ddg_ranks[6].source = Some(b.module.ddg_ranks[5].value);
            b.cert.termination_certs.clear();
        }),
        ("B22_r5_u1_versioned_read_none_source", true, |b| {
            b.module.ddg_ranks[2].source = None;
        }),
        ("B23_r5_u1_disjoint_witness_wrong_target", true, |b| {
            b.cert.disjoint_witnesses[0].target_value = b.v_const;
        }),
        ("B24_r5_u1_hyperplane_witness_wrong_target", true, |b| {
            b.cert.hyperplane_witnesses[0].target_value = b.v_const;
        }),
        ("B25_r5_u1_vacuous_empty_ddg_ranks", true, |b| {
            b.module.ddg_ranks.clear();
            b.cert.disjoint_witnesses.clear();
            b.cert.hyperplane_witnesses.clear();
            b.cert.gen_lag_witnesses.clear();
            b.cert.wave_delay_witnesses.clear();
        }),
        // Group D: Embedded TerminationCert & ZIR Integrity Mutants (6)
        ("D01_term_tampered_farkas_coeff", true, |b| {
            let mut scc = b.cert.termination_certs[0].scc.clone();
            if let NumericEdgeWitness::LinearDecrease { decrease, .. } =
                &mut scc.call_edges[0].numeric_witnesses[0].witness
            {
                decrease.problem.premises[0].bound = Int::from(99);
            }
            b.cert.termination_certs[0] = TerminationCert::new(scc);
        }),
        ("D02_term_non_tail_preallocated_claim", true, |b| {
            let mut scc = b.cert.termination_certs[0].scc.clone();
            scc.claim_preallocated = true;
            scc.claimed_static_bytes = Some(64);
            b.cert.termination_certs[0] = TerminationCert::new(scc);
        }),
        ("D03_term_uncertified_embedded_theta", true, |b| {
            let mut scc = b.cert.termination_certs[0].scc.clone();
            scc.proof = TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            };
            b.cert.termination_certs[0] = TerminationCert::new(scc);
        }),
        ("D04_term_nested_recursive_with_loops", true, |b| {
            let mut scc = b.cert.termination_certs[0].scc.clone();
            scc.proof = TerminationProofWitness::RecursiveWithLoops {
                recursion: Box::new(TerminationProofWitness::RecursiveWithLoops {
                    recursion: Box::new(TerminationProofWitness::NumericDescent {
                        member_param: 0,
                        lower_bound: Int::zero(),
                    }),
                    embedded_loops: vec![LoopWitnessKind::FiniteFor {
                        domain_is_finite: true,
                    }],
                }),
                embedded_loops: vec![LoopWitnessKind::FiniteFor {
                    domain_is_finite: true,
                }],
            };
            b.cert.termination_certs[0] = TerminationCert::new(scc);
        }),
        ("D05_term_forged_finite_for_false_domain", true, |b| {
            let mut scc = b.cert.termination_certs[0].scc.clone();
            scc.proof = TerminationProofWitness::RecursiveWithLoops {
                recursion: Box::new(TerminationProofWitness::NumericDescent {
                    member_param: 0,
                    lower_bound: Int::zero(),
                }),
                embedded_loops: vec![LoopWitnessKind::FiniteFor {
                    domain_is_finite: false,
                }],
            };
            b.cert.termination_certs[0] = TerminationCert::new(scc);
        }),
        ("D06_invalid_zir_module_missing_span", true, |b| {
            let _ = b.module.node_spans.pop();
        }),
    ]
}

#[test]
fn adversarial_mutation_audit_zero_false_accepts() -> TestRes {
    let base = build_baseline()?;
    let base_rep = verify_trace_order_cert(&base.module, &base.cert, &base.interner)?;
    assert_eq!(base_rep.grade, Grade::Proved);
    let encoded_base = encode_trace_order_cert(&base.cert);
    assert_eq!(decode_trace_order_cert(&encoded_base)?, base.cert);

    let mut tested = 0usize;
    let mut false_accepts: Vec<String> = Vec::new();

    for (name, do_rehash, mutate) in semantic_mutants() {
        let mut b = build_baseline()?;
        mutate(&mut b);
        if do_rehash {
            b.cert = rehash(&b.module, &b.interner, &b.cert)?;
        }
        let accepted = verify_trace_order_cert(&b.module, &b.cert, &b.interner).is_ok();
        check_mutant(name, accepted, &mut tested, &mut false_accepts);
    }

    // Group C: Canonical Binary Wire Codec Mutants (8)
    let mut bad_magic = encoded_base.clone();
    bad_magic[0] ^= 0x01;
    check_mutant(
        "C01_codec_bad_magic",
        decode_trace_order_cert(&bad_magic).is_ok(),
        &mut tested,
        &mut false_accepts,
    );

    let mut bad_ver = encoded_base.clone();
    bad_ver[8] ^= 0x01;
    check_mutant(
        "C02_codec_bad_version",
        decode_trace_order_cert(&bad_ver).is_ok(),
        &mut tested,
        &mut false_accepts,
    );

    let mut bad_kind = encoded_base.clone();
    bad_kind[10] = KIND_TERMINATION_CERT;
    check_mutant(
        "C03_codec_wrong_kind_tag",
        decode_trace_order_cert(&bad_kind).is_ok(),
        &mut tested,
        &mut false_accepts,
    );

    check_mutant(
        "C04_codec_truncated_body",
        decode_trace_order_cert(&encoded_base[..encoded_base.len() - 1]).is_ok(),
        &mut tested,
        &mut false_accepts,
    );

    let mut trailing = encoded_base.clone();
    trailing.push(0x00);
    check_mutant(
        "C05_codec_trailing_byte",
        decode_trace_order_cert(&trailing).is_ok(),
        &mut tested,
        &mut false_accepts,
    );

    let mut flipped_wire = encoded_base.clone();
    let last_idx = flipped_wire.len() - 1;
    flipped_wire[last_idx] ^= 0x80;
    let wire_accepts = match decode_trace_order_cert(&flipped_wire) {
        Ok(dec) => verify_trace_order_cert(&base.module, &dec, &base.interner).is_ok(),
        Err(_) => false,
    };
    check_mutant(
        "C06_codec_tampered_embedded_digest",
        wire_accepts,
        &mut tested,
        &mut false_accepts,
    );

    let mut huge_count = encoded_base.clone();
    huge_count[43] = 0xFF;
    check_mutant(
        "C07_codec_corrupted_disjoint_count",
        decode_trace_order_cert(&huge_count).is_ok(),
        &mut tested,
        &mut false_accepts,
    );

    let mut bad_varint = encoded_base[..43].to_vec();
    bad_varint.extend_from_slice(&[0x80, 0x00]);
    check_mutant(
        "C08_codec_non_canonical_varint",
        decode_trace_order_cert(&bad_varint).is_ok(),
        &mut tested,
        &mut false_accepts,
    );

    // Standalone `verify_termination_cert_against_zir` negative control.
    let mut bad_scc = base.cert.termination_certs[0].scc.clone();
    bad_scc.proof = TerminationProofWitness::NumericDescent {
        member_param: 0,
        lower_bound: Int::zero(),
    };
    let bad_tc = TerminationCert::new(bad_scc);
    let standalone_ok =
        verify_termination_cert_against_zir(&bad_tc, &base.module, &base.interner).is_ok();
    check_mutant(
        "D07_standalone_term_zir_missing_embedded_theta",
        standalone_ok,
        &mut tested,
        &mut false_accepts,
    );

    eprintln!(
        "trace_order_mutation_audit: tested={tested} rejected={} false_accepts={}",
        tested - false_accepts.len(),
        false_accepts.len()
    );
    assert!(
        tested >= 40,
        "expected >= 40 deterministic adversarial mutants, ran {tested}"
    );
    assert!(
        false_accepts.is_empty(),
        "adversarial mutants falsely accepted: {false_accepts:?}"
    );
    Ok(())
}
