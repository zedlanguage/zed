#![forbid(unsafe_code)]
//! Regression tests for `TraceOrderCert` tiny-TCB grounding (`R5-U1`):
//! - Recursive call-graph SCC completeness (`inf_rec`, mutual recursion, lambda recursion),
//! - Direct SSA operand and RVSDG region-boundary rank ordering (`F2(i)`, `F2(ii)`),
//! - Mandatory ranked `source` on `entry.source` and `Tier2VersionedRead` (`F2(iii)`, `F2(iv)`),
//! - Value/region/plan-bound witnesses with zero global pooling (`R5-O-B1(3)`, `F2(v)`),
//! - Upward stream scope jump (`0 -> 5`) and `TumblingWindow`/`FusedPushPull`/`KeyMod` checks,
//! - Vacuous empty `ddg_ranks` rejection and extended binary codec error paths.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    CertError, DisjointWriteWitness, GenLagWitness, GenPlanRef, Grade, HyperplaneWitness,
    KIND_TRACE_ORDER_CERT, TraceOrderCert, TraceOrderError, TraceOrderReport, WaveDelayWitness,
    decode_trace_order_cert, encode_trace_order_cert, verify_trace_order_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, EdgeFact, FrameVarWindowSpec, FrameWindowPlan,
    FusedChainStep, FusedTerminalFold, KeyExtractorOp, ModuleBuilder, NodeId, OrderTag, ParamSpec,
    PatchDomainPrune, PatchOpKind, PatchPlan, PatchTargetKind, PrimOp, RegionId, RegionKind,
    StreamEffect, StreamFoldOp, StreamMapOp, StreamPlan, StreamStage, StreamStageId,
    StreamStageKind, ThetaRetentionSpec, ThetaStepCountSpec, ValueDdgRank, ValueId, VersionRank,
    WaveScopeDepth, ZirEdgeInvertibility, ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;
type AddModule = (ZirModule, Interner, RegionId, ValueId, ValueId, ValueId);

fn add_module() -> Result<AddModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, body, _) = b.begin_function(interner.intern("f"), &[], false, sp)?;
    let (_, va) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, vb) = b.emit_const(body, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, vc) = b.emit_prim(body, PrimOp::Add, &[va, vb], int_f, sp)?;
    b.set_region_results(body, &[vc])?;
    Ok((b.finish(), interner, body, va, vb, vc))
}

fn verify_plain(
    module: &ZirModule,
    interner: &Interner,
) -> Result<Result<TraceOrderReport, TraceOrderError>, Box<dyn Error>> {
    let cert = TraceOrderCert::new(alpha_hash_module(module, interner)?, vec![], vec![], vec![]);
    Ok(verify_trace_order_cert(module, &cert, interner))
}

fn mk_stage(id: u32, region_id: u32, scope: u16, kind: StreamStageKind) -> StreamStage {
    StreamStage {
        id: StreamStageId(id),
        region_id,
        scope: WaveScopeDepth(scope),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    }
}

fn frame_plan(
    retention: ThetaRetentionSpec,
    steps: u64,
    interner: &Interner,
) -> Result<FrameWindowPlan, Box<dyn Error>> {
    let var = FrameVarWindowSpec {
        slot: 0,
        ty: ZirType::Int,
        local: false,
        max_lookback: match retention {
            ThetaRetentionSpec::InPlaceZero => 0,
            ThetaRetentionSpec::FixedRing(c) | ThetaRetentionSpec::BoundedHistory(c) => c,
            ThetaRetentionSpec::FullHistory => 2,
        },
        retention,
        sentinel_depth: 0,
        may_carry_skipped_sentinel: false,
        debug_name: None,
    };
    Ok(FrameWindowPlan::new(
        vec![var],
        ThetaStepCountSpec::ExactConst(steps),
        None,
        false,
        Vec::new(),
        Span::synthetic(),
        interner,
    )?)
}

#[test]
fn operand_order_unranked_source_versioned_read_and_vacuous_ranks() -> TestRes {
    // 1. Vacuous empty ddg_ranks on non-empty module rejected; truly empty module accepted.
    let (empty_nodes_mod, int0) = (ZirModule::new(), Interner::new());
    let empty_rep = verify_plain(&empty_nodes_mod, &int0)??;
    assert_eq!(empty_rep.grade, Grade::Proved);
    assert_eq!(empty_rep.tier1_count, 0);

    let (mut module, interner, _body, va, vb, vc) = add_module()?;
    assert!(matches!(
        verify_plain(&module, &interner)?,
        Err(TraceOrderError::EmptyDdgRanks { node_count: 3 })
    ));

    // 2. F2(i): consumer ranked strictly before its operands.
    module.ddg_ranks = vec![
        ValueDdgRank::new(vc, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(va, None, DdgEdgeRank::Tier1Static, VersionRank::new(5, 0)),
        ValueDdgRank::new(vb, None, DdgEdgeRank::Tier1Static, VersionRank::new(9, 9)),
    ];
    assert!(matches!(
        verify_plain(&module, &interner)?,
        Err(TraceOrderError::NonIncreasingVersionRank { value, upstream })
            if value == vc && upstream == vb
    ));

    // 3. F2(ii): undeclared operand ranked after consumer.
    module.ddg_ranks = vec![
        ValueDdgRank::new(va, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(
            vc,
            Some(va),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(vb, None, DdgEdgeRank::Tier1Static, VersionRank::new(7, 0)),
    ];
    assert!(matches!(
        verify_plain(&module, &interner)?,
        Err(TraceOrderError::NonIncreasingVersionRank { value, upstream })
            if value == vc && upstream == vb
    ));

    // 4. Unranked source on Tier1Static rejected with UnrankedSource.
    module.ddg_ranks = vec![ValueDdgRank::new(
        vc,
        Some(va),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    )];
    assert_eq!(
        verify_plain(&module, &interner)?,
        Err(TraceOrderError::UnrankedSource {
            value: vc,
            source_value: va,
        })
    );

    // 5. F2(iii) & F2(iv): Tier2VersionedRead without source or with unranked source rejected.
    module.ddg_ranks = vec![ValueDdgRank::new(
        vc,
        None,
        DdgEdgeRank::Tier2VersionedRead { ver_epoch: 3 },
        VersionRank::new(8, 0),
    )];
    assert_eq!(
        verify_plain(&module, &interner)?,
        Err(TraceOrderError::VersionedReadWithoutRankedSource { value: vc })
    );

    module.ddg_ranks = vec![ValueDdgRank::new(
        vc,
        Some(va),
        DdgEdgeRank::Tier2VersionedRead { ver_epoch: 3 },
        VersionRank::new(8, 0),
    )];
    assert_eq!(
        verify_plain(&module, &interner)?,
        Err(TraceOrderError::VersionedReadWithoutRankedSource { value: vc })
    );

    // Positive control: once `va` and `vb` are ranked with `va` at epoch 3, versioned read passes.
    module.ddg_ranks.push(ValueDdgRank::new(
        va,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(3, 0),
    ));
    module.ddg_ranks.push(ValueDdgRank::new(
        vb,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(3, 1),
    ));
    let ok = verify_plain(&module, &interner)??;
    assert_eq!(ok.grade, Grade::Proved);
    assert_eq!(ok.tier2_count, 1);
    Ok(())
}

#[test]
fn recursive_scc_completeness_rejects_self_mutual_and_lambda_recursion() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    // 1. Self-recursive `inf_rec(x) = inf_rec(x)` without TerminationCert -> UncertifiedRecursiveScc.
    let mut int1 = Interner::new();
    let mut b1 = ModuleBuilder::new();
    let (fid, body, p) = b1.begin_function(
        int1.intern("inf_rec"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, call) = b1.emit_apply(
        body,
        ApplyTarget::Direct(fid),
        &[p[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b1.set_region_results(body, &call)?;
    let mut m1 = b1.finish();
    m1.ddg_ranks = vec![
        ValueDdgRank::new(p[0], None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(
            call[0],
            Some(p[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
    ];
    assert_eq!(
        verify_plain(&m1, &int1)?,
        Err(TraceOrderError::UncertifiedRecursiveScc { func: fid })
    );

    // 2. Mutual recursion `even -> odd -> even` without TerminationCert -> UncertifiedRecursiveScc.
    let mut int2 = Interner::new();
    let mut b2 = ModuleBuilder::new();
    let (f_e, b_e, pe) = b2.begin_function(
        int2.intern("even"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (f_o, b_o, po) = b2.begin_function(
        int2.intern("odd"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, ce) = b2.emit_apply(
        b_e,
        ApplyTarget::Direct(f_o),
        &[pe[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b2.set_region_results(b_e, &ce)?;
    let (_, co) = b2.emit_apply(
        b_o,
        ApplyTarget::Direct(f_e),
        &[po[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b2.set_region_results(b_o, &co)?;
    let mut m2 = b2.finish();
    m2.ddg_ranks = vec![ValueDdgRank::new(
        pe[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    assert!(matches!(
        verify_plain(&m2, &int2)?,
        Err(TraceOrderError::UncertifiedRecursiveScc { .. })
    ));

    // 3. Direct recursion nested inside a Lambda body -> UncertifiedRecursiveScc.
    let mut int3 = Interner::new();
    let mut b3 = ModuleBuilder::new();
    let (f_l, b_l, pl) = b3.begin_function(
        int3.intern("lam_rec"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (lbody, lp) = b3.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, lcall) = b3.emit_apply(
        lbody,
        ApplyTarget::Direct(f_l),
        &[lp[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b3.set_region_results(lbody, &lcall)?;
    let (_, lam) = b3.emit_lambda(b_l, lbody, 1, 1, &[], EdgeFact::typed(ZirType::Unknown), sp)?;
    let (_, res) = b3.emit_apply(
        b_l,
        ApplyTarget::Indirect,
        &[lam, pl[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b3.set_region_results(b_l, &res)?;
    let mut m3 = b3.finish();
    m3.ddg_ranks = vec![ValueDdgRank::new(
        pl[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    assert_eq!(
        verify_plain(&m3, &int3)?,
        Err(TraceOrderError::UncertifiedRecursiveScc { func: f_l })
    );
    Ok(())
}

#[test]
fn witness_binding_rejects_const_scalar_cross_loop_and_cross_region_pooling() -> TestRes {
    // 1. F2(v): Const marked Tier2DisjointWrite and scalar Add marked Tier3Hyperplane MUST fail!
    let (mut m, interner, body, va, vb, vc) = add_module()?;
    m.ddg_ranks = vec![
        ValueDdgRank::new(
            va,
            None,
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 1 },
            VersionRank::new(0, 0),
        ),
        ValueDdgRank::new(vb, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(
            vc,
            Some(va),
            DdgEdgeRank::Tier3Hyperplane { schedule_id: 2 },
            VersionRank::new(0, 2),
        ),
    ];
    let c_bad_dw = TraceOrderCert::new(
        alpha_hash_module(&m, &interner)?,
        vec![DisjointWriteWitness {
            witness_id: 1,
            target_value: va,
            region: body,
            partition_keys: vec![0, 1],
        }],
        vec![HyperplaneWitness {
            schedule_id: 2,
            target_value: vc,
            region: body,
            normal: vec![1],
            deps: vec![vec![1]],
        }],
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m, &c_bad_dw, &interner),
        Err(TraceOrderError::UngroundedDisjointWrite { value, .. }) if value == va
    ));

    // Patch-bound dynamic value MUST STILL be rejected for Tier2DisjointWrite (no patch shortcut)!
    let dyn_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        Vec::new(),
        None,
        Span::synthetic(),
        &interner,
    )
    .with_dynamic_delta(zed_zir::DynamicPatchSpec::new(va), &interner);
    m.patch_plans.push(dyn_plan);
    let c_bad_patch = TraceOrderCert::new(
        alpha_hash_module(&m, &interner)?,
        c_bad_dw.disjoint_witnesses.clone(),
        c_bad_dw.hyperplane_witnesses.clone(),
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m, &c_bad_patch, &interner),
        Err(TraceOrderError::UngroundedDisjointWrite { value, .. }) if value == va
    ));
    // With `va` ranked Tier1Static, loop-free scalar `Add` `vc` STILL fails UngroundedHyperplane!
    m.ddg_ranks[0].edge_rank = DdgEdgeRank::Tier1Static;
    let c_bad_hp = TraceOrderCert::new(
        alpha_hash_module(&m, &interner)?,
        vec![],
        c_bad_dw.hyperplane_witnesses.clone(),
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m, &c_bad_hp, &interner),
        Err(TraceOrderError::UngroundedHyperplane { value, .. }) if value == vc
    ));

    // 2. R5-O-B1(3): Two Thetas (one InPlaceZero, one FullHistory ExactConst(4)):
    //    - InPlaceZero Theta CANNOT claim FullHistory plan (injective plan->theta check),
    //    - FullHistory ExactConst(4) CANNOT certify max_window = 999_999!
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(interner.clone().intern("f0"), &[], true, sp)?;
    let (_, z0) = b.emit_const(r0, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (tb1, tp1) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, cf1) = b.emit_const(tb1, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(tb1, &[cf1, tp1[0]])?;
    let (tn1, t1_out) = b.emit_theta(r0, tb1, &[z0], std::slice::from_ref(&int_f), sp)?;
    let (tb2, tp2) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, cf2) = b.emit_const(tb2, ConstVal::Bool(false), bool_f, sp)?;
    b.set_region_results(tb2, &[cf2, tp2[0]])?;
    let (tn2, t2_out) = b.emit_theta(r0, tb2, &[z0], std::slice::from_ref(&int_f), sp)?;
    let (_, sum_t) = b.emit_prim(r0, PrimOp::Add, &[t1_out[0], t2_out[0]], int_f.clone(), sp)?;
    b.set_region_results(r0, &[sum_t])?;
    let (_, r1, _) = b.begin_function(interner.clone().intern("f1"), &[], false, sp)?;
    let (_, z1) = b.emit_const(r1, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, s1) = b.emit_prim(r1, PrimOp::Add, &[z1, z1], int_f, sp)?;
    b.set_region_results(r1, &[s1])?;
    let mut m_pool = b.finish();
    let mut int_pool = Interner::new();
    let _ = int_pool.intern("f0");
    let _ = int_pool.intern("f1");
    m_pool
        .frame_plans
        .push(frame_plan(ThetaRetentionSpec::InPlaceZero, 4, &int_pool)?);
    m_pool
        .frame_plans
        .push(frame_plan(ThetaRetentionSpec::FullHistory, 4, &int_pool)?);
    m_pool.stream_plans.push(StreamPlan {
        stages: vec![
            mk_stage(
                0,
                r0.0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            mk_stage(
                1,
                r0.0,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(0),
                    depth: 2,
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    });

    // 2a. FullHistory ExactConst(4) rejects huge max_window = 999_999.
    m_pool.ddg_ranks = vec![
        ValueDdgRank::new(z0, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(
            t1_out[0],
            Some(z0),
            DdgEdgeRank::Tier3GenLag {
                min_lag: 1,
                max_window: 999_999,
            },
            VersionRank::new(1, 0),
        ),
    ];
    let c_huge = TraceOrderCert::new(
        alpha_hash_module(&m_pool, &int_pool)?,
        vec![],
        vec![],
        vec![],
    )
    .with_tier3_bindings(
        vec![GenLagWitness {
            target_value: t1_out[0],
            theta_node: tn1,
            plan: GenPlanRef::FramePlan(1),
            var_slot: 0,
        }],
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m_pool, &c_huge, &int_pool),
        Err(TraceOrderError::UngroundedGenLag {
            max_window: 999_999,
            ..
        })
    ));

    // 2b. Two distinct Thetas attempting to share the same FramePlan(1) -> rejected!
    m_pool.ddg_ranks = vec![
        ValueDdgRank::new(z0, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(
            t1_out[0],
            Some(z0),
            DdgEdgeRank::Tier3GenLag {
                min_lag: 1,
                max_window: 2,
            },
            VersionRank::new(1, 0),
        ),
        ValueDdgRank::new(
            t2_out[0],
            Some(z0),
            DdgEdgeRank::Tier3GenLag {
                min_lag: 1,
                max_window: 2,
            },
            VersionRank::new(1, 1),
        ),
    ];
    let c_borrow = TraceOrderCert::new(
        alpha_hash_module(&m_pool, &int_pool)?,
        vec![],
        vec![],
        vec![],
    )
    .with_tier3_bindings(
        vec![
            GenLagWitness {
                target_value: t1_out[0],
                theta_node: tn1,
                plan: GenPlanRef::FramePlan(1),
                var_slot: 0,
            },
            GenLagWitness {
                target_value: t2_out[0],
                theta_node: tn2,
                plan: GenPlanRef::FramePlan(1),
                var_slot: 0,
            },
        ],
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m_pool, &c_borrow, &int_pool),
        Err(TraceOrderError::UngroundedGenLag { .. })
    ));

    // 2c. Cross-region WaveDelay (value in `r1` claiming Delay stage in `r0`) -> rejected!
    m_pool.ddg_ranks = vec![
        ValueDdgRank::new(z1, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(
            s1,
            Some(z1),
            DdgEdgeRank::Tier3WaveDelay {
                delta_scope: 0,
                min_delay: 1,
            },
            VersionRank::new(1, 0),
        ),
    ];
    let c_xreg = TraceOrderCert::new(
        alpha_hash_module(&m_pool, &int_pool)?,
        vec![],
        vec![],
        vec![],
    )
    .with_tier3_bindings(
        vec![],
        vec![WaveDelayWitness {
            target_value: s1,
            plan_index: 0,
            stage_id: 1,
        }],
    );
    assert!(matches!(
        verify_trace_order_cert(&m_pool, &c_xreg, &int_pool),
        Err(TraceOrderError::UngroundedWaveDelay { value, .. }) if value == s1
    ));

    // Positive control: value in `r0` bound to stage 1 in `r0` passes with Grade::Proved!
    m_pool.ddg_ranks = vec![
        ValueDdgRank::new(z0, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(
            tp1[0],
            Some(z0),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(cf1, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(
            t1_out[0],
            Some(z0),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
        ValueDdgRank::new(
            tp2[0],
            Some(z0),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(cf2, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(
            t2_out[0],
            Some(z0),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
        ValueDdgRank::new(
            sum_t,
            Some(z0),
            DdgEdgeRank::Tier3WaveDelay {
                delta_scope: 0,
                min_delay: 2,
            },
            VersionRank::new(1, 0),
        ),
    ];
    let c_ok_wd = TraceOrderCert::new(
        alpha_hash_module(&m_pool, &int_pool)?,
        vec![],
        vec![],
        vec![],
    )
    .with_tier3_bindings(
        vec![],
        vec![WaveDelayWitness {
            target_value: sum_t,
            plan_index: 0,
            stage_id: 1,
        }],
    );
    assert_eq!(
        verify_trace_order_cert(&m_pool, &c_ok_wd, &int_pool)?.grade,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn stream_scope_upward_jump_stage_invariants_and_codec_tags() -> TestRes {
    let (mut m, interner, body, va, _vb, vc) = add_module()?;
    m.ddg_ranks = vec![
        ValueDdgRank::new(va, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(
            vc,
            Some(va),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
    ];

    let src0 = mk_stage(
        0,
        body.0,
        0,
        StreamStageKind::Source {
            source_id: 1,
            initially_distinct: true,
        },
    );
    let mut bad_plans = vec![
        // 1. Upward scope jump 0 -> 5 without EnterScope!
        StreamPlan {
            stages: vec![
                src0.clone(),
                mk_stage(
                    1,
                    body.0,
                    5,
                    StreamStageKind::Map {
                        input: StreamStageId(0),
                        op: StreamMapOp::AddConst(1),
                        invertibility: ZirEdgeInvertibility::Bijective,
                        witness: None,
                    },
                ),
            ],
            outputs: vec![StreamStageId(1)],
        },
        // 2. TumblingWindow width <= 0
        StreamPlan {
            stages: vec![
                src0.clone(),
                mk_stage(
                    1,
                    body.0,
                    0,
                    StreamStageKind::TumblingWindow {
                        input: StreamStageId(0),
                        width: 0,
                        allowed_lateness: 0,
                    },
                ),
            ],
            outputs: vec![StreamStageId(1)],
        },
        // 3. KeyMod modulus <= 0
        StreamPlan {
            stages: vec![
                src0.clone(),
                mk_stage(
                    1,
                    body.0,
                    0,
                    StreamStageKind::Map {
                        input: StreamStageId(0),
                        op: StreamMapOp::KeyMod { modulus: 0 },
                        invertibility: ZirEdgeInvertibility::Backlinked,
                        witness: None,
                    },
                ),
            ],
            outputs: vec![StreamStageId(1)],
        },
        // 4. ExternalPort with Pure effect
        StreamPlan {
            stages: vec![
                src0.clone(),
                mk_stage(
                    1,
                    body.0,
                    0,
                    StreamStageKind::Map {
                        input: StreamStageId(0),
                        op: StreamMapOp::ExternalPort { port_id: 1 },
                        invertibility: ZirEdgeInvertibility::Backlinked,
                        witness: None,
                    },
                ),
            ],
            outputs: vec![StreamStageId(1)],
        },
        // 5. Arrangement ModBucket <= 0 and scope mismatch
        StreamPlan {
            stages: vec![
                src0.clone(),
                mk_stage(
                    1,
                    body.0,
                    0,
                    StreamStageKind::Arrangement {
                        input: StreamStageId(0),
                        key_extractor: KeyExtractorOp::ModBucket { modulus: 0 },
                        order: OrderTag::Lex,
                        scope: WaveScopeDepth(0),
                    },
                ),
            ],
            outputs: vec![StreamStageId(1)],
        },
        StreamPlan {
            stages: vec![
                src0.clone(),
                mk_stage(
                    1,
                    body.0,
                    0,
                    StreamStageKind::Arrangement {
                        input: StreamStageId(0),
                        key_extractor: KeyExtractorOp::IdentityKey,
                        order: OrderTag::Wave,
                        scope: WaveScopeDepth(0),
                    },
                ),
            ],
            outputs: vec![StreamStageId(1)],
        },
        // 6. One-sided join without right Arrangement
        StreamPlan {
            stages: vec![
                src0.clone(),
                mk_stage(
                    1,
                    body.0,
                    0,
                    StreamStageKind::StreamJoin {
                        left: StreamStageId(0),
                        right: StreamStageId(0),
                        one_sided_left_ephemeral: true,
                    },
                ),
            ],
            outputs: vec![StreamStageId(1)],
        },
        // 7. FusedPushPull empty steps, impure step, multiple MayFailPure, wrong stage effect
        StreamPlan {
            stages: vec![
                src0.clone(),
                mk_stage(
                    1,
                    body.0,
                    0,
                    StreamStageKind::FusedPushPull {
                        input: StreamStageId(0),
                        steps: Vec::new(),
                        terminal_fold: None,
                    },
                ),
            ],
            outputs: vec![StreamStageId(1)],
        },
        StreamPlan {
            stages: vec![
                src0.clone(),
                mk_stage(
                    1,
                    body.0,
                    0,
                    StreamStageKind::FusedPushPull {
                        input: StreamStageId(0),
                        steps: vec![FusedChainStep::Map {
                            op: StreamMapOp::Identity,
                            effect: StreamEffect::Impure { port_id: 1 },
                        }],
                        terminal_fold: None,
                    },
                ),
            ],
            outputs: vec![StreamStageId(1)],
        },
        StreamPlan {
            stages: vec![
                src0.clone(),
                mk_stage(
                    1,
                    body.0,
                    0,
                    StreamStageKind::FusedPushPull {
                        input: StreamStageId(0),
                        steps: vec![
                            FusedChainStep::Map {
                                op: StreamMapOp::AddConst(1),
                                effect: StreamEffect::MayFailPure { failure_tag: 1 },
                            },
                            FusedChainStep::Map {
                                op: StreamMapOp::AddConst(2),
                                effect: StreamEffect::MayFailPure { failure_tag: 2 },
                            },
                        ],
                        terminal_fold: None,
                    },
                ),
            ],
            outputs: vec![StreamStageId(1)],
        },
        StreamPlan {
            stages: vec![
                src0,
                mk_stage(
                    1,
                    body.0,
                    0,
                    StreamStageKind::FusedPushPull {
                        input: StreamStageId(0),
                        steps: vec![FusedChainStep::Map {
                            op: StreamMapOp::AddConst(1),
                            effect: StreamEffect::Pure,
                        }],
                        terminal_fold: Some(FusedTerminalFold {
                            op: StreamFoldOp::SumWeighted,
                            effect: StreamEffect::MayFailPure { failure_tag: 7 },
                        }),
                    },
                ),
            ],
            outputs: vec![StreamStageId(1)],
        },
    ];
    let mut different_port = bad_plans[3].clone();
    different_port.stages[1].effect = StreamEffect::Impure { port_id: 2 };
    bad_plans.push(different_port);
    let mut deep = bad_plans[0].stages[0].clone();
    deep.scope = WaveScopeDepth(65);
    bad_plans.push(StreamPlan {
        stages: vec![deep],
        outputs: vec![StreamStageId(0)],
    });
    for plan in bad_plans.drain(..) {
        m.stream_plans = vec![plan];
        assert!(matches!(
            verify_plain(&m, &interner)?,
            Err(TraceOrderError::InvalidStreamScope { plan_index: 0, .. })
        ));
    }

    // Codec round-trip for GenPlanRef::ThetaPlan + invalid GenPlanRef tag rejection.
    let cert_theta = TraceOrderCert::new(zed_hash::Digest::ZERO, vec![], vec![], vec![])
        .with_tier3_bindings(
            vec![GenLagWitness {
                target_value: ValueId(1),
                theta_node: NodeId(2),
                plan: GenPlanRef::ThetaPlan(3),
                var_slot: 0,
            }],
            vec![WaveDelayWitness {
                target_value: ValueId(4),
                plan_index: 0,
                stage_id: 1,
            }],
        );
    let raw = encode_trace_order_cert(&cert_theta);
    assert_eq!(decode_trace_order_cert(&raw)?, cert_theta);

    let mut bad_tag = Vec::new();
    bad_tag.extend_from_slice(b"ZEDVCERT");
    bad_tag.extend_from_slice(&1u16.to_le_bytes());
    bad_tag.push(KIND_TRACE_ORDER_CERT);
    bad_tag.extend_from_slice(&[0u8; 32]);
    bad_tag.push(0); // disjoint
    bad_tag.push(0); // hyperplane
    bad_tag.push(1); // 1 gen_lag
    bad_tag.push(0); // target_value
    bad_tag.push(0); // theta_node
    bad_tag.push(9); // invalid GenPlanRef tag!
    bad_tag.push(0); // plan_idx
    bad_tag.push(0); // var_slot
    bad_tag.push(0); // wave_delay
    bad_tag.push(0); // term certs
    bad_tag.extend_from_slice(&[0u8; 32]);
    assert!(matches!(
        decode_trace_order_cert(&bad_tag),
        Err(CertError::InvalidTag { tag: 9, .. })
    ));
    Ok(())
}
