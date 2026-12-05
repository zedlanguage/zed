//! Round-2 regression suite (`F-13`, `F-14`, `F-16`) for `R5-03/ddg-zir-ir`.
//!
//! Covers:
//! 1. `F-16` silent scope-drop outer-cycle bypass rejection + multi-depth peeling.
//! 2. `F-16` SCC-canonical `compute_stage_alpha_digests` (distinct cycles never
//!    collide; permuted α-equivalent cycles hash identically; intra-SCC splits).
//! 3. `F-13` canonical order-independent `ValueDdgRank` α-hashing across swapped
//!    pure nodes, param-to-param sources, cross-function sources, and permuted Vecs,
//!    plus `F-15` dynamic patch version-rank monotonicity & α-invariance.
//! 4. `F-14` `SliceLastK` `StaticallyProved` sentinel rejection & `DynamicLookback`
//!    `> i64::MAX` overflow rejection.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DdgEdgeRank, DynamicPatchSpec, EdgeFact, ElseArm, FrameAccessKind, FrameAccessSite,
    FrameBoundsProof, FramePlanError, FrameVarWindowSpec, FrameWindowPlan, FuncId, ModuleBuilder,
    OrderTag, ParamSpec, PatchDomainPrune, PatchOpKind, PatchPlan, PatchTargetKind, PrimOp,
    RegionKind, StreamEffect, StreamIrError, StreamMapOp, StreamPlan, StreamStage, StreamStageId,
    StreamStageKind, ThetaRetentionSpec, ThetaStepCountSpec, ValueDdgRank, VersionRank,
    WaveScopeDepth, ZirEdgeInvertibility, ZirError, ZirModule, ZirType, alpha_hash_module,
    compute_stage_alpha_digests, infer_bounds_proof, validate_module, validate_stream_plan,
};

type TestResult = Result<(), Box<dyn Error>>;

fn st(id: u32, scope: u16, kind: StreamStageKind) -> StreamStage {
    StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: WaveScopeDepth(scope),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    }
}

fn add_update_lambda(
    mb: &mut ModuleBuilder,
    int: &mut Interner,
    name: &str,
    mult: i64,
) -> Result<FuncId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let sym = int.intern(name);
    let (fid, body, p) = mb.begin_function(
        sym,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    let (_, m_v) = mb.emit_const(
        body,
        ConstVal::Int(Int::from(mult)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, prod) = mb.emit_prim(
        body,
        PrimOp::Mul,
        &[p[0], m_v],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, sum) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[prod, p[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mb.set_region_results(body, &[sum])?;
    Ok(fid)
}

#[test]
fn f16_r2_silent_scope_drop_outer_cycle_bypass_rejected_and_multidepth_peeling() -> TestResult {
    let bypass = StreamPlan {
        stages: vec![
            st(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: false,
                },
            ),
            st(
                1,
                1,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(3),
                    step_inc: 1,
                },
            ),
            st(
                2,
                0,
                StreamStageKind::Map {
                    input: StreamStageId(1),
                    op: StreamMapOp::AddConst(1),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st(
                3,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(2),
                    inner_scope: 1,
                },
            ),
        ],
        outputs: vec![StreamStageId(2)],
    };
    assert!(matches!(
        validate_stream_plan(&bypass),
        Err(StreamIrError::InvalidStageConfig { stage: 2, .. })
    ));

    let bad_delay_scope = StreamPlan {
        stages: vec![
            st(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: false,
                },
            ),
            st(
                1,
                1,
                StreamStageKind::Delay {
                    input: StreamStageId(0),
                    depth: 1,
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    };
    assert!(matches!(
        validate_stream_plan(&bad_delay_scope),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));

    let multi = StreamPlan {
        stages: vec![
            st(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: false,
                },
            ),
            st(
                1,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(0),
                    inner_scope: 1,
                },
            ),
            st(
                2,
                1,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(3),
                    step_inc: 1,
                },
            ),
            st(
                3,
                1,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(1),
                    right: StreamStageId(2),
                    one_sided_left_ephemeral: false,
                },
            ),
            st(
                4,
                2,
                StreamStageKind::EnterScope {
                    input: StreamStageId(3),
                    inner_scope: 2,
                },
            ),
            st(
                5,
                2,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(6),
                    step_inc: 1,
                },
            ),
            st(
                6,
                2,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(4),
                    right: StreamStageId(5),
                    one_sided_left_ephemeral: false,
                },
            ),
            st(
                7,
                1,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(6),
                },
            ),
            st(
                8,
                0,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(7),
                },
            ),
        ],
        outputs: vec![StreamStageId(8)],
    };
    validate_stream_plan(&multi)?;

    let self_loops = StreamPlan {
        stages: vec![
            st(
                0,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(0),
                    depth: 1,
                },
            ),
            st(
                1,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(0),
                    inner_scope: 1,
                },
            ),
            st(
                2,
                1,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(2),
                    step_inc: 1,
                },
            ),
            st(
                3,
                0,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(2),
                },
            ),
        ],
        outputs: vec![StreamStageId(3)],
    };
    validate_stream_plan(&self_loops)?;
    Ok(())
}

#[test]
fn f16_r2_cyclic_stage_alpha_digests_distinguish_cycles_and_stay_alpha_invariant() -> TestResult {
    let mk_map = |id: u32, inp: u32, c: i64| {
        st(
            id,
            0,
            StreamStageKind::Map {
                input: StreamStageId(inp),
                op: StreamMapOp::AddConst(c),
                invertibility: ZirEdgeInvertibility::Bijective,
                witness: None,
            },
        )
    };
    let mk_join = |id: u32, l: u32, r: u32| {
        st(
            id,
            0,
            StreamStageKind::StreamJoin {
                left: StreamStageId(l),
                right: StreamStageId(r),
                one_sided_left_ephemeral: false,
            },
        )
    };

    let distinct = StreamPlan {
        stages: vec![
            st(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            st(
                1,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(4),
                    depth: 1,
                },
            ),
            mk_map(2, 1, 1),
            mk_map(3, 2, 2),
            mk_join(4, 0, 3),
            st(
                5,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(8),
                    depth: 1,
                },
            ),
            mk_map(6, 5, 1),
            mk_map(7, 6, 99),
            mk_join(8, 0, 7),
        ],
        outputs: vec![StreamStageId(2), StreamStageId(6)],
    };
    let d_dist = compute_stage_alpha_digests(&distinct);
    assert_ne!(d_dist[2], d_dist[6]);
    assert_ne!(d_dist[1], d_dist[5]);

    let eq_plan = StreamPlan {
        stages: vec![
            st(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            st(
                1,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(4),
                    depth: 1,
                },
            ),
            mk_map(2, 1, 1),
            mk_map(3, 2, 2),
            mk_join(4, 0, 3),
            st(
                5,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(8),
                    depth: 1,
                },
            ),
            mk_map(6, 5, 1),
            mk_map(7, 6, 2),
            mk_join(8, 0, 7),
        ],
        outputs: vec![StreamStageId(2), StreamStageId(6)],
    };
    let d_eq = compute_stage_alpha_digests(&eq_plan);
    assert_eq!(d_eq[2], d_eq[6]);
    assert_eq!(d_eq[1], d_eq[5]);

    let asym = StreamPlan {
        stages: vec![
            st(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            st(
                1,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(5),
                    depth: 1,
                },
            ),
            mk_map(2, 1, 1),
            mk_map(3, 2, 1),
            mk_map(4, 3, 5),
            mk_join(5, 0, 4),
            st(
                6,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(6),
                    depth: 1,
                },
            ),
        ],
        outputs: vec![StreamStageId(2), StreamStageId(3), StreamStageId(6)],
    };
    let d_asym = compute_stage_alpha_digests(&asym);
    assert_ne!(d_asym[2], d_asym[3]);
    assert_ne!(d_asym[6], d_asym[1]);

    // 4. Multi-step Hopcroft refinement: 4 identical Map(+1) stages + internal 2-input StreamJoin
    //    (exercises `b_was_queued == false`, both `had_untouched` paths, and slot 0 + slot 1 edges).
    let deep_cycle = StreamPlan {
        stages: vec![
            st(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            st(
                1,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(6),
                    depth: 1,
                },
            ),
            mk_map(2, 1, 1),
            mk_map(3, 2, 1),
            mk_map(4, 3, 1),
            mk_map(5, 4, 1),
            mk_join(6, 2, 5),
        ],
        outputs: vec![
            StreamStageId(2),
            StreamStageId(3),
            StreamStageId(4),
            StreamStageId(5),
        ],
    };
    let d_deep = compute_stage_alpha_digests(&deep_cycle);
    assert_ne!(d_deep[2], d_deep[3]);
    assert_ne!(d_deep[3], d_deep[4]);
    assert_ne!(d_deep[4], d_deep[5]);
    Ok(())
}

#[test]
fn f13_f15_r2_alpha_invariance_under_node_func_order_and_version_rank_monotonicity() -> TestResult {
    let sp = Span::synthetic();
    let build_pair = |swap: bool| -> Result<(ZirModule, Interner), Box<dyn Error>> {
        let mut int = Interner::new();
        let mut mb = ModuleBuilder::new();
        let mut h_fid = FuncId(0);
        if !swap {
            h_fid = add_update_lambda(&mut mb, &mut int, "h_a", 3)?;
        }
        let main_sym = int.intern(if swap { "m_b" } else { "m_a" });
        let (m_fid, body, params) = mb.begin_function(
            main_sym,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Int)),
                ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ],
            true,
            sp,
        )?;
        let (v_10, v_20) = if !swap {
            let (_, a) = mb.emit_const(
                body,
                ConstVal::Int(Int::from(10)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let (_, b) = mb.emit_const(
                body,
                ConstVal::Int(Int::from(20)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            (a, b)
        } else {
            let (_, b) = mb.emit_const(
                body,
                ConstVal::Int(Int::from(20)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let (_, a) = mb.emit_const(
                body,
                ConstVal::Int(Int::from(10)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            (a, b)
        };
        let (_, sum) = mb.emit_prim(
            body,
            PrimOp::Add,
            &[v_10, v_20],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, res) = mb.emit_prim(
            body,
            PrimOp::Add,
            &[sum, params[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        mb.set_region_results(body, &[res])?;
        mb.set_entry(m_fid);
        if swap {
            h_fid = add_update_lambda(&mut mb, &mut int, "h_b", 3)?;
        }
        let mut module = mb.finish();

        let mut ranks = vec![
            ValueDdgRank {
                value: params[1],
                edge_rank: DdgEdgeRank::Tier1Static,
                version_rank: VersionRank::new(0, 0),
                source: None,
            },
            ValueDdgRank {
                value: params[0],
                edge_rank: DdgEdgeRank::Tier2VersionedRead { ver_epoch: 0 },
                version_rank: VersionRank::new(0, 1),
                source: Some(params[1]),
            },
            ValueDdgRank {
                value: v_20,
                edge_rank: DdgEdgeRank::Tier1Static,
                version_rank: VersionRank::new(1, 0),
                source: None,
            },
            ValueDdgRank {
                value: v_10,
                edge_rank: DdgEdgeRank::Tier2VersionedRead { ver_epoch: 1 },
                version_rank: VersionRank::new(1, 2),
                source: Some(v_20),
            },
        ];
        if swap {
            ranks.reverse();
        }
        module.ddg_ranks = ranks;

        let dyn_spec = DynamicPatchSpec::new(sum)
            .with_version_edges(v_20, v_10)
            .with_update_lambda(h_fid);
        let dyn_plan = PatchPlan::new(
            PatchOpKind::Patch,
            PatchTargetKind::Map,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune {
                may_emit_exists: false,
                may_emit_missing: true,
                may_emit_oob: false,
            },
            vec![],
            None,
            sp,
            &int,
        )
        .with_dynamic_delta(dyn_spec, &int);
        module.patch_plans.push(dyn_plan);
        validate_module(&module)?;
        Ok((module, int))
    };

    let (mod_a, int_a) = build_pair(false)?;
    let (mod_b, int_b) = build_pair(true)?;
    assert_eq!(
        alpha_hash_module(&mod_a, &int_a)?,
        alpha_hash_module(&mod_b, &int_b)?
    );

    let mut mod_c = mod_a.clone();
    mod_c.ddg_ranks[3].version_rank = VersionRank::new(1, 9);
    assert_ne!(
        alpha_hash_module(&mod_a, &int_a)?,
        alpha_hash_module(&mod_c, &int_a)?
    );

    let mut bad_ver = mod_a.clone();
    if let Some(ref mut spec) = bad_ver.patch_plans[0].dynamic_delta {
        let (b, p) = (spec.base_version_edge, spec.post_version_edge);
        spec.base_version_edge = p;
        spec.post_version_edge = b;
    }
    assert!(matches!(
        validate_module(&bad_ver),
        Err(ZirError::InvalidDdgRank { .. })
    ));
    Ok(())
}

#[test]
fn f14_r2_slice_last_k_sentinel_mismatch_and_dynamic_lookback_i64_max_rejected() -> TestResult {
    let int = Interner::new();
    let sp = Span::synthetic();
    let var = FrameVarWindowSpec {
        slot: 0,
        ty: ZirType::Int,
        local: false,
        max_lookback: 4,
        retention: ThetaRetentionSpec::FixedRing(4),
        sentinel_depth: 3,
        may_carry_skipped_sentinel: false,
        debug_name: None,
    };

    assert_eq!(
        infer_bounds_proof(
            ThetaRetentionSpec::FixedRing(4),
            ThetaStepCountSpec::ExactConst(6),
            3,
            1,
            FrameAccessKind::SliceLastK { k: 2 },
        ),
        FrameBoundsProof::RuntimeGuarded
    );
    assert!(matches!(
        FrameWindowPlan::new(
            vec![var],
            ThetaStepCountSpec::ExactConst(6),
            None,
            false,
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::SliceLastK { k: 2 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 1,
                span: sp,
            }],
            sp,
            &int,
        ),
        Err(FramePlanError::UnsoundGuardElision { site_idx: 0, .. })
    ));

    assert_eq!(
        infer_bounds_proof(
            ThetaRetentionSpec::FixedRing(4),
            ThetaStepCountSpec::ExactConst(6),
            0,
            2,
            FrameAccessKind::SliceLastK { k: 2 },
        ),
        FrameBoundsProof::StaticallyProved
    );

    let huge = (i64::MAX as u64) + 1;
    assert_eq!(
        infer_bounds_proof(
            ThetaRetentionSpec::FullHistory,
            ThetaStepCountSpec::ExactConst(10),
            0,
            10,
            FrameAccessKind::DynamicLookback { max_window: huge },
        ),
        FrameBoundsProof::RuntimeGuarded
    );
    let full_var = FrameVarWindowSpec {
        slot: 0,
        ty: ZirType::Int,
        local: false,
        max_lookback: 2,
        retention: ThetaRetentionSpec::FullHistory,
        sentinel_depth: 0,
        may_carry_skipped_sentinel: false,
        debug_name: None,
    };
    assert!(matches!(
        FrameWindowPlan::new(
            vec![full_var],
            ThetaStepCountSpec::ExactConst(10),
            None,
            false,
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::DynamicLookback { max_window: huge },
                bounds: FrameBoundsProof::RuntimeGuarded,
                min_step_at_site: 10,
                span: sp,
            }],
            sp,
            &int,
        ),
        Err(FramePlanError::DynamicLookbackWindowOverflow { site_idx: 0, .. })
    ));
    Ok(())
}

#[test]
fn r5_u1_l6_ddg_validate_unranked_source_operand_order_and_upward_stream_scope() -> TestResult {
    let mut int = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();
    let (fid, body, _) = mb.begin_function(int.intern("f"), &[], true, sp)?;
    let (_, a) = mb.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, b) = mb.emit_const(body, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, c) = mb.emit_prim(body, PrimOp::Add, &[a, b], int_f, sp)?;
    mb.set_region_results(body, &[c])?;
    mb.set_entry(fid);
    let base = mb.finish();

    // 1. Unranked entry.source rejected by validate_module.
    let mut m_unranked = base.clone();
    m_unranked.ddg_ranks = vec![ValueDdgRank::new(
        c,
        Some(a),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    )];
    assert!(matches!(
        validate_module(&m_unranked),
        Err(ZirError::InvalidDdgRank { value, .. }) if value == c
    ));

    // 2. Tier2VersionedRead without source rejected by validate_module.
    let mut m_no_src = base.clone();
    m_no_src.ddg_ranks = vec![ValueDdgRank::new(
        c,
        None,
        DdgEdgeRank::Tier2VersionedRead { ver_epoch: 0 },
        VersionRank::new(0, 1),
    )];
    assert!(matches!(
        validate_module(&m_no_src),
        Err(ZirError::InvalidDdgRank { value, .. }) if value == c
    ));

    // 3. Ranked output before ranked direct SSA input rejected by validate_module.
    let mut m_rev = base.clone();
    m_rev.ddg_ranks = vec![
        ValueDdgRank::new(a, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(c, Some(a), DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(b, None, DdgEdgeRank::Tier1Static, VersionRank::new(5, 0)),
    ];
    assert!(matches!(
        validate_module(&m_rev),
        Err(ZirError::InvalidDdgRank { value, .. }) if value == c
    ));

    // 4. Positive control: all operands strictly precede `c` AND `index_ddg_ranks` matches `ddg_rank_of`.
    let mut m_ok = base;
    m_ok.ddg_ranks = vec![
        ValueDdgRank::new(a, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(b, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(
            c,
            Some(a),
            DdgEdgeRank::Tier2VersionedRead { ver_epoch: 0 },
            VersionRank::new(0, 2),
        ),
    ];
    validate_module(&m_ok)?;
    let idx = m_ok.index_ddg_ranks();
    assert_eq!(idx.get(c), Some(&VersionRank::new(0, 2)));
    assert_eq!(
        m_ok.ddg_rank_of(c).map(|r| r.version_rank),
        Some(VersionRank::new(0, 2))
    );

    // 5. Upward stream scope jump `0 -> 5` without EnterScope rejected by validate_stream_plan.
    let upward_jump = StreamPlan {
        stages: vec![
            st(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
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
    };
    assert!(matches!(
        validate_stream_plan(&upward_jump),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));

    // 6. EnterScope inner_scope mismatch rejected.
    let bad_inner = StreamPlan {
        stages: vec![
            st(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(0),
                    inner_scope: 9,
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    };
    assert!(matches!(
        validate_stream_plan(&bad_inner),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));
    Ok(())
}

#[test]
fn r5_r2_u5_n2_ddg_validate_strict_operands_load_param_and_child_param_order() -> TestResult {
    let mut int = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        int.intern("ddg_r2_n2"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, va) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, vb) = b.emit_const(body, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, vc) = b.emit_prim(body, PrimOp::Add, &[va, vb], int_f.clone(), sp)?;
    let (_, vd) = b.emit_prim(body, PrimOp::Add, &[vc, vb], int_f.clone(), sp)?;
    let (_, lp) = b.emit_load_param(body, 0, int_f.clone(), sp)?;
    let (_, flag) = b.emit_const(body, ConstVal::Bool(true), bool_f.clone(), sp)?;

    let (gb0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(gb0, &[gp0[0]])?;
    let (gb1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(gb1, &[gp1[0]])?;
    let (_, gout) = b.emit_gamma(
        body,
        flag,
        &[ps[0]],
        &[gb0, gb1],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, tcont) = b.emit_const(tb, ConstVal::Bool(false), bool_f, sp)?;
    b.set_region_results(tb, &[tcont, tp[0]])?;
    let (_, tout) = b.emit_theta(body, tb, &[gout[0]], std::slice::from_ref(&int_f), sp)?;

    let (lb, lps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    b.set_region_results(lb, &[lps[1]])?;
    let (_, _lval) = b.emit_lambda(body, lb, 1, 1, &[tout[0]], any_f.clone(), sp)?;

    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(eb, &[ep[0]])?;
    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(any_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    b.set_region_results(eh, &[ehp[1]])?;
    let (ed, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(any_f), ParamSpec::new(int_f.clone())],
    )?;
    b.set_region_results(ed, &[edp[1]])?;
    let (_, eout) = b.emit_else_handle(
        body,
        eb,
        &[ElseArm {
            atom: int.intern("e"),
            handler: eh,
        }],
        Some(ed),
        &[tout[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(body, &[eout[0]])?;
    let base = b.finish();
    let rk =
        |v, ep, st| ValueDdgRank::new(v, None, DdgEdgeRank::Tier1Static, VersionRank::new(ep, st));

    // 1. R5-R2-U5: `(5, 0) -> unranked vc -> (0, 1)` MUST fail in validate_module.
    let mut m_inv = base.clone();
    m_inv.ddg_ranks = vec![rk(va, 5, 0), rk(vd, 0, 1)];
    assert!(
        matches!(validate_module(&m_inv), Err(ZirError::InvalidDdgRank { value, .. }) if value == vd)
    );

    // 2. R5-R2-U5: ranked `LoadParam` with unranked or non-increasing param MUST fail.
    let mut m_lp_unr = base.clone();
    m_lp_unr.ddg_ranks = vec![rk(lp, 0, 1)];
    assert!(
        matches!(validate_module(&m_lp_unr), Err(ZirError::InvalidDdgRank { value, .. }) if value == lp)
    );
    let mut m_lp_bad = base.clone();
    m_lp_bad.ddg_ranks = vec![rk(ps[0], 2, 0), rk(lp, 1, 0)];
    assert!(
        matches!(validate_module(&m_lp_bad), Err(ZirError::InvalidDdgRank { value, .. }) if value == lp)
    );

    // 3. R5-R2-N2: unranked parent input OR non-increasing child param rank on Gamma/Theta/Lambda/ElseHandle!
    for (inp, child) in [
        (ps[0], gp0[0]),
        (gout[0], tp[0]),
        (tout[0], lps[1]),
        (tout[0], ep[0]),
        (tout[0], ehp[1]),
        (tout[0], edp[1]),
    ] {
        let mut m_unr = base.clone();
        m_unr.ddg_ranks = vec![rk(child, 1, 0)];
        assert!(
            matches!(validate_module(&m_unr), Err(ZirError::InvalidDdgRank { value, .. }) if value == child)
        );

        let mut m_rev = base.clone();
        m_rev.ddg_ranks = vec![rk(inp, 2, 0), rk(child, 1, 0)];
        if inp == gout[0] || inp == tout[0] {
            m_rev.ddg_ranks.extend([
                rk(ps[0], 0, 0),
                rk(flag, 0, 1),
                rk(gp0[0], 0, 2),
                rk(gp1[0], 0, 3),
            ]);
        }
        if inp == tout[0] {
            m_rev
                .ddg_ranks
                .extend([rk(gout[0], 1, 1), rk(tp[0], 1, 2), rk(tcont, 1, 3)]);
        }
        assert!(
            matches!(validate_module(&m_rev), Err(ZirError::InvalidDdgRank { value, .. }) if value == child)
        );
    }

    // 4. R5-R2-U5: unranked child region result of Gamma/Theta/ElseHandle MUST fail!
    let mut m_g_unr = base.clone();
    m_g_unr.ddg_ranks = vec![
        rk(ps[0], 0, 0),
        rk(flag, 0, 1),
        rk(gp0[0], 0, 2),
        rk(gout[0], 0, 5),
    ];
    assert!(
        matches!(validate_module(&m_g_unr), Err(ZirError::InvalidDdgRank { value, .. }) if value == gout[0])
    );

    // 5. Positive control: full topological ranks across Gamma/Theta/Lambda/ElseHandle/LoadParam pass!
    let mut m_ok = base;
    m_ok.ddg_ranks = [
        ps[0], va, vb, vc, vd, lp, flag, gp0[0], gp1[0], gout[0], tp[0], tcont, tout[0], lps[1],
        ep[0], ehp[1], edp[1], eout[0],
    ]
    .into_iter()
    .enumerate()
    .map(|(i, v)| rk(v, 0, i as u64))
    .collect();
    validate_module(&m_ok)?;
    Ok(())
}
