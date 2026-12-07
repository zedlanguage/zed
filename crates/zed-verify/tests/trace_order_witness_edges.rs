#![forbid(unsafe_code)]
//! Targeted edge-path verification suite covering witness bounds, codec tags,
//! `ThetaPlan` / `FullHistory` / `InPlaceZero` retention, `PatchPlan`/`SplicePlan`
//! `post_version_edge` grounding, forwarded child-region parameter ordering, and
//! `FusedPushPull` terminal-fold effect combinations (`R5-U1` `#1077`).

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    DisjointWriteWitness, GenLagWitness, GenPlanRef, Grade, HyperplaneWitness, TraceOrderCert,
    TraceOrderError, WaveDelayWitness, decode_trace_order_cert, encode_trace_order_cert,
    verify_trace_order_cert,
};
use zed_zir::{
    ConstVal, DdgEdgeRank, DynamicPatchSpec, EdgeFact, ElseArm, FrameAccessKind, FrameAccessSite,
    FrameBoundsProof, FrameVarWindowSpec, FrameWindowPlan, FusedChainStep, FusedTerminalFold,
    ModuleBuilder, NodeId, OrderTag, ParamSpec, PatchDomainPrune, PatchOpKind, PatchPlan,
    PatchTargetKind, PrimOp, RegionKind, SplicePlan, StreamEffect, StreamFoldOp, StreamMapOp,
    StreamPlan, StreamStage, StreamStageId, StreamStageKind, ThetaGenVarSpec, ThetaKeyOnlySplit,
    ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ValueDdgRank, ValueId,
    VersionRank, WaveScopeDepth, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_stage(
    id: u32,
    region_id: u32,
    scope: u16,
    effect: StreamEffect,
    kind: StreamStageKind,
) -> StreamStage {
    StreamStage {
        id: StreamStageId(id),
        region_id,
        scope: WaveScopeDepth(scope),
        order: OrderTag::Lex,
        effect,
        kind,
    }
}

#[test]
fn disjoint_write_bounds_patch_splice_and_call_grounding() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let s = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));

    let (helper_fid, h_body, _) = b.begin_function(interner.intern("mk"), &[], true, s)?;
    let (_, hc) = b.emit_const(h_body, ConstVal::Int(Int::one()), int_f.clone(), s)?;
    b.set_region_results(h_body, &[hc])?;

    let (fid, body, ps) = b.begin_function(
        interner.intern("disjoint_edges"),
        &[ParamSpec::new(int_f.clone())],
        true,
        s,
    )?;
    b.set_entry(fid);
    let (_, v_apply) = b.emit_apply(
        body,
        zed_zir::ApplyTarget::Direct(helper_fid),
        &[],
        std::slice::from_ref(&int_f),
        s,
    )?;
    let (_, v_arr) = b.emit_prim(
        body,
        PrimOp::ArrayMake,
        &[ps[0], v_apply[0]],
        arr_f.clone(),
        s,
    )?;
    let (_, k0) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), s)?;
    let (_, k1) = b.emit_const(body, ConstVal::Int(Int::one()), int_f.clone(), s)?;
    let (_, v_arr1) = b.emit_prim(
        body,
        PrimOp::ArraySet,
        &[v_arr, k0, ps[0]],
        arr_f.clone(),
        s,
    )?;
    let (_, v_arr2) = b.emit_prim(body, PrimOp::ArraySet, &[v_arr1, k1, ps[0]], arr_f, s)?;
    let (_, v_patch_post) =
        b.emit_prim(body, PrimOp::Add, &[ps[0], v_apply[0]], int_f.clone(), s)?;
    let (_, v_splice_post) =
        b.emit_prim(body, PrimOp::Add, &[v_patch_post, v_apply[0]], int_f, s)?;
    b.set_region_results(body, &[v_splice_post])?;

    let mut base = b.finish();
    let mut p_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        s,
        &interner,
    );
    let mut pd = DynamicPatchSpec::new(v_arr);
    pd.base_version_edge = Some(ps[0]);
    pd.post_version_edge = Some(v_patch_post);
    pd.keys_statically_in_domain = true;
    pd.may_contain_insert = false;
    pd.may_contain_delete = false;
    pd.may_contain_update = false;
    p_plan.dynamic_delta = Some(pd);
    p_plan.digest = p_plan.compute_digest(&interner);

    let mut sp_plan = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(4),
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        s,
        &interner,
    );
    let mut spd = DynamicPatchSpec::new(v_arr);
    spd.base_version_edge = Some(v_patch_post);
    spd.post_version_edge = Some(v_splice_post);
    spd.keys_statically_in_domain = true;
    spd.may_contain_insert = false;
    spd.may_contain_delete = false;
    spd.may_contain_update = false;
    sp_plan.inner.dynamic_delta = Some(spd);
    sp_plan.inner.digest = sp_plan.compute_digest(&interner);
    base.patch_plans.push(p_plan);
    base.splice_plans.push(sp_plan);
    // Static patch plan (`dynamic_delta: None`) verifies non-dynamic plans don't pollute bound values.
    base.patch_plans.push(PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        s,
        &interner,
    ));

    // 1. Valid keyed-write grounding (`ArraySet` with distinct constant keys `[0, 1]`).
    let t1 = |v, st| ValueDdgRank::new(v, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, st));
    let mk_dw = |witness_id, target_value, region| DisjointWriteWitness {
        witness_id,
        target_value,
        region,
        partition_keys: vec![0, 1],
    };
    let mut m_ok = base.clone();
    m_ok.ddg_ranks = vec![
        t1(ps[0], 0),
        t1(v_apply[0], 0),
        t1(k0, 0),
        t1(k1, 0),
        t1(v_arr, 1),
        t1(v_arr1, 2),
        ValueDdgRank::new(
            v_arr2,
            Some(v_arr1),
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 1 },
            VersionRank::new(0, 3),
        ),
    ];
    let c_ok = TraceOrderCert::new(
        alpha_hash_module(&m_ok, &interner)?,
        vec![mk_dw(1, v_arr2, body)],
        vec![],
        vec![],
    );
    assert_eq!(
        verify_trace_order_cert(&m_ok, &c_ok, &interner)?.grade,
        Grade::Proved
    );

    // 2. Out-of-bounds `target_value` and mismatched `region` -> `InvalidDisjointWitness`.
    for bad_dw in [mk_dw(1, ValueId(999), body), mk_dw(1, v_arr2, h_body)] {
        let mut m = base.clone();
        m.ddg_ranks = vec![ValueDdgRank::new(
            v_arr2,
            None,
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 1 },
            VersionRank::new(0, 1),
        )];
        let c = TraceOrderCert::new(
            alpha_hash_module(&m, &interner)?,
            vec![bad_dw],
            vec![],
            vec![],
        );
        assert!(matches!(
            verify_trace_order_cert(&m, &c, &interner),
            Err(TraceOrderError::InvalidDisjointWitness { witness_id: 1, .. })
        ));
    }

    // 3. `Apply`, `PatchPlan`, `SplicePlan`, and `RegionParam` MUST fail closed (`UngroundedDisjointWrite`).
    for bad_val in [v_apply[0], v_patch_post, v_splice_post, ps[0]] {
        let mut m = base.clone();
        m.ddg_ranks = vec![ValueDdgRank::new(
            bad_val,
            None,
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 7 },
            VersionRank::new(0, 0),
        )];
        let c = TraceOrderCert::new(
            alpha_hash_module(&m, &interner)?,
            vec![mk_dw(7, bad_val, body)],
            vec![],
            vec![],
        );
        assert!(matches!(
            verify_trace_order_cert(&m, &c, &interner),
            Err(TraceOrderError::UngroundedDisjointWrite { witness_id: 7, .. })
        ));
    }
    Ok(())
}

#[test]
fn child_param_order_and_else_default_arm_rank_checks() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let s = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let any_f = EdgeFact::typed(ZirType::Unknown);

    let (fid, body, ps) = b.begin_function(
        interner.intern("child_order"),
        &[ParamSpec::new(int_f.clone())],
        true,
        s,
    )?;
    b.set_entry(fid);
    let (_, flag) = b.emit_const(body, ConstVal::Bool(true), bool_f.clone(), s)?;

    // Gamma with forwarded input `ps[0]`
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
        s,
    )?;

    // Theta with forwarded input `gout[0]`
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, tcont) = b.emit_const(tb, ConstVal::Bool(false), bool_f, s)?;
    b.set_region_results(tb, &[tcont, tp[0]])?;
    let (_, tout) = b.emit_theta(body, tb, &[gout[0]], std::slice::from_ref(&int_f), s)?;

    // Lambda capturing `tout[0]`
    let (lb, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    b.set_region_results(lb, &[lp[1]])?;
    let (_, _lval) = b.emit_lambda(body, lb, 1, 1, &[tout[0]], any_f.clone(), s)?;

    // ElseHandle with forwarded input `tout[0]`, handler arm, AND default catch-all arm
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
            atom: interner.intern("e"),
            handler: eh,
        }],
        Some(ed),
        &[tout[0]],
        std::slice::from_ref(&int_f),
        s,
    )?;
    b.set_region_results(body, &[eout[0]])?;
    let base = b.finish();

    let rk =
        |v, ep, st| ValueDdgRank::new(v, None, DdgEdgeRank::Tier1Static, VersionRank::new(ep, st));
    // Forwarded param with rank <= parent input MUST fail closed on Gamma, Theta, Lambda, ElseHandle!
    for (inp, child_param) in [
        (ps[0], gp0[0]),
        (gout[0], tp[0]),
        (tout[0], lp[1]),
        (tout[0], ep[0]),
        (tout[0], ehp[1]),
        (tout[0], edp[1]),
    ] {
        let mut m = base.clone();
        m.ddg_ranks = vec![rk(inp, 2, 0), rk(child_param, 1, 0)];
        if inp == gout[0] || inp == tout[0] {
            m.ddg_ranks.extend([
                rk(ps[0], 0, 0),
                rk(flag, 0, 1),
                rk(gp0[0], 0, 2),
                rk(gp1[0], 0, 3),
            ]);
        }
        if inp == tout[0] {
            m.ddg_ranks
                .extend([rk(gout[0], 1, 1), rk(tp[0], 1, 2), rk(tcont, 1, 3)]);
        }
        let c = TraceOrderCert::new(alpha_hash_module(&m, &interner)?, vec![], vec![], vec![]);
        assert_eq!(
            verify_trace_order_cert(&m, &c, &interner),
            Err(TraceOrderError::NonIncreasingVersionRank {
                value: child_param,
                upstream: inp,
            })
        );
    }

    // ElseHandle default_arm result rank >= parent output rank MUST fail closed!
    let mut m_def = base;
    m_def.ddg_ranks = [
        ps[0], flag, gp0[0], gp1[0], gout[0], tp[0], tcont, tout[0], ep[0], ehp[1],
    ]
    .into_iter()
    .enumerate()
    .map(|(i, v)| rk(v, 0, i as u64))
    .collect();
    m_def.ddg_ranks.extend([
        rk(edp[1], 5, 0),
        ValueDdgRank::new(
            eout[0],
            None,
            DdgEdgeRank::Tier2BranchInduced,
            VersionRank::new(3, 0),
        ),
    ]);
    let c_def = TraceOrderCert::new(
        alpha_hash_module(&m_def, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    assert_eq!(
        verify_trace_order_cert(&m_def, &c_def, &interner),
        Err(TraceOrderError::NonIncreasingVersionRank {
            value: eout[0],
            upstream: edp[1],
        })
    );
    Ok(())
}

#[test]
fn tier3_hyperplane_gen_lag_wave_delay_and_fused_stream_edge_cases() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let s = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let (fid, body, ps) = b.begin_function(
        interner.intern("tier3_edges"),
        &[ParamSpec::new(int_f.clone())],
        true,
        s,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), s)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::one()), int_f.clone(), s)?;
    let (_, tb_add) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], int_f.clone(), s)?;
    let (_, tcont) = b.emit_const(tb, ConstVal::Bool(false), bool_f, s)?;
    b.set_region_results(tb, &[tcont, tb_add])?;
    let (theta_nid, tout) = b.emit_theta(body, tb, &[c0], std::slice::from_ref(&int_f), s)?;
    let (add_nid, after_theta) = b.emit_prim(body, PrimOp::Add, &[tout[0], ps[0]], int_f, s)?;
    b.set_region_results(body, &[after_theta])?;

    let mut base = b.finish();
    let mk_fp = |ret: ThetaRetentionSpec,
                 steps: ThetaStepCountSpec|
     -> Result<FrameWindowPlan, Box<dyn Error>> {
        let is_zero = matches!(ret, ThetaRetentionSpec::InPlaceZero);
        let lb = if is_zero { 0 } else { 2 };
        let sites = if is_zero {
            vec![]
        } else {
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::RelativeLookback { dist: 1 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 1,
                span: s,
            }]
        };
        Ok(FrameWindowPlan::new(
            vec![FrameVarWindowSpec {
                slot: 0,
                ty: ZirType::Int,
                local: false,
                max_lookback: lb,
                retention: ret,
                sentinel_depth: lb,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            }],
            steps,
            None,
            false,
            sites,
            s,
            &interner,
        )?)
    };
    base.frame_plans.push(mk_fp(
        ThetaRetentionSpec::FullHistory,
        ThetaStepCountSpec::ExactConst(4),
    )?);
    base.frame_plans.push(mk_fp(
        ThetaRetentionSpec::InPlaceZero,
        ThetaStepCountSpec::ExactConst(4),
    )?);
    base.frame_plans.push(mk_fp(
        ThetaRetentionSpec::FullHistory,
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 1,
            has_upper_bound: true,
        },
    )?);
    base.theta_plans.push(ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 2,
            retention: ThetaRetentionSpec::FixedRing(2),
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::ExactConst(4),
        None,
        ThetaKeyOnlySplit::default(),
        true,
        None,
        s,
        &interner,
    ));
    base.stream_plans.push(StreamPlan {
        stages: vec![
            mk_stage(
                0,
                body.0,
                0,
                StreamEffect::Pure,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            mk_stage(
                1,
                body.0,
                0,
                StreamEffect::Pure,
                StreamStageKind::Delay {
                    input: StreamStageId(0),
                    depth: 1,
                },
            ),
            mk_stage(
                2,
                body.0,
                0,
                StreamEffect::MayFailPure { failure_tag: 7 },
                StreamStageKind::FusedPushPull {
                    input: StreamStageId(1),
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
        outputs: vec![StreamStageId(2)],
    });

    // 1. Valid `ThetaPlan(0)` + `FullHistory(ExactConst)` + `FullHistory(BoundedBy)` + inside-`ThetaBody`
    //    Hyperplane/GenLag + `is_output_of_node` consumer + codec round-trip of `GenPlanRef::ThetaPlan`!
    let mut m_ok = base.clone();
    let gl = DdgEdgeRank::Tier3GenLag {
        min_lag: 1,
        max_window: 2,
    };
    let hp = DdgEdgeRank::Tier3Hyperplane { schedule_id: 1 };
    let t1 = |v, st| ValueDdgRank::new(v, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, st));
    m_ok.ddg_ranks = vec![
        t1(ps[0], 0),
        t1(c0, 1),
        t1(tp[0], 2),
        t1(c1, 3),
        t1(tcont, 4),
        ValueDdgRank::new(tb_add, Some(c0), hp, VersionRank::new(0, 5)),
        t1(tout[0], 6),
        ValueDdgRank::new(after_theta, Some(tb_add), gl, VersionRank::new(1, 0)),
    ];
    let c_ok = TraceOrderCert::new_with_bindings(
        alpha_hash_module(&m_ok, &interner)?,
        vec![],
        vec![HyperplaneWitness {
            schedule_id: 1,
            target_value: tb_add,
            region: tb,
            normal: vec![1],
            deps: vec![vec![1]],
        }],
        vec![GenLagWitness {
            target_value: after_theta,
            theta_node: theta_nid,
            plan: GenPlanRef::ThetaPlan(0),
            var_slot: 0,
        }],
        vec![],
        vec![],
    );
    let enc = encode_trace_order_cert(&c_ok);
    assert_eq!(decode_trace_order_cert(&enc)?, c_ok);
    assert_eq!(
        verify_trace_order_cert(&m_ok, &c_ok, &interner)?.grade,
        Grade::Proved
    );

    // Exhaustive prefix-truncation check across all witness tables in the canonical binary codec
    // (2 multi-byte-varint entries per table so `count_min` succeeds and every inner `?` hits EOF).
    let big = 0x0010_0001u32;
    let gl_big = |plan| GenLagWitness {
        target_value: ValueId(big),
        theta_node: NodeId(big),
        plan,
        var_slot: big,
    };
    let wd_big = |stage_id| WaveDelayWitness {
        target_value: ValueId(big),
        plan_index: big,
        stage_id,
    };
    let c_full = TraceOrderCert::new_with_bindings(
        alpha_hash_module(&m_ok, &interner)?,
        vec![DisjointWriteWitness {
            witness_id: big,
            target_value: ValueId(big),
            region: tb,
            partition_keys: vec![0, 1],
        }],
        vec![HyperplaneWitness {
            schedule_id: big,
            target_value: ValueId(big),
            region: tb,
            normal: vec![1],
            deps: vec![vec![1]],
        }],
        vec![
            gl_big(GenPlanRef::FramePlan(big)),
            gl_big(GenPlanRef::ThetaPlan(big)),
        ],
        vec![wd_big(big), wd_big(big + 1)],
        vec![],
    );
    let full_bytes = encode_trace_order_cert(&c_full);
    assert_eq!(decode_trace_order_cert(&full_bytes)?, c_full);
    for cut in 0..full_bytes.len() {
        assert!(
            decode_trace_order_cert(&full_bytes[..cut]).is_err(),
            "prefix truncation at {cut}/{} must fail cleanly",
            full_bytes.len()
        );
    }

    // FullHistory(ExactConst(4)) & FullHistory(BoundedBy) succeed for inside-ThetaBody `tb_add`!
    for fp_idx in [0u32, 2u32] {
        let mut m_fh = base.clone();
        m_fh.ddg_ranks = vec![
            t1(c0, 0),
            t1(tp[0], 1),
            t1(c1, 2),
            ValueDdgRank::new(
                tb_add,
                None,
                DdgEdgeRank::Tier3GenLag {
                    min_lag: 1,
                    max_window: 2,
                },
                VersionRank::new(1, 0),
            ),
        ];
        let c_fh = TraceOrderCert::new_with_bindings(
            alpha_hash_module(&m_fh, &interner)?,
            vec![],
            vec![],
            vec![GenLagWitness {
                target_value: tb_add,
                theta_node: theta_nid,
                plan: GenPlanRef::FramePlan(fp_idx),
                var_slot: 0,
            }],
            vec![],
            vec![],
        );
        assert_eq!(
            verify_trace_order_cert(&m_fh, &c_fh, &interner)?.grade,
            Grade::Proved
        );
    }

    // 2. Hyperplane witness OOB target_value, mismatched region, and RegionParam target.
    for bad_hp in [
        HyperplaneWitness {
            schedule_id: 1,
            target_value: ValueId(999),
            region: body,
            normal: vec![1],
            deps: vec![vec![1]],
        },
        HyperplaneWitness {
            schedule_id: 1,
            target_value: tb_add,
            region: body,
            normal: vec![1],
            deps: vec![vec![1]],
        },
    ] {
        let mut m = base.clone();
        m.ddg_ranks = vec![ValueDdgRank::new(
            tb_add,
            None,
            DdgEdgeRank::Tier3Hyperplane { schedule_id: 1 },
            VersionRank::new(0, 1),
        )];
        let c = TraceOrderCert::new(
            alpha_hash_module(&m, &interner)?,
            vec![],
            vec![bad_hp],
            vec![],
        );
        assert!(matches!(
            verify_trace_order_cert(&m, &c, &interner),
            Err(TraceOrderError::InvalidHyperplaneWitness { schedule_id: 1, .. })
        ));
    }
    let mut m_hp_param = base.clone();
    m_hp_param.ddg_ranks = vec![ValueDdgRank::new(
        ps[0],
        None,
        DdgEdgeRank::Tier3Hyperplane { schedule_id: 1 },
        VersionRank::new(0, 1),
    )];
    let c_hp_param = TraceOrderCert::new(
        alpha_hash_module(&m_hp_param, &interner)?,
        vec![],
        vec![HyperplaneWitness {
            schedule_id: 1,
            target_value: ps[0],
            region: body,
            normal: vec![1],
            deps: vec![vec![1]],
        }],
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m_hp_param, &c_hp_param, &interner),
        Err(TraceOrderError::UngroundedHyperplane { schedule_id: 1, .. })
    ));

    // 3. GenLag witness edge rejections: OOB target, duplicate, InvalidGenLag, missing witness,
    //    bad theta_node (non-Theta & OOB), OOB plan/slot, InPlaceZero, FullHistory overflow.
    let mut m_gl = base.clone();
    m_gl.ddg_ranks = vec![ValueDdgRank::new(
        tout[0],
        None,
        DdgEdgeRank::Tier3GenLag {
            min_lag: 1,
            max_window: 2,
        },
        VersionRank::new(1, 0),
    )];
    let gl_alpha = alpha_hash_module(&m_gl, &interner)?;
    let c_gl_oob = TraceOrderCert::new_with_bindings(
        gl_alpha,
        vec![],
        vec![],
        vec![GenLagWitness {
            target_value: ValueId(999),
            theta_node: theta_nid,
            plan: GenPlanRef::FramePlan(0),
            var_slot: 0,
        }],
        vec![],
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m_gl, &c_gl_oob, &interner),
        Err(TraceOrderError::OutOfBoundsValue { .. })
    ));
    let dup_gl = GenLagWitness {
        target_value: tout[0],
        theta_node: theta_nid,
        plan: GenPlanRef::FramePlan(0),
        var_slot: 0,
    };
    let c_gl_dup = TraceOrderCert::new_with_bindings(
        gl_alpha,
        vec![],
        vec![],
        vec![dup_gl, dup_gl],
        vec![],
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m_gl, &c_gl_dup, &interner),
        Err(TraceOrderError::DuplicateGenLagWitness { .. })
    ));
    for bad_gl_list in [
        vec![],
        vec![GenLagWitness {
            target_value: tout[0],
            theta_node: add_nid,
            plan: GenPlanRef::FramePlan(0),
            var_slot: 0,
        }],
        vec![GenLagWitness {
            target_value: tout[0],
            theta_node: NodeId(999),
            plan: GenPlanRef::FramePlan(0),
            var_slot: 0,
        }],
        vec![GenLagWitness {
            target_value: tout[0],
            theta_node: theta_nid,
            plan: GenPlanRef::FramePlan(0),
            var_slot: 9,
        }],
        vec![GenLagWitness {
            target_value: tout[0],
            theta_node: theta_nid,
            plan: GenPlanRef::ThetaPlan(9),
            var_slot: 0,
        }],
        vec![GenLagWitness {
            target_value: tout[0],
            theta_node: theta_nid,
            plan: GenPlanRef::ThetaPlan(0),
            var_slot: 9,
        }],
        vec![GenLagWitness {
            target_value: tout[0],
            theta_node: theta_nid,
            plan: GenPlanRef::FramePlan(1),
            var_slot: 0,
        }],
    ] {
        let c = TraceOrderCert::new_with_bindings(
            gl_alpha,
            vec![],
            vec![],
            bad_gl_list,
            vec![],
            vec![],
        );
        assert!(matches!(
            verify_trace_order_cert(&m_gl, &c, &interner),
            Err(TraceOrderError::UngroundedGenLag { .. })
        ));
    }
    let mut m_gl_inv = base.clone();
    m_gl_inv.ddg_ranks = vec![ValueDdgRank::new(
        tout[0],
        None,
        DdgEdgeRank::Tier3GenLag {
            min_lag: 0,
            max_window: 2,
        },
        VersionRank::new(1, 0),
    )];
    let c_gl_inv = TraceOrderCert::new(
        alpha_hash_module(&m_gl_inv, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m_gl_inv, &c_gl_inv, &interner),
        Err(TraceOrderError::InvalidGenLag { .. })
    ));

    // 4. WaveDelay witness edge rejections: OOB target, duplicate, InvalidWaveDelay, missing,
    //    RegionParam, Const, OOB plan, OOB stage, non-delay stage, insufficient delay!
    let mut m_wd = base.clone();
    m_wd.ddg_ranks = vec![ValueDdgRank::new(
        after_theta,
        None,
        DdgEdgeRank::Tier3WaveDelay {
            delta_scope: 0,
            min_delay: 2,
        },
        VersionRank::new(1, 0),
    )];
    let wd_alpha = alpha_hash_module(&m_wd, &interner)?;
    let c_wd_oob = TraceOrderCert::new_with_bindings(
        wd_alpha,
        vec![],
        vec![],
        vec![],
        vec![WaveDelayWitness {
            target_value: ValueId(999),
            plan_index: 0,
            stage_id: 1,
        }],
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m_wd, &c_wd_oob, &interner),
        Err(TraceOrderError::OutOfBoundsValue { .. })
    ));
    let dup_wd = WaveDelayWitness {
        target_value: after_theta,
        plan_index: 0,
        stage_id: 1,
    };
    let c_wd_dup = TraceOrderCert::new_with_bindings(
        wd_alpha,
        vec![],
        vec![],
        vec![],
        vec![dup_wd, dup_wd],
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m_wd, &c_wd_dup, &interner),
        Err(TraceOrderError::DuplicateWaveDelayWitness { .. })
    ));
    for bad_wd_list in [
        vec![],
        vec![WaveDelayWitness {
            target_value: after_theta,
            plan_index: 9,
            stage_id: 1,
        }],
        vec![WaveDelayWitness {
            target_value: after_theta,
            plan_index: 0,
            stage_id: 99,
        }],
        vec![WaveDelayWitness {
            target_value: after_theta,
            plan_index: 0,
            stage_id: 0,
        }],
        vec![WaveDelayWitness {
            target_value: after_theta,
            plan_index: 0,
            stage_id: 1,
        }],
    ] {
        let c = TraceOrderCert::new_with_bindings(
            wd_alpha,
            vec![],
            vec![],
            vec![],
            bad_wd_list,
            vec![],
        );
        assert!(matches!(
            verify_trace_order_cert(&m_wd, &c, &interner),
            Err(TraceOrderError::UngroundedWaveDelay { .. })
        ));
    }
    for bad_target in [ps[0], c0] {
        let mut m = base.clone();
        m.ddg_ranks = vec![ValueDdgRank::new(
            bad_target,
            None,
            DdgEdgeRank::Tier3WaveDelay {
                delta_scope: 0,
                min_delay: 1,
            },
            VersionRank::new(1, 0),
        )];
        let c = TraceOrderCert::new_with_bindings(
            alpha_hash_module(&m, &interner)?,
            vec![],
            vec![],
            vec![],
            vec![WaveDelayWitness {
                target_value: bad_target,
                plan_index: 0,
                stage_id: 1,
            }],
            vec![],
        );
        assert!(matches!(
            verify_trace_order_cert(&m, &c, &interner),
            Err(TraceOrderError::UngroundedWaveDelay { .. })
        ));
    }
    let mut m_wd_inv = base.clone();
    m_wd_inv.ddg_ranks = vec![ValueDdgRank::new(
        after_theta,
        None,
        DdgEdgeRank::Tier3WaveDelay {
            delta_scope: 0,
            min_delay: 0,
        },
        VersionRank::new(1, 0),
    )];
    let c_wd_inv = TraceOrderCert::new(
        alpha_hash_module(&m_wd_inv, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m_wd_inv, &c_wd_inv, &interner),
        Err(TraceOrderError::InvalidWaveDelay { .. })
    ));

    // 5. FusedPushPull conflicting terminal fold MayFailPure + chain MayFailPure!
    let mut m_fold_bad = base;
    m_fold_bad.ddg_ranks = vec![ValueDdgRank::new(
        c0,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    m_fold_bad.stream_plans[0].stages[2] = mk_stage(
        2,
        body.0,
        0,
        StreamEffect::MayFailPure { failure_tag: 7 },
        StreamStageKind::FusedPushPull {
            input: StreamStageId(1),
            steps: vec![FusedChainStep::Map {
                op: StreamMapOp::AddConst(1),
                effect: StreamEffect::MayFailPure { failure_tag: 5 },
            }],
            terminal_fold: Some(FusedTerminalFold {
                op: StreamFoldOp::SumWeighted,
                effect: StreamEffect::MayFailPure { failure_tag: 7 },
            }),
        },
    );
    let c_fb = TraceOrderCert::new(
        alpha_hash_module(&m_fold_bad, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    assert!(matches!(
        verify_trace_order_cert(&m_fold_bad, &c_fb, &interner),
        Err(TraceOrderError::InvalidStreamScope {
            plan_index: 0,
            stage: 2,
            ..
        })
    ));
    Ok(())
}
