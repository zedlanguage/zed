use crate::fuse_check::compact::compact_module_with_node_map;
use crate::fuse_check::index::EditBatch;
use zed_ds::Id;
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ChunkPlan, DagSchedulePlan, DdgEdgeRank, ElseArm, ForkMode, NodeKind, OrderTag, ParForkPlan,
    PrimOp, StreamEffect, StreamPlan, StreamStage, StreamStageId, StreamStageKind, ValueDdgRank,
    VersionRank, WaveScopeDepth, ZirModule, ZirType,
};

#[test]
fn compact_module_preserves_attached_stream_plans() {
    let mut m = ZirModule::new();
    m.stream_plans.push(StreamPlan {
        stages: vec![StreamStage {
            id: StreamStageId(0),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind: StreamStageKind::Source {
                source_id: 0,
                initially_distinct: true,
            },
        }],
        outputs: vec![StreamStageId(0)],
    });
    let expected = m.stream_plans.clone();
    let mut batch = EditBatch::new(&m);
    let (out, _) = compact_module_with_node_map(&mut m, &mut batch);
    assert_eq!(out.stream_plans, expected);
}

#[test]
fn compact_module_remaps_dag_schedule_par_fork_and_ddg_ranks() {
    let mut m = ZirModule::new();
    let root = m.alloc_region(None);
    let p0 = m.add_region_param(root, ZirType::Int);
    let p1 = m.add_region_param(root, ZirType::Int);
    let (_, lp_outs) = m.add_node(
        root,
        NodeKind::LoadParam { index: 0 },
        &[],
        &[ZirType::Int],
        Span::synthetic(),
    );
    let lp_v = lp_outs[0];

    let g_br0 = m.alloc_region(Some(root));
    let g_bp0 = m.add_region_param(g_br0, ZirType::Int);
    m.set_region_results(g_br0, &[g_bp0]);
    let g_br1 = m.alloc_region(Some(root));
    let g_bp1 = m.add_region_param(g_br1, ZirType::Int);
    m.set_region_results(g_br1, &[g_bp1]);
    let g_branches = m.alloc_gamma_branches(&[g_br0, g_br1]);
    let (_, g_outs) = m.add_node(
        root,
        NodeKind::Gamma {
            branches: g_branches,
        },
        &[p0, lp_v],
        &[ZirType::Int],
        Span::synthetic(),
    );
    let g_v = g_outs[0];

    let pf_br0 = m.alloc_region(Some(root));
    let pf_bp0 = m.add_region_param(pf_br0, ZirType::Int);
    m.set_region_results(pf_br0, &[pf_bp0]);
    let pf_branches = m.alloc_gamma_branches(&[pf_br0]);
    let (pf_nid, pf_outs) = m.add_node(
        root,
        NodeKind::ParFork {
            branches: pf_branches,
            fork_mode: ForkMode::Guarded,
        },
        &[p0, g_v],
        &[ZirType::Int],
        Span::synthetic(),
    );
    let pf_v = pf_outs[0];
    m.par_fork_plans.push(ParForkPlan {
        node: pf_nid,
        branch_quanta: vec![16],
        guard: Some(p0),
        spec_mem_headroom_pct: 50,
        cryptosafe: false,
    });

    let pfu_br0 = m.alloc_region(Some(root));
    let pfu_bp0 = m.add_region_param(pfu_br0, ZirType::Int);
    m.set_region_results(pfu_br0, &[pfu_bp0]);
    let pfu_branches = m.alloc_gamma_branches(&[pfu_br0]);
    let (_, pfu_outs) = m.add_node(
        root,
        NodeKind::ParFork {
            branches: pfu_branches,
            fork_mode: ForkMode::Unconditional,
        },
        &[pf_v],
        &[ZirType::Int],
        Span::synthetic(),
    );
    let pfu_v = pfu_outs[0];

    let th_body = m.alloc_region(Some(root));
    let th_bp = m.add_region_param(th_body, ZirType::Int);
    m.set_region_results(th_body, &[th_bp]);
    let (_, th_outs) = m.add_node(
        root,
        NodeKind::Theta { body: th_body },
        &[pfu_v],
        &[ZirType::Int],
        Span::synthetic(),
    );
    let th_v = th_outs[0];

    let lam_body = m.alloc_region(Some(root));
    let _lam_arg = m.add_region_param(lam_body, ZirType::Int);
    let lam_cap = m.add_region_param(lam_body, ZirType::Int);
    m.set_region_results(lam_body, &[lam_cap]);
    let (_, lam_outs) = m.add_node(
        root,
        NodeKind::Lambda {
            body: lam_body,
            param_count: 1,
            capture_count: 1,
        },
        &[th_v],
        &[ZirType::Int],
        Span::synthetic(),
    );
    let lam_v = lam_outs[0];

    let eh_body = m.alloc_region(Some(root));
    let eh_bp = m.add_region_param(eh_body, ZirType::Int);
    m.set_region_results(eh_body, &[eh_bp]);
    let eh_arm_r = m.alloc_region(Some(root));
    let _eh_err = m.add_region_param(eh_arm_r, ZirType::Int);
    let eh_arm_cap = m.add_region_param(eh_arm_r, ZirType::Int);
    m.set_region_results(eh_arm_r, &[eh_arm_cap]);
    let eh_def_r = m.alloc_region(Some(root));
    let _eh_def_err = m.add_region_param(eh_def_r, ZirType::Int);
    let eh_def_cap = m.add_region_param(eh_def_r, ZirType::Int);
    m.set_region_results(eh_def_r, &[eh_def_cap]);
    let eh_arms = m.alloc_else_arms(&[ElseArm {
        atom: SymId::from_raw(1),
        handler: eh_arm_r,
    }]);
    let (_, eh_outs) = m.add_node(
        root,
        NodeKind::ElseHandle {
            body: eh_body,
            arms: eh_arms,
            default_arm: Some(eh_def_r),
        },
        &[th_v],
        &[ZirType::Int],
        Span::synthetic(),
    );
    let eh_v = eh_outs[0];

    let ds_c0 = m.alloc_region(Some(root));
    let ds_cp0 = m.add_region_param(ds_c0, ZirType::Int);
    m.set_region_results(ds_c0, &[ds_cp0]);
    let ds_chunks = m.alloc_gamma_branches(&[ds_c0]);
    let ds_idx = m.dag_schedules.len() as u32;
    let (ds_nid, ds_outs) = m.add_node(
        root,
        NodeKind::DagSchedule {
            chunks: ds_chunks,
            schedule_idx: ds_idx,
        },
        &[eh_v],
        &[ZirType::Int],
        Span::synthetic(),
    );
    m.dag_schedules.push(DagSchedulePlan {
        node: ds_nid,
        fork_mode: ForkMode::Unconditional,
        chunks: vec![ChunkPlan {
            chunk_id: 0,
            region: ds_c0,
            input_sources: vec![],
            estimated_cost: 10,
            max_work_depth: 1,
            output_count: 1,
        }],
        edges: vec![],
        output_sources: vec![(0, 0)],
    });
    let ds_v = ds_outs[0];

    let (_, bad_outs) = m.add_node(
        root,
        NodeKind::Prim(PrimOp::Add),
        &[ds_v, lam_v],
        &[ZirType::Int],
        Span::synthetic(),
    );
    let bad_v = bad_outs[0];
    let (_, bad2_outs) = m.add_node(
        root,
        NodeKind::Prim(PrimOp::Add),
        &[bad_v, p1],
        &[ZirType::Int],
        Span::synthetic(),
    );
    let bad2_v = bad2_outs[0];
    m.set_region_results(root, &[bad2_v]);
    m.add_func(SymId::from_raw(0), root, 2, true, Span::synthetic());

    let chain = [
        p0, lp_v, g_bp0, g_bp1, g_v, pf_bp0, pf_v, pfu_bp0, pfu_v, th_bp, th_v, lam_cap, eh_bp,
        eh_arm_cap, eh_def_cap, eh_v, ds_cp0, ds_v,
    ];
    for (i, &v) in chain.iter().enumerate() {
        let src = if i == 0 { None } else { Some(chain[i - 1]) };
        let edge = if i == 1 {
            DdgEdgeRank::Tier2VersionedRead { ver_epoch: 0 }
        } else {
            DdgEdgeRank::Tier0Pure
        };
        m.ddg_ranks.push(ValueDdgRank::new(
            v,
            src,
            edge,
            VersionRank {
                epoch: 0,
                step: (i + 1) as u32,
            },
        ));
    }
    m.ddg_ranks.push(ValueDdgRank::new(
        p0,
        None,
        DdgEdgeRank::Tier0Pure,
        VersionRank { epoch: 0, step: 1 },
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        lam_v,
        Some(lam_v),
        DdgEdgeRank::Tier0Pure,
        VersionRank { epoch: 0, step: 99 },
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        bad_v,
        Some(ds_v),
        DdgEdgeRank::Tier2VersionedRead { ver_epoch: 9 },
        VersionRank {
            epoch: 0,
            step: 100,
        },
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        bad2_v,
        Some(bad_v),
        DdgEdgeRank::Tier0Pure,
        VersionRank {
            epoch: 0,
            step: 101,
        },
    ));

    let mut batch = EditBatch::new(&m);
    let (out, _) = compact_module_with_node_map(&mut m, &mut batch);
    assert_eq!(out.dag_schedules.len(), 1);
    assert_eq!(out.par_fork_plans.len(), 1);
    assert!(out.ddg_ranks.len() >= 10);
    assert!(out.ddg_ranks.len() < m.ddg_ranks.len());
    let _ = Id::index(pf_nid);
}
