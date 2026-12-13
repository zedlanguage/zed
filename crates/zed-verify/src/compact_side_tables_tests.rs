use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    CpuTierSpec, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, DdgEdgeRank, EdgeFact, ElseArm,
    ForkMode, IntrinsicId, IntrinsicTag, JoinMode, ModuleBuilder, OrderTag, ParForkEmitSpec,
    ParamSpec, PrimOp, RegionKind, StreamEffect, StreamPlan, StreamStage, StreamStageId,
    StreamStageKind, TargetArch, TierVariantEntry, ValueDdgRank, VersionRank, WaveScopeDepth,
    WorkQuantum, ZirModule, ZirType, validate_module,
};

use crate::fuse_check::compact::compact_module_with_node_map;
use crate::fuse_check::index::EditBatch;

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
fn compact_module_preserves_parallel_side_tables_and_metadata() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let p_int = [ParamSpec::typed(None, ZirType::Int)];
    let p_bool = [ParamSpec::typed(None, ZirType::Bool)];
    let mut b = ModuleBuilder::new();
    let (r0, p0) = b.create_region(RegionKind::Function, &p_int).expect("r0");
    let f0 = b.add_function(it.intern("f0"), r0, true, sp).expect("f0");
    let (r1, p1) = b.create_region(RegionKind::Function, &p_int).expect("r1");
    let f1 = b.add_function(it.intern("f1"), r1, false, sp).expect("f1");
    b.set_region_results(r1, &[p1[0]]).expect("res1");
    let (br_a, pa) = b
        .create_region(RegionKind::ParForkBranch, &p_int)
        .expect("ba");
    b.set_region_results(br_a, &[pa[0]]).expect("ra");
    let (br_b, pb) = b
        .create_region(RegionKind::ParForkBranch, &p_int)
        .expect("bb");
    b.set_region_results(br_b, &[pb[0]]).expect("rb");
    let (_, v_add) = b
        .emit_prim(r0, zed_zir::PrimOp::Add, &[p0[0], p0[0]], i_f.clone(), sp)
        .expect("add");
    let (_, v_t) = b
        .emit_const(r0, zed_zir::ConstVal::Bool(true), b_f.clone(), sp)
        .expect("t");
    let (pb0, bp0) = b
        .create_region(RegionKind::ParBoolBranch, &p_bool)
        .expect("pb0");
    b.set_region_results(pb0, &[bp0[0]]).expect("rpb0");
    let (pb1, bp1) = b
        .create_region(RegionKind::ParBoolBranch, &p_bool)
        .expect("pb1");
    b.set_region_results(pb1, &[bp1[0]]).expect("rpb1");
    let (_, v_guard) = b
        .emit_par_bool(
            r0,
            zed_zir::ParBoolOp::And,
            false,
            &[v_t],
            &[pb0, pb1],
            b_f,
            sp,
        )
        .expect("parbool");
    let (_, pf_outs) = b
        .emit_par_fork(
            r0,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Guarded,
                spec_arm_mask: 0,
                guard: Some(v_guard),
                forwarded_inputs: &[v_add],
                branches: &[br_a, br_b],
                branch_quanta: vec![WorkQuantum::default(); 2],
                out_facts: &[i_f.clone(), i_f.clone()],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )
        .expect("parfork");
    let (ch0, cp0) = b.create_region(RegionKind::DagChunk, &p_int).expect("ch0");
    b.set_region_results(ch0, &[cp0[0]]).expect("rc0");
    let (ch1, cp1) = b.create_region(RegionKind::DagChunk, &p_int).expect("ch1");
    b.set_region_results(ch1, &[cp1[0]]).expect("rc1");
    let mk = |region, lane| DagChunkMeta {
        region,
        quantum: WorkQuantum::default(),
        heft_rank: 1,
        lpt_rank: 1,
        heft_lane: lane,
        input_sources: vec![DagInputSource::OuterInput(0)],
        result_count: 1,
    };
    let (_, ds_outs) = b
        .emit_dag_schedule(
            r0,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Always,
                guard: None,
                outer_inputs: &[pf_outs[0]],
                chunks: vec![mk(ch0, 0), mk(ch1, 1)],
                edges: vec![],
                output_sources: vec![(0, 0)],
                out_facts: &[i_f],
            },
            sp,
        )
        .expect("dag");
    b.set_region_results(r0, &[ds_outs[0]]).expect("r0_res");
    b.set_entry(f0);
    let mut m = b.finish();
    m.ddg_ranks.push(ValueDdgRank::new(
        p0[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        v_add,
        Some(p0[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        pa[0],
        Some(v_add),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 2),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        pb[0],
        Some(v_add),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 2),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        pf_outs[0],
        Some(v_add),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 3),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        cp0[0],
        Some(pf_outs[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 4),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        ds_outs[0],
        Some(pf_outs[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 5),
    ));
    m.cryptosafe_funcs.push(f0);
    m.intrinsics.push(IntrinsicTag {
        func: f0,
        id: IntrinsicId::BitPopcount,
    });
    m.cpu_tiers.push(CpuTierSpec::baseline(TargetArch::X86_64));
    m.tier_variants.push(TierVariantEntry {
        base_func: f0,
        tier_idx: 0,
        variant_func: f1,
    });
    let mut m_law = m.clone();
    let mut batch = EditBatch::new(&m);
    let (out, _) = compact_module_with_node_map(&mut m, &mut batch);
    validate_module(&out).expect("valid");
    assert_eq!(out.cryptosafe_funcs, vec![f0]);
    assert_eq!(out.intrinsics.len(), 1);
    assert_eq!(out.cpu_tiers.len(), 1);
    assert_eq!(out.tier_variants.len(), 1);
    assert!(out.ddg_ranks.len() >= 2);
    assert_eq!(out.par_fork_plans.len(), 1);
    assert_eq!(out.dag_schedules.len(), 1);

    let mut rbatch =
        crate::law_replay::index::ReplayBatch::new(&m_law, Vec::new(), Vec::new(), Vec::new());
    let out_law = crate::law_replay::compact::compact_module(&mut m_law, &mut rbatch);
    validate_module(&out_law).expect("valid law_replay");
    assert_eq!(out_law.par_fork_plans.len(), 1);
    assert_eq!(out_law.dag_schedules.len(), 1);
    assert_eq!(out_law.cryptosafe_funcs, vec![f0]);
    assert_eq!(out_law.intrinsics.len(), 1);
    assert_eq!(out_law.cpu_tiers.len(), 1);
    assert_eq!(out_law.tier_variants.len(), 1);
}

#[test]
fn compact_ddg_ranks_transitively_prunes_invalidated_entries() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let p_int = [ParamSpec::typed(None, ZirType::Int)];
    let mut b = ModuleBuilder::new();
    let (r0, p0) = b.create_region(RegionKind::Function, &p_int).expect("r0");
    let f0 = b.add_function(it.intern("f0"), r0, true, sp).expect("f0");
    let (_, v_lp) = b.emit_load_param(r0, 0, i_f.clone(), sp).expect("lp");
    let (_, v_c0) = b
        .emit_const(r0, zed_zir::ConstVal::Int(1.into()), i_f.clone(), sp)
        .expect("c0");
    let (_, v_casc) = b
        .emit_const(r0, zed_zir::ConstVal::Int(7.into()), i_f.clone(), sp)
        .expect("casc");
    let (_, v_add) = b
        .emit_prim(r0, zed_zir::PrimOp::Add, &[v_lp, v_c0], i_f.clone(), sp)
        .expect("add");
    let (_, v_t) = b
        .emit_const(r0, zed_zir::ConstVal::Bool(true), b_f.clone(), sp)
        .expect("t");

    let (ok_g0, ok_gp0) = b
        .create_region(RegionKind::GammaBranch, &p_int)
        .expect("og0");
    b.set_region_results(ok_g0, &[ok_gp0[0]]).expect("rog0");
    let (ok_g1, ok_gp1) = b
        .create_region(RegionKind::GammaBranch, &p_int)
        .expect("og1");
    b.set_region_results(ok_g1, &[ok_gp1[0]]).expect("rog1");
    let (_, v_ok_g) = b
        .emit_gamma(
            r0,
            v_t,
            &[v_lp],
            &[ok_g0, ok_g1],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("okg");

    let (g0, gp0) = b
        .create_region(RegionKind::GammaBranch, &p_int)
        .expect("g0");
    b.set_region_results(g0, &[gp0[0]]).expect("rg0");
    let (g1, gp1) = b
        .create_region(RegionKind::GammaBranch, &p_int)
        .expect("g1");
    b.set_region_results(g1, &[gp1[0]]).expect("rg1");
    let (_, v_g) = b
        .emit_gamma(r0, v_t, &[v_add], &[g0, g1], std::slice::from_ref(&i_f), sp)
        .expect("g");

    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &p_int).expect("tb");
    let (_, v_tc) = b
        .emit_const(tb, zed_zir::ConstVal::Bool(false), b_f, sp)
        .expect("tc");
    b.set_region_results(tb, &[v_tc, tp[0]]).expect("rtb");
    let (_, v_th) = b
        .emit_theta(r0, tb, &[v_g[0]], std::slice::from_ref(&i_f), sp)
        .expect("th");

    let (lb, lp_l) = b
        .create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("lb");
    b.set_region_results(lb, &[lp_l[1]]).expect("rlb");
    let _ = b
        .emit_lambda(
            r0,
            lb,
            1,
            1,
            &[v_th[0]],
            EdgeFact::typed(ZirType::Unknown),
            sp,
        )
        .expect("lam");

    let (eb, ep) = b.create_region(RegionKind::ElseBody, &p_int).expect("eb");
    b.set_region_results(eb, &[ep[0]]).expect("reb");
    let eh_ps = [
        ParamSpec::typed(None, ZirType::Unknown),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (eh, ehp) = b
        .create_region(RegionKind::ElseHandler, &eh_ps)
        .expect("eh");
    b.set_region_results(eh, &[ehp[1]]).expect("reh");
    let (ed, edp) = b
        .create_region(RegionKind::ElseHandler, &eh_ps)
        .expect("ed");
    b.set_region_results(ed, &[edp[1]]).expect("red");
    let (_, v_else_vec) = b
        .emit_else_handle(
            r0,
            eb,
            &[ElseArm {
                atom: it.intern("err"),
                handler: eh,
            }],
            Some(ed),
            &[v_th[0]],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("else");
    let v_else = v_else_vec[0];
    let (_, v_mix) = b
        .emit_prim(
            r0,
            zed_zir::PrimOp::Add,
            &[v_else, v_ok_g[0]],
            i_f.clone(),
            sp,
        )
        .expect("mix");
    let (_, v_fin) = b
        .emit_prim(r0, zed_zir::PrimOp::Add, &[v_mix, v_casc], i_f, sp)
        .expect("fin");
    b.set_region_results(r0, &[v_fin]).expect("res0");
    b.set_entry(f0);
    let mut m = b.finish();

    let entries = [
        (
            p0[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ),
        (v_t, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        (
            v_lp,
            Some(p0[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        (
            ok_gp0[0],
            Some(v_lp),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
        (
            ok_gp1[0],
            Some(v_lp),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
        (
            v_ok_g[0],
            Some(v_lp),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 3),
        ),
        (
            v_add,
            Some(v_lp),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
        (
            v_casc,
            Some(v_add),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 3),
        ),
        (
            gp0[0],
            Some(v_add),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 3),
        ),
        (
            gp1[0],
            Some(v_add),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 3),
        ),
        (
            v_g[0],
            Some(v_add),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 4),
        ),
        (
            tp[0],
            Some(v_g[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 5),
        ),
        (
            v_th[0],
            Some(v_g[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 6),
        ),
        (
            lp_l[1],
            Some(v_th[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 7),
        ),
    ];
    let (t1, vr) = (DdgEdgeRank::Tier1Static, VersionRank::new);
    let extra = [
        (ep[0], Some(v_th[0]), t1, vr(0, 7)),
        (ehp[1], Some(v_th[0]), t1, vr(0, 7)),
        (edp[1], Some(v_th[0]), t1, vr(0, 7)),
        (
            v_else,
            Some(v_th[0]),
            DdgEdgeRank::Tier2VersionedRead { ver_epoch: 9 },
            vr(9, 8),
        ),
        (v_fin, Some(v_else), t1, vr(9, 9)),
        (p0[0], None, t1, vr(0, 0)),
        (v_mix, Some(v_mix), t1, vr(0, 9)),
    ];
    for (v, src, er, rank) in entries.into_iter().chain(extra) {
        m.ddg_ranks.push(ValueDdgRank::new(v, src, er, rank));
    }

    let mut batch = EditBatch::new(&m);
    let (out, _) = compact_module_with_node_map(&mut m, &mut batch);
    validate_module(&out).expect("valid");
    assert_eq!(out.ddg_ranks.len(), 6);

    // Also cover LoadParam rank precedence and transitive queue cascade drop.
    let f_int = EdgeFact::typed(ZirType::Int);
    let mut b2 = ModuleBuilder::new();
    let (_, r2, q2) = b2
        .begin_function(
            it.intern("lp_cascade"),
            &[ParamSpec::new(f_int.clone())],
            true,
            sp,
        )
        .expect("fn2");
    let (_, lp) = b2.emit_load_param(r2, 0, f_int.clone(), sp).expect("lp");
    let (_, a1) = b2
        .emit_prim(r2, PrimOp::Neg, &[lp], f_int.clone(), sp)
        .expect("a1");
    let (_, a2) = b2.emit_prim(r2, PrimOp::Neg, &[a1], f_int, sp).expect("a2");
    b2.set_region_results(r2, &[a2]).expect("res2");
    let mut m2 = b2.finish();
    // q2 has rank 5 (invalid > lp rank 1), so lp drops -> cascades to a1 -> cascades to a2!
    for (v, r) in [(q2[0], 5), (lp, 1), (a1, 2), (a2, 3)] {
        m2.ddg_ranks.push(ValueDdgRank::new(
            v,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, r),
        ));
    }
    let mut batch2 = EditBatch::new(&m2);
    let (out2, _) = compact_module_with_node_map(&mut m2, &mut batch2);
    assert_eq!(out2.ddg_ranks.len(), 1);

    // Cover remap_dag_schedule_plan missing plan, map_live None source, and for_each_child_region.
    let mut dummy_out = zed_zir::ZirModule::new();
    assert_eq!(
        super::remap_dag_schedule_plan(&m2, zed_zir::NodeId(0), 999, &[], &[], &mut dummy_out),
        0
    );
    let mut visited = 0usize;
    super::for_each_child_region(&m, zed_zir::NodeId(99_999), |_| visited += 1);
    for (nid, _) in m.nodes.iter_enumerated() {
        super::for_each_child_region(&m, nid, |_| visited += 1);
    }
    assert!(visited >= 4);
    let mut m3 = m2.clone();
    m3.ddg_ranks.clear();
    m3.ddg_ranks.push(ValueDdgRank::new(
        a2,
        Some(zed_zir::ValueId(99_999)),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 4),
    ));
    let mut batch3 = EditBatch::new(&m3);
    let (out3, _) = compact_module_with_node_map(&mut m3, &mut batch3);
    assert!(out3.ddg_ranks.is_empty());
}
