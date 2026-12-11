//! Unit tests for [`super`] side-table preservation and parallel node compaction.

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    CpuTierSpec, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, DdgEdgeRank, EdgeFact,
    ForkMode, IntrinsicId, IntrinsicTag, JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec,
    RegionKind, TargetArch, TierVariantEntry, ValueDdgRank, VersionRank, WorkQuantum, ZirType,
    validate_module,
};

use super::*;
use crate::laws::clone::inline_region_into;
use crate::laws::compact::compact_module;
use crate::laws::index::{ModuleIndex, RewriteBatch};

fn build_parallel_side_table_module() -> (
    ZirModule,
    zed_zir::FuncId,
    RegionId,
    RegionId,
    NodeId,
    ValueId,
    ValueId,
) {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let p_int = [ParamSpec::typed(None, ZirType::Int)];
    let (r0, p0) = b.create_region(RegionKind::Function, &p_int).unwrap();
    let f0 = b.add_function(it.intern("f0"), r0, true, sp).unwrap();
    let (r1, p1) = b.create_region(RegionKind::Function, &p_int).unwrap();
    let f1 = b.add_function(it.intern("f1"), r1, false, sp).unwrap();
    b.set_region_results(r1, &[p1[0]]).unwrap();
    let (br_a, pa) = b.create_region(RegionKind::ParForkBranch, &p_int).unwrap();
    b.set_region_results(br_a, &[pa[0]]).unwrap();
    let (br_b, pb) = b.create_region(RegionKind::ParForkBranch, &p_int).unwrap();
    b.set_region_results(br_b, &[pb[0]]).unwrap();
    let (_, v_add) = b
        .emit_prim(r0, zed_zir::PrimOp::Add, &[p0[0], p0[0]], i_f.clone(), sp)
        .unwrap();
    let b_f = EdgeFact::typed(ZirType::Bool);
    let p_bool = [ParamSpec::typed(None, ZirType::Bool)];
    let (_, v_t) = b
        .emit_const(r0, zed_zir::ConstVal::Bool(true), b_f.clone(), sp)
        .unwrap();
    let (pb0, bp0) = b.create_region(RegionKind::ParBoolBranch, &p_bool).unwrap();
    b.set_region_results(pb0, &[bp0[0]]).unwrap();
    let (pb1, bp1) = b.create_region(RegionKind::ParBoolBranch, &p_bool).unwrap();
    b.set_region_results(pb1, &[bp1[0]]).unwrap();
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
        .unwrap();
    let (pf_n, pf_outs) = b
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
        .unwrap();
    let (ch0, cp0) = b.create_region(RegionKind::DagChunk, &p_int).unwrap();
    b.set_region_results(ch0, &[cp0[0]]).unwrap();
    let (ch1, cp1) = b.create_region(RegionKind::DagChunk, &p_int).unwrap();
    b.set_region_results(ch1, &[cp1[0]]).unwrap();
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
        .unwrap();
    b.set_region_results(r0, &[ds_outs[0]]).unwrap();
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
    (m, f0, r0, r1, pf_n, pa[0], p1[0])
}

#[test]
fn compact_and_clone_preserve_side_tables_and_parallel_nodes() {
    let (mut m, f0, r0, r1, pf_n, pa0, p10) = build_parallel_side_table_module();
    let mut needles = FxHashSet::default();
    needles.insert(pa0);
    assert!(region_tree_uses_any_set(&m, r0, &needles));
    let mut seen_children = 0usize;
    super::super::purity_cache::for_each_child_region(&m, pf_n, |_| seen_children += 1);
    assert_eq!(seen_children, 2);

    let idx = ModuleIndex::build(&m);
    let mut batch = RewriteBatch::new(&m, 64);
    let cloned_res = inline_region_into(&mut batch, &mut m, &idx, r0, r1, None, &[p10]);
    m.regions.get_mut(r1).unwrap().results = cloned_res;
    let out = compact_module(&mut m, &mut batch).unwrap();
    validate_module(&out).unwrap();
    assert_eq!(out.cryptosafe_funcs, vec![f0]);
    assert_eq!(out.intrinsics.len(), 1);
    assert_eq!(out.cpu_tiers.len(), 1);
    assert_eq!(out.tier_variants.len(), 1);
    assert_eq!(out.ddg_ranks.len(), 2);
    assert_eq!(out.par_fork_plans.len(), 2);
    assert_eq!(out.dag_schedules.len(), 2);
}

#[test]
fn compact_ddg_ranks_transitively_prunes_invalidated_entries_preserving_validate_module() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let p_int = [ParamSpec::typed(None, ZirType::Int)];

    // Build a module with:
    // - LoadParam, Const, Add, Gamma, Theta, Lambda, ElseHandle (with arm + default_arm)
    // - A ranked chain where an upstream node is substituted by a freshly emitted unranked node
    //   and a Tier2VersionedRead entry has a mismatched epoch after rewrite.
    let mut b = ModuleBuilder::new();
    let (r0, p0) = b.create_region(RegionKind::Function, &p_int).unwrap();
    let f0 = b.add_function(it.intern("f0"), r0, true, sp).unwrap();
    let (_, v_lp) = b.emit_load_param(r0, 0, i_f.clone(), sp).unwrap();
    let (_, v_c0) = b
        .emit_const(r0, zed_zir::ConstVal::Int(1.into()), i_f.clone(), sp)
        .unwrap();
    // An unrelated Const ranked via `source: Some(v_add)` so `collect_source_constraints`
    // records a dependent edge before `collect_node_constraints` invalidates `v_add`,
    // exercising transitive BFS cascade (`queue.push(dep)`).
    let (_, v_casc) = b
        .emit_const(r0, zed_zir::ConstVal::Int(7.into()), i_f.clone(), sp)
        .unwrap();
    let (_, v_add) = b
        .emit_prim(r0, zed_zir::PrimOp::Add, &[v_lp, v_c0], i_f.clone(), sp)
        .unwrap();
    let (_, v_t) = b
        .emit_const(r0, zed_zir::ConstVal::Bool(true), b_f.clone(), sp)
        .unwrap();

    // Surviving ranked Gamma over `v_lp` to exercise live child-region result precedence.
    let (ok_g0, ok_gp0) = b.create_region(RegionKind::GammaBranch, &p_int).unwrap();
    b.set_region_results(ok_g0, &[ok_gp0[0]]).unwrap();
    let (ok_g1, ok_gp1) = b.create_region(RegionKind::GammaBranch, &p_int).unwrap();
    b.set_region_results(ok_g1, &[ok_gp1[0]]).unwrap();
    let (_, v_ok_g) = b
        .emit_gamma(
            r0,
            v_t,
            &[v_lp],
            &[ok_g0, ok_g1],
            std::slice::from_ref(&i_f),
            sp,
        )
        .unwrap();

    // Gamma with forwarded input
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &p_int).unwrap();
    b.set_region_results(g0, &[gp0[0]]).unwrap();
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &p_int).unwrap();
    b.set_region_results(g1, &[gp1[0]]).unwrap();
    let (_, v_g) = b
        .emit_gamma(r0, v_t, &[v_add], &[g0, g1], std::slice::from_ref(&i_f), sp)
        .unwrap();

    // Theta with carried input
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &p_int).unwrap();
    let (_, v_tc) = b
        .emit_const(tb, zed_zir::ConstVal::Bool(false), b_f.clone(), sp)
        .unwrap();
    b.set_region_results(tb, &[v_tc, tp[0]]).unwrap();
    let (_, v_th) = b
        .emit_theta(r0, tb, &[v_g[0]], std::slice::from_ref(&i_f), sp)
        .unwrap();

    // Lambda with captured input
    let (lb, lp_l) = b
        .create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .unwrap();
    b.set_region_results(lb, &[lp_l[1]]).unwrap();
    let (_, v_lam) = b
        .emit_lambda(
            r0,
            lb,
            1,
            1,
            &[v_th[0]],
            EdgeFact::typed(ZirType::Unknown),
            sp,
        )
        .unwrap();

    // ElseHandle with arm + default_arm
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &p_int).unwrap();
    b.set_region_results(eb, &[ep[0]]).unwrap();
    let (eh, ehp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Unknown),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .unwrap();
    b.set_region_results(eh, &[ehp[1]]).unwrap();
    let (ed, edp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Unknown),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .unwrap();
    b.set_region_results(ed, &[edp[1]]).unwrap();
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
        .unwrap();
    let v_else = v_else_vec[0];
    let (_, v_mix) = b
        .emit_prim(
            r0,
            zed_zir::PrimOp::Add,
            &[v_else, v_ok_g[0]],
            i_f.clone(),
            sp,
        )
        .unwrap();
    let (_, v_fin) = b
        .emit_prim(r0, zed_zir::PrimOp::Add, &[v_mix, v_casc], i_f.clone(), sp)
        .unwrap();
    let _ = v_lam;
    b.set_region_results(r0, &[v_fin]).unwrap();
    b.set_entry(f0);
    let mut m = b.finish();

    // Attach ranks where `v_c0` is intentionally unranked and `v_else` has an invalid
    // Tier2VersionedRead epoch, forcing transitive pruning across node inputs, child params,
    // child results, LoadParam, and source links.
    m.ddg_ranks.push(ValueDdgRank::new(
        p0[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        v_t,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        v_lp,
        Some(p0[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        ok_gp0[0],
        Some(v_lp),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 2),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        ok_gp1[0],
        Some(v_lp),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 2),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        v_ok_g[0],
        Some(v_lp),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 3),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        v_add,
        Some(v_lp),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 2),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        v_casc,
        Some(v_add),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 3),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        gp0[0],
        Some(v_add),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 3),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        gp1[0],
        Some(v_add),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 3),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        v_g[0],
        Some(v_add),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 4),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        tp[0],
        Some(v_g[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 5),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        v_th[0],
        Some(v_g[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 6),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        lp_l[1],
        Some(v_th[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 7),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        ep[0],
        Some(v_th[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 7),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        ehp[1],
        Some(v_th[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 7),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        edp[1],
        Some(v_th[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 7),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        v_else,
        Some(v_th[0]),
        DdgEdgeRank::Tier2VersionedRead { ver_epoch: 9 },
        VersionRank::new(9, 8),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        v_fin,
        Some(v_else),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(9, 9),
    ));
    // Duplicate entry on `p0[0]` should be ignored without panic.
    m.ddg_ranks.push(ValueDdgRank::new(
        p0[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));

    let mut batch = RewriteBatch::new(&m, 8);
    let out = compact_module(&mut m, &mut batch).unwrap();
    validate_module(&out).unwrap();
    // `p0[0]`, `v_t`, `v_lp`, `ok_gp0[0]`, `ok_gp1[0]`, `v_ok_g[0]` survive cleanly;
    // `v_casc` and the downstream invalidated chain were transitively pruned.
    assert_eq!(out.ddg_ranks.len(), 6);
}
