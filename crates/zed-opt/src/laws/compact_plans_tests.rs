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
