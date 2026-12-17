//! `O(|func|)` general `ArrayPush` stream-producer matcher, driver, and
//! zero-based `for`-range scalarizer for [`super`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
    ZirType,
};

use super::clone::{collect_subtree_regions, compute_subtree_uses, topo_reorder_region_nodes};
use super::hoist_emit::rewrite_producer_with_consumers;
pub(super) use super::hoist_emit::verify_linear_push_tree;
use super::hoist_map::{MapFuseOutcome, try_hoist_map_producer};
pub(super) use super::hoist_parfold::subtree_may_fail;
use super::hoist_parfold::try_hoist_parfold_chain;
use super::hoist_range::{collect_exclusive_consumers, scalarize_zero_based_for_ranges};
use super::hoist_set::try_hoist_set_producer;
use super::hoist_zip::try_deforest_indexable_producer;
use super::simplify::simplify_region_tree;
use zed_intern::SymId;

pub(super) use super::hoist_map::HoistStats;

#[derive(Clone, Copy)]
pub(super) struct GuardedOuter {
    pub(super) gamma_nid: NodeId,
    pub(super) gamma_out_slot: usize,
    pub(super) br_zero: RegionId,
    pub(super) br_run: RegionId,
    pub(super) fwd_arr_idx: Option<usize>,
}

pub(super) struct ArrayPushProducer {
    pub(super) region: RegionId,
    pub(super) outer_node: NodeId,
    pub(super) init_arr_node: NodeId,
    pub(super) guarded: Option<GuardedOuter>,
    pub(super) prod_theta: NodeId,
    pub(super) prod_body: RegionId,
    pub(super) theta_arr_slot: usize,
    pub(super) mid_val: ValueId,
    pub(super) is_source_free_or_range: bool,
}

pub(super) struct ConsumerAccSlot {
    pub(super) init_val: ValueId,
    pub(super) body_param: ValueId,
    pub(super) body_next: ValueId,
    pub(super) caller_out: Option<ValueId>,
    pub(super) fact: EdgeFact,
}

pub(super) struct ProjectedGammaPlan {
    pub(super) keep_outputs: Vec<usize>,
    pub(super) keep_fwds: Vec<usize>,
    pub(super) branch_plans: Vec<RegionSlicePlan>,
}

pub(super) struct RegionSlicePlan {
    pub(super) live_nodes: FastHashSet<NodeId>,
    pub(super) gammas: FastHashMap<NodeId, ProjectedGammaPlan>,
    pub(super) used_param_indices: Vec<usize>,
}

pub(super) struct CountedStreamConsumer {
    pub(super) outer_node: NodeId,
    pub(super) pre_len_node: NodeId,
    pub(super) pre_cmp_node: NodeId,
    pub(super) cons_body: RegionId,
    pub(super) j_param: ValueId,
    pub(super) uses_idx: bool,
    pub(super) elem_vals: Vec<ValueId>,
    pub(super) invariant_param_map: Vec<(ValueId, ValueId)>,
    pub(super) acc_slots: Vec<ConsumerAccSlot>,
    pub(super) slice_plan: RegionSlicePlan,
    pub(super) captured_outer_vals: Vec<ValueId>,
    pub(super) may_fail: bool,
}

/// Iteratively hoists non-escaping counted stream consumers into `ArrayPush`
/// producers across `root`'s region tree and scalarizes `0..<n` `for` ranges.
#[cfg(test)]
pub(super) fn hoist_stream_producers_in_tree(
    module: &mut ZirModule,
    root: RegionId,
    enable_horizontal: bool,
    enable_range_hoist: bool,
    pure_funcs: &[bool],
) -> HoistStats {
    hoist_stream_producers_in_tree_with_sym(
        module,
        root,
        enable_horizontal,
        enable_range_hoist,
        pure_funcs,
        (None, None),
    )
}

pub(super) fn hoist_stream_producers_in_tree_with_sym(
    module: &mut ZirModule,
    root: RegionId,
    enable_horizontal: bool,
    enable_range_hoist: bool,
    pure_funcs: &[bool],
    coll_syms: (Option<SymId>, Option<SymId>),
) -> HoistStats {
    let mut stats = HoistStats::default();
    if enable_range_hoist {
        scalarize_zero_based_for_ranges(module, root);
    }
    for _ in 0..8 {
        simplify_region_tree(module, root);
        if !try_hoist_one_in_tree(
            module,
            root,
            enable_horizontal,
            enable_range_hoist,
            pure_funcs,
            coll_syms,
            &mut stats,
        ) {
            break;
        }
    }
    if enable_range_hoist {
        scalarize_zero_based_for_ranges(module, root);
    }
    simplify_region_tree(module, root);
    stats
}

fn try_hoist_one_in_tree(
    module: &mut ZirModule,
    root: RegionId,
    enable_horizontal: bool,
    enable_range_hoist: bool,
    pure_funcs: &[bool],
    coll_syms: (Option<SymId>, Option<SymId>),
    stats: &mut HoistStats,
) -> bool {
    let regions = collect_subtree_regions(module, root);
    let uses = compute_subtree_uses(module, &regions);
    for &rid in &regions {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for &nid in &nodes {
            if let Some(outcome) = try_hoist_map_producer(
                module, root, &regions, &uses, rid, nid, pure_funcs, coll_syms,
            ) {
                topo_reorder_region_nodes(module, rid);
                stats.maps_eliminated += 1;
                match outcome {
                    MapFuseOutcome::PointQuery => stats.map_point_query_fusions += 1,
                    MapFuseOutcome::InjectiveStream | MapFuseOutcome::Pipeline => {
                        stats.map_injective_stream_fusions += 1
                    }
                    MapFuseOutcome::IdempotentFold => stats.map_idempotent_fusions += 1,
                }
                return true;
            }
            if try_hoist_set_producer(
                module,
                root,
                &regions,
                &uses,
                (rid, nid),
                pure_funcs,
                coll_syms.1,
            )
            .is_some()
            {
                topo_reorder_region_nodes(module, rid);
                stats.sets_eliminated += 1;
                stats.set_fusions += 1;
                return true;
            }
            let Some(prod) = match_array_push_producer(module, &uses, rid, nid, pure_funcs) else {
                continue;
            };
            if prod.is_source_free_or_range && !enable_range_hoist {
                continue;
            }
            let is_range = prod.is_source_free_or_range;
            if let Some(consumers) = collect_exclusive_consumers(
                module,
                &regions,
                &uses,
                &prod,
                enable_horizontal,
                pure_funcs,
            ) {
                let fan_out = consumers.len();
                let fallible_stages =
                    usize::from(subtree_may_fail(module, prod.prod_body, None, None))
                        + consumers.iter().filter(|c| c.may_fail).count();
                if fallible_stages <= 1
                    && rewrite_producer_with_consumers(module, root, prod, &consumers)
                {
                    topo_reorder_region_nodes(module, rid);
                    stats.intermediates_eliminated += 1;
                    stats.horizontal_fusions += usize::from(fan_out >= 2);
                    stats.range_stream_hoists += usize::from(is_range);
                    return true;
                }
                continue;
            }
            if try_hoist_parfold_chain(module, root, &uses, prod, pure_funcs) {
                topo_reorder_region_nodes(module, rid);
                stats.intermediates_eliminated += 1;
                stats.range_stream_hoists += usize::from(is_range);
                return true;
            }
            if let Some(prod2) = match_array_push_producer(module, &uses, rid, nid, pure_funcs)
                && try_deforest_indexable_producer(module, root, &regions, &uses, prod2, pure_funcs)
            {
                topo_reorder_region_nodes(module, rid);
                stats.intermediates_eliminated += 1;
                stats.range_stream_hoists += usize::from(is_range);
                return true;
            }
        }
    }
    false
}

pub(super) fn match_empty_array_make_in(
    module: &ZirModule,
    rid: RegionId,
    v: ValueId,
) -> Option<NodeId> {
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(v)?.origin else {
        return None;
    };
    let n = module.nodes.get(node)?;
    (n.region == rid
        && n.kind == NodeKind::Prim(PrimOp::ArrayMake)
        && module.node_inputs(node).unwrap_or(&[]).is_empty())
    .then_some(node)
}

pub(super) fn find_sole_theta_only(
    module: &ZirModule,
    rid: RegionId,
) -> Option<(NodeId, RegionId)> {
    let reg = module.regions.get(rid)?;
    let mut found = None;
    for &nid in &reg.nodes {
        match module.nodes.get(nid)?.kind {
            NodeKind::Theta { body } => {
                if found.is_some() {
                    return None;
                }
                found = Some((nid, body));
            }
            NodeKind::Const(_) | NodeKind::Return => {}
            _ => return None,
        }
    }
    found
}

pub(super) fn region_has_only_consts(module: &ZirModule, rid: RegionId) -> bool {
    module.regions.get(rid).is_some_and(|reg| {
        reg.nodes.iter().all(|&n| {
            matches!(
                module.nodes.get(n).map(|x| x.kind),
                Some(NodeKind::Const(_) | NodeKind::Return)
            )
        })
    })
}

pub(super) fn subtree_is_pure_no_load_param(
    module: &ZirModule,
    root: RegionId,
    pure_funcs: &[bool],
) -> bool {
    collect_subtree_regions(module, root)
        .into_iter()
        .all(|rid| {
            module.regions.get(rid).is_some_and(|reg| {
                reg.nodes
                    .iter()
                    .all(|&nid| match module.nodes.get(nid).map(|n| n.kind) {
                        Some(
                            NodeKind::Const(_)
                            | NodeKind::Gamma { .. }
                            | NodeKind::Theta { .. }
                            | NodeKind::Lambda { .. }
                            | NodeKind::ElseHandle { .. }
                            | NodeKind::Return,
                        ) => true,
                        Some(NodeKind::Apply {
                            target: ApplyTarget::Direct(callee),
                        }) => pure_funcs.get(callee.index()).copied().unwrap_or(false),
                        Some(NodeKind::Prim(op)) => !matches!(
                            op,
                            PrimOp::RtCompile
                                | PrimOp::StoreOp
                                | PrimOp::DbspApply
                                | PrimOp::CodecApply
                                | PrimOp::GrammarParse
                                | PrimOp::GrammarSerialize
                                | PrimOp::GrammarParseRecover
                        ),
                        _ => false,
                    })
            })
        })
}

pub(super) fn match_array_push_producer(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    rid: RegionId,
    nid: NodeId,
    pure_funcs: &[bool],
) -> Option<ArrayPushProducer> {
    match module.nodes.get(nid)?.kind {
        NodeKind::Gamma { branches } => {
            let brs = module.gamma_branches(branches)?;
            if brs.len() != 2 {
                return None;
            }
            match_guarded_producer(module, uses, rid, nid, brs[0], brs[1], pure_funcs).or_else(
                || match_guarded_producer(module, uses, rid, nid, brs[1], brs[0], pure_funcs),
            )
        }
        NodeKind::Theta { body } => match_bare_producer(module, uses, rid, nid, body, pure_funcs),
        _ => None,
    }
}

fn match_guarded_producer(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    rid: RegionId,
    gamma_nid: NodeId,
    br_zero: RegionId,
    br_run: RegionId,
    pure_funcs: &[bool],
) -> Option<ArrayPushProducer> {
    if !region_has_only_consts(module, br_zero) {
        return None;
    }
    let (prod_theta, prod_body) = find_sole_theta_only(module, br_run)?;
    let g_fwd = module.node_inputs(gamma_nid)?.get(1..)?;
    let g_outs = module.node_outputs(gamma_nid)?;
    let (zreg, rreg) = (module.regions.get(br_zero)?, module.regions.get(br_run)?);
    let (t_ins, t_outs) = (
        module.node_inputs(prod_theta)?,
        module.node_outputs(prod_theta)?,
    );

    for (g_slot, &mid_val) in g_outs.iter().enumerate() {
        if uses.get(&mid_val).copied().unwrap_or(0) == 0
            || !matches!(
                module.edge_fact(mid_val).map(|f| &f.ty),
                Some(ZirType::Array(_))
            )
        {
            continue;
        }
        let zv = *zreg.results.get(g_slot)?;
        let (init_val, fwd_arr_idx) = match zreg.params.iter().position(|&p| p == zv) {
            Some(fi) if uses.get(&zv).copied() == Some(1) => (*g_fwd.get(fi)?, Some(fi)),
            None => (zv, None),
            Some(_) => continue,
        };
        let Some(init_arr_node) = match_empty_array_make_in(module, rid, init_val) else {
            continue;
        };
        let rv = *rreg.results.get(g_slot)?;
        let Some(t_slot) = t_outs.iter().position(|&o| o == rv) else {
            continue;
        };
        if uses.get(&rv).copied() != Some(1) {
            continue;
        }
        let init_ok = match fwd_arr_idx {
            Some(fi) => {
                let pr = *rreg.params.get(fi)?;
                t_ins.get(t_slot) == Some(&pr)
                    && uses.get(&pr).copied() == Some(1)
                    && uses.get(&init_val).copied() == Some(1)
            }
            None => t_ins.get(t_slot) == Some(&init_val) && uses.get(&init_val).copied() == Some(2),
        };
        if init_ok && validate_producer_body(module, uses, prod_body, t_slot, pure_funcs) {
            return Some(ArrayPushProducer {
                region: rid,
                outer_node: gamma_nid,
                init_arr_node,
                guarded: Some(GuardedOuter {
                    gamma_nid,
                    gamma_out_slot: g_slot,
                    br_zero,
                    br_run,
                    fwd_arr_idx,
                }),
                prod_theta,
                prod_body,
                theta_arr_slot: t_slot,
                mid_val,
                is_source_free_or_range: !subtree_has_array_get(module, prod_body),
            });
        }
    }
    None
}

fn match_bare_producer(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    rid: RegionId,
    prod_theta: NodeId,
    prod_body: RegionId,
    pure_funcs: &[bool],
) -> Option<ArrayPushProducer> {
    let (t_ins, t_outs) = (
        module.node_inputs(prod_theta)?,
        module.node_outputs(prod_theta)?,
    );
    for (t_slot, &mid_val) in t_outs.iter().enumerate() {
        if uses.get(&mid_val).copied().unwrap_or(0) == 0
            || !matches!(
                module.edge_fact(mid_val).map(|f| &f.ty),
                Some(ZirType::Array(_))
            )
        {
            continue;
        }
        let init_val = *t_ins.get(t_slot)?;
        if uses.get(&init_val).copied() != Some(1) {
            continue;
        }
        let Some(init_arr_node) = match_empty_array_make_in(module, rid, init_val) else {
            continue;
        };
        if validate_producer_body(module, uses, prod_body, t_slot, pure_funcs) {
            return Some(ArrayPushProducer {
                region: rid,
                outer_node: prod_theta,
                init_arr_node,
                guarded: None,
                prod_theta,
                prod_body,
                theta_arr_slot: t_slot,
                mid_val,
                is_source_free_or_range: !subtree_has_array_get(module, prod_body),
            });
        }
    }
    None
}

fn subtree_has_array_get(module: &ZirModule, root: RegionId) -> bool {
    collect_subtree_regions(module, root)
        .into_iter()
        .any(|rid| {
            module.regions.get(rid).is_some_and(|reg| {
                reg.nodes.iter().any(|&nid| {
                    matches!(
                        module.nodes.get(nid).map(|n| n.kind),
                        Some(NodeKind::Prim(PrimOp::ArrayGet))
                    )
                })
            })
        })
}

pub(super) fn validate_producer_body(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    prod_body: RegionId,
    arr_slot: usize,
    pure_funcs: &[bool],
) -> bool {
    if !subtree_is_pure_no_load_param(module, prod_body, pure_funcs) {
        return false;
    }
    let Some(reg) = module.regions.get(prod_body) else {
        return false;
    };
    let (Some(&arr_p), Some(&arr_out)) = (reg.params.get(arr_slot), reg.results.get(1 + arr_slot))
    else {
        return false;
    };
    verify_linear_push_tree(module, uses, prod_body, arr_p, arr_out, 0).is_some_and(|c| c >= 1)
}
