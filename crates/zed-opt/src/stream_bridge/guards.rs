//! Fail-closed safety guards for `UMP-8D` stream pipeline fusion:
//! non-escape verification, `@cryptosafe`, `@fuel`/`ForWithStops`,
//! `ParBool`/`ParFork`/`DagSchedule` temporal boundaries, and effectful predicates.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ThetaLoopKind, ValueId, ZirModule, ZirType};

use crate::laws::index::ModuleIndex;
use crate::laws::purity_cache::{for_each_child_region, node_pure_total_with_table};

use super::analyze::{AnalyzedConsumer, AnalyzedStage};
use super::types::{SkipReason, StreamBridgeConfig, StreamBridgeSkip, StreamSourceKind};

/// Enforces all fail-closed safety guards on a candidate multi-stage stream pipeline.
pub(crate) fn check_guards(
    module: &ZirModule,
    idx: &ModuleIndex,
    consumer: &AnalyzedConsumer,
    stages: &[AnalyzedStage],
    config: &StreamBridgeConfig,
    already_fused: usize,
) -> Result<(), StreamBridgeSkip> {
    let outer = consumer.outer_node;
    if already_fused >= config.max_pipelines {
        return Err(StreamBridgeSkip {
            node: outer,
            reason: SkipReason::BudgetExhausted,
        });
    }
    if config.respect_cryptosafe && idx.is_cryptosafe_region(consumer.parent_region) {
        return Err(StreamBridgeSkip {
            node: outer,
            reason: SkipReason::CryptosafeRegion,
        });
    }
    if !config.enable_short_circuit && consumer.terminal.is_short_circuit() {
        return Err(StreamBridgeSkip {
            node: outer,
            reason: SkipReason::ShortCircuitDisabled,
        });
    }
    if config.respect_fuel && has_fuel_or_stop_plan(module) {
        return Err(StreamBridgeSkip {
            node: outer,
            reason: SkipReason::FuelBoundedLoop,
        });
    }
    if module.regions.get(consumer.body_region).is_some_and(|r| {
        r.params
            .iter()
            .any(|&p| matches!(module.edge_fact(p).map(|f| &f.ty), Some(ZirType::State(_))))
    }) {
        return Err(StreamBridgeSkip {
            node: outer,
            reason: SkipReason::EffectfulPredicate,
        });
    }
    let mut regions_to_check = vec![(consumer.body_region, consumer.access.elem_node)];
    for st in stages {
        regions_to_check.push((st.body_region, st.access.elem_node));
    }
    for (rid, elem_nid) in regions_to_check {
        if config.respect_par_boundaries && region_tree_has_par_boundary(module, rid) {
            return Err(StreamBridgeSkip {
                node: outer,
                reason: SkipReason::ParTemporalBoundary,
            });
        }
        if region_tree_has_effect(module, idx, rid, Some(elem_nid)) {
            return Err(StreamBridgeSkip {
                node: outer,
                reason: SkipReason::EffectfulPredicate,
            });
        }
    }
    Ok(())
}

/// Classifies the root source value feeding stage 0 (or the consumer if 0 intermediate stages).
pub(crate) type ClassifiedRoot = (StreamSourceKind, ValueId, Option<(NodeId, ValueId)>);

pub(crate) fn classify_root_source(
    module: &ZirModule,
    idx: &ModuleIndex,
    src_val: ValueId,
    consumer_node: NodeId,
    len_node: Option<NodeId>,
) -> Result<ClassifiedRoot, StreamBridgeSkip> {
    if let Some(prod_nid) = idx.producer(src_val)
        && let Some(node) = module.nodes.get(prod_nid)
    {
        match node.kind {
            NodeKind::Prim(PrimOp::RangeMake { inclusive }) => {
                if !value_exclusively_used_by(module, idx, src_val, consumer_node, len_node) {
                    return Err(StreamBridgeSkip {
                        node: consumer_node,
                        reason: SkipReason::EscapingIntermediate,
                    });
                }
                return Ok((
                    StreamSourceKind::Range { inclusive },
                    src_val,
                    Some((prod_nid, src_val)),
                ));
            }
            NodeKind::Prim(PrimOp::StrBytes) => {
                if !value_exclusively_used_by(module, idx, src_val, consumer_node, len_node) {
                    return Err(StreamBridgeSkip {
                        node: consumer_node,
                        reason: SkipReason::EscapingIntermediate,
                    });
                }
                let s_val = module
                    .node_inputs(prod_nid)
                    .and_then(|ins| ins.first().copied())
                    .unwrap_or(src_val);
                return Ok((StreamSourceKind::StrBytes, s_val, Some((prod_nid, src_val))));
            }
            NodeKind::Prim(PrimOp::StrCodepoints) => {
                return Ok((StreamSourceKind::StrCodepoints, src_val, None));
            }
            NodeKind::Prim(PrimOp::StrSplit) => {
                return Ok((StreamSourceKind::StrSplit, src_val, None));
            }
            _ => {}
        }
    }
    let kind = match module.edge_fact(src_val).map(|f| &f.ty) {
        Some(ZirType::Bytes) => StreamSourceKind::Bytes,
        _ => StreamSourceKind::Array,
    };
    Ok((kind, src_val, None))
}

fn has_fuel_or_stop_plan(module: &ZirModule) -> bool {
    module
        .theta_plans
        .iter()
        .any(|p| matches!(p.kind, ThetaLoopKind::ForWithStops))
}

fn region_tree_has_par_boundary(module: &ZirModule, root: RegionId) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for (nid, node) in module
            .regions
            .get(rid)
            .into_iter()
            .flat_map(|r| r.nodes.iter().copied())
            .filter_map(|nid| module.nodes.get(nid).map(|n| (nid, n)))
        {
            if matches!(
                node.kind,
                NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. }
            ) {
                return true;
            }
            for_each_child_region(module, nid, |r| stack.push(r));
        }
    }
    false
}

fn region_tree_has_effect(
    module: &ZirModule,
    idx: &ModuleIndex,
    root: RegionId,
    allowed_elem: Option<NodeId>,
) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for (nid, node) in module
            .regions
            .get(rid)
            .into_iter()
            .flat_map(|r| r.nodes.iter().copied())
            .filter_map(|nid| module.nodes.get(nid).map(|n| (nid, n)))
        {
            if allowed_elem == Some(nid) {
                continue;
            }
            if matches!(
                node.kind,
                NodeKind::PortCall { .. } | NodeKind::Apply { .. }
            ) {
                return true;
            }
            if !node_pure_total_with_table(module, idx, nid, &idx.purity.region_pure_total)
                && !is_allowed_stream_prim(node.kind)
            {
                return true;
            }
            if matches!(node.kind, NodeKind::Gamma { .. } | NodeKind::Theta { .. }) {
                for_each_child_region(module, nid, |r| stack.push(r));
            }
        }
    }
    false
}

const fn is_allowed_stream_prim(kind: NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Gamma { .. }
            | NodeKind::Theta { .. }
            | NodeKind::Prim(
                PrimOp::ArrayGet
                    | PrimOp::BytesGet
                    | PrimOp::RangeGet
                    | PrimOp::ArrayPush
                    | PrimOp::Div
                    | PrimOp::Mod
            )
    )
}

/// Checks that `val` is used ONLY by `consumer_node` (including its nested regions)
/// and optionally `len_node`, and NEVER escapes as a region result or to any other node.
pub(crate) fn value_exclusively_used_by(
    module: &ZirModule,
    idx: &ModuleIndex,
    val: ValueId,
    consumer_node: NodeId,
    len_node: Option<NodeId>,
) -> bool {
    let total = idx.use_counts.get(val.index()).copied().unwrap_or(0);
    if total == 0 {
        return false;
    }
    let mut allowed = count_uses_in_node_tree(module, consumer_node, val);
    if let Some(ln) = len_node
        && !node_inside_tree(module, consumer_node, ln)
    {
        allowed += count_uses_in_node_tree(module, ln, val);
    }
    allowed == total
}

fn count_uses_in_node_tree(module: &ZirModule, root_nid: NodeId, target: ValueId) -> u32 {
    let mut count = 0u32;
    for &inp in module.node_inputs(root_nid).unwrap_or(&[]) {
        if inp == target {
            count += 1;
        }
    }
    let mut rstack = Vec::new();
    for_each_child_region(module, root_nid, |r| rstack.push(r));
    while let Some(rid) = rstack.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                count += module
                    .node_inputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .filter(|&&inp| inp == target)
                    .count() as u32;
                for_each_child_region(module, nid, |r| rstack.push(r));
            }
            count += reg.results.iter().filter(|&&r| r == target).count() as u32;
        }
    }
    count
}

fn node_inside_tree(module: &ZirModule, root_nid: NodeId, needle: NodeId) -> bool {
    let mut rstack = Vec::new();
    for_each_child_region(module, root_nid, |r| rstack.push(r));
    while let Some(rid) = rstack.pop() {
        for &nid in module.regions.get(rid).into_iter().flat_map(|r| &r.nodes) {
            if nid == needle {
                return true;
            }
            for_each_child_region(module, nid, |r| rstack.push(r));
        }
    }
    root_nid == needle
}
