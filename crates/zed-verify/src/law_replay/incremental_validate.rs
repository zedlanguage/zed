//! Local `O(log n)` arity and dominance validators for Tier-1 incremental
//! certificate replay commits and incremental `DomainFact` verification.

#![forbid(unsafe_code)]

use zed_hash::FxHashSet;
use zed_zir::{NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirError, ZirModule};

use crate::cert::{DomainFactKind, LinearWitness, RewriteStep};
use crate::cert_replay::CombinedReplayError;
use crate::domain_fact::verify_domain_fact_nodes;

use super::LawReplayError;
use super::btree_seq::{Fenwick, RegionNodeTree};

pub(super) type MatchedTranslation = (Vec<u32>, Vec<NodeId>, Vec<usize>);

/// Validates arity and dominance of a newly emitted `Const`/`Prim` node in `O(log n)`.
pub(crate) fn validate_emitted_node_local(
    module: &ZirModule,
    node_tree: &RegionNodeTree,
    rid: RegionId,
    nid: NodeId,
) -> Result<(), ZirError> {
    let node = module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
        node: nid,
        count: module.nodes.len(),
    })?;
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let outputs = module.node_outputs(nid).unwrap_or(&[]);
    match node.kind {
        NodeKind::Const(cid) => {
            if !inputs.is_empty() || outputs.len() != 1 || module.consts.get(cid).is_none() {
                return Err(ZirError::ArityMismatch {
                    region: rid,
                    node: nid,
                    expected: 0,
                    got: inputs.len(),
                });
            }
        }
        NodeKind::Prim(op) => {
            let arity = op.arity();
            if !arity.matches(inputs.len()) || outputs.len() != 1 {
                return Err(ZirError::ArityMismatch {
                    region: rid,
                    node: nid,
                    expected: arity.expected_count(),
                    got: inputs.len(),
                });
            }
        }
        _ => {}
    }
    for &inp in inputs {
        validate_def_dominates_node(module, node_tree, rid, nid, inp)?;
    }
    Ok(())
}

/// Validates that `vid` is live and dominates `use_node` in `use_rid` (`O(log n)`).
pub(crate) fn validate_def_dominates_node(
    module: &ZirModule,
    node_tree: &RegionNodeTree,
    use_rid: RegionId,
    use_node: NodeId,
    vid: ValueId,
) -> Result<(), ZirError> {
    let def = module.values.get(vid).ok_or(ZirError::ValueOutOfBounds {
        value: vid,
        count: module.values.len(),
    })?;
    if def.region != use_rid {
        return Err(ZirError::ScopeViolation {
            value: vid,
            def_region: def.region,
            use_region: use_rid,
            use_node: Some(use_node),
        });
    }
    if let ValueOrigin::NodeOutput { node: def_n, .. } = def.origin {
        let Some(def_rank) = node_tree.rank_of(def_n) else {
            return Err(ZirError::ScopeViolation {
                value: vid,
                def_region: def.region,
                use_region: use_rid,
                use_node: Some(use_node),
            });
        };
        let Some(use_rank) = node_tree.rank_of(use_node) else {
            return Err(ZirError::NodeOutOfBounds {
                node: use_node,
                count: module.nodes.len(),
            });
        };
        if def_rank >= use_rank {
            return Err(ZirError::ScopeViolation {
                value: vid,
                def_region: def.region,
                use_region: use_rid,
                use_node: Some(use_node),
            });
        }
    }
    Ok(())
}

/// Validates that `vid` is live in `rid` for a `reg.results` entry (`O(1)`).
pub(crate) fn validate_def_dominates_result(
    module: &ZirModule,
    node_tree: &RegionNodeTree,
    rid: RegionId,
    vid: ValueId,
) -> Result<(), ZirError> {
    let def = module.values.get(vid).ok_or(ZirError::ValueOutOfBounds {
        value: vid,
        count: module.values.len(),
    })?;
    let ok = def.region == rid
        && match def.origin {
            ValueOrigin::RegionParam { .. } => true,
            ValueOrigin::NodeOutput { node, .. } => node_tree.is_live(node),
        };
    if !ok {
        return Err(ZirError::ScopeViolation {
            value: vid,
            def_region: def.region,
            use_region: rid,
            use_node: None,
        });
    }
    Ok(())
}

/// Validates all emitted nodes, dirty users, and touched region results for Tier 1.
pub(super) fn validate_tier1_edits_inc(
    module: &ZirModule,
    node_tree: &RegionNodeTree,
    emitted: &[NodeId],
    dirty_nodes: &[NodeId],
    emitted_set: &FxHashSet<NodeId>,
    touched_rids: &[RegionId],
) -> Result<(), ZirError> {
    for &nid in emitted {
        let rid = module.nodes.get(nid).map_or(RegionId(0), |n| n.region);
        validate_emitted_node_local(module, node_tree, rid, nid)?;
    }
    for &c in dirty_nodes {
        if !emitted_set.contains(&c) && node_tree.is_live(c) {
            let rid = module.nodes.get(c).map_or(RegionId(0), |n| n.region);
            for &inp in module.node_inputs(c).unwrap_or(&[]) {
                validate_def_dominates_node(module, node_tree, rid, c, inp)?;
            }
        }
    }
    for &rid in touched_rids {
        for &rv in module
            .regions
            .get(rid)
            .map_or(&[][..], |r| r.results.as_slice())
        {
            validate_def_dominates_result(module, node_tree, rid, rv)?;
        }
    }
    Ok(())
}

/// Validates value bounds and same-region dominance after a deferred-digest commit.
pub(super) fn validate_deferred_edits_inc(
    module: &ZirModule,
    node_tree: &RegionNodeTree,
    dirty_nodes: &[NodeId],
    subst_order: &[(ValueId, ValueId)],
) -> Result<(), ZirError> {
    let vcount = module.values.len();
    for &(old_v, new_v) in subst_order {
        let Some(new_def) = module.values.get(new_v) else {
            return Err(ZirError::ValueOutOfBounds {
                value: new_v,
                count: vcount,
            });
        };
        if let Some(old_def) = module.values.get(old_v)
            && old_def.region == new_def.region
            && module
                .regions
                .get(old_def.region)
                .is_some_and(|r| r.results.contains(&new_v))
        {
            validate_def_dominates_result(module, node_tree, old_def.region, new_v)?;
        }
    }
    for &c in dirty_nodes {
        if node_tree.is_live(c) {
            let rid = module.nodes.get(c).map_or(RegionId(0), |n| n.region);
            for &inp in module.node_inputs(c).unwrap_or(&[]) {
                let vdef = module.values.get(inp).ok_or(ZirError::ValueOutOfBounds {
                    value: inp,
                    count: vcount,
                })?;
                if vdef.region == rid {
                    validate_def_dominates_node(module, node_tree, rid, c, inp)?;
                }
            }
        }
    }
    Ok(())
}

/// Verifies a `StepJustification::DomainFact` step against incremental replay state.
#[expect(
    clippy::too_many_arguments,
    reason = "verifies domain-fact step matched IDs via incremental Fenwick and node tree"
)]
pub(super) fn verify_domain_fact_inc(
    module: &ZirModule,
    use_raw_ids: bool,
    fenwick: &Fenwick,
    bfs_regions: &[RegionId],
    node_tree: &RegionNodeTree,
    step: &RewriteStep,
    kind: DomainFactKind,
    witness: &LinearWitness,
    step_idx: usize,
) -> Result<(), CombinedReplayError> {
    let bad = |reason| CombinedReplayError::InvalidDomainFactMatched {
        step: step_idx,
        reason,
    };
    if step.matched.is_empty() {
        return Err(bad("domain-fact step has an empty matched node set"));
    }
    if !step.matched.windows(2).all(|w| w[0] < w[1]) {
        return Err(bad(
            "domain-fact matched node ids must be strictly ascending",
        ));
    }
    let oob = "domain-fact matched node id is out of bounds";
    let mut matched_nodes = Vec::with_capacity(step.matched.len());
    if use_raw_ids {
        let count = module.nodes.len();
        for &id in &step.matched {
            if (id as usize) >= count {
                return Err(bad(oob));
            }
            matched_nodes.push(NodeId(id));
        }
    } else {
        for &compact in &step.matched {
            let phys = fenwick
                .find(compact as usize)
                .and_then(|(b, o)| node_tree.nth(bfs_regions[b], o))
                .ok_or_else(|| bad(oob))?;
            matched_nodes.push(phys);
        }
    }
    verify_domain_fact_nodes(module, step, &matched_nodes, kind, witness, step_idx)
}

/// Translates compact (or raw on step 0) matched node IDs into physical IDs and region ranks.
pub(super) fn translate_matched_inc(
    module: &ZirModule,
    use_raw_ids: bool,
    fenwick: &Fenwick,
    bfs_regions: &[RegionId],
    node_tree: &RegionNodeTree,
    matched: &[u32],
    step_idx: usize,
) -> Result<MatchedTranslation, LawReplayError> {
    if matched.is_empty() {
        return Err(LawReplayError::EmptyMatchedNodes { step: step_idx });
    }
    if !matched.windows(2).all(|w| w[0] < w[1]) {
        return Err(LawReplayError::UnsortedMatchedNodes { step: step_idx });
    }
    if use_raw_ids {
        let node_count = module.nodes.len();
        let mut entries = Vec::with_capacity(matched.len());
        for &id in matched {
            if (id as usize) >= node_count {
                return Err(LawReplayError::MatchedNodeOutOfBounds {
                    step: step_idx,
                    node: id,
                    node_count,
                });
            }
            let nid = NodeId(id);
            let rid_key = module.nodes.get(nid).map_or(u32::MAX, |n| n.region.0);
            let rank = node_tree.rank_of(nid).unwrap_or(usize::MAX);
            entries.push((rid_key, rank, id, nid));
        }
        entries.sort_unstable_by_key(|&(rid_key, rank, id, _)| (rid_key, rank, id));
        let mut compact = Vec::with_capacity(entries.len());
        let mut nodes = Vec::with_capacity(entries.len());
        let mut ranks = Vec::with_capacity(entries.len());
        for (_, rank, id, nid) in entries {
            compact.push(id);
            nodes.push(nid);
            ranks.push(rank);
        }
        return Ok((compact, nodes, ranks));
    }
    let node_count = fenwick.total();
    let mut nodes = Vec::with_capacity(matched.len());
    let mut ranks = Vec::with_capacity(matched.len());
    for &compact in matched {
        let (phys, offset) = fenwick
            .find(compact as usize)
            .and_then(|(b, o)| node_tree.nth(bfs_regions[b], o).map(|p| (p, o)))
            .ok_or(LawReplayError::MatchedNodeOutOfBounds {
                step: step_idx,
                node: compact,
                node_count,
            })?;
        nodes.push(phys);
        ranks.push(offset);
    }
    Ok((matched.to_vec(), nodes, ranks))
}
