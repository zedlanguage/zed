//! Local `O(log n)` arity and dominance validators for Tier-1 incremental
//! certificate replay commits.

use zed_zir::{NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirError, ZirModule};

use super::btree_seq::RegionNodeTree;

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
