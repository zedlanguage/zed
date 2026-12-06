//! Strictly iterative chronological (`< edge_id`) witness reconstruction for
//! `AcCanonicalize` proof edges (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_verify::egraph_verify::{CertAcOp, MAX_CERT_ARITY};

use super::super::core::EGraph;
use super::super::node::{EAcOp, EClassId, ENode, ENodeId};
use super::super::proof::ProofEdge;
use super::CertEmitError;
use super::convert::ac_to_cert;
use super::lca::ProofTreeIndex;

/// One node in a nested AC flattening bridge rewriting `l_anchor`'s leaves to match `r_anchor`.
pub(crate) enum AcFlatNode {
    Leaf {
        raw_node: ENodeId,
        target_node: ENodeId,
    },
    Inner {
        node: ENodeId,
        children: Vec<usize>,
    },
}

pub(crate) enum AcPlanKind {
    /// Replaces direct children of `l_anchor = AcMulti(op, ..)` with `child_targets`
    /// so `AcMulti(op, child_targets) == r_anchor` in one `AcCanonicalize` step.
    DirectReduce {
        op: CertAcOp,
        child_targets: Vec<ENodeId>,
    },
    /// Rewrites leaves of a nested `AcMulti(op, ..)` tree so its multiset of leaves
    /// equals `r_anchor`'s multiset of leaves in one `AcCanonicalize` step.
    NestedFlatten {
        op: CertAcOp,
        nodes: Vec<AcFlatNode>,
        root: usize,
    },
}

pub(crate) struct AcCanonPlan {
    pub(crate) forward: bool,
    pub(crate) l_anchor: ENodeId,
    pub(crate) r_anchor: ENodeId,
    pub(crate) kind: AcPlanKind,
}

impl AcCanonPlan {
    pub(crate) fn collect_subpaths(
        &self,
        eg: &EGraph,
        edge: &ProofEdge,
        out: &mut Vec<(ENodeId, ENodeId)>,
    ) {
        let (e_src, e_dst) = if self.forward {
            (edge.lhs, edge.rhs)
        } else {
            (edge.rhs, edge.lhs)
        };
        if e_src != self.l_anchor {
            out.push((e_src, self.l_anchor));
        }
        if self.r_anchor != e_dst {
            out.push((self.r_anchor, e_dst));
        }
        let classes = eg.classes_ref();
        match &self.kind {
            AcPlanKind::DirectReduce { child_targets, .. } => {
                if let Ok(raw) = eg.raw_node(self.l_anchor) {
                    let mut raw_reps = Vec::with_capacity(raw.arity());
                    raw.for_each_child(|c| raw_reps.push(classes[c.0 as usize].rep_node));
                    for (&r, &t) in raw_reps.iter().zip(child_targets.iter()) {
                        if r != t {
                            out.push((r, t));
                        }
                    }
                }
            }
            AcPlanKind::NestedFlatten { nodes, .. } => {
                for n in nodes {
                    if let AcFlatNode::Leaf {
                        raw_node,
                        target_node,
                    } = *n
                        && raw_node != target_node
                    {
                        out.push((raw_node, target_node));
                    }
                }
            }
        }
    }
}

pub(crate) fn plan_ac_canon_edge(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    edge: &ProofEdge,
) -> Result<AcCanonPlan, CertEmitError> {
    let limit = edge.id.0;
    if let Some(p) = try_plan_ac_dir(eg, lca, edge.lhs, edge.rhs, limit, true) {
        return Ok(p);
    }
    if let Some(p) = try_plan_ac_dir(eg, lca, edge.rhs, edge.lhs, limit, false) {
        return Ok(p);
    }
    Err(CertEmitError::WitnessNotFound { edge_id: limit })
}

fn try_plan_ac_dir(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    src_seed: ENodeId,
    dst_seed: ENodeId,
    limit: u32,
    forward: bool,
) -> Option<AcCanonPlan> {
    let src_nodes = lca.component_nodes_below(src_seed, limit);
    let dst_nodes = lca.component_nodes_below(dst_seed, limit);
    for &l_nid in &src_nodes {
        let Ok(ENode::AcMulti(op, l_args)) = eg.raw_node(l_nid) else {
            continue;
        };
        for &r_nid in &dst_nodes {
            if let Some(kind) = try_direct_ac_reduce(eg, lca, *op, l_args, r_nid, limit)
                .or_else(|| try_nested_ac_flatten(eg, lca, *op, l_nid, r_nid, limit))
            {
                return Some(AcCanonPlan {
                    forward,
                    l_anchor: l_nid,
                    r_anchor: r_nid,
                    kind,
                });
            }
        }
    }
    None
}

fn try_direct_ac_reduce(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    op: EAcOp,
    l_args: &[EClassId],
    r_nid: ENodeId,
    limit: u32,
) -> Option<AcPlanKind> {
    let classes = eg.classes_ref();
    let mut candidate_targets: Vec<Vec<ENodeId>> = Vec::with_capacity(2);
    if let ENode::AcMulti(r_op, r_args) = eg.raw_node(r_nid).ok()?
        && *r_op == op
    {
        candidate_targets.push(
            r_args
                .iter()
                .map(|c| classes[c.0 as usize].rep_node)
                .collect(),
        );
    }
    candidate_targets.push(vec![r_nid]);

    for r_targets in candidate_targets {
        if r_targets.len() >= l_args.len() {
            continue;
        }
        if let Some(child_targets) =
            try_match_identity_strip(eg, lca, op, l_args, &r_targets, limit)
        {
            return Some(AcPlanKind::DirectReduce {
                op: ac_to_cert(op),
                child_targets,
            });
        }
        if is_idempotent_ac_op(op)
            && let Some(child_targets) =
                try_match_idempotent_dedup(eg, lca, l_args, &r_targets, limit)
        {
            return Some(AcPlanKind::DirectReduce {
                op: ac_to_cert(op),
                child_targets,
            });
        }
    }
    None
}

const fn is_idempotent_ac_op(op: EAcOp) -> bool {
    matches!(
        op,
        EAcOp::And
            | EAcOp::Or
            | EAcOp::BitAnd
            | EAcOp::BitOr
            | EAcOp::Min
            | EAcOp::Max
            | EAcOp::SetUnion
            | EAcOp::SetInter
    )
}

fn try_match_idempotent_dedup(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    l_args: &[EClassId],
    r_targets: &[ENodeId],
    limit: u32,
) -> Option<Vec<ENodeId>> {
    let classes = eg.classes_ref();
    let mut hit = vec![false; r_targets.len()];
    let mut child_targets = Vec::with_capacity(l_args.len());
    for &lc in l_args {
        let l_rep = classes[lc.0 as usize].rep_node;
        let (ri, &r_rep) = r_targets
            .iter()
            .enumerate()
            .find(|(_, r)| lca.path_max_edge_below(l_rep, **r, limit))?;
        hit[ri] = true;
        child_targets.push(r_rep);
    }
    hit.iter().all(|&h| h).then_some(child_targets)
}

fn try_match_identity_strip(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    op: EAcOp,
    l_args: &[EClassId],
    r_targets: &[ENodeId],
    limit: u32,
) -> Option<Vec<ENodeId>> {
    let classes = eg.classes_ref();
    let mut used = vec![false; r_targets.len()];
    let mut child_targets = Vec::with_capacity(l_args.len());
    for &lc in l_args {
        let l_rep = classes[lc.0 as usize].rep_node;
        if let Some((ri, &r_rep)) = r_targets
            .iter()
            .enumerate()
            .find(|(ri, r)| !used[*ri] && lca.path_max_edge_below(l_rep, **r, limit))
        {
            used[ri] = true;
            child_targets.push(r_rep);
        } else {
            let id_nid = find_ac_identity_below(eg, lca, op, l_rep, limit)?;
            child_targets.push(id_nid);
        }
    }
    used.iter().all(|&u| u).then_some(child_targets)
}

fn try_nested_ac_flatten(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    op: EAcOp,
    l_nid: ENodeId,
    r_nid: ENodeId,
    limit: u32,
) -> Option<AcPlanKind> {
    let r_leaves = collect_raw_ac_leaves(eg, r_nid, op)?;
    let mut l_nodes: Vec<AcFlatNode> = Vec::new();
    let mut l_leaf_slots: Vec<(usize, ENodeId)> = Vec::new();
    let root = build_ac_flat_tree(eg, l_nid, op, &mut l_nodes, &mut l_leaf_slots)?;
    if l_leaf_slots.len() != r_leaves.len() || r_leaves.is_empty() {
        return None;
    }
    let mut used = vec![false; r_leaves.len()];
    for &(slot, l_leaf) in &l_leaf_slots {
        let (ri, &r_leaf) = r_leaves
            .iter()
            .enumerate()
            .find(|(ri, r)| !used[*ri] && lca.path_max_edge_below(l_leaf, **r, limit))?;
        used[ri] = true;
        l_nodes[slot] = AcFlatNode::Leaf {
            raw_node: l_leaf,
            target_node: r_leaf,
        };
    }
    Some(AcPlanKind::NestedFlatten {
        op: ac_to_cert(op),
        nodes: l_nodes,
        root,
    })
}

fn collect_raw_ac_leaves(eg: &EGraph, root: ENodeId, op: EAcOp) -> Option<Vec<ENodeId>> {
    let classes = eg.classes_ref();
    let mut out = Vec::new();
    let mut stack = vec![root];
    let mut visits = 0usize;
    let max_visits = MAX_CERT_ARITY.saturating_mul(2);
    while let Some(cur) = stack.pop() {
        visits += 1;
        if visits > max_visits {
            return None;
        }
        if let Ok(ENode::AcMulti(cur_op, args)) = eg.raw_node(cur)
            && *cur_op == op
        {
            if out
                .len()
                .saturating_add(stack.len())
                .saturating_add(args.len())
                > MAX_CERT_ARITY
            {
                return None;
            }
            for &c in args.iter().rev() {
                stack.push(classes[c.0 as usize].rep_node);
            }
        } else {
            out.push(cur);
        }
    }
    Some(out)
}

fn build_ac_flat_tree(
    eg: &EGraph,
    root: ENodeId,
    op: EAcOp,
    out: &mut Vec<AcFlatNode>,
    leaf_slots: &mut Vec<(usize, ENodeId)>,
) -> Option<usize> {
    let classes = eg.classes_ref();
    let mut stack: Vec<(ENodeId, Option<usize>)> = vec![(root, None)];
    let mut root_slot = 0usize;
    let mut visits = 0usize;
    let max_visits = MAX_CERT_ARITY.saturating_mul(2);
    while let Some((nid, parent_slot)) = stack.pop() {
        visits += 1;
        if visits > max_visits {
            return None;
        }
        let slot = out.len();
        if let Ok(ENode::AcMulti(cur_op, args)) = eg.raw_node(nid)
            && *cur_op == op
        {
            if leaf_slots
                .len()
                .saturating_add(stack.len())
                .saturating_add(args.len())
                > MAX_CERT_ARITY
            {
                return None;
            }
            out.push(AcFlatNode::Inner {
                node: nid,
                children: Vec::with_capacity(args.len()),
            });
            for &c in args.iter().rev() {
                stack.push((classes[c.0 as usize].rep_node, Some(slot)));
            }
        } else {
            out.push(AcFlatNode::Leaf {
                raw_node: nid,
                target_node: nid,
            });
            leaf_slots.push((slot, nid));
        }
        if let Some(ps) = parent_slot {
            if let AcFlatNode::Inner { children, .. } = &mut out[ps] {
                children.push(slot);
            }
        } else {
            root_slot = slot;
        }
    }
    Some(root_slot)
}

fn find_ac_identity_below(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    op: EAcOp,
    seed: ENodeId,
    limit: u32,
) -> Option<ENodeId> {
    for nid in lca.component_nodes_below(seed, limit) {
        let ok = match (op, eg.raw_node(nid).ok()?) {
            (EAcOp::Add, ENode::ConstInt(v)) => v.is_zero(),
            (EAcOp::Mul, ENode::ConstInt(v)) => v == &Int::one(),
            (EAcOp::And, ENode::ConstBool(true)) => true,
            (EAcOp::Or, ENode::ConstBool(false)) => true,
            _ => false,
        };
        if ok {
            return Some(nid);
        }
    }
    None
}
