//! Strictly iterative chronological (`< edge_id`) witness reconstruction for
//! `ConstantFold` proof edges (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_verify::egraph_verify::CertRewriteSafety;

use super::super::analysis::RewriteSafety;
use super::super::core::EGraph;
use super::super::node::{EAcOp, EBinOp, EClassId, ENode, ENodeId, EUnaryOp};
use super::super::proof::ProofEdge;
use super::CertEmitError;
use super::convert::safety_to_cert;
use super::lca::ProofTreeIndex;

pub(crate) struct FoldPlan {
    pub(crate) safety: CertRewriteSafety,
    pub(crate) forward: bool,
    pub(crate) l_anchor: ENodeId,
    pub(crate) r_anchor: ENodeId,
    pub(crate) child_targets: Vec<Option<ENodeId>>,
}

impl FoldPlan {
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
        if let Ok(raw) = eg.raw_node(self.l_anchor) {
            let mut raw_reps = Vec::with_capacity(raw.arity());
            raw.for_each_child(|c| raw_reps.push(classes[c.0 as usize].rep_node));
            for (&raw_rep, &maybe_tgt) in raw_reps.iter().zip(self.child_targets.iter()) {
                if let Some(tgt) = maybe_tgt
                    && raw_rep != tgt
                {
                    out.push((raw_rep, tgt));
                }
            }
        }
    }
}

pub(crate) fn plan_fold_edge(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    edge: &ProofEdge,
    safety: RewriteSafety,
) -> Result<FoldPlan, CertEmitError> {
    let limit = edge.id.0;
    let cert_safety = safety_to_cert(safety);
    if let Some(p) = try_plan_fold_dir(eg, lca, edge.lhs, edge.rhs, limit, true, cert_safety) {
        return Ok(p);
    }
    if let Some(p) = try_plan_fold_dir(eg, lca, edge.rhs, edge.lhs, limit, false, cert_safety) {
        return Ok(p);
    }
    Err(CertEmitError::WitnessNotFound { edge_id: limit })
}

fn try_plan_fold_dir(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    src_seed: ENodeId,
    dst_seed: ENodeId,
    limit: u32,
    forward: bool,
    safety: CertRewriteSafety,
) -> Option<FoldPlan> {
    let dst_nodes = lca.component_nodes_below(dst_seed, limit);
    let src_nodes = lca.component_nodes_below(src_seed, limit);
    for &r_nid in &dst_nodes {
        let Ok(r_raw) = eg.raw_node(r_nid) else {
            continue;
        };
        if !matches!(r_raw, ENode::ConstInt(_) | ENode::ConstBool(_)) {
            continue;
        }
        for &l_nid in &src_nodes {
            if let Some(child_targets) = match_fold_node(eg, lca, l_nid, r_raw, limit) {
                return Some(FoldPlan {
                    safety,
                    forward,
                    l_anchor: l_nid,
                    r_anchor: r_nid,
                    child_targets,
                });
            }
        }
    }
    None
}

fn match_fold_node(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    l_nid: ENodeId,
    expected: &ENode,
    limit: u32,
) -> Option<Vec<Option<ENodeId>>> {
    let classes = eg.classes_ref();
    let raw = eg.raw_node(l_nid).ok()?;
    match (raw, expected) {
        (ENode::Unary(EUnaryOp::Neg, a), ENode::ConstInt(want)) => {
            let (kn, v) = find_int_const_below(eg, lca, classes[a.0 as usize].rep_node, limit)?;
            (v.neg() == *want).then(|| vec![Some(kn)])
        }
        (ENode::Unary(EUnaryOp::Abs, a), ENode::ConstInt(want)) => {
            let (kn, v) = find_int_const_below(eg, lca, classes[a.0 as usize].rep_node, limit)?;
            (v.abs() == *want).then(|| vec![Some(kn)])
        }
        (ENode::Unary(EUnaryOp::Not, a), ENode::ConstBool(want)) => {
            let (kn, b) = find_bool_const_below(eg, lca, classes[a.0 as usize].rep_node, limit)?;
            ((!b) == *want).then(|| vec![Some(kn)])
        }
        (ENode::Binary(EBinOp::Sub, a, b), ENode::ConstInt(want)) => {
            let (ka, va) = find_int_const_below(eg, lca, classes[a.0 as usize].rep_node, limit)?;
            let (kb, vb) = find_int_const_below(eg, lca, classes[b.0 as usize].rep_node, limit)?;
            (va.sub(&vb) == *want).then(|| vec![Some(ka), Some(kb)])
        }
        (ENode::AcMulti(EAcOp::Add, args), ENode::ConstInt(want)) if !args.is_empty() => {
            match_ac_add_fold(eg, lca, args, want, limit)
        }
        (ENode::AcMulti(EAcOp::Mul, args), ENode::ConstInt(want)) if !args.is_empty() => {
            match_ac_mul_fold(eg, lca, args, want, limit)
        }
        (ENode::AcMulti(op @ (EAcOp::And | EAcOp::Or), args), ENode::ConstBool(want))
            if !args.is_empty() =>
        {
            match_ac_bool_fold(eg, lca, *op, args, *want, limit)
        }
        _ => None,
    }
}

fn match_ac_add_fold(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    args: &[EClassId],
    want: &Int,
    limit: u32,
) -> Option<Vec<Option<ENodeId>>> {
    let classes = eg.classes_ref();
    let mut acc = Int::zero();
    let mut targets = Vec::with_capacity(args.len());
    for &c in args {
        let (kn, v) = find_int_const_below(eg, lca, classes[c.0 as usize].rep_node, limit)?;
        acc = acc.add(&v);
        targets.push(Some(kn));
    }
    (acc == *want).then_some(targets)
}

fn match_ac_mul_fold(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    args: &[EClassId],
    want: &Int,
    limit: u32,
) -> Option<Vec<Option<ENodeId>>> {
    let classes = eg.classes_ref();
    let mut all_const = true;
    let mut acc = Int::one();
    let mut targets = Vec::with_capacity(args.len());
    let mut zero_slot = None;
    for (i, &c) in args.iter().enumerate() {
        if let Some((kn, v)) = find_int_const_below(eg, lca, classes[c.0 as usize].rep_node, limit)
        {
            if v.is_zero() {
                zero_slot = Some((i, kn));
            }
            acc = acc.mul(&v);
            targets.push(Some(kn));
        } else {
            all_const = false;
            targets.push(None);
        }
    }
    if all_const && acc == *want {
        return Some(targets);
    }
    if want.is_zero()
        && let Some((zi, zkn)) = zero_slot
    {
        let mut ann = vec![None; args.len()];
        ann[zi] = Some(zkn);
        return Some(ann);
    }
    None
}

fn match_ac_bool_fold(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    op: EAcOp,
    args: &[EClassId],
    want: bool,
    limit: u32,
) -> Option<Vec<Option<ENodeId>>> {
    let classes = eg.classes_ref();
    let is_and = op == EAcOp::And;
    let annihilator = !is_and;
    let mut all_const = true;
    let mut acc = is_and;
    let mut targets = Vec::with_capacity(args.len());
    let mut ann_slot = None;
    for (i, &c) in args.iter().enumerate() {
        if let Some((kn, b)) = find_bool_const_below(eg, lca, classes[c.0 as usize].rep_node, limit)
        {
            if b == annihilator {
                ann_slot = Some((i, kn));
            }
            acc = if is_and { acc && b } else { acc || b };
            targets.push(Some(kn));
        } else {
            all_const = false;
            targets.push(None);
        }
    }
    if all_const && acc == want {
        return Some(targets);
    }
    if want == annihilator
        && let Some((ai, akn)) = ann_slot
    {
        let mut ann = vec![None; args.len()];
        ann[ai] = Some(akn);
        return Some(ann);
    }
    None
}

fn find_int_const_below(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    seed: ENodeId,
    limit: u32,
) -> Option<(ENodeId, Int)> {
    for nid in lca.component_nodes_below(seed, limit) {
        if let Ok(ENode::ConstInt(v)) = eg.raw_node(nid) {
            return Some((nid, v.clone()));
        }
    }
    None
}

fn find_bool_const_below(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    seed: ENodeId,
    limit: u32,
) -> Option<(ENodeId, bool)> {
    for nid in lca.component_nodes_below(seed, limit) {
        if let Ok(ENode::ConstBool(b)) = eg.raw_node(nid) {
            return Some((nid, *b));
        }
    }
    None
}
