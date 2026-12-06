//! Strictly iterative chronological (`< edge_id`) witness reconstruction for
//! `Congruence` and `Explicit` rule proof edges (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_verify::egraph_verify::{CertAcOp, CertRewriteSafety};

use super::super::analysis::{MergeReason, RewriteSafety};
use super::super::core::EGraph;
use super::super::node::{EClassId, ENode, ENodeId};
use super::super::pat::{EPat, EPatNode, PatId};
use super::super::proof::ProofEdge;
use super::super::rules::EGraphRewriteRule;
use super::CertEmitError;
use super::convert::{ac_to_cert, safety_to_cert};
use super::lca::ProofTreeIndex;
use super::witness_ac::{AcCanonPlan, plan_ac_canon_edge};
use super::witness_fold::{FoldPlan, plan_fold_edge};

const MAX_WITNESS_SEARCH_FRAMES: usize = 256;

/// Declarative, strictly acyclic (`sub_edge < edge.id`) witness plan for one [`ProofEdge`].
pub(crate) enum EdgePlan {
    Congruence(CongruencePlan),
    Rule(RulePlan),
    Fold(FoldPlan),
    AcCanon(AcCanonPlan),
}

pub(crate) struct CongruencePlan {
    /// Pair `(rep(lhs_child_k), rep(rhs_child_matched_k))` in `raw_nodes[edge.lhs]` child order.
    pub(crate) child_pairs: Vec<(ENodeId, ENodeId)>,
    /// `Some((op, true))` when `AcMulti` operands required permutation before matching `edge.rhs`.
    pub(crate) ac_reordered: Option<CertAcOp>,
}

/// One node in a concrete matched pattern tree (parallel to `pat.nodes` slots).
#[derive(Clone)]
pub(crate) enum MatchedPat {
    Var {
        var: u32,
        node: ENodeId,
    },
    Node {
        node: ENodeId,
        /// Maps each pattern child index `j` to `(raw_child_idx, matched_slot)`.
        children: Vec<(usize, usize)>,
    },
}

impl MatchedPat {
    pub(crate) const fn anchor(&self) -> ENodeId {
        match *self {
            Self::Var { node, .. } | Self::Node { node, .. } => node,
        }
    }
}

pub(crate) struct RulePlan {
    pub(crate) rule_id: u32,
    pub(crate) safety: CertRewriteSafety,
    pub(crate) forward: bool,
    pub(crate) l_anchor: ENodeId,
    pub(crate) r_anchor: ENodeId,
    pub(crate) l_nodes: Vec<MatchedPat>,
    pub(crate) l_root: usize,
    pub(crate) r_nodes: Vec<MatchedPat>,
    pub(crate) r_root: usize,
    pub(crate) canon_var_nodes: FastHashMap<u32, ENodeId>,
}

impl EdgePlan {
    /// Collects every `(src, dst)` node sub-path strictly `< edge.id` required by this plan.
    pub(crate) fn collect_subpaths(
        &self,
        eg: &EGraph,
        edge: &ProofEdge,
        out: &mut Vec<(ENodeId, ENodeId)>,
    ) {
        match self {
            Self::Congruence(p) => {
                for &(u, v) in &p.child_pairs {
                    if u != v {
                        out.push((u, v));
                    }
                }
            }
            Self::Rule(p) => {
                let (e_src, e_dst) = if p.forward {
                    (edge.lhs, edge.rhs)
                } else {
                    (edge.rhs, edge.lhs)
                };
                if e_src != p.l_anchor {
                    out.push((e_src, p.l_anchor));
                }
                if p.r_anchor != e_dst {
                    out.push((p.r_anchor, e_dst));
                }
                collect_matched_pat_subpaths(eg, &p.l_nodes, &p.canon_var_nodes, out);
                collect_matched_pat_subpaths(eg, &p.r_nodes, &p.canon_var_nodes, out);
            }
            Self::Fold(p) => p.collect_subpaths(eg, edge, out),
            Self::AcCanon(p) => p.collect_subpaths(eg, edge, out),
        }
    }
}

fn collect_matched_pat_subpaths(
    eg: &EGraph,
    nodes: &[MatchedPat],
    canon_vars: &FastHashMap<u32, ENodeId>,
    out: &mut Vec<(ENodeId, ENodeId)>,
) {
    let classes = eg.classes_ref();
    for mp in nodes {
        match mp {
            MatchedPat::Var { var, node } => {
                if let Some(&canon) = canon_vars.get(var)
                    && *node != canon
                {
                    out.push((*node, canon));
                }
            }
            MatchedPat::Node { node, children } => {
                let Ok(raw) = eg.raw_node(*node) else {
                    continue;
                };
                let mut raw_children = Vec::with_capacity(raw.arity());
                raw.for_each_child(|c| raw_children.push(classes[c.0 as usize].rep_node));
                for &(raw_idx, mc_slot) in children {
                    let raw_rep = raw_children[raw_idx];
                    let mc_anchor = nodes[mc_slot].anchor();
                    if raw_rep != mc_anchor {
                        out.push((raw_rep, mc_anchor));
                    }
                }
            }
        }
    }
}

/// Reconstructs the chronological witness plan for `edge`.
pub(crate) fn plan_edge_witness(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    edge: &ProofEdge,
    rule_map: &FastHashMap<u32, &EGraphRewriteRule>,
) -> Result<EdgePlan, CertEmitError> {
    match edge.reason {
        MergeReason::Congruence => plan_congruence_edge(eg, lca, edge).map(EdgePlan::Congruence),
        MergeReason::Explicit { rule_id, safety } => {
            plan_rule_edge(eg, lca, edge, rule_id, safety, rule_map).map(EdgePlan::Rule)
        }
        MergeReason::ConstantFold { safety } => {
            plan_fold_edge(eg, lca, edge, safety).map(EdgePlan::Fold)
        }
        MergeReason::AcCanonicalize => plan_ac_canon_edge(eg, lca, edge).map(EdgePlan::AcCanon),
    }
}

fn plan_congruence_edge(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    edge: &ProofEdge,
) -> Result<CongruencePlan, CertEmitError> {
    let limit = edge.id.0;
    let classes = eg.classes_ref();
    let ln = eg.raw_node(edge.lhs)?;
    let rn = eg.raw_node(edge.rhs)?;
    if let (ENode::AcMulti(lo, la), ENode::AcMulti(ro, ra)) = (ln, rn) {
        if lo != ro || la.len() != ra.len() {
            return Err(CertEmitError::WitnessNotFound { edge_id: limit });
        }
        let perm = align_ac_children_below(eg, lca, la, ra, limit)
            .ok_or(CertEmitError::WitnessNotFound { edge_id: limit })?;
        let reordered = perm.iter().enumerate().any(|(i, &p)| i != p);
        let child_pairs = la
            .iter()
            .zip(perm.iter())
            .map(|(&lc, &ri)| {
                (
                    classes[lc.0 as usize].rep_node,
                    classes[ra[ri].0 as usize].rep_node,
                )
            })
            .collect();
        return Ok(CongruencePlan {
            child_pairs,
            ac_reordered: reordered.then(|| ac_to_cert(*lo)),
        });
    }
    if !same_enode_head(ln, rn) {
        return Err(CertEmitError::WitnessNotFound { edge_id: limit });
    }
    let mut lc = Vec::with_capacity(ln.arity());
    ln.for_each_child(|c| lc.push(classes[c.0 as usize].rep_node));
    let mut rc = Vec::with_capacity(rn.arity());
    rn.for_each_child(|c| rc.push(classes[c.0 as usize].rep_node));
    let mut child_pairs = Vec::with_capacity(lc.len());
    for (&u, &v) in lc.iter().zip(rc.iter()) {
        if !lca.path_max_edge_below(u, v, limit) {
            return Err(CertEmitError::WitnessNotFound { edge_id: limit });
        }
        child_pairs.push((u, v));
    }
    Ok(CongruencePlan {
        child_pairs,
        ac_reordered: None,
    })
}

/// Computes a bijection `perm[i] = j` such that `rep(la[i])` and `rep(ra[j])`
/// are equivalent using ONLY edges `< limit` (`O(m)` fast path, `O(m)` bucketed).
pub(crate) fn align_ac_children_below(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    la: &[EClassId],
    ra: &[EClassId],
    limit: u32,
) -> Option<Vec<usize>> {
    let m = la.len();
    if m != ra.len() {
        return None;
    }
    let classes = eg.classes_ref();
    if (0..m).all(|i| {
        lca.path_max_edge_below(
            classes[la[i].0 as usize].rep_node,
            classes[ra[i].0 as usize].rep_node,
            limit,
        )
    }) {
        return Some((0..m).collect());
    }
    let uf = eg.uf_ref();
    let mut r_buckets: FastHashMap<u32, Vec<usize>> = FastHashMap::default();
    for (j, &rc) in ra.iter().enumerate() {
        r_buckets
            .entry(uf.find_immutable(rc.0))
            .or_default()
            .push(j);
    }
    let mut perm = Vec::with_capacity(m);
    for &lc in la {
        let leader = uf.find_immutable(lc.0);
        let bucket = r_buckets.get_mut(&leader)?;
        let l_rep = classes[lc.0 as usize].rep_node;
        let pos = bucket.iter().position(|&j| {
            lca.path_max_edge_below(l_rep, classes[ra[j].0 as usize].rep_node, limit)
        })?;
        perm.push(bucket.swap_remove(pos));
    }
    Some(perm)
}

#[derive(Clone, Copy)]
struct RuleMatchCtx<'a> {
    eg: &'a EGraph,
    lca: &'a ProofTreeIndex,
    rule: &'a EGraphRewriteRule,
    limit: u32,
}

fn plan_rule_edge(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    edge: &ProofEdge,
    rule_id: u32,
    safety: RewriteSafety,
    rule_map: &FastHashMap<u32, &EGraphRewriteRule>,
) -> Result<RulePlan, CertEmitError> {
    let Some(&rule) = rule_map.get(&rule_id) else {
        return Err(CertEmitError::UnknownRuleId { rule_id });
    };
    let limit = edge.id.0;
    let cert_safety = safety_to_cert(safety);
    let ctx = RuleMatchCtx {
        eg,
        lca,
        rule,
        limit,
    };
    if let Some(plan) = try_match_rule_dir(ctx, edge.lhs, edge.rhs, true, cert_safety) {
        return Ok(plan);
    }
    if let Some(plan) = try_match_rule_dir(ctx, edge.rhs, edge.lhs, false, cert_safety) {
        return Ok(plan);
    }
    Err(CertEmitError::WitnessNotFound { edge_id: limit })
}

#[derive(Clone)]
struct PatSearchFrame {
    work: Vec<(bool, usize, PatId, ENodeId)>,
    l_slots: Vec<Option<MatchedPat>>,
    r_slots: Vec<Option<MatchedPat>>,
    vars: FastHashMap<u32, ENodeId>,
}

fn try_match_rule_dir(
    ctx: RuleMatchCtx<'_>,
    src_seed: ENodeId,
    dst_seed: ENodeId,
    forward: bool,
    safety: CertRewriteSafety,
) -> Option<RulePlan> {
    let mut frames = vec![PatSearchFrame {
        work: vec![
            (true, 0, ctx.rule.rhs.root(), dst_seed),
            (false, 0, ctx.rule.lhs.root(), src_seed),
        ],
        l_slots: vec![None],
        r_slots: vec![None],
        vars: FastHashMap::default(),
    }];
    let mut spawned = 1usize;

    while let Some(mut frame) = frames.pop() {
        if run_pat_search_frame(ctx, &mut frame, &mut frames, &mut spawned) {
            let l_nodes: Vec<MatchedPat> = frame.l_slots.into_iter().collect::<Option<_>>()?;
            let r_nodes: Vec<MatchedPat> = frame.r_slots.into_iter().collect::<Option<_>>()?;
            return Some(RulePlan {
                rule_id: ctx.rule.id,
                safety,
                forward,
                l_anchor: l_nodes[0].anchor(),
                r_anchor: r_nodes[0].anchor(),
                l_nodes,
                l_root: 0,
                r_nodes,
                r_root: 0,
                canon_var_nodes: frame.vars,
            });
        }
    }
    None
}

fn run_pat_search_frame(
    ctx: RuleMatchCtx<'_>,
    frame: &mut PatSearchFrame,
    frames: &mut Vec<PatSearchFrame>,
    spawned: &mut usize,
) -> bool {
    while let Some((is_rhs, slot, pid, seed)) = frame.work.pop() {
        let pat: &EPat = if is_rhs { &ctx.rule.rhs } else { &ctx.rule.lhs };
        let pnode = &pat.nodes()[pid.0 as usize];
        if let EPatNode::Var(pv) = pnode {
            if let Some(&prev) = frame.vars.get(&pv.0) {
                if !ctx.lca.path_max_edge_below(prev, seed, ctx.limit) {
                    return false;
                }
            } else {
                frame.vars.insert(pv.0, seed);
            }
            set_slot(
                frame,
                is_rhs,
                slot,
                MatchedPat::Var {
                    var: pv.0,
                    node: seed,
                },
            );
            continue;
        }
        let candidates = find_matching_candidates(ctx.eg, ctx.lca, pnode, seed, ctx.limit);
        if candidates.is_empty() {
            return false;
        }
        for (cand, order) in candidates.iter().skip(1) {
            if *spawned >= MAX_WITNESS_SEARCH_FRAMES {
                break;
            }
            let mut alt = frame.clone();
            apply_pat_candidate(ctx.eg, &mut alt, is_rhs, slot, pnode, *cand, order);
            frames.push(alt);
            *spawned += 1;
        }
        let (first_cand, first_order) = &candidates[0];
        apply_pat_candidate(ctx.eg, frame, is_rhs, slot, pnode, *first_cand, first_order);
    }
    true
}

fn set_slot(frame: &mut PatSearchFrame, is_rhs: bool, slot: usize, val: MatchedPat) {
    if is_rhs {
        frame.r_slots[slot] = Some(val);
    } else {
        frame.l_slots[slot] = Some(val);
    }
}

fn find_matching_candidates(
    eg: &EGraph,
    lca: &ProofTreeIndex,
    pnode: &EPatNode,
    seed: ENodeId,
    limit: u32,
) -> Vec<(ENodeId, Vec<usize>)> {
    let mut out = Vec::new();
    for nid in lca.component_nodes_below(seed, limit) {
        let Ok(raw) = eg.raw_node(nid) else {
            continue;
        };
        match (pnode, raw) {
            (EPatNode::ConstInt(a), ENode::ConstInt(b)) if a == b => out.push((nid, Vec::new())),
            (EPatNode::ConstRat(a), ENode::ConstRat(b)) if a == b => out.push((nid, Vec::new())),
            (EPatNode::ConstF64(a), ENode::ConstF64(b)) if a == b => out.push((nid, Vec::new())),
            (EPatNode::ConstF32(a), ENode::ConstF32(b)) if a == b => out.push((nid, Vec::new())),
            (EPatNode::ConstBool(a), ENode::ConstBool(b)) if a == b => out.push((nid, Vec::new())),
            (EPatNode::Unary(po, _), ENode::Unary(ro, _)) if po == ro => out.push((nid, vec![0])),
            (EPatNode::Binary(po, _, _), ENode::Binary(ro, _, _)) if po == ro => {
                out.push((nid, vec![0, 1]));
            }
            (EPatNode::CtSelect { .. }, ENode::CtSelect { .. }) => out.push((nid, vec![0, 1, 2])),
            (EPatNode::Op { tag: pt, args: pa }, ENode::Op { tag: rt, args: ra })
                if pt == rt && pa.len() == ra.len() =>
            {
                out.push((nid, (0..pa.len()).collect()));
            }
            (EPatNode::AcMulti(po, pa), ENode::AcMulti(ro, ra))
                if po == ro && pa.len() == ra.len() =>
            {
                if pa.len() == 2 {
                    out.push((nid, vec![0, 1]));
                    out.push((nid, vec![1, 0]));
                } else {
                    out.push((nid, (0..pa.len()).collect()));
                }
            }
            _ => {}
        }
    }
    out
}

fn apply_pat_candidate(
    eg: &EGraph,
    frame: &mut PatSearchFrame,
    is_rhs: bool,
    slot: usize,
    pnode: &EPatNode,
    cand: ENodeId,
    raw_order: &[usize],
) {
    let classes = eg.classes_ref();
    let mut pat_children = Vec::new();
    pnode.for_each_child(|c| pat_children.push(c));
    let mut raw_children = Vec::new();
    if let Ok(raw) = eg.raw_node(cand) {
        raw.for_each_child(|c| raw_children.push(classes[c.0 as usize].rep_node));
    }
    let slots_vec = if is_rhs {
        &mut frame.r_slots
    } else {
        &mut frame.l_slots
    };
    let mut child_links = Vec::with_capacity(pat_children.len());
    for (pat_idx, &raw_idx) in raw_order.iter().enumerate() {
        let child_slot = slots_vec.len();
        slots_vec.push(None);
        child_links.push((raw_idx, child_slot));
        frame.work.push((
            is_rhs,
            child_slot,
            pat_children[pat_idx],
            raw_children[raw_idx],
        ));
    }
    set_slot(
        frame,
        is_rhs,
        slot,
        MatchedPat::Node {
            node: cand,
            children: child_links,
        },
    );
}

pub(crate) fn same_enode_head(a: &ENode, b: &ENode) -> bool {
    match (a, b) {
        (ENode::Unary(oa, _), ENode::Unary(ob, _)) => oa == ob,
        (ENode::Binary(oa, _, _), ENode::Binary(ob, _, _)) => oa == ob,
        (ENode::AcMulti(oa, xa), ENode::AcMulti(ob, xb)) => oa == ob && xa.len() == xb.len(),
        (ENode::CtSelect { .. }, ENode::CtSelect { .. }) => true,
        (ENode::Op { tag: ta, args: xa }, ENode::Op { tag: tb, args: xb }) => {
            ta == tb && xa.len() == xb.len()
        }
        _ => false,
    }
}
