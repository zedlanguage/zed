//! Atomic step materialization helpers (`Congruence`, `Rule`, `ConstantFold`,
//! `AcCanonicalize`) for [`super::emit::CertEmitter`] (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_verify::egraph_verify::{
    CertAcOp, CertJustification, CertNode, CertTermId, SELF_EQUAL_STEP,
};

use super::super::node::{ENode, ENodeId};
use super::super::proof::ProofEdge;
use super::CertEmitError;
use super::emit::{CertEmitter, rebuild_cert_node_with_children};
use super::witness::{CongruencePlan, MatchedPat, RulePlan};
use super::witness_ac::{AcCanonPlan, AcFlatNode, AcPlanKind};
use super::witness_fold::FoldPlan;

struct PatProofArrays<'a> {
    nodes: &'a [MatchedPat],
    tids: &'a [CertTermId],
    proofs: &'a [Option<u32>],
}

impl CertEmitter<'_> {
    pub(crate) fn finish_congruence(
        &mut self,
        l_tid: CertTermId,
        r_tid: CertTermId,
        plan: CongruencePlan,
    ) -> Result<Option<u32>, CertEmitError> {
        let mut child_proofs = Vec::with_capacity(plan.child_pairs.len());
        let mut aligned_r_tids = Vec::with_capacity(plan.child_pairs.len());
        for &(u, v) in &plan.child_pairs {
            aligned_r_tids.push(self.cached_term(v));
            let cp = self.emit_node_path_memo(u, v)?.unwrap_or(SELF_EQUAL_STEP);
            child_proofs.push(cp);
        }
        if let Some(op) = plan.ac_reordered {
            let mid_tid = self.intern(CertNode::AcMulti(op, aligned_r_tids))?;
            let mut chain = Vec::new();
            if l_tid != mid_tid {
                chain.push(self.push_step(
                    l_tid,
                    mid_tid,
                    CertJustification::Congruence { child_proofs },
                )?);
            }
            if mid_tid != r_tid {
                chain.push(self.push_step(
                    mid_tid,
                    r_tid,
                    CertJustification::AcCanonicalize { forward: true },
                )?);
            }
            return self.chain_steps(l_tid, r_tid, &chain);
        }
        Ok(Some(self.push_step(
            l_tid,
            r_tid,
            CertJustification::Congruence { child_proofs },
        )?))
    }

    pub(crate) fn finish_rule(
        &mut self,
        edge: &ProofEdge,
        l_tid: CertTermId,
        r_tid: CertTermId,
        plan: RulePlan,
    ) -> Result<Option<u32>, CertEmitError> {
        let (e_src, e_dst, src_tid, dst_tid) = if plan.forward {
            (edge.lhs, edge.rhs, l_tid, r_tid)
        } else {
            (edge.rhs, edge.lhs, r_tid, l_tid)
        };
        let mut var_terms: FastHashMap<u32, (ENodeId, CertTermId)> = FastHashMap::default();
        for (&v, &nid) in &plan.canon_var_nodes {
            var_terms.insert(v, (nid, self.term_of(nid)?));
        }

        let mut chain = Vec::new();
        if let Some(s) = self.emit_node_path_memo(e_src, plan.l_anchor)? {
            chain.push(s);
        }
        let (lhs_pat_tid, l_bridge) =
            self.prove_matched_pat(&plan.l_nodes, plan.l_root, &var_terms)?;
        if let Some(s) = l_bridge {
            chain.push(s);
        }
        let (rhs_pat_tid, r_bridge) =
            self.prove_matched_pat(&plan.r_nodes, plan.r_root, &var_terms)?;
        if lhs_pat_tid != rhs_pat_tid {
            chain.push(self.push_step(
                lhs_pat_tid,
                rhs_pat_tid,
                CertJustification::Rule {
                    rule_id: plan.rule_id,
                    forward: true,
                    safety: plan.safety,
                },
            )?);
        }
        if let Some(s) = r_bridge {
            chain.push(s);
        }
        if let Some(s) = self.emit_node_path_memo(plan.r_anchor, e_dst)? {
            chain.push(s);
        }
        self.chain_steps(src_tid, dst_tid, &chain)
    }

    fn prove_matched_pat(
        &mut self,
        nodes: &[MatchedPat],
        root: usize,
        var_terms: &FastHashMap<u32, (ENodeId, CertTermId)>,
    ) -> Result<(CertTermId, Option<u32>), CertEmitError> {
        let mut tids = vec![CertTermId(0); nodes.len()];
        let mut proofs: Vec<Option<u32>> = vec![None; nodes.len()];

        // Parent slot < child slot, so rev() visits nodes strictly bottom-up.
        for slot in (0..nodes.len()).rev() {
            match &nodes[slot] {
                MatchedPat::Var { var, node } => {
                    let (canon_nid, canon_tid) = var_terms[var];
                    tids[slot] = canon_tid;
                    proofs[slot] = self.emit_node_path_memo(*node, canon_nid)?;
                }
                MatchedPat::Node { node, children } => {
                    let raw = self.eg.raw_nodes[node.0 as usize].clone();
                    let raw_tid = self.term_of(*node)?;
                    if children.is_empty() {
                        tids[slot] = raw_tid;
                        continue;
                    }
                    let state = PatProofArrays {
                        nodes,
                        tids: &tids,
                        proofs: &proofs,
                    };
                    let (pat_tid, step) =
                        self.prove_matched_compound(&raw, raw_tid, children, &state)?;
                    tids[slot] = pat_tid;
                    proofs[slot] = step;
                }
            }
        }
        Ok((tids[root], proofs[root]))
    }

    fn prove_matched_compound(
        &mut self,
        raw: &ENode,
        raw_tid: CertTermId,
        children: &[(usize, usize)],
        state: &PatProofArrays<'_>,
    ) -> Result<(CertTermId, Option<u32>), CertEmitError> {
        let classes = self.eg.classes_ref();
        let mut raw_reps = Vec::with_capacity(raw.arity());
        raw.for_each_child(|c| raw_reps.push(classes[c.0 as usize].rep_node));

        let mut raw_order_tids = vec![CertTermId(0); raw_reps.len()];
        let mut raw_order_proofs = vec![SELF_EQUAL_STEP; raw_reps.len()];

        for &(raw_idx, mc_slot) in children {
            let mc_tid = state.tids[mc_slot];
            raw_order_tids[raw_idx] = mc_tid;

            let raw_rep = raw_reps[raw_idx];
            let mc_anchor = state.nodes[mc_slot].anchor();
            let raw_rep_tid = self.cached_term(raw_rep);
            let mut sub_chain = Vec::new();
            if let Some(s) = self.emit_node_path_memo(raw_rep, mc_anchor)? {
                sub_chain.push(s);
            }
            if let Some(s) = state.proofs[mc_slot] {
                sub_chain.push(s);
            }
            raw_order_proofs[raw_idx] = self
                .chain_steps(raw_rep_tid, mc_tid, &sub_chain)?
                .unwrap_or(SELF_EQUAL_STEP);
        }

        let mid_tid = self.intern(rebuild_cert_node_with_children(raw, &raw_order_tids))?;
        let cong = if raw_tid == mid_tid {
            None
        } else {
            Some(self.push_step(
                raw_tid,
                mid_tid,
                CertJustification::Congruence {
                    child_proofs: raw_order_proofs,
                },
            )?)
        };
        Ok((mid_tid, cong))
    }

    pub(crate) fn finish_fold(
        &mut self,
        edge: &ProofEdge,
        l_tid: CertTermId,
        r_tid: CertTermId,
        plan: FoldPlan,
    ) -> Result<Option<u32>, CertEmitError> {
        let (e_src, e_dst, src_tid, dst_tid) = if plan.forward {
            (edge.lhs, edge.rhs, l_tid, r_tid)
        } else {
            (edge.rhs, edge.lhs, r_tid, l_tid)
        };
        let mut chain = Vec::new();
        if let Some(s) = self.emit_node_path_memo(e_src, plan.l_anchor)? {
            chain.push(s);
        }
        let raw = self.eg.raw_nodes[plan.l_anchor.0 as usize].clone();
        let classes = self.eg.classes_ref();
        let mut raw_reps = Vec::with_capacity(raw.arity());
        raw.for_each_child(|c| raw_reps.push(classes[c.0 as usize].rep_node));

        let mut child_tids = Vec::with_capacity(plan.child_targets.len());
        let mut child_proofs = Vec::with_capacity(plan.child_targets.len());
        for (&raw_rep, &maybe_tgt) in raw_reps.iter().zip(plan.child_targets.iter()) {
            let tgt = maybe_tgt.unwrap_or(raw_rep);
            child_proofs.push(
                self.emit_node_path_memo(raw_rep, tgt)?
                    .unwrap_or(SELF_EQUAL_STEP),
            );
            child_tids.push(self.cached_term(tgt));
        }
        let anchor_tid = self.cached_term(plan.l_anchor);
        let fold_src_tid = self.intern(rebuild_cert_node_with_children(&raw, &child_tids))?;
        if anchor_tid != fold_src_tid {
            chain.push(self.push_step(
                anchor_tid,
                fold_src_tid,
                CertJustification::Congruence { child_proofs },
            )?);
        }
        let r_tail = self.emit_node_path_memo(plan.r_anchor, e_dst)?;
        let r_anchor_tid = self.cached_term(plan.r_anchor);
        if fold_src_tid != r_anchor_tid {
            chain.push(self.push_step(
                fold_src_tid,
                r_anchor_tid,
                CertJustification::ConstantFold {
                    forward: true,
                    safety: plan.safety,
                },
            )?);
        }
        if let Some(s) = r_tail {
            chain.push(s);
        }
        self.chain_steps(src_tid, dst_tid, &chain)
    }

    pub(crate) fn finish_ac_canon(
        &mut self,
        edge: &ProofEdge,
        l_tid: CertTermId,
        r_tid: CertTermId,
        plan: AcCanonPlan,
    ) -> Result<Option<u32>, CertEmitError> {
        let (e_src, e_dst, src_tid, dst_tid) = if plan.forward {
            (edge.lhs, edge.rhs, l_tid, r_tid)
        } else {
            (edge.rhs, edge.lhs, r_tid, l_tid)
        };
        let mut chain = Vec::new();
        if let Some(s) = self.emit_node_path_memo(e_src, plan.l_anchor)? {
            chain.push(s);
        }
        let (aligned_tid, bridge) = match plan.kind {
            AcPlanKind::DirectReduce { op, child_targets } => {
                self.bridge_direct_ac(plan.l_anchor, op, &child_targets)?
            }
            AcPlanKind::NestedFlatten { op, nodes, root } => {
                self.bridge_nested_ac(op, &nodes, root)?
            }
        };
        if let Some(s) = bridge {
            chain.push(s);
        }
        let r_tail = self.emit_node_path_memo(plan.r_anchor, e_dst)?;
        let r_anchor_tid = self.cached_term(plan.r_anchor);
        if aligned_tid != r_anchor_tid {
            chain.push(self.push_step(
                aligned_tid,
                r_anchor_tid,
                CertJustification::AcCanonicalize { forward: true },
            )?);
        }
        if let Some(s) = r_tail {
            chain.push(s);
        }
        self.chain_steps(src_tid, dst_tid, &chain)
    }

    fn bridge_direct_ac(
        &mut self,
        l_anchor: ENodeId,
        op: CertAcOp,
        child_targets: &[ENodeId],
    ) -> Result<(CertTermId, Option<u32>), CertEmitError> {
        let raw = self.eg.raw_nodes[l_anchor.0 as usize].clone();
        let classes = self.eg.classes_ref();
        let mut raw_reps = Vec::with_capacity(raw.arity());
        raw.for_each_child(|c| raw_reps.push(classes[c.0 as usize].rep_node));
        let mut tids = Vec::with_capacity(child_targets.len());
        let mut cproofs = Vec::with_capacity(child_targets.len());
        for (&r, &t) in raw_reps.iter().zip(child_targets.iter()) {
            cproofs.push(self.emit_node_path_memo(r, t)?.unwrap_or(SELF_EQUAL_STEP));
            tids.push(self.cached_term(t));
        }
        let anchor_tid = self.cached_term(l_anchor);
        let aligned_tid = self.intern(CertNode::AcMulti(op, tids))?;
        let step = if anchor_tid == aligned_tid {
            None
        } else {
            Some(self.push_step(
                anchor_tid,
                aligned_tid,
                CertJustification::Congruence {
                    child_proofs: cproofs,
                },
            )?)
        };
        Ok((aligned_tid, step))
    }

    fn bridge_nested_ac(
        &mut self,
        op: CertAcOp,
        nodes: &[AcFlatNode],
        root: usize,
    ) -> Result<(CertTermId, Option<u32>), CertEmitError> {
        let mut tids = vec![CertTermId(0); nodes.len()];
        let mut proofs: Vec<Option<u32>> = vec![None; nodes.len()];
        for slot in (0..nodes.len()).rev() {
            match &nodes[slot] {
                AcFlatNode::Leaf {
                    raw_node,
                    target_node,
                } => {
                    proofs[slot] = self.emit_node_path_memo(*raw_node, *target_node)?;
                    tids[slot] = self.cached_term(*target_node);
                }
                AcFlatNode::Inner { node, children } => {
                    let raw_tid = self.cached_term(*node);
                    let c_tids: Vec<CertTermId> = children.iter().map(|&c| tids[c]).collect();
                    let c_proofs: Vec<u32> = children
                        .iter()
                        .map(|&c| proofs[c].unwrap_or(SELF_EQUAL_STEP))
                        .collect();
                    let new_tid = self.intern(CertNode::AcMulti(op, c_tids))?;
                    tids[slot] = new_tid;
                    proofs[slot] = if raw_tid == new_tid {
                        None
                    } else {
                        Some(self.push_step(
                            raw_tid,
                            new_tid,
                            CertJustification::Congruence {
                                child_proofs: c_proofs,
                            },
                        )?)
                    };
                }
            }
        }
        Ok((tids[root], proofs[root]))
    }
}
