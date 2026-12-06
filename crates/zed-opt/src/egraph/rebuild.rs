//! Strictly iterative `O(n log n)` union, deferred congruence closure (`rebuild`),
//! small-to-large parent merging, and `O(E)` upward `@cryptosafe` secret propagation
//! (`R7-02a/egraph-core`).

#![forbid(unsafe_code)]

use std::mem;

use zed_hash::FastHashMap;

use super::analysis::{ConstLattice, EClassData, MergeReason, check_merge_secret_invariant};
use super::core::EGraph;
use super::node::{EClassId, EGraphError, ENode, ENodeId};

/// Summary statistics returned by [`EGraph::rebuild`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct RebuildStats {
    /// Number of deferred repair waves executed until fixpoint.
    pub waves: usize,
    /// Total repair work steps executed across all waves.
    pub repair_steps: usize,
    /// Number of congruence merges discovered and applied during rebuild.
    pub congruence_merges: usize,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct CongruencePair {
    pub(crate) lhs_node: ENodeId,
    pub(crate) rhs_node: ENodeId,
    pub(crate) lhs_class: EClassId,
    pub(crate) rhs_class: EClassId,
}

impl EGraph {
    /// Merges e-classes `a` and `b` with justification `reason`, enforcing the
    /// `@cryptosafe` secret-bit invariant atomically before mutating state.
    ///
    /// Returns `(canonical_leader, merged_new)` where `merged_new` is `true`
    /// iff `a` and `b` were previously distinct classes.
    pub fn union(
        &mut self,
        a: EClassId,
        b: EClassId,
        reason: MergeReason,
    ) -> Result<(EClassId, bool), EGraphError> {
        let ra = self.find(a)?;
        let rb = self.find(b)?;
        check_merge_secret_invariant(
            ra,
            rb,
            &self.classes[ra.0 as usize],
            &self.classes[rb.0 as usize],
            reason,
        )?;
        if ra == rb {
            return Ok((ra, false));
        }
        let lhs_node = self.classes[a.0 as usize].rep_node;
        let rhs_node = self.classes[b.0 as usize].rep_node;
        let winner = self.union_distinct(ra, rb, lhs_node, rhs_node, reason);
        Ok((winner, true))
    }

    fn union_distinct(
        &mut self,
        ra: EClassId,
        rb: EClassId,
        lhs_node: ENodeId,
        rhs_node: ENodeId,
        reason: MergeReason,
    ) -> EClassId {
        let (winner_raw, _merged) = self.uf.union_changed(ra.0, rb.0);
        let winner = EClassId(winner_raw);
        let loser = if winner == ra { rb } else { ra };
        self.num_live_classes -= 1;

        let winner_was_secret = self.classes[winner.0 as usize].secret;
        let loser_was_secret = self.classes[loser.0 as usize].secret;
        let mut loser_nodes = mem::take(&mut self.classes[loser.0 as usize].nodes);
        let mut loser_parents = mem::take(&mut self.classes[loser.0 as usize].parents);
        let loser_has_wipe = self.classes[loser.0 as usize].has_wipe;
        let loser_const = mem::replace(
            &mut self.classes[loser.0 as usize].const_val,
            ConstLattice::Unknown,
        );

        let mut secret_seeds = self.collect_flipped_secret_parents(
            winner,
            winner_was_secret,
            loser_was_secret,
            &loser_parents,
        );

        let w_data = &mut self.classes[winner.0 as usize];
        w_data.secret = winner_was_secret || loser_was_secret;
        w_data.has_wipe |= loser_has_wipe;
        w_data.const_val = w_data.const_val.join(&loser_const);
        if w_data.nodes.len() < loser_nodes.len() {
            mem::swap(&mut w_data.nodes, &mut loser_nodes);
        }
        w_data.nodes.extend(loser_nodes);
        if w_data.parents.len() < loser_parents.len() {
            mem::swap(&mut w_data.parents, &mut loser_parents);
        }
        w_data.parents.extend(loser_parents);

        self.proof.record_merge(lhs_node, rhs_node, ra, rb, reason);
        self.pending.push(winner);
        self.clean = false;

        if !secret_seeds.is_empty() {
            self.propagate_secret_worklist(&mut secret_seeds);
        }
        winner
    }

    fn collect_flipped_secret_parents(
        &mut self,
        winner: EClassId,
        winner_was_secret: bool,
        loser_was_secret: bool,
        loser_parents: &[(ENodeId, EClassId)],
    ) -> Vec<EClassId> {
        let mut seeds = Vec::new();
        if winner_was_secret == loser_was_secret {
            return seeds;
        }
        if winner_was_secret {
            for &(_, p_class_raw) in loser_parents {
                let p_root = EClassId(self.uf.find(p_class_raw.0));
                if !self.classes[p_root.0 as usize].secret {
                    self.classes[p_root.0 as usize].secret = true;
                    seeds.push(p_root);
                }
            }
        } else {
            let parent_len = self.classes[winner.0 as usize].parents.len();
            for idx in 0..parent_len {
                let p_class_raw = self.classes[winner.0 as usize].parents[idx].1;
                let p_root = EClassId(self.uf.find(p_class_raw.0));
                if !self.classes[p_root.0 as usize].secret {
                    self.classes[p_root.0 as usize].secret = true;
                    seeds.push(p_root);
                }
            }
        }
        seeds
    }

    pub(crate) fn propagate_secret_worklist(&mut self, worklist: &mut Vec<EClassId>) {
        while let Some(cur) = worklist.pop() {
            let parent_len = self.classes[cur.0 as usize].parents.len();
            for idx in 0..parent_len {
                let p_class_raw = self.classes[cur.0 as usize].parents[idx].1;
                let p_root = EClassId(self.uf.find(p_class_raw.0));
                if !self.classes[p_root.0 as usize].secret {
                    self.classes[p_root.0 as usize].secret = true;
                    worklist.push(p_root);
                }
            }
        }
    }

    /// Runs strictly iterative deferred congruence closure until fixpoint or
    /// `max_rebuild_steps` is exceeded.
    pub fn rebuild(&mut self) -> Result<RebuildStats, EGraphError> {
        let mut stats = RebuildStats::default();
        while !self.pending.is_empty() {
            stats.waves += 1;
            let mut wave = mem::take(&mut self.pending);
            for cid in &mut wave {
                *cid = EClassId(self.uf.find(cid.0));
            }
            wave.sort_unstable();
            wave.dedup();

            for (idx, &cid) in wave.iter().enumerate() {
                let canon = EClassId(self.uf.find(cid.0));
                if let Err(err) = self.repair_class(canon, &mut stats.repair_steps) {
                    self.pending.extend_from_slice(&wave[idx..]);
                    self.clean = false;
                    return Err(err);
                }
            }

            let merges = mem::take(&mut self.pending_merges);
            for pair in merges {
                let ra = EClassId(self.uf.find(pair.lhs_class.0));
                let rb = EClassId(self.uf.find(pair.rhs_class.0));
                if ra != rb {
                    self.union_distinct(
                        ra,
                        rb,
                        pair.lhs_node,
                        pair.rhs_node,
                        MergeReason::Congruence,
                    );
                    stats.congruence_merges += 1;
                }
            }
        }
        self.clean = true;
        Ok(stats)
    }

    fn repair_class(&mut self, c: EClassId, steps: &mut usize) -> Result<(), EGraphError> {
        *steps += 1;
        if *steps > self.limits.max_rebuild_steps {
            return Err(EGraphError::RebuildLimitExceeded {
                limit: self.limits.max_rebuild_steps,
            });
        }
        let parents = mem::take(&mut self.classes[c.0 as usize].parents);
        for &(p_node, _) in &parents {
            *steps += 1;
            if *steps > self.limits.max_rebuild_steps {
                self.classes[c.0 as usize].parents = parents;
                return Err(EGraphError::RebuildLimitExceeded {
                    limit: self.limits.max_rebuild_steps,
                });
            }
            self.rehash_parent(p_node);
        }

        let mut seen: FastHashMap<ENode, (ENodeId, EClassId)> =
            FastHashMap::with_capacity_and_hasher(parents.len(), Default::default());
        let mut deduped = Vec::with_capacity(parents.len());
        for (p_node, _) in parents {
            let p_class = EClassId(self.uf.find(self.node_class[p_node.0 as usize].0));
            let key = self.canon_nodes[p_node.0 as usize].clone();
            if let Some(&(prev_node, prev_class_raw)) = seen.get(&key) {
                let prev_class = EClassId(self.uf.find(prev_class_raw.0));
                if prev_class != p_class {
                    self.pending_merges.push(CongruencePair {
                        lhs_node: p_node,
                        rhs_node: prev_node,
                        lhs_class: p_class,
                        rhs_class: prev_class,
                    });
                    deduped.push((p_node, p_class));
                }
            } else {
                seen.insert(key.clone(), (p_node, p_class));
                if let Some(&(hc_class_raw, _)) = self.hashcons.get(&key)
                    && EClassId(self.uf.find(hc_class_raw.0)) == p_class
                {
                    self.hashcons.insert(key, (p_class, p_node));
                }
                deduped.push((p_node, p_class));
            }
        }
        self.classes[c.0 as usize].parents = deduped;
        Ok(())
    }

    fn rehash_parent(&mut self, p_node: ENodeId) {
        let p_class = EClassId(self.uf.find(self.node_class[p_node.0 as usize].0));
        let mut new_key = self.canon_nodes[p_node.0 as usize].clone();
        let uf = &mut self.uf;
        new_key.canonicalize_with(|child| EClassId(uf.find(child.0)));

        if new_key != self.canon_nodes[p_node.0 as usize] {
            self.hashcons.remove(&self.canon_nodes[p_node.0 as usize]);
            self.canon_nodes[p_node.0 as usize] = new_key.clone();
        }

        if let Some(&(existing_class_raw, existing_node)) = self.hashcons.get(&new_key) {
            let existing_class = EClassId(self.uf.find(existing_class_raw.0));
            if existing_class != p_class {
                self.pending_merges.push(CongruencePair {
                    lhs_node: p_node,
                    rhs_node: existing_node,
                    lhs_class: p_class,
                    rhs_class: existing_class,
                });
            }
        } else {
            self.hashcons.insert(new_key, (p_class, p_node));
        }
    }
}

pub(crate) fn register_parents(
    classes: &mut [EClassData],
    node_id: ENodeId,
    class_id: EClassId,
    node: &ENode,
) {
    match node {
        ENode::ConstInt(_)
        | ENode::ConstRat(_)
        | ENode::ConstF64(_)
        | ENode::ConstF32(_)
        | ENode::ConstBool(_)
        | ENode::Var(_) => {}
        ENode::Unary(_, a) => classes[a.0 as usize].parents.push((node_id, class_id)),
        ENode::Binary(_, a, b) => {
            classes[a.0 as usize].parents.push((node_id, class_id));
            if b != a {
                classes[b.0 as usize].parents.push((node_id, class_id));
            }
        }
        ENode::CtSelect {
            cond,
            then_val,
            else_val,
        } => {
            classes[cond.0 as usize].parents.push((node_id, class_id));
            if then_val != cond {
                classes[then_val.0 as usize]
                    .parents
                    .push((node_id, class_id));
            }
            if else_val != cond && else_val != then_val {
                classes[else_val.0 as usize]
                    .parents
                    .push((node_id, class_id));
            }
        }
        ENode::AcMulti(_, args) => {
            let mut prev: Option<EClassId> = None;
            for &arg in args {
                if prev != Some(arg) {
                    classes[arg.0 as usize].parents.push((node_id, class_id));
                    prev = Some(arg);
                }
            }
        }
        ENode::Op { args, .. } => {
            if args.len() == 1 {
                classes[args[0].0 as usize]
                    .parents
                    .push((node_id, class_id));
            } else if args.len() > 1 {
                let mut uniq = args.clone();
                uniq.sort_unstable();
                uniq.dedup();
                for arg in uniq {
                    classes[arg.0 as usize].parents.push((node_id, class_id));
                }
            }
        }
    }
}
