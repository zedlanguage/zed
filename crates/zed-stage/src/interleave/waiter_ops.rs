//! Iterative PE-cone promotion, contamination propagation, pruning, poisoning,
//! WTO `Iterable` SCC solving, Wait-SCC cycle refusal, and canonical digest
//! assembly for [`InterleaveDagScheduler`] (`R7-01/interleave-sched`).

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::VecDeque;

use zed_ds::Id;

use crate::StageError;
use crate::dag::{CompileDag, CompileNodeId, NodeClass, NodeStatus};
use crate::interleave::cone_batch::{
    ReadyConeItem, compute_schedule_digest, find_bottom_iterable_sccs,
};
use crate::interleave::waiter::InterleaveDagScheduler;
use crate::interleave::{DagSettleHooks, InterleaveScheduleMetrics};
use crate::pe_barrier::ScheduleMetrics;

impl InterleaveDagScheduler {
    fn is_iterable_node(&self, dag: &CompileDag, id: CompileNodeId) -> bool {
        self.analysis.node_iterable_scc[id.index()].is_some()
            || dag
                .node(id)
                .is_some_and(|nd| nd.kind.class() == NodeClass::Iterable)
    }

    pub(super) fn promote_reverse_pe_cone(&mut self, dag: &CompileDag, root: CompileNodeId) {
        let mut q = VecDeque::from([root]);
        while let Some(u) = q.pop_front() {
            let ui = u.index();
            if self.status[ui].is_settled() || self.is_pe_node[ui] || self.is_iterable_node(dag, u)
            {
                continue;
            }
            self.is_pe_node[ui] = true;
            self.promotions_to_pe = self.promotions_to_pe.saturating_add(1);
            self.propagate_contam_from(dag, u);
            if self.status[ui] == NodeStatus::InReadyCheck
                || (self.status[ui] == NodeStatus::Pending
                    && self.unresolved_deps[ui] == 0
                    && !self.poison_pending[ui])
            {
                self.status[ui] = NodeStatus::InReadyPe;
                let rank = self.analysis.topo_rank[ui];
                self.ready_pe_q.push(Reverse((rank, self.keys[ui])));
            }
            for &(pred, _) in dag.incoming(u) {
                let pi = pred.index();
                if !self.status[pi].is_settled()
                    && !self.is_pe_node[pi]
                    && !self.is_iterable_node(dag, pred)
                {
                    q.push_back(pred);
                }
            }
        }
    }

    pub(super) fn propagate_contam_from(&mut self, dag: &CompileDag, start: CompileNodeId) {
        let mut q = VecDeque::from([start]);
        while let Some(u) = q.pop_front() {
            let ui = u.index();
            if self.status[ui].is_settled() || self.contam_propagated[ui] {
                continue;
            }
            self.contam_propagated[ui] = true;
            let u_scc = self.analysis.node_iterable_scc[ui];
            for &(w, _) in dag.outgoing(u) {
                let wi = w.index();
                if u_scc.is_some() && u_scc == self.analysis.node_iterable_scc[wi] {
                    continue;
                }
                self.pe_dirty_preds[wi] = self.pe_dirty_preds[wi].saturating_add(1);
                if self.analysis.node_iterable_scc[wi].is_none()
                    && self.status[wi] == NodeStatus::InReadyCheck
                {
                    self.status[wi] = NodeStatus::Pending;
                }
                if !self.status[wi].is_settled() && !self.contam_propagated[wi] {
                    q.push_back(w);
                }
            }
        }
    }

    pub(super) fn maybe_enqueue(&mut self, id: CompileNodeId) {
        let i = id.index();
        if self.status[i] != NodeStatus::Pending
            || self.unresolved_deps[i] != 0
            || self.poison_pending[i]
        {
            return;
        }
        if let Some(scc_idx) = self.analysis.node_iterable_scc[i] {
            self.maybe_enqueue_iterable_scc(scc_idx);
            return;
        }
        let rank = self.analysis.topo_rank[i];
        if self.is_pe_node[i] {
            self.status[i] = NodeStatus::InReadyPe;
            self.ready_pe_q.push(Reverse((rank, self.keys[i])));
        } else if self.pe_dirty_preds[i] == 0 {
            self.status[i] = NodeStatus::InReadyCheck;
            let entry = Reverse((rank, self.keys[i]));
            if self.is_once_node[i] {
                self.ready_once_q.push(entry);
            } else {
                self.ready_iter_q.push(entry);
            }
        }
    }

    fn maybe_enqueue_iterable_scc(&mut self, scc_idx: usize) {
        if self.scc_solved[scc_idx] {
            return;
        }
        let members = &self.analysis.iterable_sccs[scc_idx];
        let all_ready = members.iter().all(|&m| {
            let mi = m.index();
            self.status[mi] == NodeStatus::Pending
                && self.unresolved_deps[mi] == 0
                && self.pe_dirty_preds[mi] == 0
                && !self.poison_pending[mi]
        });
        if !all_ready {
            return;
        }
        if let Some(&anchor) = members.first() {
            for &m in members {
                self.status[m.index()] = NodeStatus::InReadyCheck;
            }
            let rank = self.analysis.topo_rank[anchor.index()];
            self.ready_scc_q.push(Reverse((rank, scc_idx)));
        }
    }

    pub(super) fn step_iterable_scc(
        &mut self,
        dag: &CompileDag,
        scc_idx: usize,
        executor: &mut impl DagSettleHooks,
    ) {
        if self.scc_solved[scc_idx] {
            return;
        }
        let members = self.analysis.iterable_sccs[scc_idx].clone();
        if !members
            .iter()
            .all(|&m| self.status[m.index()] == NodeStatus::InReadyCheck)
        {
            return;
        }
        self.scc_solved[scc_idx] = true;
        self.solve_iterable_members(dag, &members, executor);
    }

    fn solve_iterable_members(
        &mut self,
        dag: &CompileDag,
        members: &[CompileNodeId],
        executor: &mut impl DagSettleHooks,
    ) {
        let active: Vec<CompileNodeId> = members
            .iter()
            .copied()
            .filter(|&m| !self.status[m.index()].is_settled())
            .collect();
        if active.is_empty() {
            return;
        }
        self.iterable_sccs_solved = self.iterable_sccs_solved.saturating_add(1);
        for &m in &active {
            self.check_executions[m.index()] = self.check_executions[m.index()].saturating_add(1);
        }
        let wto = dag.compute_iterable_wto(&active);
        let ok = executor.solve_iterable_scc(dag, &active, &wto);
        if let Some(ordered) = crate::pe_barrier::walk_wto_scc_members(&active, &wto) {
            for (m, _) in ordered {
                if ok {
                    self.settle_node(dag, m, NodeStatus::FinalDynamic, executor);
                } else {
                    self.poison_from(dag, m, executor);
                }
            }
        } else {
            for &m in &active {
                self.poison_from(dag, m, executor);
            }
        }
    }

    pub(super) fn settle_node(
        &mut self,
        dag: &CompileDag,
        id: CompileNodeId,
        next_status: NodeStatus,
        executor: &mut impl DagSettleHooks,
    ) {
        let mut deferred_poisons = Vec::new();
        self.settle_node_inner(dag, id, next_status, &mut deferred_poisons, executor);
        self.drain_poison_queue(dag, deferred_poisons, executor);
    }

    fn settle_node_inner(
        &mut self,
        dag: &CompileDag,
        id: CompileNodeId,
        next_status: NodeStatus,
        deferred_poisons: &mut Vec<CompileNodeId>,
        executor: &mut impl DagSettleHooks,
    ) {
        let i = id.index();
        if self.status[i].is_settled() {
            return;
        }
        let was_pe = self.is_pe_node[i];
        self.is_pe_node[i] = false;
        self.status[i] = next_status;
        if !self.waiters[i].is_empty() {
            self.waiter_wakeups = self.waiter_wakeups.saturating_add(self.waiters[i].len());
            self.waiters[i].clear();
        }
        executor.on_node_settled(
            dag,
            ReadyConeItem {
                key: self.keys[i],
                rank: self.analysis.topo_rank[i],
                is_pe: was_pe,
            },
            &self.status[i],
        );
        if self.contam_propagated[i] {
            self.clear_pe_dirty_cone(dag, id, deferred_poisons);
        }
        let my_scc = self.analysis.node_iterable_scc[i];
        for &(w, _) in dag.outgoing(id) {
            let same_iter =
                my_scc.is_some() && my_scc == self.analysis.node_iterable_scc[w.index()];
            if !same_iter && self.unresolved_deps[w.index()] > 0 {
                self.unresolved_deps[w.index()] -= 1;
            }
            self.maybe_enqueue(w);
        }
    }

    fn clear_pe_dirty_cone(
        &mut self,
        dag: &CompileDag,
        root: CompileNodeId,
        deferred_poisons: &mut Vec<CompileNodeId>,
    ) {
        let mut q = VecDeque::from([root]);
        while let Some(u) = q.pop_front() {
            let ui = u.index();
            if !self.contam_propagated[ui] {
                continue;
            }
            self.contam_propagated[ui] = false;
            let u_scc = self.analysis.node_iterable_scc[ui];
            for &(w, _) in dag.outgoing(u) {
                let wi = w.index();
                if u_scc.is_some() && u_scc == self.analysis.node_iterable_scc[wi] {
                    continue;
                }
                self.pe_dirty_preds[wi] = self.pe_dirty_preds[wi].saturating_sub(1);
                if let Some(w_scc) = self.analysis.node_iterable_scc[wi] {
                    self.check_iterable_scc_unblocked(w_scc, &mut q, deferred_poisons);
                } else {
                    if self.pe_dirty_preds[wi] == 0
                        && self.poison_pending[wi]
                        && !self.status[wi].is_settled()
                    {
                        deferred_poisons.push(w);
                    } else if self.pe_dirty_preds[wi] == 0
                        && !self.is_pe_node[wi]
                        && self.contam_propagated[wi]
                    {
                        q.push_back(w);
                    }
                    self.maybe_enqueue(w);
                }
            }
        }
    }

    fn check_iterable_scc_unblocked(
        &mut self,
        w_scc: usize,
        q: &mut VecDeque<CompileNodeId>,
        deferred_poisons: &mut Vec<CompileNodeId>,
    ) {
        let clean = self.analysis.iterable_sccs[w_scc].iter().all(|&m| {
            let mi = m.index();
            self.pe_dirty_preds[mi] == 0 && !self.is_pe_node[mi]
        });
        if !clean {
            return;
        }
        for &m in &self.analysis.iterable_sccs[w_scc] {
            let mi = m.index();
            if self.poison_pending[mi] && !self.status[mi].is_settled() {
                deferred_poisons.push(m);
            } else if self.contam_propagated[mi] {
                q.push_back(m);
            }
        }
        self.maybe_enqueue_iterable_scc(w_scc);
    }

    pub(super) fn prune_roots(
        &mut self,
        dag: &CompileDag,
        roots: &[CompileNodeId],
        executor: &mut impl DagSettleHooks,
    ) {
        let mut q: VecDeque<CompileNodeId> = roots.iter().copied().collect();
        while let Some(u) = q.pop_front() {
            if self.status[u.index()].is_settled() {
                continue;
            }
            self.settle_node(dag, u, NodeStatus::Pruned, executor);
            for &(w, _) in dag.outgoing(u) {
                let wi = w.index();
                self.pruned_in_preds[wi] = self.pruned_in_preds[wi].saturating_add(1);
                if self.pruned_in_preds[wi] as usize == dag.incoming(w).len()
                    && !self.status[wi].is_settled()
                {
                    q.push_back(w);
                }
            }
        }
    }

    pub(super) fn poison_from(
        &mut self,
        dag: &CompileDag,
        root: CompileNodeId,
        executor: &mut impl DagSettleHooks,
    ) {
        self.drain_poison_queue(dag, vec![root], executor);
    }

    fn drain_poison_queue(
        &mut self,
        dag: &CompileDag,
        roots: Vec<CompileNodeId>,
        executor: &mut impl DagSettleHooks,
    ) {
        let mut q: VecDeque<CompileNodeId> = roots.into();
        let mut deferred = Vec::new();
        while let Some(u) = q.pop_front() {
            if self.status[u.index()].is_settled() {
                continue;
            }
            self.settle_node_inner(dag, u, NodeStatus::Poisoned, &mut deferred, executor);
            q.extend(deferred.drain(..));
            for &(w, _) in dag.outgoing(u) {
                let wi = w.index();
                if self.status[wi].is_settled() {
                    continue;
                }
                if self.pe_dirty_preds[wi] > 0 {
                    self.poison_pending[wi] = true;
                } else {
                    q.push_back(w);
                }
            }
        }
    }

    pub(super) fn handle_stalled_sccs(
        &mut self,
        dag: &CompileDag,
        executor: &mut impl DagSettleHooks,
    ) -> Result<bool, StageError> {
        let waiting: Vec<bool> = self.status.iter().map(|s| !s.is_settled()).collect();
        if !waiting.iter().any(|&w| w) {
            return Ok(false);
        }
        self.tick(waiting.len() as u64)?;
        let witnesses = dag.extract_once_cycle_witnesses(&waiting);
        if !witnesses.is_empty() {
            let mut poison_roots = Vec::new();
            for w in witnesses {
                let anchor = w.once_node;
                self.settle_node(dag, anchor, NodeStatus::Refused, executor);
                for &m in &w.cycle_nodes {
                    if m != anchor && !self.status[m.index()].is_settled() {
                        poison_roots.push(m);
                    }
                }
                for &(succ, _) in dag.outgoing(anchor) {
                    if !self.status[succ.index()].is_settled() {
                        poison_roots.push(succ);
                    }
                }
                self.refused_cycles.push(w);
            }
            self.drain_poison_queue(dag, poison_roots, executor);
            return Ok(true);
        }
        let dyn_iter_sccs = find_bottom_iterable_sccs(dag, &waiting);
        if !dyn_iter_sccs.is_empty() {
            for members in &dyn_iter_sccs {
                self.solve_iterable_members(dag, members, executor);
            }
            return Ok(true);
        }
        let remaining: Vec<CompileNodeId> = waiting
            .iter()
            .enumerate()
            .filter_map(|(i, &w)| w.then_some(CompileNodeId(i as u32)))
            .collect();
        self.drain_poison_queue(dag, remaining, executor);
        Ok(true)
    }

    pub(super) fn collect_metrics(&self) -> InterleaveScheduleMetrics {
        let pruned_nodes = self
            .status
            .iter()
            .filter(|s| matches!(s, NodeStatus::Pruned))
            .count();
        let poisoned_nodes = self
            .status
            .iter()
            .filter(|s| matches!(s, NodeStatus::Poisoned))
            .count();
        let max_check_executions = self.check_executions.iter().copied().max().unwrap_or(0);
        let canonical_digest =
            compute_schedule_digest(&self.keys, &self.status, &self.refused_cycles);
        InterleaveScheduleMetrics {
            base: ScheduleMetrics {
                check_executions: self.check_executions.clone(),
                pe_executions: self.pe_executions.clone(),
                pruned_nodes,
                poisoned_nodes,
                refused_cycles: self.refused_cycles.clone(),
                max_check_executions,
            },
            batches_run: self.batches_run,
            pe_batches_run: self.pe_batches_run,
            check_batches_run: self.check_batches_run,
            max_parallel_batch_width: self.max_parallel_batch_width,
            iterable_sccs_solved: self.iterable_sccs_solved,
            dynamic_demands_added: self.dynamic_demands_added,
            waiter_registrations: self.waiter_registrations,
            waiter_wakeups: self.waiter_wakeups,
            promotions_to_pe: self.promotions_to_pe,
            work_steps: self.work_steps,
            canonical_digest,
        }
    }
}
