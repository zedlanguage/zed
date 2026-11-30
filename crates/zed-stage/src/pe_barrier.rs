//! Zero-duplication PE-barrier scheduler (`PeBarrierScheduler`) over [`CompileDag`].
//!
//! Enforces the Zero-Duplication Invariant:
//! - Every node tracks `(unresolved_deps, pe_dirty_preds)`.
//! - A checker or iterable SCC enters `ready_check_q` iff BOTH are `0`.
//! - `ready_pe_q` strictly preempts ascending-topo-rank `ready_check_q`.
//! - Dynamic `Check -> PE` promotion increments `pe_dirty_preds` ONLY on immediate
//!   outgoing edges (`O(out_deg)`), preempting all downstream checks immediately.
//! - Every `Check*`/`GuardSelect` node executes at most once (`check_executions <= 1`).
//! - Cycles through any `Once` node are refused with deterministic shortest-cycle
//!   BFS witnesses while independent definitions continue compiling.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};

use zed_ds::{Id, WtoElem};
use zed_zir::ConstVal;

use crate::dag::{CompileDag, CompileNodeId, CycleWitness, DagAnalysis, NodeStatus};

/// Result returned by [`DagExecutor::execute_check`] for a checker node.
#[derive(Clone, Debug)]
pub enum CheckOutcome {
    /// Node settled with static types/domains only (no concrete compile-time value).
    SettledDynamic,
    /// Node settled directly with a known compile-time constant.
    SettledStatic(ConstVal),
    /// Checking discovered a PE redex: promote this node into `ready_pe_q` immediately.
    PromoteToPe,
    /// Guard decision pruned dead arm node(s) before they were checked.
    PruneArms {
        /// Settled value of the guard itself (if static) or dynamic.
        guard_const: Option<ConstVal>,
        /// Root node IDs of dead branches to mark [`NodeStatus::Pruned`].
        pruned: Vec<CompileNodeId>,
    },
    /// Type error or upstream failure poisoned this node's forward cone.
    Poisoned,
}

/// Result returned by [`DagExecutor::execute_pe`] for an `EvalPe` or promoted PE node.
#[derive(Clone, Debug)]
pub enum PeOutcome {
    /// Partial evaluation produced an exact compile-time constant.
    Evaluated(ConstVal),
    /// Partial evaluation declined (limit, impurity, or non-static); types remain valid.
    Residualized,
    /// Partial evaluation decided a guard and pruned dead arm root(s).
    PrunedArms {
        /// Evaluated constant value of the guard.
        value: ConstVal,
        /// Dead branch roots to mark [`NodeStatus::Pruned`].
        pruned: Vec<CompileNodeId>,
    },
    /// Evaluation failed fatally and poisons downstream consumers.
    Poisoned,
}

/// Synchronous, value-to-value executor interface invoked by [`PeBarrierScheduler`].
pub trait DagExecutor {
    /// Executes a PE-quiescent checker node (`unresolved_deps == 0 && pe_dirty_preds == 0`).
    fn execute_check(&mut self, dag: &CompileDag, node: CompileNodeId) -> CheckOutcome;
    /// Executes a ready PE or `GuardSelect` node (`unresolved_deps == 0`).
    fn execute_pe(&mut self, dag: &CompileDag, node: CompileNodeId) -> PeOutcome;
    /// Solves a purely iterable SCC once using its Bourdoncle WTO; returns `true` on success.
    fn solve_iterable_scc(
        &mut self,
        _dag: &CompileDag,
        _members: &[CompileNodeId],
        _wto: &[WtoElem],
    ) -> bool {
        true
    }
}

/// Instrumented scheduling telemetry proving the Zero-Duplication Invariant.
#[derive(Clone, Debug, Default)]
pub struct ScheduleMetrics {
    /// Per-node count of checker executions (guaranteed `<= 1` for every node).
    pub check_executions: Vec<u32>,
    /// Per-node count of PE executions (guaranteed `<= 1` for every node).
    pub pe_executions: Vec<u32>,
    /// Number of dead-branch nodes marked [`NodeStatus::Pruned`] without checking.
    pub pruned_nodes: usize,
    /// Number of nodes marked [`NodeStatus::Poisoned`].
    pub poisoned_nodes: usize,
    /// Deterministic shortest-cycle witnesses for every refused `Once` cycle.
    pub refused_cycles: Vec<CycleWitness>,
    /// Maximum `check_executions` observed across all nodes (`<= 1`).
    pub max_check_executions: u32,
}

/// Two-queue zero-duplication scheduler over an immutable [`CompileDag`].
#[derive(Clone, Debug)]
pub struct PeBarrierScheduler {
    analysis: DagAnalysis,
    status: Vec<NodeStatus>,
    unresolved_deps: Vec<u32>,
    is_pe_node: Vec<bool>,
    pe_dirty_preds: Vec<u32>,
    contam_propagated: Vec<bool>,
    scc_solved: Vec<bool>,
    ready_pe_q: BinaryHeap<Reverse<(u32, CompileNodeId)>>,
    ready_check_q: BinaryHeap<Reverse<(u32, CompileNodeId)>>,
    check_executions: Vec<u32>,
    pe_executions: Vec<u32>,
    refused_cycles: Vec<CycleWitness>,
}

impl PeBarrierScheduler {
    /// Initializes counters, initial PE contamination, and frontier queues in `O((V + E) log V)`.
    #[must_use]
    pub fn new(dag: &CompileDag) -> Self {
        let n = dag.len();
        let analysis = dag.analyze();
        let (unresolved_deps, is_pe_node) = compute_initial_degrees(dag, &analysis);
        let (pe_dirty_preds, contam_propagated) =
            propagate_initial_pe_dirty(dag, &analysis, &is_pe_node);
        let scc_count = analysis.iterable_sccs.len();
        let mut sched = Self {
            analysis,
            status: vec![NodeStatus::Pending; n],
            unresolved_deps,
            is_pe_node,
            pe_dirty_preds,
            contam_propagated,
            scc_solved: vec![false; scc_count],
            ready_pe_q: BinaryHeap::new(),
            ready_check_q: BinaryHeap::new(),
            check_executions: vec![0; n],
            pe_executions: vec![0; n],
            refused_cycles: Vec::new(),
        };
        for i in 0..n {
            sched.maybe_enqueue(CompileNodeId(i as u32));
        }
        sched
    }

    /// Returns the final [`NodeStatus`] slice indexed by `CompileNodeId.index()`.
    #[must_use]
    pub fn statuses(&self) -> &[NodeStatus] {
        &self.status
    }
    /// Returns the [`NodeStatus`] of a single node.
    #[must_use]
    pub fn status(&self, id: CompileNodeId) -> Option<&NodeStatus> {
        self.status.get(id.index())
    }
    /// Returns settled [`ConstVal`] if `id` finished in [`NodeStatus::FinalStatic`].
    #[must_use]
    pub fn const_value(&self, id: CompileNodeId) -> Option<&ConstVal> {
        match self.status.get(id.index()) {
            Some(NodeStatus::FinalStatic(v)) => Some(v),
            _ => None,
        }
    }

    /// Runs the scheduler to full quiescence, enforcing `ready_pe_q` preemption,
    /// dynamic `Check -> PE` promotion, WTO iterable SCC solving, dead-arm pruning,
    /// and deterministic `Once`-cycle refusal.
    pub fn run(&mut self, dag: &CompileDag, executor: &mut impl DagExecutor) -> ScheduleMetrics {
        loop {
            if let Some(Reverse((_, id))) = self.ready_pe_q.pop() {
                self.step_pe(dag, id, executor);
                continue;
            }
            if let Some(Reverse((_, id))) = self.ready_check_q.pop() {
                self.step_check(dag, id, executor);
                continue;
            }
            if !self.refuse_waiting_once_cycles(dag) {
                break;
            }
        }
        self.collect_metrics()
    }

    fn maybe_enqueue(&mut self, id: CompileNodeId) {
        let i = id.index();
        if self.status[i] != NodeStatus::Pending || self.unresolved_deps[i] != 0 {
            return;
        }
        if let Some(scc_idx) = self.analysis.node_iterable_scc[i] {
            self.maybe_enqueue_iterable_scc(scc_idx);
            return;
        }
        let rank = self.analysis.topo_rank[i];
        if self.is_pe_node[i] {
            self.status[i] = NodeStatus::InReadyPe;
            self.ready_pe_q.push(Reverse((rank, id)));
        } else if self.pe_dirty_preds[i] == 0 {
            self.status[i] = NodeStatus::InReadyCheck;
            self.ready_check_q.push(Reverse((rank, id)));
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
        });
        if !all_ready {
            return;
        }
        if let Some(&anchor) = members.first() {
            for &m in members {
                self.status[m.index()] = NodeStatus::InReadyCheck;
            }
            let rank = self.analysis.topo_rank[anchor.index()];
            self.ready_check_q.push(Reverse((rank, anchor)));
        }
    }

    fn step_pe(&mut self, dag: &CompileDag, id: CompileNodeId, executor: &mut impl DagExecutor) {
        let i = id.index();
        if self.status[i] != NodeStatus::InReadyPe {
            return;
        }
        self.pe_executions[i] = self.pe_executions[i].saturating_add(1);
        match executor.execute_pe(dag, id) {
            PeOutcome::Evaluated(val) => self.settle_node(dag, id, NodeStatus::FinalStatic(val)),
            PeOutcome::Residualized => self.settle_node(dag, id, NodeStatus::Residualized),
            PeOutcome::PrunedArms { value, pruned } => {
                self.prune_roots(dag, &pruned);
                self.settle_node(dag, id, NodeStatus::FinalStatic(value));
            }
            PeOutcome::Poisoned => self.poison_from(dag, id),
        }
    }

    fn step_check(&mut self, dag: &CompileDag, id: CompileNodeId, executor: &mut impl DagExecutor) {
        let i = id.index();
        if self.status[i] != NodeStatus::InReadyCheck {
            return;
        }
        if let Some(scc_idx) = self.analysis.node_iterable_scc[i] {
            self.step_iterable_scc(dag, scc_idx, executor);
            return;
        }
        self.check_executions[i] = self.check_executions[i].saturating_add(1);
        match executor.execute_check(dag, id) {
            CheckOutcome::SettledDynamic => self.settle_node(dag, id, NodeStatus::FinalDynamic),
            CheckOutcome::SettledStatic(v) => self.settle_node(dag, id, NodeStatus::FinalStatic(v)),
            CheckOutcome::PromoteToPe => self.promote_check_to_pe(dag, id),
            CheckOutcome::PruneArms {
                guard_const,
                pruned,
            } => {
                self.prune_roots(dag, &pruned);
                let st = guard_const.map_or(NodeStatus::FinalDynamic, NodeStatus::FinalStatic);
                self.settle_node(dag, id, st);
            }
            CheckOutcome::Poisoned => self.poison_from(dag, id),
        }
    }

    fn step_iterable_scc(
        &mut self,
        dag: &CompileDag,
        scc_idx: usize,
        executor: &mut impl DagExecutor,
    ) {
        if self.scc_solved[scc_idx] {
            return;
        }
        self.scc_solved[scc_idx] = true;
        let members = self.analysis.iterable_sccs[scc_idx].clone();
        for &m in &members {
            self.check_executions[m.index()] = self.check_executions[m.index()].saturating_add(1);
        }
        let wto = dag.compute_iterable_wto(&members);
        let ok = executor.solve_iterable_scc(dag, &members, &wto);
        for &m in &members {
            if ok {
                self.settle_node(dag, m, NodeStatus::FinalDynamic);
            } else {
                self.poison_from(dag, m);
            }
        }
    }

    fn promote_check_to_pe(&mut self, dag: &CompileDag, id: CompileNodeId) {
        let i = id.index();
        self.is_pe_node[i] = true;
        self.status[i] = NodeStatus::InReadyPe;
        // Increment `pe_dirty_preds` ONLY on immediate outgoing edges (`O(out_deg)`).
        if !self.contam_propagated[i] {
            self.contam_propagated[i] = true;
            for &(w, _) in dag.outgoing(id) {
                self.pe_dirty_preds[w.index()] = self.pe_dirty_preds[w.index()].saturating_add(1);
            }
        }
        let rank = self.analysis.topo_rank[i];
        self.ready_pe_q.push(Reverse((rank, id)));
    }

    fn settle_node(&mut self, dag: &CompileDag, id: CompileNodeId, next_status: NodeStatus) {
        let i = id.index();
        if self.status[i].is_settled() {
            return;
        }
        self.is_pe_node[i] = false;
        self.status[i] = next_status;

        if self.contam_propagated[i] {
            self.clear_pe_dirty_cone(dag, id);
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

    fn iterable_scc_clean(&self, scc_idx: usize) -> bool {
        self.analysis.iterable_sccs[scc_idx].iter().all(|&m| {
            let mi = m.index();
            self.pe_dirty_preds[mi] == 0 && !self.is_pe_node[mi]
        })
    }

    fn clear_pe_dirty_cone(&mut self, dag: &CompileDag, root: CompileNodeId) {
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
                    if self.iterable_scc_clean(w_scc) {
                        for &m in &self.analysis.iterable_sccs[w_scc] {
                            if self.contam_propagated[m.index()] {
                                q.push_back(m);
                            }
                        }
                        self.maybe_enqueue_iterable_scc(w_scc);
                    }
                } else {
                    if self.pe_dirty_preds[wi] == 0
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

    fn prune_roots(&mut self, dag: &CompileDag, roots: &[CompileNodeId]) {
        let mut q: VecDeque<CompileNodeId> = roots.iter().copied().collect();
        while let Some(u) = q.pop_front() {
            if self.status[u.index()].is_settled() {
                continue;
            }
            self.settle_node(dag, u, NodeStatus::Pruned);
            for &(w, _) in dag.outgoing(u) {
                let all_pruned = dag
                    .incoming(w)
                    .iter()
                    .all(|&(p, _)| self.status[p.index()] == NodeStatus::Pruned);
                if all_pruned && !self.status[w.index()].is_settled() {
                    q.push_back(w);
                }
            }
        }
    }

    fn poison_from(&mut self, dag: &CompileDag, root: CompileNodeId) {
        let mut q = VecDeque::from([root]);
        while let Some(u) = q.pop_front() {
            if self.status[u.index()].is_settled() {
                continue;
            }
            self.settle_node(dag, u, NodeStatus::Poisoned);
            for &(w, _) in dag.outgoing(u) {
                if !self.status[w.index()].is_settled() {
                    q.push_back(w);
                }
            }
        }
    }

    fn refuse_waiting_once_cycles(&mut self, dag: &CompileDag) -> bool {
        let waiting: Vec<bool> = self.status.iter().map(|s| !s.is_settled()).collect();
        if !waiting.iter().any(|&w| w) {
            return false;
        }
        let witnesses = dag.extract_once_cycle_witnesses(&waiting);
        if witnesses.is_empty() {
            for (i, &w) in waiting.iter().enumerate() {
                if w {
                    self.poison_from(dag, CompileNodeId(i as u32));
                }
            }
            return false;
        }
        for w in &witnesses {
            for &m in &w.cycle_nodes {
                self.settle_node(dag, m, NodeStatus::Refused);
            }
            for &m in &w.cycle_nodes {
                for &(succ, _) in dag.outgoing(m) {
                    if !self.status[succ.index()].is_settled() {
                        self.poison_from(dag, succ);
                    }
                }
            }
        }
        self.refused_cycles.extend(witnesses);
        true
    }

    fn collect_metrics(&self) -> ScheduleMetrics {
        let count_of = |st| self.status.iter().filter(|s| **s == st).count();
        ScheduleMetrics {
            check_executions: self.check_executions.clone(),
            pe_executions: self.pe_executions.clone(),
            pruned_nodes: count_of(NodeStatus::Pruned),
            poisoned_nodes: count_of(NodeStatus::Poisoned),
            refused_cycles: self.refused_cycles.clone(),
            max_check_executions: self.check_executions.iter().copied().max().unwrap_or(0),
        }
    }
}

fn compute_initial_degrees(dag: &CompileDag, analysis: &DagAnalysis) -> (Vec<u32>, Vec<bool>) {
    let n = dag.len();
    let (mut unresolved, mut is_pe) = (vec![0u32; n], vec![false; n]);
    for i in 0..n {
        let id = CompileNodeId(i as u32);
        is_pe[i] = dag.node(id).is_some_and(|nd| nd.kind.is_initial_pe());
        let my_scc = analysis.node_iterable_scc[i];
        for &(pred, _) in dag.incoming(id) {
            if !(my_scc.is_some() && my_scc == analysis.node_iterable_scc[pred.index()]) {
                unresolved[i] = unresolved[i].saturating_add(1);
            }
        }
    }
    (unresolved, is_pe)
}

fn propagate_initial_pe_dirty(
    dag: &CompileDag,
    analysis: &DagAnalysis,
    is_pe: &[bool],
) -> (Vec<u32>, Vec<bool>) {
    let n = dag.len();
    let (mut dirty, mut contam) = (vec![0u32; n], vec![false; n]);
    let mut scc_done = vec![false; analysis.iterable_sccs.len()];
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&i| (analysis.topo_rank[i], i));
    for u in order {
        if let Some(si) = analysis.node_iterable_scc[u] {
            if !scc_done[si] {
                scc_done[si] = true;
                let ms = &analysis.iterable_sccs[si];
                if ms.iter().any(|&m| is_pe[m.index()] || dirty[m.index()] > 0) {
                    for &m in ms {
                        contam[m.index()] = true;
                        for &(v, _) in dag.outgoing(m) {
                            if analysis.node_iterable_scc[v.index()] != Some(si) {
                                dirty[v.index()] = dirty[v.index()].saturating_add(1);
                            }
                        }
                    }
                }
            }
        } else if is_pe[u] || dirty[u] > 0 {
            contam[u] = true;
            for &(v, _) in dag.outgoing(CompileNodeId(u as u32)) {
                dirty[v.index()] = dirty[v.index()].saturating_add(1);
            }
        }
    }
    (dirty, contam)
}
