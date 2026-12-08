//! Parallel-ready zero-duplication [`CompileDag`] scheduler with deterministic
//! `DynamicDemand` waiter lists, `O(V_cone + E_cone)` reverse-cone `Check -> PE`
//! promotion, Bourdoncle WTO purely-`Iterable` SCC solving, and deadlock-free
//! Wait-SCC cycle-waiter refusal (`R7-01/interleave-sched`,
//! `design/05-02 §2.3–§2.6, §2.9`).

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_ds::Id;
use zed_hash::FastHashSet;

use crate::dag::{
    CompileDag, CompileNodeId, CycleWitness, DagAnalysis, EdgeKind, NodeClass, NodeStatus,
};
use crate::dag_cycle::{compute_initial_degrees, propagate_initial_pe_dirty};
use crate::interleave::cone_batch::{
    CanonicalNodeKey, DisjointOnceBatch, ParallelConeRunner, ReadyConeItem, ReadyQueueEntry,
    build_canonical_keys, extract_disjoint_once_batch,
};
use crate::interleave::{
    DagSettleHooks, DynamicDemandReq, InterleaveOutcome, InterleaveScheduleMetrics,
    ParallelDagExecutor,
};
use crate::{StageError, StageLimits};

/// Domain-separation prefix for canonical [`InterleaveScheduleMetrics`] digests.
pub const DOM_INTERLEAVE_DAG_V1: &[u8] = b"zed.stage.interleave_dag.v1";

/// Deterministic zero-duplication parallel-batch [`CompileDag`] scheduler with
/// waiter lists and deadlock-free Wait-SCC cycle refusal.
#[derive(Clone, Debug)]
pub struct InterleaveDagScheduler {
    pub(super) limits: StageLimits,
    pub(super) analysis: DagAnalysis,
    pub(super) keys: Vec<CanonicalNodeKey>,
    pub(super) status: Vec<NodeStatus>,
    pub(super) unresolved_deps: Vec<u32>,
    pub(super) is_pe_node: Vec<bool>,
    pub(super) pe_dirty_preds: Vec<u32>,
    pub(super) pruned_in_preds: Vec<u32>,
    pub(super) poison_pending: Vec<bool>,
    pub(super) contam_propagated: Vec<bool>,
    pub(super) scc_solved: Vec<bool>,
    pub(super) is_once_node: Vec<bool>,
    pub(super) waiters: Vec<Vec<CompileNodeId>>,
    pub(super) waiter_pairs: FastHashSet<(CompileNodeId, CompileNodeId)>,
    pub(super) edge_set: FastHashSet<(CompileNodeId, CompileNodeId, u8)>,
    pub(super) edge_set_seeded: bool,
    pub(super) ready_pe_q: Vec<ReadyQueueEntry>,
    pub(super) ready_once_q: BinaryHeap<ReadyQueueEntry>,
    pub(super) ready_iter_q: BinaryHeap<ReadyQueueEntry>,
    pub(super) ready_scc_q: BinaryHeap<Reverse<(u32, usize)>>,
    pub(super) check_executions: Vec<u32>,
    pub(super) pe_executions: Vec<u32>,
    pub(super) refused_cycles: Vec<CycleWitness>,
    pub(super) batches_run: usize,
    pub(super) pe_batches_run: usize,
    pub(super) check_batches_run: usize,
    pub(super) max_parallel_batch_width: usize,
    pub(super) iterable_sccs_solved: usize,
    pub(super) dynamic_demands_added: usize,
    pub(super) waiter_registrations: usize,
    pub(super) waiter_wakeups: usize,
    pub(super) promotions_to_pe: usize,
    pub(super) work_steps: u64,
}

impl InterleaveDagScheduler {
    /// Initializes degree counters, PE contamination, canonical keys, and
    /// initial frontier queues in `O((V + E) log V)`.
    #[must_use]
    pub fn new(dag: &CompileDag, unit_ids: Option<&[u32]>, limits: StageLimits) -> Self {
        let n = dag.len();
        let analysis = dag.analyze();
        let keys = build_canonical_keys(dag, unit_ids);
        let (unresolved_deps, is_pe_node) = compute_initial_degrees(dag, &analysis);
        let (pe_dirty_preds, contam_propagated) =
            propagate_initial_pe_dirty(dag, &analysis, &is_pe_node);
        let scc_count = analysis.iterable_sccs.len();
        let mut sched = Self {
            limits,
            analysis,
            keys,
            status: vec![NodeStatus::Pending; n],
            unresolved_deps,
            is_pe_node,
            pe_dirty_preds,
            pruned_in_preds: vec![0; n],
            poison_pending: vec![false; n],
            contam_propagated,
            scc_solved: vec![false; scc_count],
            is_once_node: (0..n)
                .map(|i| {
                    dag.node(CompileNodeId(i as u32))
                        .is_none_or(|nd| nd.kind.class() == NodeClass::Once)
                })
                .collect(),
            waiters: vec![Vec::new(); n],
            waiter_pairs: FastHashSet::default(),
            edge_set: FastHashSet::default(),
            edge_set_seeded: false,
            ready_pe_q: Vec::new(),
            ready_once_q: BinaryHeap::new(),
            ready_iter_q: BinaryHeap::new(),
            ready_scc_q: BinaryHeap::new(),
            check_executions: vec![0; n],
            pe_executions: vec![0; n],
            refused_cycles: Vec::new(),
            batches_run: 0,
            pe_batches_run: 0,
            check_batches_run: 0,
            max_parallel_batch_width: 0,
            iterable_sccs_solved: 0,
            dynamic_demands_added: 0,
            waiter_registrations: 0,
            waiter_wakeups: 0,
            promotions_to_pe: 0,
            work_steps: 0,
        };
        for i in 0..n {
            sched.maybe_enqueue(CompileNodeId(i as u32));
        }
        sched
    }

    /// Returns the settled [`NodeStatus`] slice indexed by `CompileNodeId.index()`.
    #[must_use]
    pub fn statuses(&self) -> &[NodeStatus] {
        &self.status
    }

    /// Returns the [`NodeStatus`] of `id`, if in bounds.
    #[must_use]
    pub fn status(&self, id: CompileNodeId) -> Option<&NodeStatus> {
        self.status.get(id.index())
    }

    /// Returns the canonical key for `id`, if in bounds.
    #[must_use]
    pub fn canonical_key(&self, id: CompileNodeId) -> Option<CanonicalNodeKey> {
        self.keys.get(id.index()).copied()
    }

    /// Extracts the next disjoint ready `Once` frontier batch (strictly
    /// prioritizing `ready_pe_q` ahead of `ready_check_q`).
    pub fn next_once_batch(
        &mut self,
        _dag: &CompileDag,
    ) -> Result<Option<DisjointOnceBatch>, StageError> {
        let Some(batch) = extract_disjoint_once_batch(
            &self.status,
            &self.pe_dirty_preds,
            &mut self.ready_pe_q,
            &mut self.ready_once_q,
            &mut self.ready_iter_q,
        ) else {
            return Ok(None);
        };
        self.tick(batch.items.len() as u64)?;
        Ok(Some(batch))
    }

    /// Commits a batch's outcomes strictly in ascending [`CanonicalNodeKey`]
    /// order (`outcomes.len() == batch.items.len()`).
    pub fn commit_once_batch(
        &mut self,
        dag: &mut CompileDag,
        batch: &DisjointOnceBatch,
        outcomes: Vec<InterleaveOutcome>,
        hooks: &mut impl DagSettleHooks,
    ) -> Result<(), StageError> {
        if outcomes.len() != batch.items.len() {
            return Err(StageError::InvalidZir(zed_zir::ZirError::ArityMismatch {
                region: zed_zir::RegionId(0),
                node: zed_zir::NodeId(0),
                expected: batch.items.len(),
                got: outcomes.len(),
            }));
        }
        self.batches_run = self.batches_run.saturating_add(1);
        if batch.is_pe_batch {
            self.pe_batches_run = self.pe_batches_run.saturating_add(1);
        } else {
            self.check_batches_run = self.check_batches_run.saturating_add(1);
        }
        self.max_parallel_batch_width = self.max_parallel_batch_width.max(batch.items.len());
        for (&item, outcome) in batch.items.iter().zip(outcomes) {
            self.apply_item_outcome(dag, item, outcome, hooks)?;
        }
        Ok(())
    }

    /// Advances one non-`Once` step (ready `Iterable` WTO SCC or Wait-SCC cycle
    /// refusal). Returns `false` once every node is settled.
    pub fn step_non_once(
        &mut self,
        dag: &CompileDag,
        hooks: &mut impl DagSettleHooks,
    ) -> Result<bool, StageError> {
        if let Some(Reverse((_, scc_idx))) = self.ready_scc_q.pop() {
            self.tick(1)?;
            self.step_iterable_scc(dag, scc_idx, hooks);
            return Ok(true);
        }
        self.handle_stalled_sccs(dag, hooks)
    }

    /// Snapshots final schedule metrics and canonical BLAKE3 digest.
    #[must_use]
    pub fn finish_metrics(&self) -> InterleaveScheduleMetrics {
        self.collect_metrics()
    }

    /// Runs the scheduler to global quiescence, executing disjoint ready `Once`
    /// batches through `runner`, merging strictly in canonical `(unit_id,
    /// def_id, node_id)` order, solving purely `Iterable` SCCs via WTO, and
    /// refusing Wait-SCC cycles deterministically without thread deadlock.
    pub fn run(
        &mut self,
        dag: &mut CompileDag,
        executor: &mut impl ParallelDagExecutor,
        runner: &impl ParallelConeRunner,
    ) -> Result<InterleaveScheduleMetrics, StageError> {
        loop {
            if let Some(batch) = self.next_once_batch(dag)? {
                let outcomes =
                    runner.run_batch(&batch.items, &|item| executor.eval_once(dag, *item));
                self.commit_once_batch(dag, &batch, outcomes, executor)?;
                continue;
            }
            if !self.step_non_once(dag, executor)? {
                break;
            }
        }
        Ok(self.finish_metrics())
    }

    pub(super) fn tick(&mut self, steps: u64) -> Result<(), StageError> {
        self.work_steps = self.work_steps.saturating_add(steps);
        if self.work_steps > self.limits.work_limit {
            return Err(StageError::WorkLimitExceeded {
                limit: self.limits.work_limit,
            });
        }
        Ok(())
    }

    fn apply_item_outcome(
        &mut self,
        dag: &mut CompileDag,
        item: ReadyConeItem,
        outcome: InterleaveOutcome,
        hooks: &mut impl DagSettleHooks,
    ) -> Result<(), StageError> {
        let id = item.node_id();
        let i = id.index();
        if self.status[i].is_settled()
            || (!item.is_pe && (self.is_pe_node[i] || self.status[i] != NodeStatus::InReadyCheck))
        {
            return Ok(());
        }
        match outcome {
            InterleaveOutcome::YieldDynamicDemand { demands } => {
                self.apply_dynamic_demand(dag, id, demands, hooks)
            }
            other => {
                if item.is_pe {
                    self.pe_executions[i] = self.pe_executions[i].saturating_add(1);
                } else {
                    self.check_executions[i] = self.check_executions[i].saturating_add(1);
                }
                self.commit_non_yield_outcome(dag, id, other, hooks);
                Ok(())
            }
        }
    }

    fn commit_non_yield_outcome(
        &mut self,
        dag: &CompileDag,
        id: CompileNodeId,
        outcome: InterleaveOutcome,
        hooks: &mut impl DagSettleHooks,
    ) {
        match outcome {
            InterleaveOutcome::SettledDynamic => {
                self.settle_node(dag, id, NodeStatus::FinalDynamic, hooks);
            }
            InterleaveOutcome::SettledStatic(v) => {
                self.settle_node(dag, id, NodeStatus::FinalStatic(v), hooks);
            }
            InterleaveOutcome::Residualized => {
                self.settle_node(dag, id, NodeStatus::Residualized, hooks);
            }
            InterleaveOutcome::PromoteToPe => {
                if self.is_pe_node[id.index()] {
                    self.settle_node(dag, id, NodeStatus::Residualized, hooks);
                } else {
                    self.promote_reverse_pe_cone(dag, id);
                }
            }
            InterleaveOutcome::PruneArms {
                guard_const,
                pruned,
            } => {
                self.prune_roots(dag, &pruned, hooks);
                let st = guard_const.map_or(NodeStatus::FinalDynamic, NodeStatus::FinalStatic);
                self.settle_node(dag, id, st, hooks);
            }
            InterleaveOutcome::Poisoned | InterleaveOutcome::YieldDynamicDemand { .. } => {
                self.poison_from(dag, id, hooks);
            }
        }
    }

    fn ensure_edge_set_seeded(&mut self, dag: &CompileDag) {
        if self.edge_set_seeded {
            return;
        }
        self.edge_set_seeded = true;
        for i in 0..dag.len() {
            let src = CompileNodeId(i as u32);
            for &(dst, kind) in dag.outgoing(src) {
                self.edge_set.insert((src, dst, edge_kind_tag(kind)));
            }
        }
    }

    fn apply_dynamic_demand(
        &mut self,
        dag: &mut CompileDag,
        requester: CompileNodeId,
        mut demands: Vec<DynamicDemandReq>,
        hooks: &mut impl DagSettleHooks,
    ) -> Result<(), StageError> {
        self.ensure_edge_set_seeded(dag);
        demands.sort_unstable_by_key(|d| {
            (d.target, edge_kind_tag(d.edge_kind), d.promote_target_to_pe)
        });
        demands.dedup();
        let req_idx = requester.index();
        self.status[req_idx] = NodeStatus::Pending;
        let mut added_unsettled = 0usize;
        let mut added_settled_edges = 0usize;
        for req in demands {
            self.tick(1)?;
            let ti = req.target.index();
            if ti >= dag.len() {
                self.poison_from(dag, requester, hooks);
                return Ok(());
            }
            if self.status[ti].is_settled() {
                if matches!(self.status[ti], NodeStatus::Refused | NodeStatus::Poisoned) {
                    self.poison_from(dag, requester, hooks);
                    return Ok(());
                }
                if self
                    .edge_set
                    .insert((req.target, requester, edge_kind_tag(req.edge_kind)))
                {
                    dag.add_edge(req.target, requester, req.edge_kind);
                    self.dynamic_demands_added = self.dynamic_demands_added.saturating_add(1);
                    added_settled_edges = added_settled_edges.saturating_add(1);
                }
                continue;
            }
            added_unsettled = added_unsettled.saturating_add(1);
            self.attach_demand_edge_and_waiter(dag, requester, req);
        }
        if added_unsettled == 0 {
            if added_settled_edges > 0 {
                self.maybe_enqueue(requester);
            } else {
                self.poison_from(dag, requester, hooks);
            }
        }
        Ok(())
    }

    fn attach_demand_edge_and_waiter(
        &mut self,
        dag: &mut CompileDag,
        requester: CompileNodeId,
        req: DynamicDemandReq,
    ) {
        let req_idx = requester.index();
        let ti = req.target.index();
        if self
            .edge_set
            .insert((req.target, requester, edge_kind_tag(req.edge_kind)))
        {
            dag.add_edge(req.target, requester, req.edge_kind);
            self.dynamic_demands_added = self.dynamic_demands_added.saturating_add(1);
            self.unresolved_deps[req_idx] = self.unresolved_deps[req_idx].saturating_add(1);
            if self.contam_propagated[ti] || self.is_pe_node[ti] {
                self.pe_dirty_preds[req_idx] = self.pe_dirty_preds[req_idx].saturating_add(1);
                self.propagate_contam_from(dag, requester);
            }
        }
        if self.waiter_pairs.insert((req.target, requester)) {
            self.waiters[ti].push(requester);
            self.waiter_registrations = self.waiter_registrations.saturating_add(1);
        }
        if req.promote_target_to_pe {
            self.promote_reverse_pe_cone(dag, req.target);
        }
    }
}

fn edge_kind_tag(kind: EdgeKind) -> u8 {
    match kind {
        EdgeKind::HardDep => 0,
        EdgeKind::PePrecondition => 1,
        EdgeKind::PeOutcome => 2,
        EdgeKind::DynamicDemand => 3,
    }
}
