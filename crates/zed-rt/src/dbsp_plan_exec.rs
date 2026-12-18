//! Long-lived multi-output DBSP plan handle ([`DbspPlanHandle`]) with epoch
//! staging and atomic two-phase prepare / commit / rollback (`ZedPL/zedc#7`).
//!
//! - [`DbspPlanHandle::stage`] accumulates signed input batches for the open
//!   epoch (unsealed batches are never evaluated or exposed).
//! - [`DbspPlanHandle::prepare`] evaluates every operator once, in topological
//!   order, against `O(1)` persistent snapshots (`AltNeu` old/new roots); work is
//!   `O(Σ |Δ| log n)` and nodes whose inputs are empty do no work at all.
//! - [`DbspPlanHandle::commit`] publishes one consolidated delta per output port
//!   (empty batches included) by **moving** staged roots — infallible and `O(nodes)`.
//! - Any operator failure, abort request, or explicit [`DbspPlanHandle::rollback`]
//!   discards every staged root and pending input, leaving committed state
//!   bit-identical to the last commit so the caller can retry.

#![forbid(unsafe_code)]

use crate::abi_dbsp_ops::{eval_zset_filter, eval_zset_map};
use crate::dbsp::DbspError;
use crate::dbsp_plan::{CompiledDbspPlan, InputPort, OutputPort, PlanNode, PlanOp};
use crate::dbsp_plan_ops::{
    Batch, NodeState, Staged, join_delta, node_init, stage_distinct, stage_reach, stage_ring,
};
use crate::zset::ZBatch;

/// Transaction phase of a [`DbspPlanHandle`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Open,
    Prepared,
}

/// Decision returned by a cooperative abort hook after each staged node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepControl {
    /// Keep evaluating the remaining nodes.
    Continue,
    /// Abort the step: roll everything back and fail with [`DbspError::StepAborted`].
    Abort,
}

/// Borrowed per-output deltas of the last prepared or committed step.
#[derive(Clone, Copy, Debug)]
pub struct StepOutputs<'a> {
    deltas: &'a [Batch],
    nodes: &'a [PlanNode],
    canonical: &'a [PlanNode],
}

impl<'a> StepOutputs<'a> {
    /// Returns the number of output ports.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Returns `true` iff the plan has no output ports.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Borrows the consolidated delta published on `port` (`None` if out of range).
    #[must_use]
    pub fn get(&self, port: OutputPort) -> Option<&'a Batch> {
        let node = self.nodes.get(port.index())?;
        let canon = self.canonical.get(node.index()).copied().unwrap_or(*node);
        self.deltas.get(canon.index())
    }

    /// Iterates output deltas in port order.
    pub fn iter(&self) -> impl Iterator<Item = &'a Batch> + 'a {
        let deltas = self.deltas;
        let canonical = self.canonical;
        self.nodes.iter().filter_map(move |n| {
            let canon = canonical.get(n.index()).copied().unwrap_or(*n);
            deltas.get(canon.index())
        })
    }
}

/// Comparable materialized copy of every committed operator state (diagnostics/tests).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlanStateSnapshot {
    /// Committed epoch counter.
    pub epoch: u64,
    /// Materialized traces, rings, edges, arrangements, and output integrals in node order.
    pub batches: Vec<Batch>,
    /// Nested-reach trace depths in node order.
    pub depths: Vec<usize>,
}

/// Instantiated, long-lived incremental plan with retained operator state.
pub struct DbspPlanHandle {
    plan: CompiledDbspPlan,
    nodes: Vec<NodeState>,
    arrangements: Vec<Option<Staged>>,
    integrals: Vec<Staged>,
    deltas: Vec<Batch>,
    pending: Vec<Batch>,
    phase: Phase,
    epoch: u64,
    has_rings: bool,
    deltas_dirty: bool,
    prepared_noop: bool,
}

impl CompiledDbspPlan {
    /// Instantiates fresh empty operator state for this plan.
    pub fn instantiate(&self) -> Result<DbspPlanHandle, DbspError> {
        let mut nodes = Vec::with_capacity(self.ops.len());
        for (i, op) in self.ops.iter().enumerate() {
            if self.canonical[i].index() == i {
                nodes.push(node_init(*op)?);
            } else {
                nodes.push(NodeState::Stateless);
            }
        }
        let has_rings = self.ops.iter().enumerate().any(|(i, op)| {
            self.canonical[i].index() == i
                && matches!(op, PlanOp::Delay { .. } | PlanOp::WaveWindow { .. })
        });
        let arrangements = self.arranged.iter().map(|&a| a.then(Staged::new)).collect();
        Ok(DbspPlanHandle {
            plan: self.clone(),
            nodes,
            arrangements,
            integrals: self.output_nodes.iter().map(|_| Staged::new()).collect(),
            deltas: vec![ZBatch::empty(); self.ops.len()],
            pending: vec![ZBatch::empty(); self.input_nodes.len()],
            phase: Phase::Open,
            epoch: 0,
            has_rings,
            deltas_dirty: false,
            prepared_noop: false,
        })
    }
}

const fn phase_err(reason: &'static str) -> DbspError {
    DbspError::PlanPhase { reason }
}

impl DbspPlanHandle {
    /// Borrows the immutable compiled plan.
    #[inline]
    #[must_use]
    pub const fn plan(&self) -> &CompiledDbspPlan {
        &self.plan
    }

    /// Returns the number of committed epochs.
    #[inline]
    #[must_use]
    pub const fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Returns `true` iff a prepared step awaits [`Self::commit`] or [`Self::rollback`].
    #[inline]
    #[must_use]
    pub fn is_prepared(&self) -> bool {
        self.phase == Phase::Prepared
    }

    /// Returns `true` iff some input batch is staged in the open epoch.
    #[must_use]
    pub fn has_pending(&self) -> bool {
        self.pending.iter().any(|p| !p.is_empty())
    }

    /// Accumulates one signed batch per input port into the open epoch (all-or-nothing).
    pub fn stage(&mut self, inputs: &[Batch]) -> Result<(), DbspError> {
        if self.phase == Phase::Prepared {
            return Err(phase_err("cannot stage inputs while a step is prepared"));
        }
        if inputs.len() != self.pending.len() {
            return Err(DbspError::InvalidPlan {
                reason: "input batch count must equal plan input port count",
            });
        }
        if inputs.iter().all(ZBatch::is_empty) {
            return Ok(());
        }
        let mut sums = Vec::new();
        for (i, delta) in inputs.iter().enumerate() {
            if !delta.is_empty() && !self.pending[i].is_empty() {
                sums.push((i, self.pending[i].add(delta)?));
            }
        }
        for (slot, delta) in self.pending.iter_mut().zip(inputs) {
            if !delta.is_empty() && slot.is_empty() {
                *slot = delta.clone();
            }
        }
        for (i, sum) in sums {
            self.pending[i] = sum;
        }
        Ok(())
    }

    /// Accumulates `delta` into a single input `port` of the open epoch.
    pub fn stage_port(&mut self, port: InputPort, delta: &Batch) -> Result<(), DbspError> {
        if self.phase == Phase::Prepared {
            return Err(phase_err("cannot stage inputs while a step is prepared"));
        }
        let slot = self
            .pending
            .get_mut(port.index())
            .ok_or(DbspError::InvalidPlan {
                reason: "input port out of range",
            })?;
        if !delta.is_empty() {
            if slot.is_empty() {
                slot.clone_from(delta);
            } else {
                *slot = slot.add(delta)?;
            }
        }
        Ok(())
    }

    /// Evaluates the open epoch; see [`Self::prepare_with`].
    pub fn prepare(&mut self) -> Result<StepOutputs<'_>, DbspError> {
        if self.phase == Phase::Prepared {
            return Err(phase_err(
                "step already prepared; commit or roll back first",
            ));
        }
        if !self.has_rings && !self.has_pending() {
            if self.deltas_dirty {
                for slot in &mut self.deltas {
                    if !slot.is_empty() {
                        *slot = ZBatch::empty();
                    }
                }
                self.deltas_dirty = false;
            }
            self.prepared_noop = true;
            self.phase = Phase::Prepared;
            return Ok(self.outputs());
        }
        self.prepare_with(&mut |_| StepControl::Continue)
    }

    /// Evaluates every node in topological order on staged snapshots, consulting
    /// `control` after each node. On any failure or [`StepControl::Abort`] the whole
    /// step rolls back and committed state is untouched.
    pub fn prepare_with(
        &mut self,
        control: &mut dyn FnMut(PlanNode) -> StepControl,
    ) -> Result<StepOutputs<'_>, DbspError> {
        if self.phase == Phase::Prepared {
            return Err(phase_err(
                "step already prepared; commit or roll back first",
            ));
        }
        for i in 0..self.nodes.len() {
            let node = PlanNode(u32::try_from(i).unwrap_or(u32::MAX));
            if let Err(err) = self.eval_node(i) {
                self.rollback();
                return Err(err);
            }
            if control(node) == StepControl::Abort {
                self.rollback();
                return Err(DbspError::StepAborted { node: i });
            }
        }
        if let Err(err) = self.stage_integrals() {
            self.rollback();
            return Err(err);
        }
        self.phase = Phase::Prepared;
        Ok(self.outputs())
    }

    /// Publishes the prepared step atomically (pure root moves) and seals the epoch.
    pub fn commit(&mut self) -> Result<StepOutputs<'_>, DbspError> {
        if self.phase != Phase::Prepared {
            return Err(phase_err("commit requires a successful prepare"));
        }
        if self.prepared_noop {
            self.prepared_noop = false;
            self.epoch = self.epoch.saturating_add(1);
            self.phase = Phase::Open;
            return Ok(self.outputs());
        }
        for node in &mut self.nodes {
            node.commit();
        }
        for arr in self.arrangements.iter_mut().flatten() {
            arr.commit();
        }
        for integral in &mut self.integrals {
            integral.commit();
        }
        self.epoch = self.epoch.saturating_add(1);
        self.phase = Phase::Open;
        Ok(self.outputs())
    }

    /// Discards every staged root, pending input, and scratch delta (infallible).
    pub fn rollback(&mut self) {
        if self.prepared_noop {
            self.prepared_noop = false;
            self.phase = Phase::Open;
            return;
        }
        for node in &mut self.nodes {
            node.rollback();
        }
        for arr in self.arrangements.iter_mut().flatten() {
            arr.staged = None;
        }
        for integral in &mut self.integrals {
            integral.staged = None;
        }
        for slot in self.pending.iter_mut().chain(self.deltas.iter_mut()) {
            *slot = ZBatch::empty();
        }
        self.deltas_dirty = false;
        self.phase = Phase::Open;
    }

    /// Stages `inputs`, prepares, and commits one epoch (atomic; empty batches allowed).
    pub fn step(&mut self, inputs: &[Batch]) -> Result<StepOutputs<'_>, DbspError> {
        self.stage(inputs)?;
        let _staged = self.prepare()?;
        self.commit()
    }

    /// Borrows the deltas of the last prepared or committed step.
    #[must_use]
    pub fn outputs(&self) -> StepOutputs<'_> {
        StepOutputs {
            deltas: &self.deltas,
            nodes: &self.plan.output_nodes,
            canonical: &self.plan.canonical,
        }
    }

    /// Materializes the committed integral `I(Δ)` of output `port`.
    #[must_use]
    pub fn output_snapshot(&self, port: OutputPort) -> Option<Batch> {
        Some(self.integrals.get(port.index())?.committed.to_batch())
    }

    fn stage_integrals(&mut self) -> Result<(), DbspError> {
        let Self {
            plan,
            integrals,
            deltas,
            ..
        } = self;
        for (integral, node) in integrals.iter_mut().zip(&plan.output_nodes) {
            let canon = plan.canonical[node.index()];
            integral.stage_integrate(&deltas[canon.index()])?;
        }
        Ok(())
    }

    fn eval_node(&mut self, i: usize) -> Result<(), DbspError> {
        let Self {
            plan,
            nodes,
            arrangements,
            deltas,
            pending,
            epoch,
            ..
        } = self;
        if plan.canonical[i].index() != i {
            return Ok(());
        }
        let cn = |n: PlanNode| plan.canonical[n.index()];
        let (prev, cur) = deltas.split_at_mut(i);
        let out = match plan.ops[i] {
            PlanOp::Input { port } => std::mem::take(&mut pending[port.index()]),
            PlanOp::Map { src, tag, param } => eval_zset_map(&prev[cn(src).index()], tag, param)?,
            PlanOp::Filter { src, tag, param } => {
                eval_zset_filter(&prev[cn(src).index()], tag, param)?
            }
            PlanOp::Add { lhs, rhs } => prev[cn(lhs).index()].add(&prev[cn(rhs).index()])?,
            PlanOp::Negate { src } => prev[cn(src).index()].negate()?,
            PlanOp::Join { left, right, proj } => {
                join_delta(arrangements, prev, cn(left), cn(right), proj)?
            }
            PlanOp::Distinct { src } => stage_distinct(&mut nodes[i], &prev[cn(src).index()])?,
            PlanOp::Delay { src, .. } => stage_ring(&mut nodes[i], &prev[cn(src).index()], false)?,
            PlanOp::WaveWindow { src, .. } => {
                stage_ring(&mut nodes[i], &prev[cn(src).index()], true)?
            }
            PlanOp::NestedReach { edges, seeds, .. } => stage_reach(
                &mut nodes[i],
                *epoch,
                &prev[cn(edges).index()],
                &prev[cn(seeds).index()],
            )?,
        };
        if !out.is_empty() {
            self.deltas_dirty = true;
            if let Some(arr) = &mut arrangements[i] {
                arr.stage_integrate(&out)?;
            }
        }
        cur[0] = out;
        Ok(())
    }

    /// Materializes every committed operator state for bit-identity comparison.
    #[must_use]
    pub fn snapshot_state(&self) -> PlanStateSnapshot {
        let mut batches = Vec::new();
        let mut depths = Vec::new();
        for node in &self.nodes {
            node.snapshot_into(&mut batches, &mut depths);
        }
        let arrs = self.arrangements.iter().flatten().chain(&self.integrals);
        batches.extend(arrs.map(|a| a.committed.to_batch()));
        PlanStateSnapshot {
            epoch: self.epoch,
            batches,
            depths,
        }
    }
}
