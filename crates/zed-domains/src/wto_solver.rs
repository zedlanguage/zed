//! Generic iterative Bourdoncle Weak Topological Ordering (WTO) fixpoint solver.
//!
//! Reuses `zed_ds::{DiGraph, NodeId, WtoElem, bourdoncle_wto, bourdoncle_wto_all}`
//! and runs Bourdoncle's canonical two-phase iteration strategy on an explicit
//! heap frame stack (`Vec<WtoFrame>`) with **zero empirical iteration budgets**:
//! - Phase 1 (Ascending): joins on first component-head entry and widens on
//!   subsequent growing revisits until post-fixpoint stability.
//! - Phase 2 (Descending): synchronous double-buffered narrowing rounds over
//!   each component against finite landmarks until exact fixpoint stability.

use zed_ds::{DiGraph, DsError, NodeId, WtoElem, bourdoncle_wto, bourdoncle_wto_all};
use zed_num::Int;

use crate::float_interval::{CanonFloat, FloatInterval};
use crate::interval::Interval;
use crate::product::ScalarDomain;

/// Abstract lattice interface required by [`solve_wto`] and [`solve_wto_all`].
pub trait WtoLattice: Clone + Eq {
    /// Bottom element (`⊥`).
    fn bottom() -> Self;
    /// Partial order check `self ⊑ other`.
    fn is_leq(&self, other: &Self) -> bool;
    /// Least upper bound `self ⊔ other`.
    fn join(&self, other: &Self) -> Self;
    /// Widening operator `self ∇ next` ensuring finite ascending chains.
    fn widen(&self, next: &Self) -> Self;
    /// Landmark-guided widening `self ∇_L next` using sorted ascending `landmarks`.
    /// Defaults to [`Self::widen`] for lattices without integer landmarks.
    fn widen_with(&self, next: &Self, _landmarks: &[Int]) -> Self {
        self.widen(next)
    }
    /// Descending finite-landmark narrowing operator `self Δ next` satisfying
    /// `(self ⊓ next) ⊑ (self Δ next) ⊑ self` with finite descending chains.
    fn narrow(&self, _next: &Self) -> Self {
        self.clone()
    }
}

impl WtoLattice for Interval {
    fn bottom() -> Self {
        Self::Empty
    }

    fn is_leq(&self, other: &Self) -> bool {
        self.is_subset_of(other)
    }

    fn join(&self, other: &Self) -> Self {
        Self::join(self, other)
    }

    fn widen(&self, next: &Self) -> Self {
        Self::widen(self, next)
    }

    fn widen_with(&self, next: &Self, landmarks: &[Int]) -> Self {
        Self::widen_with(self, next, landmarks)
    }

    fn narrow(&self, next: &Self) -> Self {
        Self::narrow(self, next)
    }
}

impl<F: CanonFloat> WtoLattice for FloatInterval<F> {
    fn bottom() -> Self {
        Self::empty()
    }

    fn is_leq(&self, other: &Self) -> bool {
        self.is_subset_of(*other)
    }

    fn join(&self, other: &Self) -> Self {
        Self::join(*self, *other)
    }

    fn widen(&self, next: &Self) -> Self {
        Self::widen(*self, *next)
    }

    fn narrow(&self, next: &Self) -> Self {
        Self::narrow(*self, *next)
    }
}

impl WtoLattice for ScalarDomain {
    fn bottom() -> Self {
        Self::Bottom
    }

    fn is_leq(&self, other: &Self) -> bool {
        self.is_subset_of(other)
    }

    fn join(&self, other: &Self) -> Self {
        Self::join(self, other)
    }

    fn widen(&self, next: &Self) -> Self {
        Self::widen(self, next)
    }

    fn narrow(&self, next: &Self) -> Self {
        Self::narrow(self, next)
    }
}

/// Canonical zero-budget configuration marker for [`solve_wto`] and [`solve_wto_all`].
///
/// Per `design/04-02` (§3.1, §4.1), WTO iteration uses no empirical iteration
/// caps or precision-altering budgets: Phase 1 widens at component heads on
/// revisit and Phase 2 narrows against finite landmarks to an exact fixpoint.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WtoConfig {
    _private: (),
}

/// Result returned by [`solve_wto`] and [`solve_wto_all`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WtoSolveReport<L> {
    /// Converged abstract state at every vertex `0..graph.node_count()`.
    pub states: Vec<L>,
    /// Total node evaluations performed.
    pub evaluations: u64,
    /// Number of widening applications performed at component heads.
    pub widenings: u64,
    /// Number of narrowing updates performed after ascending convergence.
    pub narrowings: u64,
}

/// Computes the canonical Bourdoncle WTO fixpoint over all vertices reachable from `entry`.
///
/// `transfer(node, &preds, &states)` computes the new abstract state for `node`
/// given its incoming predecessor list and the current state table.
pub fn solve_wto<L, F>(
    graph: &DiGraph,
    entry: NodeId,
    _config: WtoConfig,
    transfer: F,
) -> Result<WtoSolveReport<L>, DsError>
where
    L: WtoLattice,
    F: FnMut(NodeId, &[NodeId], &[L]) -> L,
{
    let wto = bourdoncle_wto(graph, entry)?;
    Ok(run_wto(graph, &wto, transfer))
}

/// Computes the canonical Bourdoncle WTO fixpoint over every vertex in `graph`.
pub fn solve_wto_all<L, F>(graph: &DiGraph, _config: WtoConfig, transfer: F) -> WtoSolveReport<L>
where
    L: WtoLattice,
    F: FnMut(NodeId, &[NodeId], &[L]) -> L,
{
    let wto = bourdoncle_wto_all(graph);
    run_wto(graph, &wto, transfer)
}

enum WtoFrame<'a> {
    Seq {
        elems: &'a [WtoElem],
        next_idx: usize,
    },
    Component {
        head: NodeId,
        body: &'a [WtoElem],
        revisited: bool,
        phase: ComponentPhase,
    },
}

enum ComponentPhase {
    AscendHead,
    AscendAfterBody,
    NarrowComponent,
}

struct WtoRunner<'a, L, F> {
    graph: &'a DiGraph,
    rev: DiGraph,
    states: Vec<L>,
    comp_stamp: Vec<u64>,
    queued_stamp: Vec<u64>,
    comp_gen: u64,
    round_gen: u64,
    evaluations: u64,
    widenings: u64,
    narrowings: u64,
    transfer: F,
    stack: Vec<WtoFrame<'a>>,
}

impl<'a, L: WtoLattice, F: FnMut(NodeId, &[NodeId], &[L]) -> L> WtoRunner<'a, L, F> {
    fn step_component(
        &mut self,
        head: NodeId,
        body: &'a [WtoElem],
        revisited: bool,
        phase: ComponentPhase,
    ) {
        match phase {
            ComponentPhase::AscendHead => self.step_ascend_head(head, body, revisited),
            ComponentPhase::AscendAfterBody => {
                self.stack.push(WtoFrame::Component {
                    head,
                    body,
                    revisited: true,
                    phase: ComponentPhase::AscendHead,
                });
            }
            ComponentPhase::NarrowComponent => self.step_narrow_component(head, body),
        }
    }

    fn step_ascend_head(&mut self, head: NodeId, body: &'a [WtoElem], revisited: bool) {
        let next = (self.transfer)(head, self.rev.successors(head), &self.states);
        self.evaluations += 1;
        let old = &self.states[head.index()];
        if revisited && next.is_leq(old) {
            self.stack.push(WtoFrame::Component {
                head,
                body,
                revisited: true,
                phase: ComponentPhase::NarrowComponent,
            });
            return;
        }
        let updated = if revisited {
            self.widenings += 1;
            old.widen(&next)
        } else {
            old.join(&next)
        };
        self.states[head.index()] = updated;
        self.stack.push(WtoFrame::Component {
            head,
            body,
            revisited: true,
            phase: ComponentPhase::AscendAfterBody,
        });
        self.stack.push(WtoFrame::Seq {
            elems: body,
            next_idx: 0,
        });
    }

    /// Runs synchronous double-buffered Phase-2 narrowing rounds over component
    /// `(head, body)` using a frontier of nodes whose inputs changed on the
    /// preceding round: every transfer evaluates against the unmodified
    /// start-of-round `&self.states` snapshot, all updates commit simultaneously,
    /// and total work stays `O(H · (|C| + |E_C|))` (avoiding `Θ(|C|^2)` on long
    /// single loops).
    fn step_narrow_component(&mut self, head: NodeId, body: &'a [WtoElem]) {
        let mut frontier = collect_component_nodes(head, body);
        self.comp_gen += 1;
        let comp_id = self.comp_gen;
        for &node in &frontier {
            self.comp_stamp[node.index()] = comp_id;
        }

        let mut updates: Vec<(NodeId, L)> = Vec::new();
        let mut next_frontier: Vec<NodeId> = Vec::new();
        loop {
            updates.clear();
            for &node in &frontier {
                let next = (self.transfer)(node, self.rev.successors(node), &self.states);
                self.evaluations += 1;
                let narrowed = self.states[node.index()].narrow(&next);
                if narrowed != self.states[node.index()] {
                    updates.push((node, narrowed));
                }
            }
            if updates.is_empty() {
                break;
            }
            self.round_gen += 1;
            let round_id = self.round_gen;
            next_frontier.clear();
            for (node, val) in updates.drain(..) {
                self.states[node.index()] = val;
                self.narrowings += 1;
                enqueue_in_component(
                    node,
                    comp_id,
                    round_id,
                    &self.comp_stamp,
                    &mut self.queued_stamp,
                    &mut next_frontier,
                );
                for &succ in self.graph.successors(node) {
                    enqueue_in_component(
                        succ,
                        comp_id,
                        round_id,
                        &self.comp_stamp,
                        &mut self.queued_stamp,
                        &mut next_frontier,
                    );
                }
            }
            std::mem::swap(&mut frontier, &mut next_frontier);
        }
    }
}

fn enqueue_in_component(
    node: NodeId,
    comp_id: u64,
    round_id: u64,
    comp_stamp: &[u64],
    queued_stamp: &mut [u64],
    next_frontier: &mut Vec<NodeId>,
) {
    let idx = node.index();
    if comp_stamp[idx] == comp_id && queued_stamp[idx] != round_id {
        queued_stamp[idx] = round_id;
        next_frontier.push(node);
    }
}

/// Iteratively collects all vertex ids in a WTO component `(head, body)` in
/// deterministic Bourdoncle order without recursion.
fn collect_component_nodes(head: NodeId, body: &[WtoElem]) -> Vec<NodeId> {
    let mut nodes = vec![head];
    let mut work: Vec<(&[WtoElem], usize)> = vec![(body, 0)];
    while let Some((slice, idx)) = work.pop() {
        if idx >= slice.len() {
            continue;
        }
        work.push((slice, idx + 1));
        match &slice[idx] {
            WtoElem::Vertex(v) => nodes.push(*v),
            WtoElem::Component {
                head: inner_head,
                body: inner_body,
            } => {
                nodes.push(*inner_head);
                work.push((inner_body, 0));
            }
        }
    }
    nodes
}

fn run_wto<L, F>(graph: &DiGraph, wto: &[WtoElem], transfer: F) -> WtoSolveReport<L>
where
    L: WtoLattice,
    F: FnMut(NodeId, &[NodeId], &[L]) -> L,
{
    let n = graph.node_count();
    let mut runner = WtoRunner {
        graph,
        rev: graph.reverse(),
        states: vec![L::bottom(); n],
        comp_stamp: vec![0; n],
        queued_stamp: vec![0; n],
        comp_gen: 0,
        round_gen: 0,
        evaluations: 0,
        widenings: 0,
        narrowings: 0,
        transfer,
        stack: vec![WtoFrame::Seq {
            elems: wto,
            next_idx: 0,
        }],
    };

    while let Some(frame) = runner.stack.pop() {
        match frame {
            WtoFrame::Seq { elems, next_idx } => {
                if next_idx >= elems.len() {
                    continue;
                }
                runner.stack.push(WtoFrame::Seq {
                    elems,
                    next_idx: next_idx + 1,
                });
                match &elems[next_idx] {
                    WtoElem::Vertex(v) => {
                        let next = (runner.transfer)(*v, runner.rev.successors(*v), &runner.states);
                        runner.states[v.index()] = next;
                        runner.evaluations += 1;
                    }
                    WtoElem::Component { head, body } => {
                        runner.stack.push(WtoFrame::Component {
                            head: *head,
                            body,
                            revisited: false,
                            phase: ComponentPhase::AscendHead,
                        });
                    }
                }
            }
            WtoFrame::Component {
                head,
                body,
                revisited,
                phase,
            } => runner.step_component(head, body, revisited, phase),
        }
    }

    WtoSolveReport {
        states: runner.states,
        evaluations: runner.evaluations,
        widenings: runner.widenings,
        narrowings: runner.narrowings,
    }
}
