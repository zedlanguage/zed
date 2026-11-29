//! Generic iterative Bourdoncle Weak Topological Ordering (WTO) fixpoint solver.
//!
//! Reuses `zed_ds::{DiGraph, NodeId, WtoElem, bourdoncle_wto, bourdoncle_wto_all}`
//! and runs Bourdoncle's recursive iteration strategy using an explicit heap
//! frame stack (`Vec<WtoFrame>`) so deeply nested loops never overflow the call
//! stack.

use zed_ds::{DiGraph, DsError, NodeId, WtoElem, bourdoncle_wto, bourdoncle_wto_all};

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
    /// Optional descending narrowing operator `self Δ next`.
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

/// Configuration for [`solve_wto`] and [`solve_wto_all`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WtoConfig {
    /// Number of ascending iterations at a loop head before applying `widen`.
    pub widen_after: u32,
    /// Number of descending narrowing passes over each loop component after stabilization.
    pub narrow_rounds: u32,
}

impl Default for WtoConfig {
    fn default() -> Self {
        Self {
            widen_after: 1,
            narrow_rounds: 1,
        }
    }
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

/// Computes the Bourdoncle WTO fixpoint over all vertices reachable from `entry`.
///
/// `transfer(node, &preds, &states)` computes the new abstract state for `node`
/// given its incoming predecessor list and the current state table.
pub fn solve_wto<L, F>(
    graph: &DiGraph,
    entry: NodeId,
    config: WtoConfig,
    transfer: F,
) -> Result<WtoSolveReport<L>, DsError>
where
    L: WtoLattice,
    F: FnMut(NodeId, &[NodeId], &[L]) -> L,
{
    let wto = bourdoncle_wto(graph, entry)?;
    Ok(run_wto(graph, &wto, config, transfer))
}

/// Computes the Bourdoncle WTO fixpoint over every vertex in `graph`.
pub fn solve_wto_all<L, F>(graph: &DiGraph, config: WtoConfig, transfer: F) -> WtoSolveReport<L>
where
    L: WtoLattice,
    F: FnMut(NodeId, &[NodeId], &[L]) -> L,
{
    let wto = bourdoncle_wto_all(graph);
    run_wto(graph, &wto, config, transfer)
}

enum WtoFrame<'a> {
    Seq {
        elems: &'a [WtoElem],
        next_idx: usize,
    },
    Component {
        head: NodeId,
        body: &'a [WtoElem],
        iter: u32,
        phase: ComponentPhase,
    },
}

enum ComponentPhase {
    AscendHead,
    AscendAfterBody,
    NarrowHead { remaining: u32 },
    NarrowAfterBody { remaining: u32 },
}

struct WtoRunner<'a, L, F> {
    rev: DiGraph,
    config: WtoConfig,
    states: Vec<L>,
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
        iter: u32,
        phase: ComponentPhase,
    ) {
        match phase {
            ComponentPhase::AscendHead => self.step_ascend_head(head, body, iter),
            ComponentPhase::AscendAfterBody => {
                self.stack.push(WtoFrame::Component {
                    head,
                    body,
                    iter,
                    phase: ComponentPhase::AscendHead,
                });
            }
            ComponentPhase::NarrowHead { remaining } => {
                self.step_narrow_head(head, body, iter, remaining);
            }
            ComponentPhase::NarrowAfterBody { remaining } => {
                if remaining > 0 {
                    self.stack.push(WtoFrame::Component {
                        head,
                        body,
                        iter,
                        phase: ComponentPhase::NarrowHead { remaining },
                    });
                }
            }
        }
    }

    fn step_ascend_head(&mut self, head: NodeId, body: &'a [WtoElem], iter: u32) {
        let next = (self.transfer)(head, self.rev.successors(head), &self.states);
        self.evaluations += 1;
        let old = &self.states[head.index()];
        let updated = if iter > 0 && iter >= self.config.widen_after {
            self.widenings += 1;
            old.widen(&next)
        } else {
            old.join(&next)
        };
        let stable = iter > 0 && updated.is_leq(old);
        self.states[head.index()] = updated;
        if stable {
            if self.config.narrow_rounds > 0 {
                self.stack.push(WtoFrame::Component {
                    head,
                    body,
                    iter,
                    phase: ComponentPhase::NarrowHead {
                        remaining: self.config.narrow_rounds,
                    },
                });
            }
        } else {
            self.stack.push(WtoFrame::Component {
                head,
                body,
                iter: iter.saturating_add(1),
                phase: ComponentPhase::AscendAfterBody,
            });
            self.stack.push(WtoFrame::Seq {
                elems: body,
                next_idx: 0,
            });
        }
    }

    fn step_narrow_head(&mut self, head: NodeId, body: &'a [WtoElem], iter: u32, remaining: u32) {
        let next = (self.transfer)(head, self.rev.successors(head), &self.states);
        self.evaluations += 1;
        let narrowed = self.states[head.index()].narrow(&next);
        let changed = narrowed != self.states[head.index()];
        self.states[head.index()] = narrowed;
        if changed {
            self.narrowings += 1;
            self.stack.push(WtoFrame::Component {
                head,
                body,
                iter,
                phase: ComponentPhase::NarrowAfterBody {
                    remaining: remaining - 1,
                },
            });
            self.stack.push(WtoFrame::Seq {
                elems: body,
                next_idx: 0,
            });
        }
    }
}

fn run_wto<L, F>(
    graph: &DiGraph,
    wto: &[WtoElem],
    config: WtoConfig,
    transfer: F,
) -> WtoSolveReport<L>
where
    L: WtoLattice,
    F: FnMut(NodeId, &[NodeId], &[L]) -> L,
{
    let mut runner = WtoRunner {
        rev: graph.reverse(),
        config,
        states: vec![L::bottom(); graph.node_count()],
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
                            iter: 0,
                            phase: ComponentPhase::AscendHead,
                        });
                    }
                }
            }
            WtoFrame::Component {
                head,
                body,
                iter,
                phase,
            } => runner.step_component(head, body, iter, phase),
        }
    }

    WtoSolveReport {
        states: runner.states,
        evaluations: runner.evaluations,
        widenings: runner.widenings,
        narrowings: runner.narrowings,
    }
}
