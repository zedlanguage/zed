//! Generic iterative Bourdoncle Weak Topological Ordering (WTO) fixpoint solver.
//!
//! Reuses `zed_ds::{DiGraph, NodeId, WtoElem, bourdoncle_wto, bourdoncle_wto_all}`
//! and runs Bourdoncle's canonical two-phase iteration strategy on an explicit
//! heap frame stack (`Vec<WtoFrame>`) with **zero empirical iteration budgets**:
//! - Phase 1 (Ascending): joins during initial entry and any configured
//!   unrolling delay (`widen_delay`), then invokes landmark-guided widening
//!   [`WtoLattice::widen_with`] at component heads until post-fixpoint stability.
//! - Phase 2 (Descending): synchronous double-buffered narrowing rounds over
//!   each component against finite landmarks until exact fixpoint stability.

use std::marker::PhantomData;

use zed_ds::{DiGraph, DsError, NodeId, WtoElem, bourdoncle_wto, bourdoncle_wto_all};
use zed_num::Int;

pub use crate::wto_lattice::{WtoConfig, WtoCtxLattice, WtoLattice, WtoSolveReport};

/// Computes the canonical Bourdoncle WTO fixpoint over all vertices reachable from `entry`.
///
/// `transfer(node, &preds, &states)` computes the new abstract state for `node`
/// given its incoming predecessor list and the current state table.
pub fn solve_wto<L, F>(
    graph: &DiGraph,
    entry: NodeId,
    config: WtoConfig,
    mut transfer: F,
) -> Result<WtoSolveReport<L>, DsError>
where
    L: WtoLattice,
    F: FnMut(NodeId, &[NodeId], &[L]) -> L,
{
    let wto = bourdoncle_wto(graph, entry)?;
    let mut unit = ();
    Ok(run_wto_engine::<L, (), PlainOps<L>, _>(
        graph,
        &wto,
        &mut unit,
        &config,
        |node, preds, states, ()| transfer(node, preds, states),
    ))
}

/// Computes the canonical Bourdoncle WTO fixpoint over every vertex in `graph`.
pub fn solve_wto_all<L, F>(graph: &DiGraph, config: WtoConfig, mut transfer: F) -> WtoSolveReport<L>
where
    L: WtoLattice,
    F: FnMut(NodeId, &[NodeId], &[L]) -> L,
{
    let wto = bourdoncle_wto_all(graph);
    let mut unit = ();
    run_wto_engine::<L, (), PlainOps<L>, _>(
        graph,
        &wto,
        &mut unit,
        &config,
        |node, preds, states, ()| transfer(node, preds, states),
    )
}

/// Computes the canonical Bourdoncle WTO fixpoint over all vertices reachable
/// from `entry` for a context-backed [`WtoCtxLattice`].
pub fn solve_wto_with_ctx<L, Ctx, F>(
    graph: &DiGraph,
    entry: NodeId,
    ctx: &mut Ctx,
    config: &WtoConfig,
    transfer: F,
) -> Result<WtoSolveReport<L>, DsError>
where
    L: WtoCtxLattice<Ctx>,
    F: FnMut(NodeId, &[NodeId], &[L], &mut Ctx) -> L,
{
    let wto = bourdoncle_wto(graph, entry)?;
    Ok(run_wto_engine::<L, Ctx, CtxOps<L>, _>(
        graph, &wto, ctx, config, transfer,
    ))
}

/// Computes the canonical Bourdoncle WTO fixpoint over every vertex in `graph`
/// for a context-backed [`WtoCtxLattice`].
pub fn solve_wto_all_with_ctx<L, Ctx, F>(
    graph: &DiGraph,
    ctx: &mut Ctx,
    config: &WtoConfig,
    transfer: F,
) -> WtoSolveReport<L>
where
    L: WtoCtxLattice<Ctx>,
    F: FnMut(NodeId, &[NodeId], &[L], &mut Ctx) -> L,
{
    let wto = bourdoncle_wto_all(graph);
    run_wto_engine::<L, Ctx, CtxOps<L>, _>(graph, &wto, ctx, config, transfer)
}

/// Runs the canonical Bourdoncle WTO fixpoint over a caller-precomputed `wto`
/// decomposition for `graph`, avoiding redundant WTO construction.
pub fn solve_precomputed_wto_with_ctx<L, Ctx, F>(
    graph: &DiGraph,
    wto: &[WtoElem],
    ctx: &mut Ctx,
    config: &WtoConfig,
    transfer: F,
) -> WtoSolveReport<L>
where
    L: WtoCtxLattice<Ctx>,
    F: FnMut(NodeId, &[NodeId], &[L], &mut Ctx) -> L,
{
    run_wto_engine::<L, Ctx, CtxOps<L>, _>(graph, wto, ctx, config, transfer)
}

trait LatticeOps<L, Ctx> {
    fn bottom(ctx: &mut Ctx) -> L;
    fn is_leq(a: &L, b: &L, ctx: &mut Ctx) -> bool;
    fn join(a: &L, b: &L, ctx: &mut Ctx) -> L;
    fn widen_with(a: &L, b: &L, landmarks: &[Int], round: usize, ctx: &mut Ctx) -> L;
    fn narrow(a: &L, b: &L, ctx: &mut Ctx) -> L;
    fn on_update(node: NodeId, val: &L, ctx: &mut Ctx);
}

struct PlainOps<L>(PhantomData<L>);

impl<L: WtoLattice> LatticeOps<L, ()> for PlainOps<L> {
    fn bottom((): &mut ()) -> L {
        L::bottom()
    }

    fn is_leq(a: &L, b: &L, (): &mut ()) -> bool {
        a.is_leq(b)
    }

    fn join(a: &L, b: &L, (): &mut ()) -> L {
        a.join(b)
    }

    fn widen_with(a: &L, b: &L, landmarks: &[Int], _round: usize, (): &mut ()) -> L {
        a.widen_with(b, landmarks)
    }

    fn narrow(a: &L, b: &L, (): &mut ()) -> L {
        a.narrow(b)
    }

    fn on_update(_node: NodeId, _val: &L, (): &mut ()) {}
}

struct CtxOps<L>(PhantomData<L>);

impl<L: WtoCtxLattice<Ctx>, Ctx> LatticeOps<L, Ctx> for CtxOps<L> {
    fn bottom(ctx: &mut Ctx) -> L {
        L::bottom(ctx)
    }

    fn is_leq(a: &L, b: &L, ctx: &mut Ctx) -> bool {
        a.is_leq(b, ctx)
    }

    fn join(a: &L, b: &L, ctx: &mut Ctx) -> L {
        a.join(b, ctx)
    }

    fn widen_with(a: &L, b: &L, landmarks: &[Int], round: usize, ctx: &mut Ctx) -> L {
        a.widen_with(b, landmarks, round, ctx)
    }

    fn narrow(a: &L, b: &L, ctx: &mut Ctx) -> L {
        a.narrow(b, ctx)
    }

    fn on_update(node: NodeId, val: &L, ctx: &mut Ctx) {
        L::on_update(node, val, ctx);
    }
}

enum WtoFrame<'a> {
    Seq {
        elems: &'a [WtoElem],
        next_idx: usize,
    },
    Component {
        head: NodeId,
        body: &'a [WtoElem],
        revisits: usize,
        phase: ComponentPhase,
    },
}

enum ComponentPhase {
    AscendHead,
    AscendAfterBody,
    NarrowComponent,
}

struct WtoRunner<'a, 'c, L, Ctx, Ops, F> {
    graph: &'a DiGraph,
    rev: DiGraph,
    ctx: &'c mut Ctx,
    config: &'a WtoConfig,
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
    _ops: PhantomData<Ops>,
}

impl<'a, L, Ctx, Ops, F> WtoRunner<'a, '_, L, Ctx, Ops, F>
where
    L: Clone + Eq,
    Ops: LatticeOps<L, Ctx>,
    F: FnMut(NodeId, &[NodeId], &[L], &mut Ctx) -> L,
{
    fn step_component(
        &mut self,
        head: NodeId,
        body: &'a [WtoElem],
        revisits: usize,
        phase: ComponentPhase,
    ) {
        match phase {
            ComponentPhase::AscendHead => self.step_ascend_head(head, body, revisits),
            ComponentPhase::AscendAfterBody => {
                self.stack.push(WtoFrame::Component {
                    head,
                    body,
                    revisits,
                    phase: ComponentPhase::AscendHead,
                });
            }
            ComponentPhase::NarrowComponent => self.step_narrow_component(head, body),
        }
    }

    fn step_ascend_head(&mut self, head: NodeId, body: &'a [WtoElem], revisits: usize) {
        let next = (self.transfer)(head, self.rev.successors(head), &self.states, self.ctx);
        self.evaluations += 1;
        let old = &self.states[head.index()];
        if revisits > 0 && Ops::is_leq(&next, old, self.ctx) {
            if self.config.narrowing {
                self.stack.push(WtoFrame::Component {
                    head,
                    body,
                    revisits,
                    phase: ComponentPhase::NarrowComponent,
                });
            }
            return;
        }
        let updated = if revisits > self.config.widen_delay {
            self.widenings += 1;
            let widen_round = revisits - self.config.widen_delay - 1;
            Ops::widen_with(old, &next, &self.config.landmarks, widen_round, self.ctx)
        } else {
            Ops::join(old, &next, self.ctx)
        };
        let changed = updated != *old;
        self.states[head.index()] = updated;
        if changed {
            Ops::on_update(head, &self.states[head.index()], self.ctx);
        }
        self.stack.push(WtoFrame::Component {
            head,
            body,
            revisits: revisits + 1,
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
    /// and total work stays `O(H · (|C| + |E_C|))`.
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
                let next = (self.transfer)(node, self.rev.successors(node), &self.states, self.ctx);
                self.evaluations += 1;
                let narrowed = Ops::narrow(&self.states[node.index()], &next, self.ctx);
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
                Ops::on_update(node, &self.states[node.index()], self.ctx);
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

fn run_wto_engine<L, Ctx, Ops, F>(
    graph: &DiGraph,
    wto: &[WtoElem],
    ctx: &mut Ctx,
    config: &WtoConfig,
    transfer: F,
) -> WtoSolveReport<L>
where
    L: Clone + Eq,
    Ops: LatticeOps<L, Ctx>,
    F: FnMut(NodeId, &[NodeId], &[L], &mut Ctx) -> L,
{
    let n = graph.node_count();
    let bot = Ops::bottom(ctx);
    let mut runner = WtoRunner::<L, Ctx, Ops, F> {
        graph,
        rev: graph.reverse(),
        ctx,
        config,
        states: vec![bot; n],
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
        _ops: PhantomData,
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
                        let next = (runner.transfer)(
                            *v,
                            runner.rev.successors(*v),
                            &runner.states,
                            runner.ctx,
                        );
                        let changed = next != runner.states[v.index()];
                        runner.states[v.index()] = next;
                        if changed {
                            Ops::on_update(*v, &runner.states[v.index()], runner.ctx);
                        }
                        runner.evaluations += 1;
                    }
                    WtoElem::Component { head, body } => {
                        runner.stack.push(WtoFrame::Component {
                            head: *head,
                            body,
                            revisits: 0,
                            phase: ComponentPhase::AscendHead,
                        });
                    }
                }
            }
            WtoFrame::Component {
                head,
                body,
                revisits,
                phase,
            } => runner.step_component(head, body, revisits, phase),
        }
    }

    WtoSolveReport {
        states: runner.states,
        evaluations: runner.evaluations,
        widenings: runner.widenings,
        narrowings: runner.narrowings,
    }
}
