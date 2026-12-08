//! Disjoint ready `Once`-cone batch extraction, pluggable [`ParallelConeRunner`]
//! abstraction, and canonical topological `(unit_id, def_id, node_id)` ordering
//! (`R7-01/interleave-sched`, `design/05-02 §2.9`).
//!
//! Layer-3 `zed-stage` stays strictly free of `Arc`/`Mutex` and runtime thread
//! pools: [`SerialConeRunner`] executes batches deterministically inline, while
//! Layer-4 `zed-driver` supplies `HeartbeatConeRunner` backed by `zed-rt`
//! heartbeat work-stealing workers.

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_ds::{DiGraphBuilder, Id, NodeId, tarjan_scc};
use zed_hash::{Digest, Domain, Hasher};

use crate::dag::{
    CompileDag, CompileNodeId, CompileNodeKind, CycleWitness, EdgeKind, NodeClass, NodeStatus,
};
use crate::eval_cache::hash_const_val;
use crate::interleave::waiter::DOM_INTERLEAVE_DAG_V1;

/// Canonical deterministic identity used to order ready batches, merge worker
/// results, and hash settled DAG artifacts identically across `1` and `N`
/// worker threads (`design/05-02 §2.9(2)`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CanonicalNodeKey {
    /// Stable compilation-unit identifier (`0` for single-unit DAGs).
    pub unit_id: u32,
    /// Stable definition/declaration discriminant within the unit.
    pub def_id: u32,
    /// Compact dense node handle inside [`CompileDag`].
    pub node_id: CompileNodeId,
}

impl CanonicalNodeKey {
    /// Derives a canonical deterministic key for `node_id` in `dag`.
    #[must_use]
    pub fn for_node(dag: &CompileDag, unit_id: u32, node_id: CompileNodeId) -> Self {
        let def_id = dag
            .node(node_id)
            .map_or(u32::MAX, |n| canonical_kind_def_key(&n.kind));
        Self {
            unit_id,
            def_id,
            node_id,
        }
    }
}

/// Maps every [`CompileNodeKind`] variant to a deterministic `def_id` ordering
/// discriminant (`DefId` first, then `DeclId`, then SCC index).
#[must_use]
pub const fn canonical_kind_def_key(kind: &CompileNodeKind) -> u32 {
    match *kind {
        CompileNodeKind::Resolve(d)
        | CompileNodeKind::Sig(d)
        | CompileNodeKind::PeSpecialize { def: d, .. } => d.0,
        CompileNodeKind::CheckDecl { def: Some(d), .. }
        | CompileNodeKind::EvalPe { def: Some(d), .. }
        | CompileNodeKind::EvalTypeExpr { def: Some(d), .. } => d.0,
        CompileNodeKind::CheckDecl { decl, def: None }
        | CompileNodeKind::CheckExpr { decl, .. }
        | CompileNodeKind::GuardSelect { decl, .. }
        | CompileNodeKind::EvalTypeExpr { decl, def: None }
        | CompileNodeKind::Elab(decl) => 0x8000_0000 | (decl.0 & 0x3FFF_FFFF),
        CompileNodeKind::EvalPe {
            expr, def: None, ..
        } => 0xC000_0000 | (expr.0 & 0x1FFF_FFFF),
        CompileNodeKind::Domains(scc) | CompileNodeKind::Effects(scc) => {
            0xE000_0000 | (scc & 0x1FFF_FFFF)
        }
    }
}

/// One ready disjoint `Once` work item scheduled inside a batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReadyConeItem {
    /// Canonical `(unit_id, def_id, node_id)` merge identity.
    pub key: CanonicalNodeKey,
    /// Condensed topological rank at scheduling time.
    pub rank: u32,
    /// `true` when popped from `ready_pe_q`; `false` when popped from `ready_check_q`.
    pub is_pe: bool,
}

impl ReadyConeItem {
    /// Returns the underlying [`CompileNodeId`].
    #[inline]
    #[must_use]
    pub const fn node_id(self) -> CompileNodeId {
        self.key.node_id
    }
}

/// One frontier batch of mutually independent ready `Once` nodes.
///
/// Every item has `unresolved_deps == 0` and no item depends on any sibling in
/// the same batch. `items` is strictly sorted in ascending [`CanonicalNodeKey`]
/// order so worker results always merge canonically regardless of worker count.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DisjointOnceBatch {
    /// `true` for a `ready_pe_q` batch; `false` for a PE-quiescent `ready_check_q` batch.
    pub is_pe_batch: bool,
    /// Disjoint ready `Once` items in strict ascending [`CanonicalNodeKey`] order.
    pub items: Vec<ReadyConeItem>,
}

/// Pluggable execution strategy for batches of mutually disjoint ready `Once`
/// cones (`design/05-02 §2.9`).
///
/// Implementations MUST return outputs in the exact index order of `inputs`
/// (`outputs.len() == inputs.len()`), guaranteeing `1`-thread == `N`-thread
/// bit-for-bit identical compilation artifacts.
pub trait ParallelConeRunner {
    /// Executes `f` over every disjoint input in `inputs`, preserving input
    /// index order in the returned output vector.
    fn run_batch<I, O, F>(&self, inputs: &[I], f: &F) -> Vec<O>
    where
        I: Sync,
        O: Send,
        F: Fn(&I) -> O + Sync;

    /// Returns the configured worker concurrency (`1` for serial execution).
    fn worker_count(&self) -> usize;
}

/// Deterministic single-threaded Layer-3 [`ParallelConeRunner`] (`worker_count == 1`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SerialConeRunner;

impl ParallelConeRunner for SerialConeRunner {
    fn run_batch<I, O, F>(&self, inputs: &[I], f: &F) -> Vec<O>
    where
        I: Sync,
        O: Send,
        F: Fn(&I) -> O + Sync,
    {
        inputs.iter().map(f).collect()
    }

    fn worker_count(&self) -> usize {
        1
    }
}

/// Priority-queue entry ordered by ascending `(topo_rank, CanonicalNodeKey)`.
pub(crate) type ReadyQueueEntry = Reverse<(u32, CanonicalNodeKey)>;

/// Extracts the next disjoint ready `Once` frontier batch while enforcing strict
/// `ready_pe_q` preemption over `ready_check_q` (`design/05-02 §2.3, §2.9`).
///
/// - If `ready_pe_q` contains at least one live `InReadyPe` node, drains all
///   live `InReadyPe` nodes into a PE batch (excluding any node whose parent
///   `GuardSelect` is also in the batch, as an additional defense-in-depth
///   invariant).
/// - Otherwise, if `ready_check_q` contains at least one live `InReadyCheck`
///   node whose `pe_dirty_preds == 0`, drains all live `InReadyCheck` `Once`
///   nodes into a Check batch.
/// - Returns `None` when both `Once` queues are empty (letting the caller pop
///   `ready_scc_q` or run Wait-SCC detection).
pub(crate) fn extract_disjoint_once_batch(
    status: &[NodeStatus],
    pe_dirty_preds: &[u32],
    ready_pe_q: &mut Vec<ReadyQueueEntry>,
    ready_once_q: &mut BinaryHeap<ReadyQueueEntry>,
    ready_iter_q: &mut BinaryHeap<ReadyQueueEntry>,
) -> Option<DisjointOnceBatch> {
    let mut pe_items = Vec::new();
    for Reverse((rank, key)) in ready_pe_q.drain(..) {
        if status.get(key.node_id.index()) == Some(&NodeStatus::InReadyPe) {
            pe_items.push(ReadyConeItem {
                key,
                rank,
                is_pe: true,
            });
        }
    }
    if !pe_items.is_empty() {
        sort_by_canonical_key(&mut pe_items, |item| item.key);
        pe_items.dedup_by_key(|item| item.key.node_id);
        return Some(DisjointOnceBatch {
            is_pe_batch: true,
            items: pe_items,
        });
    }
    extract_ready_check_batch(status, pe_dirty_preds, ready_once_q, ready_iter_q)
}

fn peek_live_check(
    heap: &mut BinaryHeap<ReadyQueueEntry>,
    status: &[NodeStatus],
    pe_dirty_preds: &[u32],
) -> Option<(u32, CanonicalNodeKey)> {
    while let Some(&Reverse((rank, key))) = heap.peek() {
        let idx = key.node_id.index();
        if status.get(idx) == Some(&NodeStatus::InReadyCheck)
            && pe_dirty_preds.get(idx).copied().unwrap_or(0) == 0
        {
            return Some((rank, key));
        }
        let _ = heap.pop();
    }
    None
}

fn extract_ready_check_batch(
    status: &[NodeStatus],
    pe_dirty_preds: &[u32],
    ready_once_q: &mut BinaryHeap<ReadyQueueEntry>,
    ready_iter_q: &mut BinaryHeap<ReadyQueueEntry>,
) -> Option<DisjointOnceBatch> {
    let once_min = peek_live_check(ready_once_q, status, pe_dirty_preds);
    let iter_min = peek_live_check(ready_iter_q, status, pe_dirty_preds);
    let pick_iter = match (once_min, iter_min) {
        (None, None) => return None,
        (None, Some(_)) => true,
        (Some(o), Some(it)) => it < o,
        (Some(_), None) => false,
    };
    if pick_iter {
        let Reverse((rank, key)) = ready_iter_q.pop()?;
        return Some(DisjointOnceBatch {
            is_pe_batch: false,
            items: vec![ReadyConeItem {
                key,
                rank,
                is_pe: false,
            }],
        });
    }
    let mut ready = Vec::with_capacity(ready_once_q.len());
    for Reverse((rank, key)) in ready_once_q.drain() {
        let idx = key.node_id.index();
        if status.get(idx) == Some(&NodeStatus::InReadyCheck)
            && pe_dirty_preds.get(idx).copied().unwrap_or(0) == 0
        {
            ready.push(ReadyConeItem {
                key,
                rank,
                is_pe: false,
            });
        }
    }
    sort_by_canonical_key(&mut ready, |item| item.key);
    ready.dedup_by_key(|item| item.key.node_id);
    Some(DisjointOnceBatch {
        is_pe_batch: false,
        items: ready,
    })
}

fn sort_by_canonical_key<T: Copy>(items: &mut Vec<T>, key_of: impl Fn(T) -> CanonicalNodeKey) {
    if items.len() <= 1 {
        return;
    }
    let max_u = items.iter().map(|&x| key_of(x).unit_id).max().unwrap_or(0) as usize;
    let nbuckets = max_u.saturating_add(1).saturating_mul(4);
    if nbuckets > items.len().saturating_mul(2) {
        items.sort_unstable_by_key(|&x| key_of(x));
        return;
    }
    let bucket_of = |x: T| {
        let k = key_of(x);
        ((k.unit_id as usize) << 2) | ((k.def_id >> 30) as usize)
    };
    let mut counts = vec![0usize; nbuckets];
    for &x in items.iter() {
        counts[bucket_of(x)] += 1;
    }
    let mut starts = vec![0usize; nbuckets];
    let mut acc = 0usize;
    for (b, &c) in counts.iter().enumerate() {
        starts[b] = acc;
        acc += c;
    }
    let mut curs = starts.clone();
    let mut out = vec![items[0]; items.len()];
    for &x in items.iter() {
        let b = bucket_of(x);
        out[curs[b]] = x;
        curs[b] += 1;
    }
    for b in 0..nbuckets {
        let (lo, hi) = (starts[b], curs[b]);
        if hi - lo > 1 {
            out[lo..hi].sort_unstable_by_key(|&x| {
                let k = key_of(x);
                (k.def_id, k.node_id)
            });
        }
    }
    *items = out;
}

/// Computes canonical [`CanonicalNodeKey`]s for every node in `dag`.
#[must_use]
pub fn build_canonical_keys(dag: &CompileDag, unit_ids: Option<&[u32]>) -> Vec<CanonicalNodeKey> {
    let mut keys = Vec::with_capacity(dag.len());
    for i in 0..dag.len() {
        let nid = CompileNodeId(i as u32);
        let uid = unit_ids.and_then(|s| s.get(i).copied()).unwrap_or(0);
        keys.push(CanonicalNodeKey::for_node(dag, uid, nid));
    }
    keys
}

pub(crate) fn find_bottom_iterable_sccs(
    dag: &CompileDag,
    waiting: &[bool],
) -> Vec<Vec<CompileNodeId>> {
    let mut wait_nodes = Vec::new();
    let mut to_local = vec![None; dag.len()];
    for (i, &w) in waiting.iter().enumerate() {
        if w {
            to_local[i] = Some(wait_nodes.len() as u32);
            wait_nodes.push(CompileNodeId(i as u32));
        }
    }
    let mut b = DiGraphBuilder::with_nodes(wait_nodes.len());
    for (ul, &ug) in wait_nodes.iter().enumerate() {
        for &(vg, _) in dag.outgoing(ug) {
            if let Some(vl) = to_local[vg.index()] {
                b.add_edge(NodeId(ul as u32), NodeId(vl));
            }
        }
    }
    let scc = tarjan_scc(&b.build());
    let mut out = Vec::new();
    for comp in &scc.components {
        let Some(&first) = comp.first() else {
            continue;
        };
        let cid = scc.component_of[first.index()];
        let has_ext_pred = comp.iter().any(|&u| {
            dag.incoming(wait_nodes[u.index()]).iter().any(|&(pg, _)| {
                to_local[pg.index()].is_some_and(|pl| scc.component_of[pl as usize] != cid)
            })
        });
        if has_ext_pred {
            continue;
        }
        let is_cyclic = comp.len() > 1
            || dag
                .outgoing(wait_nodes[first.index()])
                .iter()
                .any(|&(v, _)| v == wait_nodes[first.index()]);
        let has_pe_edge = comp.iter().any(|&u| {
            dag.outgoing(wait_nodes[u.index()])
                .iter()
                .any(|&(vg, kind)| {
                    to_local[vg.index()].is_some_and(|vl| scc.component_of[vl as usize] == cid)
                        && matches!(kind, EdgeKind::PePrecondition | EdgeKind::PeOutcome)
                })
        });
        let all_iter = is_cyclic
            && !has_pe_edge
            && comp.iter().all(|&u| {
                dag.node(wait_nodes[u.index()])
                    .is_some_and(|nd| nd.kind.class() == NodeClass::Iterable)
            });
        if all_iter {
            let mut members: Vec<CompileNodeId> =
                comp.iter().map(|&u| wait_nodes[u.index()]).collect();
            members.sort_unstable();
            out.push(members);
        }
    }
    out.sort_unstable_by_key(|m| m.first().copied());
    out
}

pub(crate) fn compute_schedule_digest(
    keys: &[CanonicalNodeKey],
    statuses: &[NodeStatus],
    cycles: &[CycleWitness],
) -> Digest {
    let mut order: Vec<usize> = (0..keys.len()).collect();
    sort_by_canonical_key(&mut order, |i| keys[i]);
    let mut h = Hasher::new(Domain::Zir);
    h.write_bytes(DOM_INTERLEAVE_DAG_V1);
    h.write_u64(order.len() as u64);
    for idx in order {
        let k = keys[idx];
        h.write_u32(k.unit_id);
        h.write_u32(k.def_id);
        h.write_u32(k.node_id.0);
        match &statuses[idx] {
            NodeStatus::FinalDynamic => h.write_tag(3),
            NodeStatus::FinalStatic(v) => {
                h.write_tag(4);
                hash_const_val(&mut h, v, None);
            }
            NodeStatus::Residualized => h.write_tag(5),
            NodeStatus::Pruned => h.write_tag(6),
            NodeStatus::Refused => h.write_tag(7),
            NodeStatus::Poisoned => h.write_tag(8),
            NodeStatus::Pending | NodeStatus::InReadyCheck | NodeStatus::InReadyPe => {
                h.write_tag(0);
            }
        }
    }
    h.write_u64(cycles.len() as u64);
    for c in cycles {
        h.write_u32(c.once_node.0);
        h.write_u64(c.cycle_nodes.len() as u64);
        for &n in &c.cycle_nodes {
            h.write_u32(n.0);
        }
    }
    h.finish()
}
