//! Canonical α-invariant tie-breaking for mutually recursive SCCs whose peers
//! remain indistinguishable under 1-WL body hashing.
//!
//! Extracts each SCC member's ordered live peer call occurrences and
//! canonically fingerprinted dead-call edges (`out_edges` / `in_edges`) in
//! `O(k * b log b)` time (iterative `O(1)`-cursor region-tree walk plus
//! `ElseHandle` arm, dead-cone/consumer, and peer-edge sorting), then
//! dispatches to:
//! 1. `O(k * b)` single-cycle canonicalization ([`crate::hash::scc_fast`]), or
//! 2. Exact McKay/nauty individualization-refinement canonicalization
//!    ([`crate::hash::scc_canon`]), where each Hopcroft/Paige-Tarjan equitable
//!    refinement pass runs in `O((k + E) log k)` and exact structural twin
//!    collapse + `RegionHasher`-verified automorphism pruning avoid exploring
//!    equivalent symmetry branches (with exact backtracking search remaining
//!    exponential only in worst-case asymmetric high-regularity graphs).

mod dead;
#[cfg(test)]
mod dead_tests;

use zed_ds::{DenseMap, Id, NodeId as DsNodeId};
use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;

use crate::error::ZirError;
use crate::hash::scc::dead::{DeadCtx, DeadEdgeMap, DeadScratch, collect_dead_peers};
use crate::hash::scc_canon::canonicalize_nauty_scc;
use crate::hash::scc_fast::try_canonicalize_simple_cycle;
use crate::hash::{func_body, is_order_sensitive};
use crate::hash_region::{LiveTag, RegionHasher};
use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::keypath_hash::{for_each_keypath_dep, for_each_outputs_keypath_dep};
use crate::validate::for_each_child_region;

enum WalkTarget {
    Region(RegionId),
    Value(ValueId),
    Node(NodeId),
}

/// Typed directed edge label inside an SCC peer graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum EdgeLabel {
    /// Ordered live direct call occurrence `slot` in the caller's canonical walk.
    Live(u32),
    /// Unordered dead-call edge `(multiplicity, canonical_callsite_sig)`.
    Dead(u32, u64),
}

/// Pre-extracted SCC peer adjacency used by [`crate::hash::scc_fast`],
/// [`crate::hash::scc_part`], and [`crate::hash::scc_canon`].
pub(crate) struct PeerGraph {
    pub(crate) fids: Vec<FuncId>,
    pub(crate) bodies: Vec<RegionId>,
    pub(crate) base_ranks: Vec<u32>,
    pub(crate) single_next: Vec<Option<usize>>,
    pub(crate) out_edges: Vec<Vec<(usize, EdgeLabel)>>,
    pub(crate) in_edges: Vec<Vec<(usize, EdgeLabel)>>,
    pub(crate) has_complex_dead: bool,
}

impl PeerGraph {
    /// Returns the sole non-self SCC peer of `u` iff `u` calls exactly one
    /// distinct non-self peer across both live and dead direct calls.
    pub(crate) fn single_peer(&self, u: usize) -> Option<usize> {
        self.single_next[u]
    }
}

/// Lazily initialized, module-reusable scratch buffers for tied-SCC tie-breaking.
///
/// Reusing `local_ranks`, `visited_nodes`, `live_slot`, and traversal stacks
/// across all tied SCCs avoids per-SCC `O(|V| + |F|)` reallocations so modules
/// with `M` independent small tied SCCs hash in strictly `O(V + E)` time and
/// memory.
#[derive(Default)]
pub(crate) struct TiedSccScratch {
    pub(crate) local_ranks: DenseMap<FuncId, u32>,
    comp_index: DenseMap<FuncId, usize>,
    pub(crate) visited_nodes: Vec<u64>,
    pub(crate) live_slot: Vec<u32>,
    visited_regions: Vec<u64>,
    next_stamp: u64,
    stack: Vec<WalkTarget>,
    region_stack: Vec<RegionId>,
    dep_scratch: Vec<ValueId>,
    pub(crate) dead: DeadScratch,
}

struct LivePeerCollector<'a> {
    module: &'a ZirModule,
    interner: &'a Interner,
    keypath_index: &'a DenseMap<ValueId, usize>,
    scratch: &'a mut TiedSccScratch,
    self_idx: usize,
    stamp: u64,
    next_live_slot: u32,
    out_live: Vec<usize>,
}

impl LivePeerCollector<'_> {
    fn walk_region(&mut self, root: RegionId) {
        self.scratch.stack.clear();
        self.scratch.stack.push(WalkTarget::Region(root));
        while let Some(target) = self.scratch.stack.pop() {
            match target {
                WalkTarget::Region(rid) => self.visit_region(rid),
                WalkTarget::Value(vid) => self.visit_value(vid),
                WalkTarget::Node(nid) => self.visit_node(nid),
            }
        }
    }

    fn visit_region(&mut self, rid: RegionId) {
        if let Some(reg) = self.module.regions.get(rid) {
            if !self.keypath_index.is_empty() {
                for &param_vid in reg.params.iter().rev() {
                    self.push_value_keypath_deps(param_vid);
                }
            }
            for &nid in reg.nodes.iter().rev() {
                if is_order_sensitive(self.module, nid) {
                    self.scratch.stack.push(WalkTarget::Node(nid));
                }
            }
            for &res_vid in reg.results.iter().rev() {
                self.scratch.stack.push(WalkTarget::Value(res_vid));
            }
        }
    }

    fn visit_value(&mut self, vid: ValueId) {
        if !self.keypath_index.is_empty() {
            self.push_value_keypath_deps(vid);
        }
        if let Some(def) = self.module.values.get(vid)
            && let ValueOrigin::NodeOutput { node, .. } = def.origin
        {
            self.scratch.stack.push(WalkTarget::Node(node));
        }
    }

    fn push_value_keypath_deps(&mut self, vid: ValueId) {
        if let Some(&kp_idx) = self.keypath_index.get(vid)
            && let Some(kp) = self.module.keypaths.get(kp_idx)
        {
            self.scratch.dep_scratch.clear();
            for_each_keypath_dep(kp, |dep| self.scratch.dep_scratch.push(dep));
            for &dep in self.scratch.dep_scratch.iter().rev() {
                self.scratch.stack.push(WalkTarget::Value(dep));
            }
        }
    }

    fn visit_node(&mut self, nid: NodeId) {
        let (Some(slot), Some(node)) = (
            self.scratch.visited_nodes.get_mut(nid.index()),
            self.module.nodes.get(nid),
        ) else {
            return;
        };
        if *slot == self.stamp {
            return;
        }
        *slot = self.stamp;
        if let Some(ls) = self.scratch.live_slot.get_mut(nid.index()) {
            *ls = self.next_live_slot;
        }
        self.next_live_slot = self.next_live_slot.saturating_add(1);
        let kind = node.kind;

        if let NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } = kind
            && let Some(&peer_idx) = self.scratch.comp_index.get(callee)
            && peer_idx != self.self_idx
        {
            self.out_live.push(peer_idx);
        }

        self.push_child_regions_rev(kind);
        if !self.keypath_index.is_empty() {
            self.scratch.dep_scratch.clear();
            for_each_outputs_keypath_dep(
                self.module,
                self.keypath_index,
                self.module.node_outputs(nid).unwrap_or(&[]),
                |dep| self.scratch.dep_scratch.push(dep),
            );
            for &dep in self.scratch.dep_scratch.iter().rev() {
                self.scratch.stack.push(WalkTarget::Value(dep));
            }
        }
        for &inp in self.module.node_inputs(nid).unwrap_or(&[]).iter().rev() {
            self.scratch.stack.push(WalkTarget::Value(inp));
        }
    }

    fn push_child_regions_rev(&mut self, kind: NodeKind) {
        match kind {
            NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => {
                self.scratch.stack.push(WalkTarget::Region(body));
            }
            NodeKind::Gamma { branches } => {
                for &br in self
                    .module
                    .gamma_branches(branches)
                    .unwrap_or(&[])
                    .iter()
                    .rev()
                {
                    self.scratch.stack.push(WalkTarget::Region(br));
                }
            }
            NodeKind::ParBool { branches, .. } => {
                for &br in self
                    .module
                    .par_bool_branches(branches)
                    .unwrap_or(&[])
                    .iter()
                    .rev()
                {
                    self.scratch.stack.push(WalkTarget::Region(br));
                }
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                if let Some(def) = default_arm {
                    self.scratch.stack.push(WalkTarget::Region(def));
                }
                let mut ordered: Vec<(&str, RegionId)> = self
                    .module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .map(|arm| (self.interner.resolve_or_empty(arm.atom), arm.handler))
                    .collect();
                ordered.sort_unstable_by(|a, b| a.0.cmp(b.0));
                for &(_, handler) in ordered.iter().rev() {
                    self.scratch.stack.push(WalkTarget::Region(handler));
                }
                self.scratch.stack.push(WalkTarget::Region(body));
            }
            _ => {}
        }
    }
}

/// Replaces `round` with exact α-invariant canonical digests for every member
/// of a tied SCC, sorted ascending by canonical digest.
#[expect(
    clippy::too_many_arguments,
    reason = "tied SCC tie-breaker threads module, interner, SCC, ranks, hasher, digests, scratch, and round"
)]
pub(crate) fn canonicalize_tied_scc(
    module: &ZirModule,
    interner: &Interner,
    comp: &[DsNodeId],
    base_ranks: &DenseMap<FuncId, u32>,
    hasher: &mut RegionHasher<'_>,
    digests: &DenseMap<FuncId, Digest>,
    scratch: &mut TiedSccScratch,
    round: &mut Vec<(Digest, FuncId, RegionId)>,
) -> Result<(), ZirError> {
    if scratch.visited_nodes.len() < module.nodes.len() {
        scratch.visited_nodes.resize(module.nodes.len(), 0);
    }
    if scratch.live_slot.len() < module.nodes.len() {
        scratch.live_slot.resize(module.nodes.len(), 0);
    }
    if scratch.visited_regions.len() < module.regions.len() {
        scratch.visited_regions.resize(module.regions.len(), 0);
    }
    let graph = build_peer_graph(module, interner, comp, base_ranks, hasher, digests, scratch)?;
    if try_canonicalize_simple_cycle(&graph, hasher, digests, scratch, round)? {
        return Ok(());
    }
    canonicalize_nauty_scc(&graph, hasher, digests, scratch, round)
}

fn build_peer_graph(
    module: &ZirModule,
    interner: &Interner,
    comp: &[DsNodeId],
    base_ranks: &DenseMap<FuncId, u32>,
    hasher: &mut RegionHasher<'_>,
    digests: &DenseMap<FuncId, Digest>,
    scratch: &mut TiedSccScratch,
) -> Result<PeerGraph, ZirError> {
    let k = comp.len();
    let (mut fids, mut bodies, mut ranks) = (
        Vec::with_capacity(k),
        Vec::with_capacity(k),
        Vec::with_capacity(k),
    );
    for (idx, &u) in comp.iter().enumerate() {
        let fid = FuncId(u.0);
        fids.push(fid);
        bodies.push(func_body(module, fid)?);
        ranks.push(base_ranks.get(fid).copied().unwrap_or(0));
        scratch.comp_index.insert(fid, idx);
    }

    let mut out_edges: Vec<Vec<(usize, EdgeLabel)>> = Vec::with_capacity(k);
    let mut in_edges: Vec<Vec<(usize, EdgeLabel)>> = vec![Vec::new(); k];
    let mut single_next: Vec<Option<usize>> = Vec::with_capacity(k);
    let mut has_complex_dead = false;

    for (idx, &body) in bodies.iter().enumerate() {
        scratch.next_stamp = scratch.next_stamp.saturating_add(1);
        let stamp = scratch.next_stamp;
        let mut collector = LivePeerCollector {
            module,
            interner,
            keypath_index: hasher.keypath_index(),
            scratch,
            self_idx: idx,
            stamp,
            next_live_slot: 0,
            out_live: Vec::new(),
        };
        collector.walk_region(body);
        let live_calls = collector.out_live;
        let (dead_map, complex) = collect_member_dead_edges(
            module, interner, fids[idx], body, idx, stamp, base_ranks, hasher, digests, scratch,
        )?;
        has_complex_dead |= complex;
        let (edges_u, sole) = build_vertex_edge_list(idx, &live_calls, dead_map, &mut in_edges);
        out_edges.push(edges_u);
        single_next.push(sole);
    }
    for edges in &mut in_edges {
        edges.sort_unstable();
    }
    for &fid in &fids {
        scratch.comp_index.remove(fid);
    }

    Ok(PeerGraph {
        fids,
        bodies,
        base_ranks: ranks,
        single_next,
        out_edges,
        in_edges,
        has_complex_dead,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "dead-edge extraction threads SCC member metadata, hasher, digests, and scratch"
)]
fn collect_member_dead_edges(
    module: &ZirModule,
    interner: &Interner,
    self_fid: FuncId,
    body: RegionId,
    self_idx: usize,
    stamp: u64,
    base_ranks: &DenseMap<FuncId, u32>,
    hasher: &mut RegionHasher<'_>,
    digests: &DenseMap<FuncId, Digest>,
    scratch: &mut TiedSccScratch,
) -> Result<(DeadEdgeMap, bool), ZirError> {
    if !has_any_dead_peer(module, body, self_idx, stamp, scratch) {
        return Ok((FastHashMap::default(), false));
    }
    let tag = LiveTag {
        visited: &scratch.visited_nodes,
        stamp,
        slots: &scratch.live_slot,
    };
    let hash_res = hasher.hash_region_tree_peer_neutral(body, digests, base_ranks, self_fid, tag);
    let dead_res = match hash_res {
        Ok(_) => {
            let dctx = DeadCtx {
                module,
                interner,
                hasher,
                comp_index: &scratch.comp_index,
                visited_nodes: &scratch.visited_nodes,
                live_slot: &scratch.live_slot,
                self_idx,
                stamp,
            };
            collect_dead_peers(&dctx, body, &mut scratch.dead)
        }
        Err(e) => Err(e),
    };
    hasher.clear_visited_regions();
    dead_res
}

fn build_vertex_edge_list(
    idx: usize,
    live_calls: &[usize],
    dead_map: FastHashMap<(usize, u64), u32>,
    in_edges: &mut [Vec<(usize, EdgeLabel)>],
) -> (Vec<(usize, EdgeLabel)>, Option<usize>) {
    let mut edges_u = Vec::with_capacity(live_calls.len() + dead_map.len());
    let mut sole_peer: Option<usize> = None;
    let mut multi_peer = false;
    let mut record_peer = |p: usize| match sole_peer {
        None => sole_peer = Some(p),
        Some(prev) if prev == p => {}
        Some(_) => multi_peer = true,
    };
    for (slot, &p) in live_calls.iter().enumerate() {
        record_peer(p);
        edges_u.push((p, EdgeLabel::Live(u32::try_from(slot).unwrap_or(u32::MAX))));
    }
    for ((p, sig), count) in dead_map {
        record_peer(p);
        edges_u.push((p, EdgeLabel::Dead(count, sig)));
    }
    edges_u.sort_unstable();
    for &(v, lbl) in &edges_u {
        in_edges[v].push((idx, lbl));
    }
    (edges_u, if multi_peer { None } else { sole_peer })
}

fn has_any_dead_peer(
    module: &ZirModule,
    root_body: RegionId,
    self_idx: usize,
    stamp: u64,
    scratch: &mut TiedSccScratch,
) -> bool {
    scratch.region_stack.clear();
    scratch.region_stack.push(root_body);
    while let Some(rid) = scratch.region_stack.pop() {
        let (Some(rslot), Some(reg)) = (
            scratch.visited_regions.get_mut(rid.index()),
            module.regions.get(rid),
        ) else {
            continue;
        };
        if *rslot == stamp {
            continue;
        }
        *rslot = stamp;
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            if dead_peer_callee(node.kind, nid, self_idx, stamp, scratch).is_some() {
                return true;
            }
            let _ = for_each_child_region(module, node.kind, |child, _| {
                scratch.region_stack.push(child);
                Ok(())
            });
        }
    }
    false
}

fn dead_peer_callee(
    kind: NodeKind,
    nid: NodeId,
    self_idx: usize,
    stamp: u64,
    scratch: &TiedSccScratch,
) -> Option<usize> {
    let is_live = scratch
        .visited_nodes
        .get(nid.index())
        .is_some_and(|&s| s == stamp);
    if is_live {
        return None;
    }
    if let NodeKind::Apply {
        target: ApplyTarget::Direct(callee),
    } = kind
        && let Some(&peer_idx) = scratch.comp_index.get(callee)
        && peer_idx != self_idx
    {
        return Some(peer_idx);
    }
    None
}
