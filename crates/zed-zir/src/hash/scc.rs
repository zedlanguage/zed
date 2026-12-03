//! Canonical α-invariant tie-breaking for mutually recursive SCCs whose peers
//! remain indistinguishable under 1-WL color refinement.
//!
//! Performs a single `O(k * b)` pass over the SCC to extract each member's
//! ordered live peer list and α-invariant structurally grouped dead-call peer
//! list, then dispatches to the `O(k * b)` simple-cycle or generator-verified
//! automorphism-orbit canonicalizers in [`crate::hash::scc_fast`].

use zed_ds::{DenseMap, Id, NodeId as DsNodeId};
use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::Interner;

use crate::error::ZirError;
use crate::hash::scc_fast::{canonicalize_multi_edge_scc, try_canonicalize_simple_cycle};
use crate::hash::{func_body, is_order_sensitive};
use crate::hash_region::RegionHasher;
use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::keypath_hash::{for_each_keypath_dep, for_each_outputs_keypath_dep};
use crate::validate::for_each_child_region;

enum WalkTarget {
    Region(RegionId),
    Value(ValueId),
    Node(NodeId),
}

/// Pre-extracted SCC peer adjacency used by [`crate::hash::scc_fast`].
pub(crate) struct PeerGraph {
    pub(crate) fids: Vec<FuncId>,
    pub(crate) bodies: Vec<RegionId>,
    pub(crate) live_peers: Vec<Vec<usize>>,
    pub(crate) dead_groups: Vec<Vec<Vec<usize>>>,
    pub(crate) all_out: Vec<FastHashSet<usize>>,
    pub(crate) all_in: Vec<FastHashSet<usize>>,
}

impl PeerGraph {
    /// Returns the sole non-self SCC peer of `u` iff `u` calls exactly one
    /// distinct non-self peer across both live and dead direct calls.
    pub(crate) fn single_peer(&self, u: usize) -> Option<usize> {
        let live = &self.live_peers[u];
        let dead = &self.dead_groups[u];
        match (live.len(), dead.len()) {
            (1, 0) => Some(live[0]),
            (0, 1) if dead[0].len() == 1 => Some(dead[0][0]),
            _ => None,
        }
    }
}

/// Lazily initialized, module-reusable scratch buffers for tied-SCC tie-breaking.
///
/// Reusing `local_ranks`, `visited_nodes`, and traversal stacks across all tied
/// SCCs avoids per-SCC `O(|V| + |F|)` reallocations so modules with `M`
/// independent small tied SCCs hash in strictly `O(V + E)` time and memory.
#[derive(Default)]
pub(crate) struct TiedSccScratch {
    pub(crate) local_ranks: DenseMap<FuncId, u32>,
    comp_index: DenseMap<FuncId, usize>,
    visited_nodes: Vec<u64>,
    visited_regions: Vec<u64>,
    next_stamp: u64,
    stack: Vec<WalkTarget>,
    region_stack: Vec<RegionId>,
    dep_scratch: Vec<ValueId>,
}

struct LivePeerCollector<'a> {
    module: &'a ZirModule,
    interner: &'a Interner,
    keypath_index: &'a DenseMap<ValueId, usize>,
    scratch: &'a mut TiedSccScratch,
    self_idx: usize,
    stamp: u64,
    seen_live: FastHashSet<usize>,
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
        let kind = node.kind;

        if let NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } = kind
            && let Some(&peer_idx) = self.scratch.comp_index.get(callee)
            && peer_idx != self.self_idx
            && self.seen_live.insert(peer_idx)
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

/// Replaces `round` with canonical rooted-view digests for every member of a
/// tied SCC, sorted ascending by view digest.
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
    if scratch.visited_regions.len() < module.regions.len() {
        scratch.visited_regions.resize(module.regions.len(), 0);
    }
    let graph = build_peer_graph(module, interner, comp, base_ranks, hasher, scratch)?;
    if try_canonicalize_simple_cycle(&graph, hasher, digests, scratch, round)? {
        return Ok(());
    }
    canonicalize_multi_edge_scc(&graph, base_ranks, hasher, digests, scratch, round)
}

fn build_peer_graph(
    module: &ZirModule,
    interner: &Interner,
    comp: &[DsNodeId],
    base_ranks: &DenseMap<FuncId, u32>,
    hasher: &RegionHasher<'_>,
    scratch: &mut TiedSccScratch,
) -> Result<PeerGraph, ZirError> {
    let k = comp.len();
    let mut fids = Vec::with_capacity(k);
    let mut bodies = Vec::with_capacity(k);
    for (idx, &u) in comp.iter().enumerate() {
        let fid = FuncId(u.0);
        fids.push(fid);
        bodies.push(func_body(module, fid)?);
        scratch.comp_index.insert(fid, idx);
    }

    let mut live_peers = Vec::with_capacity(k);
    let mut dead_counts: Vec<FastHashMap<usize, u32>> = Vec::with_capacity(k);
    let mut any_dead = false;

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
            seen_live: FastHashSet::default(),
            out_live: Vec::new(),
        };
        collector.walk_region(body);
        let seen_live = collector.seen_live;
        live_peers.push(collector.out_live);

        let dead = collect_dead_peers(module, body, idx, stamp, &seen_live, scratch);
        if !dead.is_empty() {
            any_dead = true;
        }
        dead_counts.push(dead);
    }

    for &fid in &fids {
        scratch.comp_index.remove(fid);
    }

    let (dead_groups, all_out, all_in) = if any_dead {
        group_dead_peers_canonically(&fids, &live_peers, &dead_counts, base_ranks)
    } else {
        (vec![Vec::new(); k], Vec::new(), Vec::new())
    };

    Ok(PeerGraph {
        fids,
        bodies,
        live_peers,
        dead_groups,
        all_out,
        all_in,
    })
}

fn collect_dead_peers(
    module: &ZirModule,
    root_body: RegionId,
    self_idx: usize,
    stamp: u64,
    seen_live: &FastHashSet<usize>,
    scratch: &mut TiedSccScratch,
) -> FastHashMap<usize, u32> {
    let mut dead = FastHashMap::default();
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
            let _ = for_each_child_region(module, node.kind, |child, _| {
                scratch.region_stack.push(child);
                Ok(())
            });
            let is_live = scratch
                .visited_nodes
                .get(nid.index())
                .is_some_and(|&s| s == stamp);
            if !is_live
                && let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = node.kind
                && let Some(&peer_idx) = scratch.comp_index.get(callee)
                && peer_idx != self_idx
                && !seen_live.contains(&peer_idx)
            {
                *dead.entry(peer_idx).or_insert(0) += 1;
            }
        }
    }
    dead
}

type DeadProfile = (u32, u32, bool, usize, usize, usize, usize);

type GroupedDeadPeers = (
    Vec<Vec<Vec<usize>>>,
    Vec<FastHashSet<usize>>,
    Vec<FastHashSet<usize>>,
);

fn group_dead_peers_canonically(
    fids: &[FuncId],
    live_peers: &[Vec<usize>],
    dead_counts: &[FastHashMap<usize, u32>],
    base_ranks: &DenseMap<FuncId, u32>,
) -> GroupedDeadPeers {
    let k = fids.len();
    let all_out: Vec<FastHashSet<usize>> = (0..k)
        .map(|u| {
            let mut s: FastHashSet<usize> = live_peers[u].iter().copied().collect();
            s.extend(dead_counts[u].keys().copied());
            s
        })
        .collect();
    let mut all_in: Vec<FastHashSet<usize>> = (0..k).map(|_| FastHashSet::default()).collect();
    for (u, nbrs) in all_out.iter().enumerate() {
        for &v in nbrs {
            all_in[v].insert(u);
        }
    }

    let mut out = Vec::with_capacity(k);
    for (u, (dead_u, live_u)) in dead_counts.iter().zip(live_peers).enumerate() {
        let mut items: Vec<(DeadProfile, usize)> = Vec::with_capacity(dead_u.len());
        for (&v, &count) in dead_u {
            let rank_v = base_ranks.get(fids[v]).copied().unwrap_or(0);
            let has_back = all_out[v].contains(&u);
            let (mut sib_out, mut sib_in) = (0usize, 0usize);
            for &x in dead_u.keys() {
                if x != v {
                    sib_out += usize::from(all_out[v].contains(&x));
                    sib_in += usize::from(all_out[x].contains(&v));
                }
            }
            let (mut live_out, mut live_in) = (0usize, 0usize);
            for &x in live_u {
                live_out += usize::from(all_out[v].contains(&x));
                live_in += usize::from(all_out[x].contains(&v));
            }
            items.push((
                (rank_v, count, has_back, sib_out, sib_in, live_out, live_in),
                v,
            ));
        }
        items.sort_unstable_by_key(|&(prof, _)| prof);

        let mut groups: Vec<Vec<usize>> = Vec::new();
        let mut prev_prof: Option<DeadProfile> = None;
        for (prof, v) in items {
            if prev_prof == Some(prof)
                && let Some(last) = groups.last_mut()
            {
                last.push(v);
            } else {
                groups.push(vec![v]);
                prev_prof = Some(prof);
            }
        }
        out.push(groups);
    }
    (out, all_out, all_in)
}
