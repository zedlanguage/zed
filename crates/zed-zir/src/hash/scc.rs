//! Canonical α-invariant tie-breaking for mutually recursive SCCs whose peers
//! remain indistinguishable under 1-WL color refinement.
//!
//! When 1-WL leaves tied peers in an SCC (`distinct_classes < |SCC|`), each
//! member `u` induces a canonical rooted view: peers are assigned dense local
//! indices `0, 1, ...` strictly in first-visit order of an iterative backward
//! traversal from region results and effectful nodes (never inspecting raw
//! `FuncId`s or the array order of independent pure nodes). Hashing the ordered
//! peer bodies under `u`'s local numbering preserves exact repeated-vs-distinct
//! peer call identity and multi-hop call-graph topology while staying 100%
//! α-invariant under all `FuncId` permutations and independent-node reorderings.

use zed_ds::{DenseMap, Id, NodeId as DsNodeId};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;

use crate::error::ZirError;
use crate::hash::{func_body, is_order_sensitive};
use crate::hash_region::RegionHasher;
use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::keypath_hash::{for_each_keypath_dep, for_each_outputs_keypath_dep};

const TAG_SCC_VIEW: u8 = 0x13;

enum WalkTarget {
    Region(RegionId),
    Value(ValueId),
    Node(NodeId),
}

/// Lazily initialized, module-reusable scratch buffers for tied-SCC tie-breaking.
///
/// Reusing `local_ranks`, `visited_nodes`, and the traversal stacks across all
/// tied SCCs in a module avoids per-SCC `O(|V| + |F|)` reallocations so modules
/// with `M` independent small tied SCCs hash in strictly `O(V + E)` time and memory.
#[derive(Default)]
pub(crate) struct TiedSccScratch {
    local_ranks: DenseMap<FuncId, u32>,
    bfs: Vec<FuncId>,
    visited_nodes: Vec<u64>,
    next_stamp: u64,
    stack: Vec<WalkTarget>,
    dep_scratch: Vec<ValueId>,
    unreached_digests: Vec<Digest>,
}

struct PeerDiscovery<'a> {
    module: &'a ZirModule,
    interner: &'a Interner,
    keypath_index: &'a DenseMap<ValueId, usize>,
    base_ranks: &'a DenseMap<FuncId, u32>,
    scratch: &'a mut TiedSccScratch,
    stamp: u64,
}

impl PeerDiscovery<'_> {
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
            // Push LIFO in reverse of canonical visit order:
            // 1. `reg.results[0..]`
            // 2. order-sensitive (effectful) nodes in program order
            // 3. region-parameter keypath dependencies (when present)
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
            && self.base_ranks.contains_key(callee)
            && !self.scratch.local_ranks.contains_key(callee)
        {
            let next_id = u32::try_from(self.scratch.bfs.len()).unwrap_or(u32::MAX);
            self.scratch.local_ranks.insert(callee, next_id);
            self.scratch.bfs.push(callee);
        }

        // Canonical visit order: inputs -> output keypath deps -> child regions.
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
    let offset = u32::try_from(comp.len()).unwrap_or(u32::MAX);
    round.clear();

    for &u in comp {
        let root_fid = FuncId(u.0);
        let root_body = func_body(module, root_fid)?;
        scratch.next_stamp = scratch.next_stamp.saturating_add(1);
        let stamp = scratch.next_stamp;
        scratch.bfs.clear();
        scratch.local_ranks.insert(root_fid, 0);
        scratch.bfs.push(root_fid);

        let mut head = 0usize;
        while head < scratch.bfs.len() {
            let cur_body = func_body(module, scratch.bfs[head])?;
            head += 1;
            let mut walker = PeerDiscovery {
                module,
                interner,
                keypath_index: hasher.keypath_index(),
                base_ranks,
                scratch,
                stamp,
            };
            walker.walk_region(cur_body);
        }

        let has_unreached = scratch.bfs.len() < comp.len();
        if has_unreached {
            for &w in comp {
                let fid = FuncId(w.0);
                if !scratch.local_ranks.contains_key(fid) {
                    let base_r = base_ranks.get(fid).copied().unwrap_or(0);
                    scratch
                        .local_ranks
                        .insert(fid, offset.saturating_add(base_r));
                }
            }
        }

        let view = hash_rooted_view(
            module,
            comp,
            offset,
            has_unreached,
            hasher,
            digests,
            scratch,
        )?;
        round.push((view, root_fid, root_body));
        for &w in comp {
            scratch.local_ranks.remove(FuncId(w.0));
        }
    }
    round.sort_unstable_by_key(|&(d, _, _)| d);
    Ok(())
}

fn hash_rooted_view(
    module: &ZirModule,
    comp: &[DsNodeId],
    offset: u32,
    has_unreached: bool,
    hasher: &mut RegionHasher<'_>,
    digests: &DenseMap<FuncId, Digest>,
    scratch: &mut TiedSccScratch,
) -> Result<Digest, ZirError> {
    let mut vh = Hasher::new(Domain::Zir);
    vh.write_tag(TAG_SCC_VIEW);
    vh.write_u64(scratch.bfs.len() as u64);
    for &fid in &scratch.bfs {
        let body = func_body(module, fid)?;
        let d =
            hasher.hash_region_tree_fresh(body, digests, Some(&scratch.local_ranks), Some(fid))?;
        vh.write_digest(d);
    }
    scratch.unreached_digests.clear();
    if has_unreached {
        for &w in comp {
            let fid = FuncId(w.0);
            if scratch.local_ranks.get(fid).copied().unwrap_or(0) >= offset {
                let body = func_body(module, fid)?;
                let d = hasher.hash_region_tree_fresh(
                    body,
                    digests,
                    Some(&scratch.local_ranks),
                    Some(fid),
                )?;
                scratch.unreached_digests.push(d);
            }
        }
        scratch.unreached_digests.sort_unstable();
    }
    vh.write_slice(&scratch.unreached_digests, |h, &d| h.write_digest(d));
    Ok(vh.finish())
}
