//! Iterative region-tree α-invariant BLAKE3 hasher with `DenseMap` memoization.

use zed_ds::{DenseMap, Id};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;

use crate::error::ZirError;
use crate::hash::captures::{build_control_capture_deps, topo_order_region};
use crate::hash::{
    is_order_sensitive, module_fact, module_inputs, module_outputs, module_value, nth_child_region,
};
use crate::hash_facts::{NodeHashCtx, hash_edge_fact, hash_node_kind, hash_region_kind};
use crate::ir::{FuncId, NodeId, Region, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::keypath::ValueKeyPath;
use crate::keypath_hash::{
    build_keypath_index, for_each_keypath_dep, for_each_outputs_keypath_dep, hash_value_keypath,
};
use crate::remap_hash::{build_remap_index, hash_node_remap};

const TAG_REGION: u8 = 0x20;
const TAG_PARAM: u8 = 0x30;
const TAG_NODE: u8 = 0x40;
const TAG_OUTPUT: u8 = 0x50;

struct HashFrame {
    rid: RegionId,
    depth: u32,
    order: Vec<NodeId>,
    cursor: usize,
    child_idx: usize,
}

/// Optional per-node canonical live-walk tags mixed into node digests during
/// dead-peer fingerprinting so distinct live values never alias each other.
#[derive(Clone, Copy)]
pub(crate) struct LiveTag<'a> {
    pub(crate) visited: &'a [u64],
    pub(crate) stamp: u64,
    pub(crate) slots: &'a [u32],
}

/// Reusable iterative `O(V + E)` region-tree hasher with `DenseMap` memoization.
pub(crate) struct RegionHasher<'a> {
    module: &'a ZirModule,
    interner: &'a Interner,
    region_digests: DenseMap<RegionId, Digest>,
    value_digests: DenseMap<ValueId, Digest>,
    keypath_index: DenseMap<ValueId, usize>,
    remap_index: DenseMap<NodeId, usize>,
    control_capture_deps: DenseMap<NodeId, Vec<NodeId>>,
    region_depths: DenseMap<RegionId, u32>,
    node_digests: DenseMap<NodeId, Digest>,
    local_pos: Vec<u32>,
    active_region: Vec<bool>,
    used_stamp: Vec<u64>,
    next_used_stamp: u64,
    visited_regions_scratch: Vec<RegionId>,
}

impl<'a> RegionHasher<'a> {
    pub(crate) fn new(module: &'a ZirModule, interner: &'a Interner) -> Self {
        Self {
            module,
            interner,
            region_digests: DenseMap::with_capacity(module.regions.len()),
            value_digests: DenseMap::with_capacity(module.values.len()),
            keypath_index: build_keypath_index(module),
            remap_index: build_remap_index(module),
            control_capture_deps: build_control_capture_deps(module),
            region_depths: DenseMap::with_capacity(module.regions.len()),
            node_digests: DenseMap::with_capacity(module.nodes.len()),
            local_pos: vec![u32::MAX; module.nodes.len()],
            active_region: vec![false; module.regions.len()],
            used_stamp: vec![0u64; module.nodes.len()],
            next_used_stamp: 0,
            visited_regions_scratch: Vec::new(),
        }
    }

    pub(crate) fn region_digest(&self, rid: RegionId) -> Option<Digest> {
        self.region_digests.get(rid).copied()
    }

    pub(crate) fn node_digest(&self, nid: NodeId) -> Option<Digest> {
        self.node_digests.get(nid).copied()
    }

    pub(crate) fn value_digest(&self, vid: ValueId) -> Option<Digest> {
        self.value_digests.get(vid).copied()
    }

    pub(crate) fn keypath_index(&self) -> &DenseMap<ValueId, usize> {
        &self.keypath_index
    }

    pub(crate) fn control_capture_deps(&self) -> &DenseMap<NodeId, Vec<NodeId>> {
        &self.control_capture_deps
    }

    pub(crate) fn into_value_digests(self) -> DenseMap<ValueId, Digest> {
        self.value_digests
    }

    pub(crate) fn hash_region_tree_fresh(
        &mut self,
        root: RegionId,
        func_digests: &DenseMap<FuncId, Digest>,
        scc_ranks: Option<&DenseMap<FuncId, u32>>,
        current_func: Option<FuncId>,
    ) -> Result<Digest, ZirError> {
        self.visited_regions_scratch.clear();
        let digest =
            self.hash_region_tree_impl(root, func_digests, scc_ranks, current_func, true, None)?;
        self.clear_visited_regions();
        Ok(digest)
    }

    pub(crate) fn hash_region_tree_peer_neutral(
        &mut self,
        root: RegionId,
        func_digests: &DenseMap<FuncId, Digest>,
        scc_ranks: &DenseMap<FuncId, u32>,
        current_func: FuncId,
        live_tag: LiveTag<'_>,
    ) -> Result<Digest, ZirError> {
        self.visited_regions_scratch.clear();
        self.hash_region_tree_impl(
            root,
            func_digests,
            Some(scc_ranks),
            Some(current_func),
            true,
            Some(live_tag),
        )
    }

    pub(crate) fn clear_visited_regions(&mut self) {
        for rid in self.visited_regions_scratch.drain(..) {
            self.region_digests.remove(rid);
        }
    }

    pub(crate) fn hash_region_tree(
        &mut self,
        root: RegionId,
        func_digests: &DenseMap<FuncId, Digest>,
        scc_ranks: Option<&DenseMap<FuncId, u32>>,
        current_func: Option<FuncId>,
    ) -> Result<Digest, ZirError> {
        self.hash_region_tree_impl(root, func_digests, scc_ranks, current_func, false, None)
    }

    fn hash_region_tree_impl(
        &mut self,
        root: RegionId,
        func_digests: &DenseMap<FuncId, Digest>,
        scc_ranks: Option<&DenseMap<FuncId, u32>>,
        current_func: Option<FuncId>,
        record_visited: bool,
        live_tag: Option<LiveTag<'_>>,
    ) -> Result<Digest, ZirError> {
        if let Some(&cached) = self.region_digests.get(root) {
            return Ok(cached);
        }
        let mut stack: Vec<HashFrame> = Vec::new();
        self.push_region_frame(root, 0, &mut stack)?;

        while let Some(frame) = stack.last_mut() {
            if frame.cursor < frame.order.len() {
                let nid = frame.order[frame.cursor];
                let depth = frame.depth;
                if let Some(child) = self.next_unhashed_child(nid, &mut frame.child_idx)? {
                    self.push_region_frame(child, depth + 1, &mut stack)?;
                    continue;
                }
                self.hash_node(nid, func_digests, scc_ranks, current_func, live_tag)?;
                frame.cursor += 1;
                frame.child_idx = 0;
            } else {
                let rid = frame.rid;
                let order = std::mem::take(&mut frame.order);
                stack.pop();
                let d = self.finalize_region(rid, &order)?;
                self.region_digests.insert(rid, d);
                self.region_depths.remove(rid);
                self.active_region[rid.index()] = false;
                if record_visited {
                    self.visited_regions_scratch.push(rid);
                }
            }
        }

        self.region_digests
            .get(root)
            .copied()
            .ok_or(ZirError::RegionOutOfBounds {
                region: root,
                count: self.module.regions.len(),
            })
    }

    fn push_region_frame(
        &mut self,
        rid: RegionId,
        depth: u32,
        stack: &mut Vec<HashFrame>,
    ) -> Result<(), ZirError> {
        let reg = self
            .module
            .regions
            .get(rid)
            .ok_or(ZirError::RegionOutOfBounds {
                region: rid,
                count: self.module.regions.len(),
            })?;
        if self.active_region[rid.index()] {
            return Err(ZirError::RegionCycle { regions: vec![rid] });
        }
        self.active_region[rid.index()] = true;
        self.region_depths.insert(rid, depth);
        for (idx, &param_vid) in reg.params.iter().enumerate() {
            let fact = module_fact(self.module, param_vid)?;
            let mut h = Hasher::new(Domain::Zir);
            h.write_tag(TAG_PARAM);
            h.write_u32(depth);
            h.write_u32(u32::try_from(idx).unwrap_or(u32::MAX));
            hash_edge_fact(&mut h, fact, self.interner, &self.region_depths);
            self.hash_opt_keypath(&mut h, param_vid)?;
            self.value_digests.insert(param_vid, h.finish());
        }
        let order = topo_order_region(
            self.module,
            rid,
            reg,
            &self.keypath_index,
            &self.control_capture_deps,
            &mut self.local_pos,
        )?;
        stack.push(HashFrame {
            rid,
            depth,
            order,
            cursor: 0,
            child_idx: 0,
        });
        Ok(())
    }

    fn lookup_scoped_value(&self, vid: ValueId) -> Option<Digest> {
        let def = self.module.values.get(vid)?;
        if !self
            .active_region
            .get(def.region.index())
            .copied()
            .unwrap_or(false)
        {
            return None;
        }
        self.value_digests.get(vid).copied()
    }

    fn check_keypath_scope(&self, kp: &ValueKeyPath) -> Result<(), ZirError> {
        let mut bad: Option<ValueId> = None;
        for_each_keypath_dep(kp, |dep| {
            if bad.is_none() && self.lookup_scoped_value(dep).is_none() {
                bad = Some(dep);
            }
        });
        let Some(dep) = bad else {
            return Ok(());
        };
        let owner_def = module_value(self.module, kp.value)?;
        let dep_def = module_value(self.module, dep)?;
        let use_node = match owner_def.origin {
            ValueOrigin::NodeOutput { node, .. } => Some(node),
            ValueOrigin::RegionParam { .. } => None,
        };
        Err(ZirError::ScopeViolation {
            value: dep,
            def_region: dep_def.region,
            use_region: owner_def.region,
            use_node,
        })
    }

    fn hash_opt_keypath(&self, h: &mut Hasher, vid: ValueId) -> Result<(), ZirError> {
        if let Some(&kp_idx) = self.keypath_index.get(vid)
            && let Some(kp) = self.module.keypaths.get(kp_idx)
        {
            self.check_keypath_scope(kp)?;
            hash_value_keypath(h, self.module, kp, &self.value_digests, self.interner)?;
        }
        Ok(())
    }

    fn next_unhashed_child(
        &self,
        nid: NodeId,
        child_idx: &mut usize,
    ) -> Result<Option<RegionId>, ZirError> {
        let m = self.module;
        let node = m.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
            node: nid,
            count: m.nodes.len(),
        })?;
        while let Some(child) = nth_child_region(m, node.kind, *child_idx) {
            *child_idx += 1;
            if !self.region_digests.contains_key(child) {
                return Ok(Some(child));
            }
        }
        Ok(None)
    }

    fn hash_node(
        &mut self,
        nid: NodeId,
        func_digests: &DenseMap<FuncId, Digest>,
        scc_ranks: Option<&DenseMap<FuncId, u32>>,
        current_func: Option<FuncId>,
        live_tag: Option<LiveTag<'_>>,
    ) -> Result<(), ZirError> {
        let module = self.module;
        let node = *module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
            node: nid,
            count: module.nodes.len(),
        })?;
        let inputs = module_inputs(module, nid)?;
        let outputs = module_outputs(module, nid)?;

        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(TAG_NODE);
        if let Some(tag) = live_tag {
            let slot = (tag.visited.get(nid.index()) == Some(&tag.stamp))
                .then(|| tag.slots.get(nid.index()).copied().unwrap_or(0));
            h.write_option(slot.as_ref(), |h, &s| h.write_u32(s));
        }
        let ctx = NodeHashCtx {
            module,
            interner: self.interner,
            region_digests: &self.region_digests,
            value_digests: &self.value_digests,
            func_digests,
            scc_ranks,
            current_func,
        };
        hash_node_kind(&mut h, &ctx, nid, node)?;
        if let Some(&r_idx) = self.remap_index.get(nid)
            && let Some(info) = module.remaps.get(r_idx)
        {
            hash_node_remap(&mut h, info, self.interner);
        }
        h.write_u64(inputs.len() as u64);
        for &inp in inputs {
            let d = self
                .lookup_scoped_value(inp)
                .ok_or_else(|| ZirError::ScopeViolation {
                    value: inp,
                    def_region: module.values.get(inp).map_or(node.region, |v| v.region),
                    use_region: node.region,
                    use_node: Some(nid),
                })?;
            h.write_digest(d);
        }
        h.write_u64(outputs.len() as u64);
        for &out_vid in outputs {
            hash_edge_fact(
                &mut h,
                module_fact(module, out_vid)?,
                self.interner,
                &self.region_depths,
            );
            self.hash_opt_keypath(&mut h, out_vid)?;
        }
        let nd = h.finish();
        self.node_digests.insert(nid, nd);

        for (slot, &out_vid) in outputs.iter().enumerate() {
            let mut vh = Hasher::new(Domain::Zir);
            vh.write_tag(TAG_OUTPUT);
            vh.write_digest(nd);
            vh.write_u32(u32::try_from(slot).unwrap_or(u32::MAX));
            if let Some(fact) = module.edge_fact(out_vid) {
                hash_edge_fact(&mut vh, fact, self.interner, &self.region_depths);
            }
            self.value_digests.insert(out_vid, vh.finish());
        }
        Ok(())
    }

    fn finalize_region(&mut self, rid: RegionId, order: &[NodeId]) -> Result<Digest, ZirError> {
        let module = self.module;
        let reg = module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
            region: rid,
            count: module.regions.len(),
        })?;
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(TAG_REGION);
        hash_region_kind(&mut h, reg.kind);
        h.write_u64(reg.params.len() as u64);
        for &param in &reg.params {
            hash_edge_fact(
                &mut h,
                module_fact(module, param)?,
                self.interner,
                &self.region_depths,
            );
            self.hash_opt_keypath(&mut h, param)?;
        }
        h.write_u64(reg.results.len() as u64);
        for &res in &reg.results {
            let d = self
                .lookup_scoped_value(res)
                .ok_or_else(|| ZirError::ScopeViolation {
                    value: res,
                    def_region: module.values.get(res).map_or(rid, |v| v.region),
                    use_region: rid,
                    use_node: None,
                })?;
            h.write_digest(d);
        }
        self.hash_region_effects_and_pure(&mut h, rid, reg, order)?;
        Ok(h.finish())
    }

    fn hash_region_effects_and_pure(
        &mut self,
        h: &mut Hasher,
        rid: RegionId,
        reg: &Region,
        order: &[NodeId],
    ) -> Result<(), ZirError> {
        self.next_used_stamp += 1;
        let stamp = self.next_used_stamp;
        let mut work: Vec<ValueId> = reg.results.clone();
        let mut effect_hashes: Vec<Digest> = Vec::new();
        for &nid in order {
            if is_order_sensitive(self.module, nid) {
                if let Some(&nd) = self.node_digests.get(nid) {
                    effect_hashes.push(nd);
                }
                self.used_stamp[nid.index()] = stamp;
                work.extend_from_slice(module_inputs(self.module, nid)?);
                for_each_outputs_keypath_dep(
                    self.module,
                    &self.keypath_index,
                    module_outputs(self.module, nid)?,
                    |dep| work.push(dep),
                );
            }
        }
        while let Some(vid) = work.pop() {
            if let Some(def) = self.module.values.get(vid)
                && def.region == rid
                && let ValueOrigin::NodeOutput { node: nid, .. } = def.origin
                && let Some(slot) = self.used_stamp.get_mut(nid.index())
                && *slot != stamp
            {
                *slot = stamp;
                work.extend_from_slice(module_inputs(self.module, nid)?);
                for_each_outputs_keypath_dep(
                    self.module,
                    &self.keypath_index,
                    module_outputs(self.module, nid)?,
                    |dep| work.push(dep),
                );
            }
        }

        h.write_slice(&effect_hashes, |h, &d| h.write_digest(d));
        let mut unreached: Vec<Digest> = Vec::new();
        for &nid in order {
            if self.used_stamp[nid.index()] != stamp
                && let Some(&nd) = self.node_digests.get(nid)
            {
                unreached.push(nd);
            }
        }
        unreached.sort_unstable();
        h.write_slice(&unreached, |h, &d| h.write_digest(d));
        Ok(())
    }
}
