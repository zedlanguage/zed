//! Iterative region-tree α-invariant BLAKE3 hasher with `DenseMap` memoization.

use zed_ds::{DenseMap, DiGraphBuilder, Id, NodeId as DsNodeId, topo_sort};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;

use crate::error::ZirError;
use crate::hash::{is_order_sensitive, module_fact, module_inputs, module_outputs, module_value};
use crate::hash_facts::{NodeHashCtx, hash_edge_fact, hash_node_kind, hash_region_kind};
use crate::ir::{FuncId, NodeId, Region, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::keypath_hash::{build_keypath_index, for_each_outputs_keypath_dep, hash_value_keypath};
use crate::remap_hash::{build_remap_index, hash_node_remap};
use crate::validate::for_each_child_region;

const TAG_REGION: u8 = 0x20;
const TAG_PARAM: u8 = 0x30;
const TAG_NODE: u8 = 0x40;
const TAG_OUTPUT: u8 = 0x50;

struct HashFrame {
    rid: RegionId,
    depth: u32,
    order: Vec<NodeId>,
    cursor: usize,
}

/// Reusable iterative `O(V + E)` region-tree hasher with `DenseMap` memoization.
pub(crate) struct RegionHasher<'a> {
    module: &'a ZirModule,
    interner: &'a Interner,
    region_digests: DenseMap<RegionId, Digest>,
    value_digests: DenseMap<ValueId, Digest>,
    keypath_index: DenseMap<ValueId, usize>,
    remap_index: DenseMap<NodeId, usize>,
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
            region_depths: DenseMap::with_capacity(module.regions.len()),
            node_digests: DenseMap::with_capacity(module.nodes.len()),
            local_pos: vec![u32::MAX; module.nodes.len()],
            active_region: vec![false; module.regions.len()],
            used_stamp: vec![0u64; module.nodes.len()],
            next_used_stamp: 0,
            visited_regions_scratch: Vec::new(),
        }
    }

    pub(crate) fn has_region_digest(&self, rid: RegionId) -> bool {
        self.region_digests.contains_key(rid)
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
            self.hash_region_tree_impl(root, func_digests, scc_ranks, current_func, true)?;
        for rid in self.visited_regions_scratch.drain(..) {
            self.region_digests.remove(rid);
        }
        Ok(digest)
    }

    pub(crate) fn hash_region_tree(
        &mut self,
        root: RegionId,
        func_digests: &DenseMap<FuncId, Digest>,
        scc_ranks: Option<&DenseMap<FuncId, u32>>,
        current_func: Option<FuncId>,
    ) -> Result<Digest, ZirError> {
        self.hash_region_tree_impl(root, func_digests, scc_ranks, current_func, false)
    }

    fn hash_region_tree_impl(
        &mut self,
        root: RegionId,
        func_digests: &DenseMap<FuncId, Digest>,
        scc_ranks: Option<&DenseMap<FuncId, u32>>,
        current_func: Option<FuncId>,
        record_visited: bool,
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
                if let Some(child) = self.next_unhashed_child(nid)? {
                    self.push_region_frame(child, depth + 1, &mut stack)?;
                    continue;
                }
                self.hash_node(nid, func_digests, scc_ranks, current_func)?;
                frame.cursor += 1;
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
        let order = self.region_topo_order(rid, reg)?;
        stack.push(HashFrame {
            rid,
            depth,
            order,
            cursor: 0,
        });
        Ok(())
    }

    fn region_topo_order(&mut self, rid: RegionId, reg: &Region) -> Result<Vec<NodeId>, ZirError> {
        let count = reg.nodes.len();
        if count <= 1 {
            return Ok(reg.nodes.clone());
        }
        for (pos, &nid) in reg.nodes.iter().enumerate() {
            let slot = self
                .local_pos
                .get_mut(nid.index())
                .ok_or(ZirError::NodeOutOfBounds {
                    node: nid,
                    count: self.module.nodes.len(),
                })?;
            *slot = u32::try_from(pos).unwrap_or(u32::MAX);
        }

        // Fast O(|region|) check: skip CSR graph allocation when already topological.
        // Equivalence proof: every value digest depends strictly on operand/child digests,
        // never on topological slot order, so any topological order yields the same digest.
        let mut ordered = true;
        for (u_pos, &nid) in reg.nodes.iter().enumerate() {
            for &inp in module_inputs(self.module, nid)? {
                if self.is_back_edge(rid, u_pos, inp)? {
                    ordered = false;
                }
            }
            if !self.keypath_index.is_empty() {
                for_each_outputs_keypath_dep(
                    self.module,
                    &self.keypath_index,
                    module_outputs(self.module, nid)?,
                    |dep| {
                        if self.is_back_edge(rid, u_pos, dep).unwrap_or(false) {
                            ordered = false;
                        }
                    },
                );
            }
        }
        if ordered {
            self.clear_local_pos(reg);
            return Ok(reg.nodes.clone());
        }

        let mut gb = DiGraphBuilder::with_nodes(count);
        for (u_pos, &nid) in reg.nodes.iter().enumerate() {
            for &inp in module_inputs(self.module, nid)? {
                self.add_intra_dep(&mut gb, rid, u_pos, inp)?;
            }
            for_each_outputs_keypath_dep(
                self.module,
                &self.keypath_index,
                module_outputs(self.module, nid)?,
                |dep| {
                    let _ = self.add_intra_dep(&mut gb, rid, u_pos, dep);
                },
            );
        }
        self.clear_local_pos(reg);
        let sorted = topo_sort(&gb.build()).map_err(|cycle| ZirError::ValueCycle {
            region: rid,
            nodes: cycle.into_iter().map(|n| reg.nodes[n.index()]).collect(),
        })?;
        Ok(sorted.into_iter().map(|n| reg.nodes[n.index()]).collect())
    }

    fn clear_local_pos(&mut self, reg: &Region) {
        for &nid in &reg.nodes {
            if let Some(slot) = self.local_pos.get_mut(nid.index()) {
                *slot = u32::MAX;
            }
        }
    }

    fn is_back_edge(&self, rid: RegionId, u_pos: usize, dep: ValueId) -> Result<bool, ZirError> {
        let def = module_value(self.module, dep)?;
        Ok(def.region == rid
            && matches!(def.origin, ValueOrigin::NodeOutput { node: def_nid, .. }
                if self.local_pos.get(def_nid.index()).is_some_and(|&d| d != u32::MAX && (d as usize) >= u_pos)))
    }

    fn add_intra_dep(
        &self,
        gb: &mut DiGraphBuilder,
        rid: RegionId,
        u_pos: usize,
        dep: ValueId,
    ) -> Result<(), ZirError> {
        let def = module_value(self.module, dep)?;
        if def.region == rid
            && let ValueOrigin::NodeOutput { node: def_nid, .. } = def.origin
            && let Some(&d_pos) = self.local_pos.get(def_nid.index())
            && d_pos != u32::MAX
        {
            gb.add_edge(
                DsNodeId(d_pos),
                DsNodeId(u32::try_from(u_pos).unwrap_or(u32::MAX)),
            );
        }
        Ok(())
    }

    fn hash_opt_keypath(&self, h: &mut Hasher, vid: ValueId) -> Result<(), ZirError> {
        if let Some(&kp_idx) = self.keypath_index.get(vid)
            && let Some(kp) = self.module.keypaths.get(kp_idx)
        {
            hash_value_keypath(h, self.module, kp, &self.value_digests, self.interner)?;
        }
        Ok(())
    }

    fn next_unhashed_child(&self, nid: NodeId) -> Result<Option<RegionId>, ZirError> {
        let node = self
            .module
            .nodes
            .get(nid)
            .ok_or(ZirError::NodeOutOfBounds {
                node: nid,
                count: self.module.nodes.len(),
            })?;
        let mut next = None;
        for_each_child_region(self.module, node.kind, |child, _| {
            if next.is_none() && !self.region_digests.contains_key(child) {
                next = Some(child);
            }
            Ok(())
        })?;
        Ok(next)
    }

    fn hash_node(
        &mut self,
        nid: NodeId,
        func_digests: &DenseMap<FuncId, Digest>,
        scc_ranks: Option<&DenseMap<FuncId, u32>>,
        current_func: Option<FuncId>,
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
            let d =
                self.value_digests
                    .get(inp)
                    .copied()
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
            hash_edge_fact(
                &mut vh,
                module_fact(module, out_vid)?,
                self.interner,
                &self.region_depths,
            );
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
            let d =
                self.value_digests
                    .get(res)
                    .copied()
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
                && self.used_stamp[nid.index()] != stamp
            {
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
