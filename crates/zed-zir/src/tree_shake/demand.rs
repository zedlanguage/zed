//! Demand-driven `O(V + E)` reachability worklist for [`crate::tree_shake`].
//!
//! Defers pure, total, zero-effect nodes (`Const`, `Lambda`, `LoadParam`) inside
//! live regions until at least one of their output values is actually demanded by
//! a live node, live region result, or live attached metadata entry. This prunes
//! dead constants, dead closures, their unreachable bodies, and callees reachable
//! solely through dead closures while staying strictly `O(V + E)`.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;

use crate::error::ZirError;
use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::keypath::KeyStep;
use crate::patch_dynamic::DynamicPatchSpec;

use super::tables::ConstValRef;
use super::{Reachability, checked_region_slice, enqueue_func};

/// Returns `true` for pure, total, zero-effect nodes whose liveness is
/// strictly demand-driven by uses of their output values.
#[inline]
pub(super) const fn is_deferrable_pure_node(kind: NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Const(_) | NodeKind::Lambda { .. } | NodeKind::LoadParam { .. }
    )
}

pub(super) struct DemandWalker<'a> {
    module: &'a ZirModule,
    patch_callees: &'a [Vec<FuncId>],
    extra_callees: &'a [Vec<FuncId>],
    reach: &'a mut Reachability,
    listed_nodes: Vec<bool>,
    demanded_values: Vec<bool>,
    func_queue: Vec<FuncId>,
    region_stack: Vec<RegionId>,
    value_stack: Vec<ValueId>,
}

impl<'a> DemandWalker<'a> {
    pub(super) fn new(
        module: &'a ZirModule,
        patch_callees: &'a [Vec<FuncId>],
        extra_callees: &'a [Vec<FuncId>],
        reach: &'a mut Reachability,
        func_queue: Vec<FuncId>,
    ) -> Self {
        Self {
            module,
            patch_callees,
            extra_callees,
            reach,
            listed_nodes: vec![false; module.nodes.len()],
            demanded_values: vec![false; module.values.len()],
            func_queue,
            region_stack: Vec::new(),
            value_stack: Vec::new(),
        }
    }

    pub(super) fn run(&mut self) -> Result<(), ZirError> {
        let f_count = self.module.funcs.len();
        loop {
            while let Some(fid) = self.func_queue.pop() {
                let fdef = self
                    .module
                    .funcs
                    .get(fid)
                    .ok_or(ZirError::FuncOutOfBounds {
                        func: fid,
                        count: f_count,
                    })?;
                if let Some(callees) = self.extra_callees.get(fid.index()) {
                    for &cfid in callees {
                        enqueue_func(cfid, f_count, self.reach, &mut self.func_queue)?;
                    }
                }
                self.region_stack.push(fdef.body);
                self.drain_regions_and_values()?;
            }
            if !self.demand_live_metadata_refs()? {
                break;
            }
            self.drain_regions_and_values()?;
        }
        Ok(())
    }

    fn drain_regions_and_values(&mut self) -> Result<(), ZirError> {
        while !self.region_stack.is_empty() || !self.value_stack.is_empty() {
            while let Some(rid) = self.region_stack.pop() {
                self.visit_region(rid)?;
            }
            while let Some(vid) = self.value_stack.pop() {
                self.visit_demanded_value(vid)?;
            }
        }
        Ok(())
    }

    fn visit_region(&mut self, rid: RegionId) -> Result<(), ZirError> {
        let f_count = self.module.funcs.len();
        let r_count = self.module.regions.len();
        let n_count = self.module.nodes.len();
        let reg = self
            .module
            .regions
            .get(rid)
            .ok_or(ZirError::RegionOutOfBounds {
                region: rid,
                count: r_count,
            })?;
        if self.reach.regions[rid.index()] {
            return Ok(());
        }
        self.reach.regions[rid.index()] = true;
        self.reach.live_regions += 1;

        if let Some(callees) = self.patch_callees.get(rid.index()) {
            for &callee in callees {
                enqueue_func(callee, f_count, self.reach, &mut self.func_queue)?;
            }
        }
        for &nid in &reg.nodes {
            let node = self
                .module
                .nodes
                .get(nid)
                .ok_or(ZirError::NodeOutOfBounds {
                    node: nid,
                    count: n_count,
                })?;
            self.listed_nodes[nid.index()] = true;
            if !is_deferrable_pure_node(node.kind) {
                self.activate_node(nid)?;
            }
        }
        for &res in &reg.results {
            self.enqueue_value(res)?;
        }
        Ok(())
    }

    fn visit_demanded_value(&mut self, vid: ValueId) -> Result<(), ZirError> {
        let Some(def) = self.module.values.get(vid) else {
            return Ok(());
        };
        if let ValueOrigin::NodeOutput { node: def_nid, .. } = def.origin {
            let def_node = self
                .module
                .nodes
                .get(def_nid)
                .ok_or(ZirError::NodeOutOfBounds {
                    node: def_nid,
                    count: self.module.nodes.len(),
                })?;
            if !self.reach.nodes[def_nid.index()]
                && self.listed_nodes[def_nid.index()]
                && is_deferrable_pure_node(def_node.kind)
            {
                let Some(&reg_live) = self.reach.regions.get(def_node.region.index()) else {
                    return Err(ZirError::RegionOutOfBounds {
                        region: def_node.region,
                        count: self.module.regions.len(),
                    });
                };
                if reg_live {
                    self.activate_node(def_nid)?;
                }
            }
        }
        Ok(())
    }

    fn activate_node(&mut self, nid: NodeId) -> Result<(), ZirError> {
        if self.reach.nodes[nid.index()] {
            return Ok(());
        }
        let node = self
            .module
            .nodes
            .get(nid)
            .ok_or(ZirError::NodeOutOfBounds {
                node: nid,
                count: self.module.nodes.len(),
            })?;
        self.reach.nodes[nid.index()] = true;
        self.reach.live_nodes += 1;

        let in_range = node
            .inputs
            .checked_range(self.module.value_pool.len())
            .ok_or(ZirError::PoolRangeOutOfBounds {
                pool: "value_pool",
                start: node.inputs.start,
                len: node.inputs.len,
                pool_len: self.module.value_pool.len(),
            })?;
        for &inp in &self.module.value_pool[in_range] {
            self.enqueue_value(inp)?;
        }
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } = node.kind
        {
            enqueue_func(
                callee,
                self.module.funcs.len(),
                self.reach,
                &mut self.func_queue,
            )?;
        }
        push_child_regions(self.module, node.kind, &mut self.region_stack)
    }

    fn enqueue_value(&mut self, vid: ValueId) -> Result<(), ZirError> {
        let slot = self
            .demanded_values
            .get_mut(vid.index())
            .ok_or(ZirError::ValueOutOfBounds {
                value: vid,
                count: self.module.values.len(),
            })?;
        if !*slot {
            *slot = true;
            self.value_stack.push(vid);
        }
        Ok(())
    }

    fn value_is_live(&self, vid: ValueId) -> bool {
        let Some(def) = self.module.values.get(vid) else {
            return false;
        };
        if !self
            .reach
            .regions
            .get(def.region.index())
            .copied()
            .unwrap_or(false)
        {
            return false;
        }
        match def.origin {
            ValueOrigin::RegionParam { .. } => true,
            ValueOrigin::NodeOutput { node, .. } => {
                self.reach.nodes.get(node.index()).copied().unwrap_or(false)
            }
        }
    }

    fn demand_if_region_live(&mut self, vid: ValueId) -> bool {
        let Some(def) = self.module.values.get(vid) else {
            return false;
        };
        if !self
            .reach
            .regions
            .get(def.region.index())
            .copied()
            .unwrap_or(false)
        {
            return false;
        }
        if !self.demanded_values[vid.index()] {
            self.demanded_values[vid.index()] = true;
            self.value_stack.push(vid);
            return true;
        }
        false
    }

    fn demand_live_metadata_refs(&mut self) -> Result<bool, ZirError> {
        if self.module.keypaths.is_empty()
            && self.module.ddg_ranks.is_empty()
            && self.module.par_fork_plans.is_empty()
            && self.module.patch_plans.is_empty()
            && self.module.splice_plans.is_empty()
        {
            return Ok(false);
        }
        let mut changed = false;
        for kp in &self.module.keypaths {
            if !self.value_is_live(kp.value) {
                continue;
            }
            if let Some(src) = kp.source {
                changed |= self.demand_if_region_live(src);
            }
            for step in kp.keypath.as_slice() {
                if let KeyStep::DynamicKey(dyn_val) = step {
                    changed |= self.demand_if_region_live(*dyn_val);
                }
            }
        }
        for rank in &self.module.ddg_ranks {
            if self.value_is_live(rank.value)
                && let Some(src) = rank.source
            {
                changed |= self.demand_if_region_live(src);
            }
        }
        for pf in &self.module.par_fork_plans {
            if self
                .reach
                .nodes
                .get(pf.node.index())
                .copied()
                .unwrap_or(false)
                && let Some(guard) = pf.guard
            {
                changed |= self.demand_if_region_live(guard);
            }
        }
        for plan in &self.module.patch_plans {
            if let Some(spec) = &plan.dynamic_delta {
                changed |= self.demand_dynamic_patch(spec);
            }
        }
        for plan in &self.module.splice_plans {
            if let Some(spec) = &plan.inner.dynamic_delta {
                changed |= self.demand_dynamic_patch(spec);
            }
        }
        Ok(changed)
    }

    fn demand_dynamic_patch(&mut self, spec: &DynamicPatchSpec) -> bool {
        let mut changed = self.demand_if_region_live(spec.delta_src);
        if let Some(base) = spec.base_version_edge {
            changed |= self.demand_if_region_live(base);
        }
        if let Some(post) = spec.post_version_edge {
            changed |= self.demand_if_region_live(post);
        }
        changed
    }
}

fn push_child_regions(
    module: &ZirModule,
    kind: NodeKind,
    region_stack: &mut Vec<RegionId>,
) -> Result<(), ZirError> {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => region_stack.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            let slice = checked_region_slice(module, branches)?;
            region_stack.extend_from_slice(slice);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            region_stack.push(body);
            let arm_slice = module
                .else_arms(arms)
                .ok_or(ZirError::PoolRangeOutOfBounds {
                    pool: "else_arm_pool",
                    start: arms.start,
                    len: arms.len,
                    pool_len: module.else_arm_pool.len(),
                })?;
            for arm in arm_slice {
                region_stack.push(arm.handler);
            }
            if let Some(def_region) = default_arm {
                region_stack.push(def_region);
            }
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
    Ok(())
}

/// Checks in `O(N + C)` whether `module.consts` contains any unreferenced
/// constant or duplicate [`crate::ConstVal`] among live `Const` nodes.
pub(super) fn consts_need_compaction(
    module: &ZirModule,
    reach: &Reachability,
) -> Result<bool, ZirError> {
    let c_count = module.consts.len();
    if c_count == 0 {
        return Ok(false);
    }
    let mut seen_cid = vec![false; c_count];
    let mut live_cids = 0usize;
    let mut seen_vals: FastHashSet<ConstValRef<'_>> =
        FastHashSet::with_capacity_and_hasher(c_count, Default::default());
    for (nid, node) in module.nodes.iter_enumerated() {
        if !reach.nodes[nid.index()] {
            continue;
        }
        if let NodeKind::Const(cid) = node.kind {
            let val = module.consts.get(cid).ok_or(ZirError::ConstOutOfBounds {
                constant: cid,
                count: c_count,
            })?;
            if !seen_cid[cid.index()] {
                seen_cid[cid.index()] = true;
                live_cids += 1;
                if !seen_vals.insert(ConstValRef(val)) {
                    return Ok(true);
                }
            }
        }
    }
    Ok(live_cids < c_count)
}
