//! Remap and keypath provenance preservation across contification rewrites.
//!
//! Indexes source [`crate::NodeRemapInfo`] and [`crate::ValueKeyPath`] tables in
//! `O(|remaps| + |keypaths|)` (zero work when empty) so every emitted node and
//! freshly created SSA value in the rewritten module retains its exact remap
//! certificates, collision metadata, and remapped dynamic keypath coordinates.

use zed_hash::FastHashMap;
use zed_span::Span;

use crate::contify::{ContifyDecision, PlannedContify, rid_idx};
use crate::contify_flow::ValFlow;
use crate::contify_lower::{ExitId, ExitSpec, WrapStep, vid_idx};
use crate::contify_rewrite::{RegionFinish, Rewriter};
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, NodeId, RegionId, RegionKind, ValueId, ZirModule};
use crate::keypath::{KeyPath, KeyStep, ValueKeyPath};

/// `O(R + E log E)` Euler-tour reachability index over the tail-lowering forest
/// so `Rewriter` can peel unreachable outer [`crate::contify_lower::ExitSpec`]
/// layers in `O(log E)` per query and lower chained loops in `O(n)` total size.
pub(crate) struct TailReachIndex {
    tail_tin: Vec<u32>,
    tail_tout: Vec<u32>,
    group_call_tins: Vec<Vec<u32>>,
}

impl TailReachIndex {
    pub(crate) fn build(src: &ZirModule, planned: &PlannedContify) -> Self {
        let r_count = src.regions.len();
        let mut children: Vec<Vec<usize>> = vec![Vec::new(); r_count];
        let mut has_parent = vec![false; r_count];
        for (rid, reg) in src.regions.iter_enumerated() {
            let r_i = rid_idx(rid);
            if matches!(reg.kind, RegionKind::GammaBranch | RegionKind::ElseHandler)
                && planned.flow.hierarchy.is_tail_region[r_i]
                && let Some(p) = planned.flow.hierarchy.parent_region[r_i]
            {
                children[rid_idx(p)].push(r_i);
                has_parent[r_i] = true;
            }
        }
        for (l_idx, lam) in planned.flow.lambdas.iter().enumerate() {
            let b_i = rid_idx(lam.body);
            match planned.plan.entries[l_idx].1 {
                ContifyDecision::SingleCall { call_site } => {
                    if let Some(node) = src.nodes.get(call_site) {
                        children[rid_idx(node.region)].push(b_i);
                        has_parent[b_i] = true;
                    }
                }
                ContifyDecision::JoinPoint { .. } | ContifyDecision::LoopScc { .. } => {
                    if let Some((gid, _)) = planned.member_group[l_idx] {
                        let host = planned.groups[gid as usize].host_region;
                        children[rid_idx(host)].push(b_i);
                        has_parent[b_i] = true;
                    }
                }
                ContifyDecision::Kept(_) => {}
            }
        }
        let (tail_tin, tail_tout) = compute_euler_tour(&children, &has_parent);
        let mut group_call_tins = vec![Vec::new(); planned.groups.len()];
        for call in &planned.flow.tail_calls {
            if let Some((gid, _)) = planned.member_group[call.target as usize] {
                group_call_tins[gid as usize].push(tail_tin[rid_idx(call.region)]);
            }
        }
        for tins in &mut group_call_tins {
            tins.sort_unstable();
            tins.dedup();
        }
        Self {
            tail_tin,
            tail_tout,
            group_call_tins,
        }
    }

    pub(crate) fn region_can_reach_group(&self, rid: RegionId, gid: u32) -> bool {
        let lo = self.tail_tin[rid_idx(rid)];
        let hi = self.tail_tout[rid_idx(rid)];
        let tins = &self.group_call_tins[gid as usize];
        let pos = tins.partition_point(|&t| t < lo);
        pos < tins.len() && tins[pos] < hi
    }

    pub(crate) fn group_can_reach_group(
        &self,
        planned: &PlannedContify,
        src_gid: u32,
        target_gid: u32,
    ) -> bool {
        planned.groups[src_gid as usize].members.iter().any(|&m| {
            self.region_can_reach_group(planned.flow.lambdas[m as usize].body, target_gid)
        })
    }
}

fn compute_euler_tour(children: &[Vec<usize>], has_parent: &[bool]) -> (Vec<u32>, Vec<u32>) {
    let n = children.len();
    let mut tin = vec![0u32; n];
    let mut tout = vec![0u32; n];
    let mut visited = vec![false; n];
    let mut timer = 0u32;
    let mut stack: Vec<(usize, bool)> = Vec::new();
    for pass in 0..2 {
        for start in 0..n {
            if visited[start] || (pass == 0 && has_parent[start]) {
                continue;
            }
            stack.push((start, false));
            while let Some((u, leaving)) = stack.pop() {
                if leaving {
                    tout[u] = timer;
                    continue;
                }
                if visited[u] {
                    continue;
                }
                visited[u] = true;
                tin[u] = timer;
                timer = timer.saturating_add(1);
                stack.push((u, true));
                for &c in children[u].iter().rev() {
                    if !visited[c] {
                        stack.push((c, false));
                    }
                }
            }
        }
    }
    (tin, tout)
}

/// Fast lookup tables for source remap and keypath annotations during rewrite.
pub(crate) struct ContifyMetaIndex {
    remap_by_node: FastHashMap<NodeId, usize>,
    keypath_by_val: FastHashMap<ValueId, usize>,
    par_fork_by_node: FastHashMap<NodeId, usize>,
}

impl ContifyMetaIndex {
    pub(crate) fn build(src: &ZirModule) -> Self {
        let mut remap_by_node = FastHashMap::default();
        if !src.remaps.is_empty() {
            remap_by_node.reserve(src.remaps.len());
            for (idx, info) in src.remaps.iter().enumerate() {
                remap_by_node.insert(info.node, idx);
            }
        }
        let mut keypath_by_val = FastHashMap::default();
        if !src.keypaths.is_empty() {
            keypath_by_val.reserve(src.keypaths.len());
            for (idx, kp) in src.keypaths.iter().enumerate() {
                keypath_by_val.insert(kp.value, idx);
            }
        }
        let mut par_fork_by_node = FastHashMap::default();
        if !src.par_fork_plans.is_empty() {
            par_fork_by_node.reserve(src.par_fork_plans.len());
            for (idx, plan) in src.par_fork_plans.iter().enumerate() {
                par_fork_by_node.insert(plan.node, idx);
            }
        }
        Self {
            remap_by_node,
            keypath_by_val,
            par_fork_by_node,
        }
    }

    pub(crate) fn remap_index(&self, old_node: NodeId) -> Option<usize> {
        self.remap_by_node.get(&old_node).copied()
    }

    pub(crate) fn keypath_index(&self, old_val: ValueId) -> Option<usize> {
        self.keypath_by_val.get(&old_val).copied()
    }

    pub(crate) fn par_fork_index(&self, old_node: NodeId) -> Option<usize> {
        self.par_fork_by_node.get(&old_node).copied()
    }
}

impl RegionFinish {
    pub(crate) fn wrap_if_needed(
        dst_region: RegionId,
        wrap_steps: Vec<WrapStep>,
        span: Span,
        next: Self,
    ) -> Self {
        if wrap_steps.is_empty() {
            next
        } else {
            Self::WrapExit {
                dst_region,
                wrap_steps,
                span,
                next: Box::new(next),
            }
        }
    }
}

impl Rewriter<'_> {
    pub(crate) fn is_contified_lambda_val(&self, old: ValueId) -> bool {
        if let ValFlow::Lambda(l) = self.planned.flow.val_flow[vid_idx(old)] {
            self.planned.plan.entries[l as usize].1.is_contified()
        } else {
            false
        }
    }

    pub(crate) fn map_or_unit(
        &mut self,
        old: ValueId,
        dst_region: RegionId,
        span: Span,
    ) -> ValueId {
        if self.is_contified_lambda_val(old) {
            self.emit_const(
                dst_region,
                ConstVal::Unit,
                EdgeFact::typed(ZirType::Unit),
                span,
            )
        } else {
            self.map_val(old)
        }
    }

    pub(crate) fn peel_exit_for_region(
        &self,
        src_rid: RegionId,
        active: ExitId,
    ) -> (ExitId, Vec<WrapStep>) {
        self.peel_exit_with(active, |gid| {
            self.tail_reach.region_can_reach_group(src_rid, gid)
        })
    }

    pub(crate) fn peel_exit_for_group(
        &self,
        src_gid: u32,
        active: ExitId,
    ) -> (ExitId, Vec<WrapStep>) {
        self.peel_exit_with(active, |gid| {
            self.tail_reach
                .group_can_reach_group(self.planned, src_gid, gid)
        })
    }

    fn peel_exit_with(
        &self,
        active: ExitId,
        mut can_reach: impl FnMut(u32) -> bool,
    ) -> (ExitId, Vec<WrapStep>) {
        let mut cur = active;
        let mut wrap_steps = Vec::new();
        loop {
            match *self.exits.get(cur) {
                ExitSpec::Direct { .. } => break,
                ExitSpec::EnterGroup {
                    group_id,
                    outer_exit,
                } => {
                    if !self.planned.groups[group_id as usize].has_direct_exit
                        || can_reach(group_id)
                    {
                        break;
                    }
                    wrap_steps.push(WrapStep::Enter(group_id));
                    cur = outer_exit;
                }
                ExitSpec::LoopBody {
                    group_id,
                    outer_exit,
                } => {
                    if can_reach(group_id) {
                        break;
                    }
                    wrap_steps.push(WrapStep::Loop(group_id));
                    cur = outer_exit;
                }
            }
        }
        (cur, wrap_steps)
    }

    /// Copies the source [`crate::NodeRemapInfo`] attached to `old_node` onto `new_node`.
    pub(crate) fn copy_remap_if_present(&mut self, old_node: NodeId, new_node: NodeId) {
        let Some(idx) = self.meta.remap_index(old_node) else {
            return;
        };
        let mut info = self.src.remaps[idx].clone();
        info.node = new_node;
        let res = self.builder.attach_remap(info);
        self.record(res, ());
    }

    /// Queues a freshly created `(old_val, new_val)` pair for keypath transfer before
    /// the enclosing region unwinds its value map.
    pub(crate) fn queue_keypath_if_present(&mut self, old_val: ValueId, new_val: ValueId) {
        if let Some(kp_idx) = self.meta.keypath_index(old_val) {
            self.pending_kps.push((kp_idx, new_val));
        }
    }

    /// Remaps and attaches all keypaths queued since `kp_mark` while every value in
    /// the current region and its dominating ancestors is still live in `self.val_map`.
    pub(crate) fn flush_keypaths_since(&mut self, kp_mark: usize) {
        if self.pending_kps.len() <= kp_mark {
            return;
        }
        let drained: Vec<(usize, ValueId)> = self.pending_kps.drain(kp_mark..).collect();
        for (kp_idx, new_val) in drained {
            let src_kp = &self.src.keypaths[kp_idx];
            if let Some(remapped) = remap_keypath(src_kp, new_val, &self.val_map) {
                let res = self.builder.attach_keypath(remapped);
                self.record(res, ());
            }
        }
    }
}

fn remap_keypath(
    src_kp: &ValueKeyPath,
    new_val: ValueId,
    val_map: &[Option<ValueId>],
) -> Option<ValueKeyPath> {
    let new_source = match src_kp.source {
        None => None,
        Some(old_src) => Some(val_map.get(vid_idx(old_src)).copied().flatten()?),
    };
    let mut steps = Vec::with_capacity(src_kp.keypath.as_slice().len());
    for step in src_kp.keypath.as_slice() {
        match step {
            KeyStep::DynamicKey(old_dep) => {
                let mapped = val_map.get(vid_idx(*old_dep)).copied().flatten()?;
                steps.push(KeyStep::DynamicKey(mapped));
            }
            other => steps.push(other.clone()),
        }
    }
    Some(ValueKeyPath {
        value: new_val,
        source: new_source,
        transform: src_kp.transform.clone(),
        keypath: KeyPath::from_steps(steps),
        origin: src_kp.origin,
    })
}
