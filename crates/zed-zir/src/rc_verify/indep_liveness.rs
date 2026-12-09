//! Independent `O(E log D)` outer-reference liveness walk and region-postorder
//! verification for [`crate::rc_verify`] (`S4-13`, `PB10 P1-1`).
//!
//! Operates directly on raw [`ZirModule`] arenas without calling
//! [`crate::rc_liveness`], ensuring bugs or corrupted assumptions in the RC
//! planner's liveness pass cannot escape verification.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_ds::{BitSet, DenseMap, Id};

use crate::ir::{NodeKind, RegionId, RegionKind, ValueId, ZirModule};
use crate::rc_liveness::ModuleLiveness;
use crate::rc_model::RcPlanError;
use crate::rc_reuse::RcOp;
use crate::rc_verify_ext::VerifyExt;

/// Independently computed bottom-up region postorder, binary-lifting tree,
/// Euler-tour use index, and sparse per-region outer-reference capture sets.
pub(super) struct IndepLiveness {
    pub(super) region_postorder: Vec<RegionId>,
    outer_live_in: DenseMap<RegionId, Vec<ValueId>>,
    top_captures: DenseMap<RegionId, Vec<ValueId>>,
    depth: Vec<u32>,
    tin: Vec<u32>,
    tout: Vec<u32>,
    up: Vec<Vec<u32>>,
    use_regions: Vec<Vec<(u32, RegionId)>>,
}

impl IndepLiveness {
    /// Walks `module` directly in `O((R + E) log D)` without invoking [`crate::rc_liveness`].
    pub(super) fn compute(module: &ZirModule) -> Self {
        let r_count = module.regions.len();
        let (children, parent) = build_children_and_parent(module, r_count);
        let (region_postorder, depth, tin, tout, nearest_lam) =
            walk_postorder_and_euler(module, &children, &parent, r_count);
        let up = build_lift_table(&parent, &depth);
        let mut live = Self {
            region_postorder,
            outer_live_in: DenseMap::with_capacity(r_count),
            top_captures: DenseMap::with_capacity(r_count),
            depth,
            tin,
            tout,
            up,
            use_regions: vec![Vec::new(); module.values.len()],
        };
        live.populate_sparse_outer(module, &parent, &nearest_lam);
        live
    }

    /// Returns the sparse outer capture set (`direct ∪ top_captures ∪ lambda_captures`).
    pub(super) fn outer_live_in(&self, rid: RegionId) -> &[ValueId] {
        self.outer_live_in.get(rid).map_or(&[], Vec::as_slice)
    }

    /// Returns values defined in `parent(rid)` referenced anywhere in `rid`'s subtree.
    pub(super) fn top_captures(&self, rid: RegionId) -> &[ValueId] {
        self.top_captures.get(rid).map_or(&[], Vec::as_slice)
    }

    /// Collects all tracked moved/restituted/residual outer values of `rid` and maps
    /// each direct child of `rid` to the tracked subset used inside that child.
    pub(super) fn region_tracked_child_uses(
        &self,
        module: &ZirModule,
        ext: &VerifyExt,
        rid: RegionId,
        entry_ops: &[RcOp],
    ) -> BTreeMap<RegionId, Vec<ValueId>> {
        let mut tracked: Vec<ValueId> = ext.moved_outer_for(rid).to_vec();
        for &op in entry_ops {
            if let RcOp::Restitute { value, .. } = op
                && module.values.get(value).is_some_and(|d| d.region != rid)
            {
                tracked.push(value);
            }
        }
        if let Some((shells, false)) = ext.else_shells_for_region(rid) {
            for &agg in shells.keys() {
                if module.values.get(agg).is_some_and(|d| d.region != rid) {
                    tracked.push(agg);
                }
            }
        }
        tracked.sort_unstable();
        tracked.dedup();
        self.collect_child_uses_for_tracked(rid, &tracked)
    }

    /// Maps each direct child of `rid` to the sorted, deduplicated tracked values
    /// used in its subtree. For each value, the first hit in a child skips to
    /// the end of that child's Euler interval in the sorted use list.
    pub(super) fn collect_child_uses_for_tracked(
        &self,
        rid: RegionId,
        tracked: &[ValueId],
    ) -> BTreeMap<RegionId, Vec<ValueId>> {
        let mut out: BTreeMap<RegionId, Vec<ValueId>> = BTreeMap::new();
        if tracked.is_empty() {
            return out;
        }
        let lo = self.tin.get(rid.index()).copied().unwrap_or(0);
        let hi = self.tout.get(rid.index()).copied().unwrap_or(0);
        let child_depth = self
            .depth
            .get(rid.index())
            .copied()
            .unwrap_or(0)
            .saturating_add(1);
        for &vid in tracked {
            let Some(uses) = self.use_regions.get(vid.index()) else {
                continue;
            };
            let mut pos = uses.partition_point(|&(t, _)| t < lo);
            while let Some(&(t, u)) = uses.get(pos) {
                if t >= hi {
                    break;
                }
                if u != rid {
                    let child = self.lift_to(u, child_depth);
                    out.entry(child).or_default().push(vid);
                    let c_out = self.tout.get(child.index()).copied().unwrap_or(hi);
                    let next = uses.partition_point(|&(t2, _)| t2 < c_out);
                    pos = next.max(pos + 1);
                    continue;
                }
                pos += 1;
            }
        }
        for vs in out.values_mut() {
            vs.sort_unstable();
            vs.dedup();
        }
        out
    }

    /// Rejects any `NodeKind::Lambda` whose body subtree references an outer
    /// value not captured in `Lambda.inputs`.
    pub(super) fn check_no_uncaptured_lambda_refs(
        &self,
        module: &ZirModule,
    ) -> Result<(), RcPlanError> {
        for (nid, node) in module.nodes.iter_enumerated() {
            if let NodeKind::Lambda { body, .. } = node.kind
                && let Some(&value) = self.outer_live_in(body).first()
            {
                return Err(RcPlanError::UncapturedLambdaOuterRef {
                    region: body,
                    node: nid,
                    value,
                });
            }
        }
        Ok(())
    }

    /// Cross-checks a planner-supplied [`ModuleLiveness`] against this
    /// independent walk, rejecting missing regions or mismatched outer captures.
    pub(super) fn cross_check_liveness(&self, assumed: &ModuleLiveness) -> Result<(), RcPlanError> {
        if assumed.region_postorder.len() != self.region_postorder.len() {
            let missing = self
                .region_postorder
                .iter()
                .copied()
                .find(|rid| !assumed.region_postorder.contains(rid))
                .unwrap_or(RegionId(0));
            return Err(RcPlanError::MissingRegionPlan { region: missing });
        }
        for &rid in &self.region_postorder {
            let Some(reg) = assumed.region(rid) else {
                return Err(RcPlanError::MissingRegionPlan { region: rid });
            };
            let expected = self.outer_live_in(rid);
            if reg.outer_live_in.as_slice() != expected {
                let diff = first_sorted_diff(expected, &reg.outer_live_in);
                return Err(RcPlanError::UseAfterDrop {
                    region: rid,
                    value: diff,
                    node: None,
                });
            }
        }
        Ok(())
    }

    fn lift_to(&self, rid: RegionId, target_depth: u32) -> RegionId {
        let mut cur = rid.index();
        let cur_d = self.depth.get(cur).copied().unwrap_or(0);
        let mut diff = cur_d.saturating_sub(target_depth);
        let mut bit = 0usize;
        while diff > 0 && bit < self.up.len() {
            if (diff & 1) != 0 {
                cur = self.up[bit][cur] as usize;
            }
            diff >>= 1;
            bit += 1;
        }
        RegionId(u32::try_from(cur).unwrap_or(u32::MAX))
    }

    fn populate_sparse_outer(
        &mut self,
        module: &ZirModule,
        parent: &[Option<RegionId>],
        nearest_lam: &[Option<RegionId>],
    ) {
        let r_count = module.regions.len();
        let mut top_lists: Vec<Vec<ValueId>> = vec![Vec::new(); r_count];
        let mut outer_lists: Vec<Vec<ValueId>> = vec![Vec::new(); r_count];
        let mut seen = BitSet::with_capacity(module.values.len());
        let mut touched: Vec<ValueId> = Vec::new();

        for (rid, region) in module.regions.iter_enumerated() {
            let r_tin = self.tin.get(rid.index()).copied().unwrap_or(0);
            collect_direct_refs(module, rid, region, &mut seen, &mut touched);
            for vid in touched.drain(..) {
                seen.remove(vid.index());
                if let Some(uses) = self.use_regions.get_mut(vid.index()) {
                    uses.push((r_tin, rid));
                }
                let Some(def) = module.values.get(vid) else {
                    continue;
                };
                if def.region == rid {
                    continue;
                }
                outer_lists[rid.index()].push(vid);
                let def_d = self.depth.get(def.region.index()).copied().unwrap_or(0);
                let use_d = self.depth.get(rid.index()).copied().unwrap_or(0);
                if use_d > def_d {
                    let top_child = self.lift_to(rid, def_d + 1);
                    if parent.get(top_child.index()).copied().flatten() == Some(def.region) {
                        top_lists[top_child.index()].push(vid);
                        outer_lists[top_child.index()].push(vid);
                    }
                }
                let mut cur_lam = nearest_lam.get(rid.index()).copied().flatten();
                while let Some(lam) = cur_lam {
                    if self.depth.get(lam.index()).copied().unwrap_or(0) <= def_d {
                        break;
                    }
                    outer_lists[lam.index()].push(vid);
                    cur_lam = parent
                        .get(lam.index())
                        .copied()
                        .flatten()
                        .and_then(|p| nearest_lam.get(p.index()).copied().flatten());
                }
            }
        }
        for uses in &mut self.use_regions {
            uses.sort_unstable_by_key(|&(t, _)| t);
        }
        for (i, (mut top, mut outer)) in top_lists.into_iter().zip(outer_lists).enumerate() {
            top.sort_unstable();
            top.dedup();
            outer.sort_unstable();
            outer.dedup();
            let rid = RegionId(u32::try_from(i).unwrap_or(u32::MAX));
            self.top_captures.insert(rid, top);
            self.outer_live_in.insert(rid, outer);
        }
    }
}

fn collect_direct_refs(
    module: &ZirModule,
    rid: RegionId,
    region: &crate::ir::Region,
    seen: &mut BitSet,
    touched: &mut Vec<ValueId>,
) {
    let mut record = |vid: ValueId| {
        if vid.index() < module.values.len() && seen.insert(vid.index()) {
            touched.push(vid);
        }
    };
    for &res in &region.results {
        record(res);
    }
    for &nid in &region.nodes {
        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            record(inp);
        }
        if let Some(node) = module.nodes.get(nid)
            && let NodeKind::LoadParam { index } = node.kind
            && let Some(&p) = module
                .regions
                .get(rid)
                .and_then(|r| r.params.get(index as usize))
        {
            record(p);
        }
    }
}

fn build_children_and_parent(
    module: &ZirModule,
    r_count: usize,
) -> (Vec<Vec<RegionId>>, Vec<Option<RegionId>>) {
    let mut children: Vec<Vec<RegionId>> = vec![Vec::new(); r_count];
    let mut parent: Vec<Option<RegionId>> = vec![None; r_count];
    let mut buf: Vec<RegionId> = Vec::new();
    for (rid, region) in module.regions.iter_enumerated() {
        for &nid in &region.nodes {
            if let Some(node) = module.nodes.get(nid) {
                buf.clear();
                push_direct_children(module, node.kind, &mut buf);
                for &child in &buf {
                    if child.index() < r_count {
                        parent[child.index()] = Some(rid);
                        children[rid.index()].push(child);
                    }
                }
            }
        }
    }
    (children, parent)
}

type WalkResult = (
    Vec<RegionId>,
    Vec<u32>,
    Vec<u32>,
    Vec<u32>,
    Vec<Option<RegionId>>,
);

fn walk_postorder_and_euler(
    module: &ZirModule,
    children: &[Vec<RegionId>],
    parent: &[Option<RegionId>],
    r_count: usize,
) -> WalkResult {
    let mut postorder = Vec::with_capacity(r_count);
    let mut depth = vec![0u32; r_count];
    let mut tin = vec![0u32; r_count];
    let mut tout = vec![0u32; r_count];
    let mut nearest_lam: Vec<Option<RegionId>> = vec![None; r_count];
    let mut visited = BitSet::with_capacity(r_count);
    let mut stack: Vec<(RegionId, bool)> = Vec::new();
    let mut timer = 0u32;

    for (_, func) in module.funcs.iter_enumerated() {
        if !visited.insert(func.body.index()) {
            continue;
        }
        stack.push((func.body, false));
        while let Some((rid, expanded)) = stack.pop() {
            let idx = rid.index();
            if expanded {
                tout[idx] = timer;
                postorder.push(rid);
                continue;
            }
            tin[idx] = timer;
            timer = timer.saturating_add(1);
            let is_lam = module
                .regions
                .get(rid)
                .is_some_and(|r| r.kind == RegionKind::Lambda);
            nearest_lam[idx] = if is_lam {
                Some(rid)
            } else {
                parent[idx].and_then(|p| nearest_lam[p.index()])
            };
            stack.push((rid, true));
            for &child in children[idx].iter().rev() {
                if visited.insert(child.index()) {
                    depth[child.index()] = depth[idx].saturating_add(1);
                    stack.push((child, false));
                }
            }
        }
    }
    (postorder, depth, tin, tout, nearest_lam)
}

fn build_lift_table(parent: &[Option<RegionId>], depth: &[u32]) -> Vec<Vec<u32>> {
    let r_count = parent.len();
    let max_d = depth.iter().copied().max().unwrap_or(0);
    if r_count == 0 || max_d == 0 {
        return Vec::new();
    }
    let levels = (32 - max_d.leading_zeros()) as usize;
    let mut up: Vec<Vec<u32>> = Vec::with_capacity(levels);
    let mut l0 = Vec::with_capacity(r_count);
    for (i, p) in parent.iter().enumerate() {
        l0.push(p.map_or(u32::try_from(i).unwrap_or(u32::MAX), |r| r.0));
    }
    up.push(l0);
    for k in 1..levels {
        let prev = &up[k - 1];
        let mut cur = Vec::with_capacity(r_count);
        for &anc in prev {
            cur.push(prev[anc as usize]);
        }
        up.push(cur);
    }
    up
}

pub(super) fn push_direct_children(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => out.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            if let Some(def) = default_arm {
                out.push(def);
            }
        }
        _ => {}
    }
}

fn first_sorted_diff(a: &[ValueId], b: &[ValueId]) -> ValueId {
    for (&x, &y) in a.iter().zip(b.iter()) {
        if x != y {
            return x.min(y);
        }
    }
    if a.len() > b.len() {
        a[b.len()]
    } else {
        b[a.len()]
    }
}
