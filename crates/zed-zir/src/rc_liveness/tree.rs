//! Binary-lifting region hierarchy and Euler-tour capture index for `O(E log D)`
//! outer-reference liveness (`PB10 P1-1`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_ds::{BitSet, DenseMap, Id};

use crate::ir::{NodeId, NodeKind, RegionId, RegionKind, ValueId, ZirModule};

/// Precomputed region-tree hierarchy, binary-lifting ancestor table, Euler-tour
/// subtree intervals, and sparse `O(E)` direct/top/lambda capture tables.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RegionTreeIndex {
    parent: Vec<Option<RegionId>>,
    depth: Vec<u32>,
    tin: Vec<u32>,
    tout: Vec<u32>,
    up: Vec<Vec<u32>>,
    use_regions: Vec<Vec<(u32, RegionId)>>,
    top_captures: DenseMap<RegionId, Vec<ValueId>>,
    outer_live_in: DenseMap<RegionId, Vec<ValueId>>,
}

impl RegionTreeIndex {
    /// Builds the hierarchy, Euler tour, binary-lifting table (`O(R log R)`), and
    /// sparse capture lists (`O(E log D)`) iteratively with zero native recursion.
    pub(crate) fn build(
        module: &ZirModule,
        region_owner: &DenseMap<RegionId, Option<NodeId>>,
        child_links: &[Vec<RegionId>],
        roots: &[RegionId],
    ) -> Self {
        let r_count = module.regions.len();
        let (parent, depth, tin, tout, nearest_lam) =
            build_euler_and_depth(module, region_owner, child_links, roots, r_count);
        let up = build_binary_lifting(&parent, &depth);
        let mut idx = Self {
            parent,
            depth,
            tin,
            tout,
            up,
            use_regions: vec![Vec::new(); module.values.len()],
            top_captures: DenseMap::with_capacity(r_count),
            outer_live_in: DenseMap::with_capacity(r_count),
        };
        idx.populate_captures(module, &nearest_lam);
        idx
    }

    pub(crate) fn parent_of(&self, rid: RegionId) -> Option<RegionId> {
        self.parent.get(rid.index()).copied().flatten()
    }

    pub(crate) fn depth_of(&self, rid: RegionId) -> u32 {
        self.depth.get(rid.index()).copied().unwrap_or(0)
    }

    pub(crate) fn tin_of(&self, rid: RegionId) -> u32 {
        self.tin.get(rid.index()).copied().unwrap_or(0)
    }

    pub(crate) fn tout_of(&self, rid: RegionId) -> u32 {
        self.tout.get(rid.index()).copied().unwrap_or(0)
    }

    /// Sorted, deduplicated values defined in `parent(rid)` used in `rid`'s subtree.
    pub(crate) fn top_captures(&self, rid: RegionId) -> &[ValueId] {
        self.top_captures.get(rid).map_or(&[], Vec::as_slice)
    }

    /// Sparse `outer_live_in(rid) = direct_outer(rid) ∪ top_captures(rid) ∪ lambda_captures(rid)`.
    pub(crate) fn outer_live_in(&self, rid: RegionId) -> &[ValueId] {
        self.outer_live_in.get(rid).map_or(&[], Vec::as_slice)
    }

    /// Returns `true` iff `vid` is directly referenced anywhere inside `rid`'s subtree
    /// in strictly `O(log deg(vid))` time via Euler-tour binary search.
    pub(crate) fn region_subtree_uses(&self, rid: RegionId, vid: ValueId) -> bool {
        let Some(uses) = self.use_regions.get(vid.index()) else {
            return false;
        };
        let lo = self.tin_of(rid);
        let hi = self.tout_of(rid);
        let pos = uses.partition_point(|&(t, _)| t < lo);
        uses.get(pos).is_some_and(|&(t, _)| t < hi)
    }

    /// Lifts `rid` up the region tree to `target_depth` (`<= depth(rid)`) in `O(log D)`.
    pub(crate) fn lift_to_depth(&self, rid: RegionId, target_depth: u32) -> RegionId {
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

    /// Maps each direct child of `rid` to the sorted, deduplicated tracked values
    /// used in its subtree. For each value, the first hit in a child skips to
    /// the end of that child's Euler interval in the sorted use list.
    pub(crate) fn collect_child_uses_for_tracked(
        &self,
        rid: RegionId,
        tracked: &[ValueId],
    ) -> BTreeMap<RegionId, Vec<ValueId>> {
        let mut out: BTreeMap<RegionId, Vec<ValueId>> = BTreeMap::new();
        if tracked.is_empty() {
            return out;
        }
        let lo = self.tin_of(rid);
        let hi = self.tout_of(rid);
        let child_depth = self.depth_of(rid).saturating_add(1);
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
                    let child = self.lift_to_depth(u, child_depth);
                    out.entry(child).or_default().push(vid);
                    let c_out = self.tout_of(child);
                    let next = uses.partition_point(|&(t2, _)| t2 < c_out);
                    pos = next.max(pos + 1);
                    continue;
                }
                pos += 1;
            }
        }
        for vals in out.values_mut() {
            vals.sort_unstable();
            vals.dedup();
        }
        out
    }

    fn populate_captures(&mut self, module: &ZirModule, nearest_lam: &[Option<RegionId>]) {
        let r_count = module.regions.len();
        let mut top_lists: Vec<Vec<ValueId>> = vec![Vec::new(); r_count];
        let mut outer_lists: Vec<Vec<ValueId>> = vec![Vec::new(); r_count];
        let mut seen = BitSet::with_capacity(module.values.len());
        let mut touched: Vec<ValueId> = Vec::new();

        for (rid, region) in module.regions.iter_enumerated() {
            let r_tin = self.tin_of(rid);
            collect_region_direct_uses(module, rid, region, &mut seen, &mut touched);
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
                let def_d = self.depth_of(def.region);
                let use_d = self.depth_of(rid);
                if use_d > def_d {
                    let top_child = self.lift_to_depth(rid, def_d + 1);
                    if self.parent_of(top_child) == Some(def.region) {
                        top_lists[top_child.index()].push(vid);
                        outer_lists[top_child.index()].push(vid);
                    }
                }
                let mut cur_lam = nearest_lam.get(rid.index()).copied().flatten();
                while let Some(lam) = cur_lam {
                    if self.depth_of(lam) <= def_d {
                        break;
                    }
                    outer_lists[lam.index()].push(vid);
                    cur_lam = self
                        .parent_of(lam)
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

fn collect_region_direct_uses(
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

type EulerTables = (
    Vec<Option<RegionId>>,
    Vec<u32>,
    Vec<u32>,
    Vec<u32>,
    Vec<Option<RegionId>>,
);

fn build_euler_and_depth(
    module: &ZirModule,
    region_owner: &DenseMap<RegionId, Option<NodeId>>,
    child_links: &[Vec<RegionId>],
    roots: &[RegionId],
    r_count: usize,
) -> EulerTables {
    let mut parent: Vec<Option<RegionId>> = vec![None; r_count];
    for (rid, _) in module.regions.iter_enumerated() {
        if let Some(Some(owner_nid)) = region_owner.get(rid)
            && let Some(node) = module.nodes.get(*owner_nid)
        {
            parent[rid.index()] = Some(node.region);
        }
    }
    let mut depth = vec![0u32; r_count];
    let mut tin = vec![0u32; r_count];
    let mut tout = vec![0u32; r_count];
    let mut nearest_lam: Vec<Option<RegionId>> = vec![None; r_count];
    let mut visited = BitSet::with_capacity(r_count);
    let mut stack: Vec<(RegionId, bool)> = Vec::new();
    let mut timer = 0u32;

    for &root in roots {
        if !visited.insert(root.index()) {
            continue;
        }
        stack.push((root, false));
        while let Some((rid, exiting)) = stack.pop() {
            let idx = rid.index();
            if exiting {
                tout[idx] = timer;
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
            for &child in child_links[idx].iter().rev() {
                if visited.insert(child.index()) {
                    depth[child.index()] = depth[idx].saturating_add(1);
                    stack.push((child, false));
                }
            }
        }
    }
    (parent, depth, tin, tout, nearest_lam)
}

fn build_binary_lifting(parent: &[Option<RegionId>], depth: &[u32]) -> Vec<Vec<u32>> {
    let r_count = parent.len();
    let max_d = depth.iter().copied().max().unwrap_or(0);
    if r_count == 0 || max_d == 0 {
        return Vec::new();
    }
    let levels = (32 - max_d.leading_zeros()) as usize;
    let mut up: Vec<Vec<u32>> = Vec::with_capacity(levels);
    let mut level0 = Vec::with_capacity(r_count);
    for (i, p) in parent.iter().enumerate() {
        level0.push(p.map_or(u32::try_from(i).unwrap_or(u32::MAX), |r| r.0));
    }
    up.push(level0);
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
