//! Iterative `O(V + E)` backward demand and last-use analysis over RVSDG regions.
//!
//! Computes deterministic topological node schedules (via [`zed_ds::topo_sort`]
//! when a region's node list is not already ordered, including intra-region
//! dependencies induced by child-region `outer_live_in` captures), per-region
//! live-in/live-out demand summaries, direct outer-region captures, and exact
//! [`LastUseSite`] positions for every [`ValueId`] in a [`ZirModule`].

mod schedule;
mod tree;

use std::collections::BTreeMap;

use zed_ds::{BitSet, DenseMap, DiGraphBuilder, Id, NodeId as DsNodeId, topo_sort};

use crate::error::ZirError;
use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::validate::for_each_child_region;

use self::schedule::tighten_region_order;
use self::tree::RegionTreeIndex;

/// Final reference point of a [`ValueId`] within its defining region.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum LastUseSite {
    /// Value is never referenced inside its defining region or its results.
    #[default]
    Unused,
    /// Value is last referenced by `node` at topological index `pos`.
    Node {
        /// Consuming or borrowing node.
        node: NodeId,
        /// Zero-based index of `node` in [`RegionLiveness::node_order`].
        pos: u32,
    },
    /// Value is yielded in `region.results` and stays live until region exit.
    RegionExit,
}

/// Per-region backward liveness summary and canonical topological node schedule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegionLiveness {
    /// Topological execution order of nodes owned by this region.
    pub node_order: Vec<NodeId>,
    /// Bit `i` is set iff `region.params[i]` is demanded in this region or a child.
    pub live_in_params: BitSet,
    /// Sorted, deduplicated outer-region values directly referenced in this subtree.
    pub outer_live_in: Vec<ValueId>,
    /// Deduplicated values yielded by `region.results`.
    pub live_out: Vec<ValueId>,
}

/// Complete module-wide liveness and last-use analysis result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleLiveness {
    /// Per-region demand summaries and topological node schedules.
    pub regions: DenseMap<RegionId, RegionLiveness>,
    /// Exact last-use site of every value within its defining region.
    pub last_use: DenseMap<ValueId, LastUseSite>,
    /// Bottom-up postorder of all regions (children strictly before parents).
    pub region_postorder: Vec<RegionId>,
    /// Enclosing structural node owning each child region (`None` for root/function regions).
    pub region_owner: DenseMap<RegionId, Option<NodeId>>,
    /// Binary-lifting hierarchy and Euler-tour capture index (`O(E log D)`).
    pub(crate) tree: RegionTreeIndex,
}

impl ModuleLiveness {
    /// Returns the liveness summary for `region`, if present.
    #[must_use]
    pub fn region(&self, region: RegionId) -> Option<&RegionLiveness> {
        self.regions.get(region)
    }

    /// Returns sorted, deduplicated values defined in `parent(rid)` used inside `rid`'s subtree.
    #[must_use]
    pub(crate) fn top_captures(&self, rid: RegionId) -> &[ValueId] {
        self.tree.top_captures(rid)
    }

    /// Returns `true` iff `vid` is referenced anywhere inside `rid`'s subtree (`O(log deg)`).
    #[must_use]
    pub(crate) fn region_subtree_uses(&self, rid: RegionId, vid: ValueId) -> bool {
        self.tree.region_subtree_uses(rid, vid)
    }

    /// Returns the direct parent of `rid` in the region tree (`None` for roots).
    #[must_use]
    pub(crate) fn region_parent(&self, rid: RegionId) -> Option<RegionId> {
        self.tree.parent_of(rid)
    }

    /// Returns the nesting depth of `rid` (`0` for root/function regions).
    #[must_use]
    pub(crate) fn region_depth(&self, rid: RegionId) -> u32 {
        self.tree.depth_of(rid)
    }

    /// Returns the Euler-tour entry/exit interval `[tin, tout)` of `rid`.
    #[must_use]
    pub(crate) fn region_tin_tout(&self, rid: RegionId) -> (u32, u32) {
        (self.tree.tin_of(rid), self.tree.tout_of(rid))
    }

    /// Maps direct children of `rid` to tracked moved/restituted outer values used in each child.
    #[must_use]
    pub(crate) fn collect_child_uses_for_tracked(
        &self,
        rid: RegionId,
        tracked: &[ValueId],
    ) -> BTreeMap<RegionId, Vec<ValueId>> {
        self.tree.collect_child_uses_for_tracked(rid, tracked)
    }

    /// Returns the [`LastUseSite`] of `value` within its defining region.
    #[must_use]
    pub fn last_use(&self, value: ValueId) -> LastUseSite {
        self.last_use
            .get(value)
            .copied()
            .unwrap_or(LastUseSite::Unused)
    }

    /// Returns `true` when `value` (defined in the current region) remains live
    /// strictly after topological node position `pos`.
    #[must_use]
    pub fn is_live_after(&self, value: ValueId, pos: u32) -> bool {
        match self.last_use(value) {
            LastUseSite::Unused => false,
            LastUseSite::Node { pos: last, .. } => last > pos,
            LastUseSite::RegionExit => true,
        }
    }
}

/// Runs iterative `O((V + E) log D)` backward liveness and last-use analysis across a
/// validated [`ZirModule`].
pub fn analyze_liveness(module: &ZirModule) -> Result<ModuleLiveness, ZirError> {
    let (region_postorder, region_owner, child_links, roots) = compute_region_postorder(module)?;
    let tree = RegionTreeIndex::build(module, &region_owner, &child_links, &roots);
    let mut regions: DenseMap<RegionId, RegionLiveness> =
        DenseMap::with_capacity(module.regions.len());
    let mut last_use: DenseMap<ValueId, LastUseSite> = DenseMap::with_capacity(module.values.len());
    for (vid, _) in module.values.iter_enumerated() {
        last_use.insert(vid, LastUseSite::Unused);
    }

    let mut local_pos = vec![u32::MAX; module.nodes.len()];
    let mut seen = BitSet::with_capacity(module.values.len());
    let mut touched: Vec<ValueId> = Vec::new();
    let mut child_buf: Vec<RegionId> = Vec::new();

    for &rid in &region_postorder {
        let sc = (&mut local_pos[..], &mut child_buf, &mut seen, &mut touched);
        let node_order = compute_region_order(module, rid, &tree, sc)?;
        let summary = analyze_single_region(
            module,
            rid,
            node_order,
            &tree,
            &mut last_use,
            &mut seen,
            &mut touched,
            &mut child_buf,
        )?;
        regions.insert(rid, summary);
    }

    Ok(ModuleLiveness {
        regions,
        last_use,
        region_postorder,
        region_owner,
        tree,
    })
}

/// Appends every direct child [`RegionId`] owned by `kind` in deterministic order.
pub(crate) fn collect_child_regions(
    module: &ZirModule,
    kind: NodeKind,
    out: &mut Vec<RegionId>,
) -> Result<(), ZirError> {
    for_each_child_region(module, kind, |child, _| {
        out.push(child);
        Ok(())
    })
}

type RegionPostorder = (
    Vec<RegionId>,
    DenseMap<RegionId, Option<NodeId>>,
    Vec<Vec<RegionId>>,
    Vec<RegionId>,
);

fn compute_region_postorder(module: &ZirModule) -> Result<RegionPostorder, ZirError> {
    let r_count = module.regions.len();
    let mut region_owner: DenseMap<RegionId, Option<NodeId>> = DenseMap::with_capacity(r_count);
    for (rid, _) in module.regions.iter_enumerated() {
        region_owner.insert(rid, None);
    }
    let mut child_links: Vec<Vec<RegionId>> = vec![Vec::new(); r_count];
    for (rid, region) in module.regions.iter_enumerated() {
        for &nid in &region.nodes {
            let node = module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
                node: nid,
                count: module.nodes.len(),
            })?;
            for_each_child_region(module, node.kind, |child, _| {
                if child.index() >= r_count {
                    return Err(ZirError::RegionOutOfBounds {
                        region: child,
                        count: r_count,
                    });
                }
                region_owner.insert(child, Some(nid));
                child_links[rid.index()].push(child);
                Ok(())
            })?;
        }
    }

    let mut roots: Vec<RegionId> = Vec::with_capacity(module.funcs.len());
    let mut queued = BitSet::with_capacity(r_count);
    for (_, func) in module.funcs.iter_enumerated() {
        if queued.insert(func.body.index()) {
            roots.push(func.body);
        }
    }
    for (rid, _) in module.regions.iter_enumerated() {
        if region_owner.get(rid).copied().flatten().is_none() && queued.insert(rid.index()) {
            roots.push(rid);
        }
    }

    let mut postorder = Vec::with_capacity(r_count);
    let mut visited = BitSet::with_capacity(r_count);
    let mut stack: Vec<(RegionId, bool)> = Vec::new();
    for &root in &roots {
        if !visited.insert(root.index()) {
            continue;
        }
        stack.push((root, false));
        while let Some((rid, expanded)) = stack.pop() {
            if expanded {
                postorder.push(rid);
                continue;
            }
            stack.push((rid, true));
            for &child in child_links[rid.index()].iter().rev() {
                if visited.insert(child.index()) {
                    stack.push((child, false));
                }
            }
        }
    }
    Ok((postorder, region_owner, child_links, roots))
}

fn compute_region_order(
    module: &ZirModule,
    rid: RegionId,
    tree: &RegionTreeIndex,
    (local_pos, child_buf, seen, touched): (
        &mut [u32],
        &mut Vec<RegionId>,
        &mut BitSet,
        &mut Vec<ValueId>,
    ),
) -> Result<Vec<NodeId>, ZirError> {
    let region = module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
        region: rid,
        count: module.regions.len(),
    })?;
    let n = region.nodes.len();
    for (pos, &nid) in region.nodes.iter().enumerate() {
        local_pos[nid.index()] = u32::try_from(pos).unwrap_or(u32::MAX);
    }

    let mut already_ordered = true;
    for (u_pos, &nid) in region.nodes.iter().enumerate() {
        for_each_local_producer_tree(module, rid, nid, tree, child_buf, |def_nid| {
            if (local_pos[def_nid.index()] as usize) >= u_pos {
                already_ordered = false;
            }
        })?;
        if !already_ordered {
            break;
        }
    }

    let order = if already_ordered {
        region.nodes.clone()
    } else {
        let mut gb = DiGraphBuilder::with_nodes(n);
        for (u_pos, &nid) in region.nodes.iter().enumerate() {
            let u_ds = DsNodeId(u32::try_from(u_pos).unwrap_or(u32::MAX));
            for_each_local_producer_tree(module, rid, nid, tree, child_buf, |def_nid| {
                gb.add_edge(DsNodeId(local_pos[def_nid.index()]), u_ds);
            })?;
        }
        let sorted = topo_sort(&gb.build()).map_err(|cycle| ZirError::ValueCycle {
            region: rid,
            nodes: cycle.into_iter().map(|c| region.nodes[c.index()]).collect(),
        })?;
        sorted
            .into_iter()
            .map(|c| region.nodes[c.index()])
            .collect()
    };

    for &nid in &region.nodes {
        local_pos[nid.index()] = u32::MAX;
    }
    tighten_region_order(
        module,
        rid,
        region,
        order,
        tree,
        (local_pos, child_buf, seen, touched),
    )
}

fn for_each_local_producer_tree(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    tree: &RegionTreeIndex,
    child_buf: &mut Vec<RegionId>,
    mut f: impl FnMut(NodeId),
) -> Result<(), ZirError> {
    let mut emit_if_local = |vid: ValueId| {
        if let Some(def) = module.values.get(vid)
            && def.region == rid
            && let ValueOrigin::NodeOutput { node: def_nid, .. } = def.origin
        {
            f(def_nid);
        }
    };
    for &inp in module.node_inputs(nid).unwrap_or(&[]) {
        emit_if_local(inp);
    }
    if let Some(node) = module.nodes.get(nid) {
        child_buf.clear();
        collect_child_regions(module, node.kind, child_buf)?;
        for &child in child_buf.iter() {
            for &ov in tree.top_captures(child) {
                emit_if_local(ov);
            }
        }
    }
    Ok(())
}

/// Visits every local producer node `def_nid` in `rid` referenced by `nid`
/// directly via `node_inputs` or indirectly via child-region `top_captures`.
pub(crate) fn for_each_local_producer(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    liveness: &ModuleLiveness,
    child_buf: &mut Vec<RegionId>,
    f: impl FnMut(NodeId),
) -> Result<(), ZirError> {
    for_each_local_producer_tree(module, rid, nid, &liveness.tree, child_buf, f)
}

#[expect(
    clippy::too_many_arguments,
    reason = "backward region pass shares reusable scratch buffers for strict O(V + E) work"
)]
fn analyze_single_region(
    module: &ZirModule,
    rid: RegionId,
    node_order: Vec<NodeId>,
    tree: &RegionTreeIndex,
    last_use: &mut DenseMap<ValueId, LastUseSite>,
    seen: &mut BitSet,
    touched: &mut Vec<ValueId>,
    child_buf: &mut Vec<RegionId>,
) -> Result<RegionLiveness, ZirError> {
    let region = module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
        region: rid,
        count: module.regions.len(),
    })?;
    let mut live_out: Vec<ValueId> = Vec::with_capacity(region.results.len());

    for &res in &region.results {
        if record_use(
            module,
            rid,
            res,
            LastUseSite::RegionExit,
            last_use,
            seen,
            touched,
        )? {
            live_out.push(res);
        }
    }

    for (pos_usize, &nid) in node_order.iter().enumerate().rev() {
        let pos = u32::try_from(pos_usize).unwrap_or(u32::MAX);
        record_node_uses(
            module,
            rid,
            region,
            nid,
            LastUseSite::Node { node: nid, pos },
            tree,
            last_use,
            seen,
            touched,
            child_buf,
        )?;
    }

    let mut live_in_params = BitSet::with_capacity(region.params.len());
    for (idx, &param) in region.params.iter().enumerate() {
        if seen.contains(param.index()) {
            live_in_params.insert(idx);
        }
    }
    for v in touched.drain(..) {
        seen.remove(v.index());
    }

    Ok(RegionLiveness {
        node_order,
        live_in_params,
        outer_live_in: tree.outer_live_in(rid).to_vec(),
        live_out,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "node reverse-use recorder shares module, region, tree index, and reusable scratch"
)]
fn record_node_uses(
    module: &ZirModule,
    rid: RegionId,
    region: &crate::ir::Region,
    nid: NodeId,
    site: LastUseSite,
    tree: &RegionTreeIndex,
    last_use: &mut DenseMap<ValueId, LastUseSite>,
    seen: &mut BitSet,
    touched: &mut Vec<ValueId>,
    child_buf: &mut Vec<RegionId>,
) -> Result<(), ZirError> {
    let node = module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
        node: nid,
        count: module.nodes.len(),
    })?;
    for &inp in module.node_inputs(nid).unwrap_or(&[]) {
        let _ = record_use(module, rid, inp, site, last_use, seen, touched)?;
    }
    if let NodeKind::LoadParam { index } = node.kind
        && let Some(&param_vid) = region.params.get(index as usize)
    {
        let _ = record_use(module, rid, param_vid, site, last_use, seen, touched)?;
    }
    child_buf.clear();
    collect_child_regions(module, node.kind, child_buf)?;
    for &child in child_buf.iter() {
        for &ov in tree.top_captures(child) {
            let _ = record_use(module, rid, ov, site, last_use, seen, touched)?;
        }
    }
    Ok(())
}

fn record_use(
    module: &ZirModule,
    rid: RegionId,
    vid: ValueId,
    site: LastUseSite,
    last_use: &mut DenseMap<ValueId, LastUseSite>,
    seen: &mut BitSet,
    touched: &mut Vec<ValueId>,
) -> Result<bool, ZirError> {
    let def = module.values.get(vid).ok_or(ZirError::ValueOutOfBounds {
        value: vid,
        count: module.values.len(),
    })?;
    if !seen.insert(vid.index()) {
        return Ok(false);
    }
    touched.push(vid);
    if def.region == rid {
        last_use.insert(vid, site);
    }
    Ok(true)
}
