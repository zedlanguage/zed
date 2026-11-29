//! Iterative `O(V + E)` backward demand and last-use analysis over RVSDG regions.
//!
//! Computes deterministic topological node schedules (via [`zed_ds::topo_sort`]
//! when a region's node list is not already ordered, including intra-region
//! dependencies induced by child-region `outer_live_in` captures), per-region
//! live-in/live-out demand summaries, direct outer-region captures, and exact
//! [`LastUseSite`] positions for every [`ValueId`] in a [`ZirModule`].

use zed_ds::{BitSet, DenseMap, DiGraphBuilder, Id, NodeId as DsNodeId, topo_sort};

use crate::error::ZirError;
use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::validate::for_each_child_region;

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
}

impl ModuleLiveness {
    /// Returns the liveness summary for `region`, if present.
    #[must_use]
    pub fn region(&self, region: RegionId) -> Option<&RegionLiveness> {
        self.regions.get(region)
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

/// Runs iterative `O(V + E)` backward liveness and last-use analysis across a
/// validated [`ZirModule`].
pub fn analyze_liveness(module: &ZirModule) -> Result<ModuleLiveness, ZirError> {
    let (region_postorder, region_owner) = compute_region_postorder(module)?;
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
        let node_order =
            compute_region_order(module, rid, &regions, &mut local_pos, &mut child_buf)?;
        let summary = analyze_single_region(
            module,
            rid,
            node_order,
            &regions,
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

type RegionPostorder = (Vec<RegionId>, DenseMap<RegionId, Option<NodeId>>);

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
    for root in roots {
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
    Ok((postorder, region_owner))
}

fn compute_region_order(
    module: &ZirModule,
    rid: RegionId,
    regions: &DenseMap<RegionId, RegionLiveness>,
    local_pos: &mut [u32],
    child_buf: &mut Vec<RegionId>,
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
        for_each_local_producer(module, rid, nid, regions, child_buf, |def_nid| {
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
            for_each_local_producer(module, rid, nid, regions, child_buf, |def_nid| {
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
    Ok(order)
}

/// Visits every local producer node `def_nid` in `rid` referenced by `nid`
/// directly via `node_inputs` or indirectly via child-region `outer_live_in`.
pub(crate) fn for_each_local_producer(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    regions: &DenseMap<RegionId, RegionLiveness>,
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
            if let Some(child_live) = regions.get(child) {
                for &ov in &child_live.outer_live_in {
                    emit_if_local(ov);
                }
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "backward region pass shares reusable scratch buffers for strict O(V + E) work"
)]
fn analyze_single_region(
    module: &ZirModule,
    rid: RegionId,
    node_order: Vec<NodeId>,
    regions: &DenseMap<RegionId, RegionLiveness>,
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
    let mut outer_live_in: Vec<ValueId> = Vec::new();

    for &res in &region.results {
        if record_use(
            module,
            rid,
            res,
            LastUseSite::RegionExit,
            last_use,
            seen,
            touched,
            &mut outer_live_in,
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
            regions,
            last_use,
            seen,
            touched,
            &mut outer_live_in,
            child_buf,
        )?;
    }

    let mut live_in_params = BitSet::with_capacity(region.params.len());
    for (idx, &param) in region.params.iter().enumerate() {
        if seen.contains(param.index()) {
            live_in_params.insert(idx);
        }
    }
    outer_live_in.sort_unstable();
    outer_live_in.dedup();
    for v in touched.drain(..) {
        seen.remove(v.index());
    }

    Ok(RegionLiveness {
        node_order,
        live_in_params,
        outer_live_in,
        live_out,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "node reverse-use recorder shares module, region, child summaries, and reusable scratch"
)]
fn record_node_uses(
    module: &ZirModule,
    rid: RegionId,
    region: &crate::ir::Region,
    nid: NodeId,
    site: LastUseSite,
    regions: &DenseMap<RegionId, RegionLiveness>,
    last_use: &mut DenseMap<ValueId, LastUseSite>,
    seen: &mut BitSet,
    touched: &mut Vec<ValueId>,
    outer_live_in: &mut Vec<ValueId>,
    child_buf: &mut Vec<RegionId>,
) -> Result<(), ZirError> {
    let node = module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
        node: nid,
        count: module.nodes.len(),
    })?;
    for &inp in module.node_inputs(nid).unwrap_or(&[]) {
        let _ = record_use(
            module,
            rid,
            inp,
            site,
            last_use,
            seen,
            touched,
            outer_live_in,
        )?;
    }
    if let NodeKind::LoadParam { index } = node.kind
        && let Some(&param_vid) = region.params.get(index as usize)
    {
        let _ = record_use(
            module,
            rid,
            param_vid,
            site,
            last_use,
            seen,
            touched,
            outer_live_in,
        )?;
    }
    child_buf.clear();
    collect_child_regions(module, node.kind, child_buf)?;
    for &child in child_buf.iter() {
        if let Some(child_live) = regions.get(child) {
            for &ov in &child_live.outer_live_in {
                let _ = record_use(
                    module,
                    rid,
                    ov,
                    site,
                    last_use,
                    seen,
                    touched,
                    outer_live_in,
                )?;
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "marks first reverse-order encounter of a value using shared scratch sets"
)]
fn record_use(
    module: &ZirModule,
    rid: RegionId,
    vid: ValueId,
    site: LastUseSite,
    last_use: &mut DenseMap<ValueId, LastUseSite>,
    seen: &mut BitSet,
    touched: &mut Vec<ValueId>,
    outer_live_in: &mut Vec<ValueId>,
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
    } else {
        outer_live_in.push(vid);
    }
    Ok(true)
}
