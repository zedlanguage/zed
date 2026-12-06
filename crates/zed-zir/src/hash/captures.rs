//! Iterative `O(V + E)` region-tree capture-dependency, intra-region topological
//! ordering, and ancestor-root helpers shared by validation and α-invariant hashing.

use zed_ds::{BitSet, DenseMap, DiGraphBuilder, Id, NodeId as DsNodeId, topo_sort};

use crate::error::ZirError;
use crate::hash::{module_inputs, module_outputs, module_value};
use crate::ir::{NodeId, NodeKind, Region, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::keypath_hash::{for_each_keypath_dep, for_each_outputs_keypath_dep};
use crate::validate::for_each_child_region;

enum CaptureFrame {
    Enter {
        rid: RegionId,
        control_parent: Option<(RegionId, NodeId)>,
    },
    Exit {
        parent_rid: Option<RegionId>,
    },
}

struct CaptureWalker<'a> {
    module: &'a ZirModule,
    child_links: Vec<Vec<(Option<NodeId>, RegionId)>>,
    region_kp_deps: DenseMap<RegionId, Vec<ValueId>>,
    visited: BitSet,
    active_owner: Vec<u32>,
    deps: DenseMap<NodeId, Vec<NodeId>>,
}

impl CaptureWalker<'_> {
    fn walk_from(&mut self, root: RegionId, stack: &mut Vec<CaptureFrame>) {
        self.visited.insert(root.index());
        stack.push(CaptureFrame::Enter {
            rid: root,
            control_parent: None,
        });
        while let Some(frame) = stack.pop() {
            match frame {
                CaptureFrame::Enter {
                    rid,
                    control_parent,
                } => {
                    if let Some((p_rid, owner_nid)) = control_parent {
                        self.active_owner[p_rid.index()] = owner_nid.0;
                    }
                    stack.push(CaptureFrame::Exit {
                        parent_rid: control_parent.map(|(p, _)| p),
                    });
                    self.scan_region_uses(rid);
                    for &(ctrl_owner, child_rid) in self.child_links[rid.index()].iter().rev() {
                        if self.visited.insert(child_rid.index()) {
                            stack.push(CaptureFrame::Enter {
                                rid: child_rid,
                                control_parent: ctrl_owner.map(|nid| (rid, nid)),
                            });
                        }
                    }
                }
                CaptureFrame::Exit { parent_rid } => {
                    if let Some(p_rid) = parent_rid {
                        self.active_owner[p_rid.index()] = u32::MAX;
                    }
                }
            }
        }
    }

    fn scan_region_uses(&mut self, rid: RegionId) {
        let Self {
            module,
            region_kp_deps,
            active_owner,
            deps,
            ..
        } = self;
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                    record_capture(module, rid, inp, active_owner, deps);
                }
            }
            for &res in &reg.results {
                record_capture(module, rid, res, active_owner, deps);
            }
            if let Some(kdeps) = region_kp_deps.get(rid) {
                for &dep in kdeps {
                    record_capture(module, rid, dep, active_owner, deps);
                }
            }
        }
    }
}

fn record_capture(
    module: &ZirModule,
    use_rid: RegionId,
    vid: ValueId,
    active_owner: &[u32],
    deps: &mut DenseMap<NodeId, Vec<NodeId>>,
) {
    if let Some(def) = module.values.get(vid)
        && def.region != use_rid
        && let ValueOrigin::NodeOutput { node: def_nid, .. } = def.origin
        && let Some(&owner_raw) = active_owner.get(def.region.index())
        && owner_raw != u32::MAX
    {
        let owner_nid = NodeId(owner_raw);
        if let Some(list) = deps.get_mut(owner_nid) {
            if list.last() != Some(&def_nid) {
                list.push(def_nid);
            }
        } else {
            deps.insert(owner_nid, vec![def_nid]);
        }
    }
}

fn is_control_node(kind: NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Gamma { .. }
            | NodeKind::ParBool { .. }
            | NodeKind::ParFork { .. }
            | NodeKind::DagSchedule { .. }
            | NodeKind::Theta { .. }
            | NodeKind::ElseHandle { .. }
    )
}

/// Computes intra-region producer dependencies induced by control-node child-region
/// lexical captures (`Gamma`, `Theta`, `ElseHandle`) in strict `O(V + E)` time.
pub(crate) fn build_control_capture_deps(module: &ZirModule) -> DenseMap<NodeId, Vec<NodeId>> {
    let has_control = module
        .nodes
        .iter_enumerated()
        .any(|(_, n)| is_control_node(n.kind));
    if !has_control {
        return DenseMap::new();
    }
    let r_count = module.regions.len();
    let mut child_links: Vec<Vec<(Option<NodeId>, RegionId)>> = vec![Vec::new(); r_count];
    let mut has_parent = BitSet::with_capacity(r_count);
    for (rid, reg) in module.regions.iter_enumerated() {
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                let ctrl = is_control_node(node.kind).then_some(nid);
                let _ = for_each_child_region(module, node.kind, |child, _| {
                    if child.index() < r_count {
                        child_links[rid.index()].push((ctrl, child));
                        has_parent.insert(child.index());
                    }
                    Ok(())
                });
            }
        }
    }
    let roots = collect_capture_roots(module, &has_parent);
    let mut walker = CaptureWalker {
        module,
        child_links,
        region_kp_deps: collect_region_keypath_deps(module),
        visited: BitSet::with_capacity(r_count),
        active_owner: vec![u32::MAX; r_count],
        deps: DenseMap::new(),
    };
    let mut stack = Vec::new();
    for root in roots {
        walker.walk_from(root, &mut stack);
    }
    walker.deps
}

fn collect_capture_roots(module: &ZirModule, has_parent: &BitSet) -> Vec<RegionId> {
    let r_count = module.regions.len();
    let mut roots = Vec::with_capacity(module.funcs.len());
    let mut queued = BitSet::with_capacity(r_count);
    for (_, func) in module.funcs.iter_enumerated() {
        if func.body.index() < r_count && queued.insert(func.body.index()) {
            roots.push(func.body);
        }
    }
    for (rid, _) in module.regions.iter_enumerated() {
        if !has_parent.contains(rid.index()) && queued.insert(rid.index()) {
            roots.push(rid);
        }
    }
    roots
}

fn collect_region_keypath_deps(module: &ZirModule) -> DenseMap<RegionId, Vec<ValueId>> {
    if module.keypaths.is_empty() {
        return DenseMap::new();
    }
    let mut map: DenseMap<RegionId, Vec<ValueId>> = DenseMap::with_capacity(module.regions.len());
    for kp in &module.keypaths {
        if let Some(owner) = module.values.get(kp.value) {
            let rid = owner.region;
            for_each_keypath_dep(kp, |dep| {
                if let Some(list) = map.get_mut(rid) {
                    list.push(dep);
                } else {
                    map.insert(rid, vec![dep]);
                }
            });
        }
    }
    map
}

/// Traces `target`'s parent-region ownership chain up to its topmost detached root,
/// returning [`ZirError::RegionCycle`] if the ownership chain cycles.
pub(crate) fn find_detached_root_region(
    module: &ZirModule,
    target: RegionId,
) -> Result<RegionId, ZirError> {
    let r_count = module.regions.len();
    let mut parent_of = vec![u32::MAX; r_count];
    for (rid, reg) in module.regions.iter_enumerated() {
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                let _ = for_each_child_region(module, node.kind, |child, _| {
                    if child.index() < r_count && parent_of[child.index()] == u32::MAX {
                        parent_of[child.index()] = rid.0;
                    }
                    Ok(())
                });
            }
        }
    }
    let mut visited = BitSet::with_capacity(r_count);
    let mut cur = target;
    while visited.insert(cur.index()) {
        let p = parent_of[cur.index()];
        if p == u32::MAX {
            return Ok(cur);
        }
        cur = RegionId(p);
    }
    Err(ZirError::RegionCycle { regions: vec![cur] })
}

/// Computes a deterministic topological node order for `reg`, honoring direct inputs,
/// output keypath references, and control-node child-region lexical capture edges.
pub(crate) fn topo_order_region(
    module: &ZirModule,
    rid: RegionId,
    reg: &Region,
    keypath_index: &DenseMap<ValueId, usize>,
    control_capture_deps: &DenseMap<NodeId, Vec<NodeId>>,
    local_pos: &mut [u32],
) -> Result<Vec<NodeId>, ZirError> {
    let count = reg.nodes.len();
    if count == 0 {
        return Ok(Vec::new());
    }
    for (pos, &nid) in reg.nodes.iter().enumerate() {
        let slot = local_pos
            .get_mut(nid.index())
            .ok_or(ZirError::NodeOutOfBounds {
                node: nid,
                count: module.nodes.len(),
            })?;
        *slot = u32::try_from(pos).unwrap_or(u32::MAX);
    }

    // Fast O(|region|) check: skip CSR graph allocation when already topological.
    // Equivalence proof: every value digest depends strictly on operand/child digests,
    // never on topological slot order, so any topological order yields the same digest.
    let mut ordered = true;
    for (u_pos, &nid) in reg.nodes.iter().enumerate() {
        for_each_local_dep_pos(
            module,
            rid,
            nid,
            keypath_index,
            control_capture_deps,
            local_pos,
            |d_pos| {
                if (d_pos as usize) >= u_pos {
                    ordered = false;
                }
            },
        )?;
    }
    if ordered {
        clear_local_pos(reg, local_pos);
        return Ok(reg.nodes.clone());
    }

    let mut gb = DiGraphBuilder::with_nodes(count);
    for (u_pos, &nid) in reg.nodes.iter().enumerate() {
        let u_ds = DsNodeId(u32::try_from(u_pos).unwrap_or(u32::MAX));
        for_each_local_dep_pos(
            module,
            rid,
            nid,
            keypath_index,
            control_capture_deps,
            local_pos,
            |d_pos| gb.add_edge(DsNodeId(d_pos), u_ds),
        )?;
    }
    clear_local_pos(reg, local_pos);
    let sorted = topo_sort(&gb.build()).map_err(|cycle| ZirError::ValueCycle {
        region: rid,
        nodes: cycle.into_iter().map(|n| reg.nodes[n.index()]).collect(),
    })?;
    Ok(sorted.into_iter().map(|n| reg.nodes[n.index()]).collect())
}

fn clear_local_pos(reg: &Region, local_pos: &mut [u32]) {
    for &nid in &reg.nodes {
        if let Some(slot) = local_pos.get_mut(nid.index()) {
            *slot = u32::MAX;
        }
    }
}

fn for_each_local_dep_pos(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    keypath_index: &DenseMap<ValueId, usize>,
    control_capture_deps: &DenseMap<NodeId, Vec<NodeId>>,
    local_pos: &[u32],
    mut f: impl FnMut(u32),
) -> Result<(), ZirError> {
    for &inp in module_inputs(module, nid)? {
        if let Some(d_pos) = local_def_pos(module, rid, inp, local_pos)? {
            f(d_pos);
        }
    }
    if !keypath_index.is_empty() {
        for_each_outputs_keypath_dep(module, keypath_index, module_outputs(module, nid)?, |dep| {
            if let Ok(Some(d_pos)) = local_def_pos(module, rid, dep, local_pos) {
                f(d_pos);
            }
        });
    }
    if let Some(producers) = control_capture_deps.get(nid) {
        for &def_nid in producers {
            if let Some(&d_pos) = local_pos.get(def_nid.index())
                && d_pos != u32::MAX
            {
                f(d_pos);
            }
        }
    }
    Ok(())
}

fn local_def_pos(
    module: &ZirModule,
    rid: RegionId,
    dep: ValueId,
    local_pos: &[u32],
) -> Result<Option<u32>, ZirError> {
    let def = module_value(module, dep)?;
    if def.region == rid
        && let ValueOrigin::NodeOutput { node: def_nid, .. } = def.origin
        && let Some(&d_pos) = local_pos.get(def_nid.index())
        && d_pos != u32::MAX
    {
        return Ok(Some(d_pos));
    }
    Ok(None)
}
