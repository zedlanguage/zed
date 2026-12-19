//! Region dominance tree, intra-region acyclicity, and `O(1)` Euler-interval scoping checks.

use zed_ds::{BitSet, DenseMap, DiGraphBuilder, Dominators, Id, NodeId as DsNodeId, topo_sort};

use crate::error::ZirError;
use crate::hash::captures::build_control_capture_deps;
use crate::ir::{
    NodeId, NodeKind, RegionId, RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule,
};
use crate::keypath::ValueKeyPath;
use crate::validate::for_each_child_region;

pub(crate) fn build_region_dominators(
    module: &ZirModule,
) -> Result<(Dominators, Vec<RegionId>), ZirError> {
    let r_count = module.regions.len();
    let root_id = DsNodeId(u32::try_from(r_count).unwrap_or(u32::MAX));
    let mut gb = DiGraphBuilder::with_nodes(r_count + 1);
    let mut owned = BitSet::with_capacity(r_count);
    let mut root_regions = Vec::with_capacity(module.funcs.len());

    for (_, func) in module.funcs.iter_enumerated() {
        let reg = get_region(module, func.body)?;
        if reg.kind != RegionKind::Function {
            return Err(ZirError::RegionKindMismatch {
                region: func.body,
                expected: RegionKind::Function,
                got: reg.kind,
            });
        }
        if !owned.insert(func.body.index()) {
            return Err(ZirError::DuplicateRegionOwnership { region: func.body });
        }
        gb.add_edge(root_id, DsNodeId(func.body.0));
        root_regions.push(func.body);
    }

    for (rid, region) in module.regions.iter_enumerated() {
        for &nid in &region.nodes {
            let node = module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
                node: nid,
                count: module.nodes.len(),
            })?;
            for_each_child_region(module, node.kind, |child, expected_kind| {
                let child_reg = get_region(module, child)?;
                if child_reg.kind != expected_kind {
                    return Err(ZirError::RegionKindMismatch {
                        region: child,
                        expected: expected_kind,
                        got: child_reg.kind,
                    });
                }
                if !owned.insert(child.index()) {
                    return Err(ZirError::DuplicateRegionOwnership { region: child });
                }
                gb.add_edge(DsNodeId(rid.0), DsNodeId(child.0));
                Ok(())
            })?;
        }
    }

    let graph = gb.build();
    if let Err(cycle) = topo_sort(&graph) {
        let regions = cycle.into_iter().map(|n| RegionId(n.0)).collect();
        return Err(ZirError::RegionCycle { regions });
    }
    for (rid, _) in module.regions.iter_enumerated() {
        if !owned.contains(rid.index()) {
            return Err(ZirError::OrphanRegion { region: rid });
        }
    }
    let Ok(dom) = Dominators::compute(&graph, root_id) else {
        return Err(ZirError::CapacityOverflow {
            what: "region dominators",
        });
    };
    Ok((dom, root_regions))
}

pub(crate) fn check_intra_region_acyclicity(
    module: &ZirModule,
    dom: &Dominators,
) -> Result<Vec<Option<Vec<NodeId>>>, ZirError> {
    let mut local_pos = vec![u32::MAX; module.nodes.len()];
    for (_, region) in module.regions.iter_enumerated() {
        for (pos, &nid) in region.nodes.iter().enumerate() {
            local_pos[nid.index()] = u32::try_from(pos).unwrap_or(u32::MAX);
        }
    }
    let node_kp_deps = build_node_keypath_deps(module)?;
    let ctrl_cap_deps = build_control_capture_deps(module);

    let mut orders = Vec::with_capacity(module.regions.len());
    for (rid, region) in module.regions.iter_enumerated() {
        let mut already_ordered = true;
        for (u_pos, &nid) in region.nodes.iter().enumerate() {
            record_region_node_deps(
                module,
                dom,
                rid,
                nid,
                u_pos,
                &local_pos,
                &node_kp_deps,
                &ctrl_cap_deps,
                &mut already_ordered,
                None,
            )?;
        }
        if already_ordered {
            orders.push(None);
            continue;
        }
        let mut gb = DiGraphBuilder::with_nodes(region.nodes.len());
        for (u_pos, &nid) in region.nodes.iter().enumerate() {
            record_region_node_deps(
                module,
                dom,
                rid,
                nid,
                u_pos,
                &local_pos,
                &node_kp_deps,
                &ctrl_cap_deps,
                &mut already_ordered,
                Some(&mut gb),
            )?;
        }
        let sorted = topo_sort(&gb.build()).map_err(|cycle| ZirError::ValueCycle {
            region: rid,
            nodes: cycle.into_iter().map(|n| region.nodes[n.index()]).collect(),
        })?;
        orders.push(Some(
            sorted
                .into_iter()
                .map(|n| region.nodes[n.index()])
                .collect(),
        ));
    }
    Ok(orders)
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared dependency collector for node inputs, keypath references, and control captures"
)]
fn record_region_node_deps(
    module: &ZirModule,
    dom: &Dominators,
    rid: RegionId,
    nid: NodeId,
    u_pos: usize,
    local_pos: &[u32],
    node_kp_deps: &DenseMap<NodeId, Vec<ValueId>>,
    ctrl_cap_deps: &DenseMap<NodeId, Vec<NodeId>>,
    already_ordered: &mut bool,
    mut gb: Option<&mut DiGraphBuilder>,
) -> Result<(), ZirError> {
    for &inp in module.node_inputs(nid).unwrap_or(&[]) {
        record_node_dep(
            module,
            dom,
            rid,
            nid,
            u_pos,
            inp,
            local_pos,
            already_ordered,
            gb.as_deref_mut(),
        )?;
    }
    if let Some(deps) = node_kp_deps.get(nid) {
        for &dep in deps {
            record_node_dep(
                module,
                dom,
                rid,
                nid,
                u_pos,
                dep,
                local_pos,
                already_ordered,
                gb.as_deref_mut(),
            )?;
        }
    }
    if let Some(producers) = ctrl_cap_deps.get(nid) {
        let u_ds = DsNodeId(u32::try_from(u_pos).unwrap_or(u32::MAX));
        for &def_nid in producers {
            let Some(&d_raw) = local_pos.get(def_nid.index()) else {
                continue;
            };
            if d_raw == u32::MAX {
                continue;
            }
            *already_ordered &= (d_raw as usize) < u_pos;
            if let Some(ref mut g) = gb {
                g.add_edge(DsNodeId(d_raw), u_ds);
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared dependency edge helper for node inputs and keypath references"
)]
fn record_node_dep(
    module: &ZirModule,
    dom: &Dominators,
    rid: RegionId,
    nid: NodeId,
    u_pos: usize,
    dep: ValueId,
    local_pos: &[u32],
    already_ordered: &mut bool,
    gb: Option<&mut DiGraphBuilder>,
) -> Result<(), ZirError> {
    let def = get_value(module, dep)?;
    if !dom.dominates(DsNodeId(def.region.0), DsNodeId(rid.0)) {
        return Err(ZirError::ScopeViolation {
            value: dep,
            def_region: def.region,
            use_region: rid,
            use_node: Some(nid),
        });
    }
    if def.region == rid
        && let ValueOrigin::NodeOutput { node: def_nid, .. } = def.origin
    {
        let d_pos = local_pos[def_nid.index()] as usize;
        *already_ordered &= d_pos < u_pos;
        if let Some(g) = gb {
            g.add_edge(
                DsNodeId(u32::try_from(d_pos).unwrap_or(u32::MAX)),
                DsNodeId(u32::try_from(u_pos).unwrap_or(u32::MAX)),
            );
        }
    }
    Ok(())
}

fn build_node_keypath_deps(module: &ZirModule) -> Result<DenseMap<NodeId, Vec<ValueId>>, ZirError> {
    if module.keypaths.is_empty() {
        return Ok(DenseMap::new());
    }
    let mut deps: DenseMap<NodeId, Vec<ValueId>> = DenseMap::with_capacity(module.nodes.len());
    for kp in &module.keypaths {
        let owner = get_value(module, kp.value)?;
        let ValueOrigin::NodeOutput { node, .. } = owner.origin else {
            continue;
        };
        collect_keypath_deps(kp, |dep| {
            if let Some(list) = deps.get_mut(node) {
                list.push(dep);
            } else {
                deps.insert(node, vec![dep]);
            }
        });
    }
    Ok(deps)
}

fn collect_keypath_deps(kp: &ValueKeyPath, mut f: impl FnMut(ValueId)) {
    if let Some(src) = kp.source {
        f(src);
    }
    for step in kp.keypath.as_slice() {
        if let Some(dep) = step.dynamic_value() {
            f(dep);
        }
    }
}

struct TourFrame {
    rid: RegionId,
    cursor: usize,
    active_node: Option<NodeId>,
    pending_start: usize,
}

struct TourState {
    region_start: Vec<u32>,
    region_end: Vec<u32>,
    node_start: Vec<u32>,
    node_end: Vec<u32>,
    live_from: Vec<u32>,
    timer: u32,
}

impl TourState {
    fn new(module: &ZirModule) -> Self {
        Self {
            region_start: vec![0u32; module.regions.len()],
            region_end: vec![0u32; module.regions.len()],
            node_start: vec![0u32; module.nodes.len()],
            node_end: vec![0u32; module.nodes.len()],
            live_from: vec![u32::MAX; module.values.len()],
            timer: 0,
        }
    }

    fn enter(
        &mut self,
        module: &ZirModule,
        rid: RegionId,
        pending_start: usize,
        stack: &mut Vec<TourFrame>,
    ) {
        self.timer = self.timer.saturating_add(1);
        self.region_start[rid.index()] = self.timer;
        if let Some(reg) = module.regions.get(rid) {
            for &param in &reg.params {
                self.live_from[param.index()] = self.timer;
            }
        }
        stack.push(TourFrame {
            rid,
            cursor: 0,
            active_node: None,
            pending_start,
        });
    }
}

pub(crate) fn check_dominance_and_scoping(
    module: &ZirModule,
    dom: &Dominators,
    root_regions: &[RegionId],
    region_orders: &[Option<Vec<NodeId>>],
) -> Result<(), ZirError> {
    let mut st = TourState::new(module);
    let mut stack: Vec<TourFrame> = Vec::new();
    let mut pending_children: Vec<RegionId> = Vec::new();
    for &root in root_regions {
        st.enter(module, root, pending_children.len(), &mut stack);
        while let Some(frame) = stack.last_mut() {
            if pending_children.len() > frame.pending_start
                && let Some(child) = pending_children.pop()
            {
                st.enter(module, child, pending_children.len(), &mut stack);
                continue;
            }
            if let Some(finished) = frame.active_node.take() {
                st.timer = st.timer.saturating_add(1);
                st.node_end[finished.index()] = st.timer;
                for &out_vid in module.node_outputs(finished).unwrap_or(&[]) {
                    st.live_from[out_vid.index()] = st.timer;
                }
            }
            let order = region_orders[frame.rid.index()]
                .as_deref()
                .unwrap_or_else(|| &module.regions.as_slice()[frame.rid.index()].nodes);
            if frame.cursor < order.len() {
                let nid = order[frame.cursor];
                frame.cursor += 1;
                st.timer = st.timer.saturating_add(1);
                st.node_start[nid.index()] = st.timer;
                frame.active_node = Some(nid);
                if let Some(node) = module.nodes.get(nid) {
                    collect_child_regions_rev(module, node.kind, &mut pending_children);
                }
            } else {
                st.timer = st.timer.saturating_add(1);
                st.region_end[frame.rid.index()] = st.timer;
                stack.pop();
            }
        }
    }
    verify_all_uses(module, dom, &st)
}

fn verify_all_uses(module: &ZirModule, dom: &Dominators, st: &TourState) -> Result<(), ZirError> {
    for (rid, region) in module.regions.iter_enumerated() {
        for &nid in &region.nodes {
            let n_s = st.node_start[nid.index()];
            let n_e = st.node_end[nid.index()];
            for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                let def = get_value(module, inp)?;
                let ok =
                    st.live_from[inp.index()] <= n_s && n_e <= st.region_end[def.region.index()];
                if !ok {
                    return Err(ZirError::ScopeViolation {
                        value: inp,
                        def_region: def.region,
                        use_region: rid,
                        use_node: Some(nid),
                    });
                }
            }
        }
        let r_e = st.region_end[rid.index()];
        for &res in &region.results {
            let def = get_value(module, res)?;
            let ok = dom.dominates(DsNodeId(def.region.0), DsNodeId(rid.0))
                && st.live_from[res.index()] <= r_e
                && r_e <= st.region_end[def.region.index()];
            if !ok {
                return Err(ZirError::ScopeViolation {
                    value: res,
                    def_region: def.region,
                    use_region: rid,
                    use_node: None,
                });
            }
        }
    }
    verify_keypath_uses(module, dom, st)
}

fn verify_keypath_uses(
    module: &ZirModule,
    dom: &Dominators,
    st: &TourState,
) -> Result<(), ZirError> {
    if module.keypaths.is_empty() {
        return Ok(());
    }
    for kp in &module.keypaths {
        let owner = get_value(module, kp.value)?;
        let check_dep = |dep: ValueId| -> Result<(), ZirError> {
            let def = get_value(module, dep)?;
            match owner.origin {
                ValueOrigin::NodeOutput { node: nid, .. } => {
                    let ok = dom.dominates(DsNodeId(def.region.0), DsNodeId(owner.region.0))
                        && st.live_from[dep.index()] <= st.node_start[nid.index()]
                        && st.node_end[nid.index()] <= st.region_end[def.region.index()];
                    if !ok {
                        return Err(ZirError::ScopeViolation {
                            value: dep,
                            def_region: def.region,
                            use_region: owner.region,
                            use_node: Some(nid),
                        });
                    }
                }
                ValueOrigin::RegionParam {
                    region: rid,
                    index: owner_idx,
                } => {
                    let ok = if def.region == rid {
                        matches!(
                            def.origin,
                            ValueOrigin::RegionParam {
                                region: r2,
                                index: dep_idx,
                            } if r2 == rid && dep_idx < owner_idx
                        )
                    } else {
                        dom.dominates(DsNodeId(def.region.0), DsNodeId(rid.0))
                            && st.live_from[dep.index()] <= st.region_start[rid.index()]
                            && st.region_end[rid.index()] <= st.region_end[def.region.index()]
                    };
                    if !ok {
                        return Err(ZirError::ScopeViolation {
                            value: dep,
                            def_region: def.region,
                            use_region: rid,
                            use_node: None,
                        });
                    }
                }
            }
            Ok(())
        };
        if let Some(src) = kp.source {
            check_dep(src)?;
        }
        for step in kp.keypath.as_slice() {
            if let Some(dep) = step.dynamic_value() {
                check_dep(dep)?;
            }
        }
    }
    Ok(())
}

fn collect_child_regions_rev(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    let start_len = out.len();
    let _ = for_each_child_region(module, kind, |child, _| {
        out.push(child);
        Ok(())
    });
    out[start_len..].reverse();
}

fn get_region(module: &ZirModule, rid: RegionId) -> Result<&crate::ir::Region, ZirError> {
    module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
        region: rid,
        count: module.regions.len(),
    })
}

fn get_value(module: &ZirModule, vid: ValueId) -> Result<&ValueDef, ZirError> {
    module.values.get(vid).ok_or(ZirError::ValueOutOfBounds {
        value: vid,
        count: module.values.len(),
    })
}
