//! Strictly `O(V + E)` iterative two-pass RVSDG compactor for law replay.

use zed_ds::Id;
use zed_hash::{FxHashMap, FxHashSet};
use zed_zir::{
    AliasClass, EdgeFact, ElseArm, FuncDef, IdSpan, KeyPath, KeyStep, Node, NodeId, NodeKind,
    Region, RegionId, ValueDef, ValueId, ValueKeyPath, ValueOrigin, ZirModule,
};

use super::index::{EMPTY_SPAN, ReplayBatch};

struct CompactMaps {
    region_map: Vec<Option<RegionId>>,
    node_map: Vec<Option<NodeId>>,
    value_map: Vec<Option<ValueId>>,
    reachable_regions: Vec<RegionId>,
}

/// Applies pending insertions, substitutions, and dead-node deletions in
/// `batch` and rebuilds a dense, orphan-free [`ZirModule`] in `O(V + E)` time.
pub(crate) fn compact_module(module: &mut ZirModule, batch: &mut ReplayBatch) -> ZirModule {
    splice_insertions(module, &batch.insert_before);
    flatten_substitutions(&mut batch.subst);

    let maps = assign_reachable_ids(module, batch);
    let mut out = ZirModule::new();
    out.entry = module.entry;
    out.consts = module.consts.clone();
    for (_, func) in module.funcs.iter_enumerated() {
        let new_body = maps.region_map[func.body.index()].unwrap_or(func.body);
        out.funcs.push(FuncDef {
            name: func.name,
            body: new_body,
            exported: func.exported,
            span: func.span,
        });
    }

    allocate_placeholder_arenas(module, &maps, &mut out);
    materialize_regions_and_nodes(module, batch, &maps, &mut out);
    remap_metadata(module, batch, &maps, &mut out);
    crate::fuse_check::downgrade_shared_container_aliases(&mut out);
    out
}

fn splice_insertions(module: &mut ZirModule, insertions: &[(RegionId, NodeId, NodeId)]) {
    if insertions.is_empty() {
        return;
    }
    let mut by_anchor: Vec<Vec<NodeId>> = vec![Vec::new(); module.nodes.len()];
    let mut region_ins_count = vec![0usize; module.regions.len()];
    for &(rid, anchor, helper) in insertions {
        by_anchor[anchor.index()].push(helper);
        region_ins_count[rid.index()] += 1;
    }
    for (rid_idx, ins_count) in region_ins_count.into_iter().enumerate() {
        let rid = RegionId(u32::try_from(rid_idx).unwrap_or(u32::MAX));
        if ins_count > 0
            && let Some(reg) = module.regions.get_mut(rid)
        {
            let mut rebuilt = Vec::with_capacity(reg.nodes.len() + ins_count);
            for &nid in &reg.nodes {
                rebuilt.extend_from_slice(&by_anchor[nid.index()]);
                rebuilt.push(nid);
            }
            reg.nodes = rebuilt;
        }
    }
}

pub(crate) fn flatten_substitutions(subst: &mut FxHashMap<ValueId, ValueId>) {
    let limit = subst.len();
    let keys: Vec<ValueId> = subst.keys().copied().collect();
    let mut done: FxHashSet<ValueId> = FxHashSet::default();
    let mut trail = Vec::new();
    for start in keys {
        if done.contains(&start) {
            continue;
        }
        let Some(mut cur) = subst.get(&start).copied() else {
            continue;
        };
        trail.clear();
        trail.push(start);
        while let Some(&next) = subst.get(&cur) {
            if done.contains(&cur) {
                cur = next;
                break;
            }
            if next == cur || trail.len() >= limit {
                break;
            }
            trail.push(cur);
            cur = next;
        }
        for &vid in &trail {
            subst.insert(vid, cur);
            done.insert(vid);
        }
    }
}

fn assign_reachable_ids(module: &ZirModule, batch: &ReplayBatch) -> CompactMaps {
    let mut region_map = vec![None; module.regions.len()];
    let mut node_map = vec![None; module.nodes.len()];
    let mut value_map = vec![None; module.values.len()];
    let mut reachable_regions = Vec::with_capacity(module.regions.len());

    let mut next_r = 0u32;
    let mut next_n = 0u32;
    let mut next_v = 0u32;
    let mut queue: Vec<RegionId> = Vec::with_capacity(module.regions.len());

    for (_, func) in module.funcs.iter_enumerated() {
        visit_region(func.body, &mut region_map, &mut next_r, &mut queue);
    }

    let mut head = 0usize;
    while head < queue.len() {
        let rid = queue[head];
        head += 1;
        reachable_regions.push(rid);
        if let Some(reg) = module.regions.get(rid) {
            for &p in &reg.params {
                value_map[p.index()] = Some(ValueId(next_v));
                next_v += 1;
            }
            for &nid in &reg.nodes {
                if batch.is_dead(nid) {
                    continue;
                }
                node_map[nid.index()] = Some(NodeId(next_n));
                next_n += 1;
                for &out_v in module.node_outputs(nid).unwrap_or(&[]) {
                    value_map[out_v.index()] = Some(ValueId(next_v));
                    next_v += 1;
                }
                if let Some(kind) = module.nodes.get(nid).map(|n| n.kind) {
                    enqueue_child_regions(module, kind, &mut region_map, &mut next_r, &mut queue);
                }
            }
        }
    }

    CompactMaps {
        region_map,
        node_map,
        value_map,
        reachable_regions,
    }
}

fn visit_region(
    child: RegionId,
    region_map: &mut [Option<RegionId>],
    next_r: &mut u32,
    queue: &mut Vec<RegionId>,
) {
    if let Some(slot) = region_map.get_mut(child.index())
        && slot.is_none()
    {
        *slot = Some(RegionId(*next_r));
        *next_r += 1;
        queue.push(child);
    }
}

fn enqueue_child_regions(
    module: &ZirModule,
    kind: NodeKind,
    region_map: &mut [Option<RegionId>],
    next_r: &mut u32,
    queue: &mut Vec<RegionId>,
) {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => {
            visit_region(body, region_map, next_r, queue);
        }
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                visit_region(br, region_map, next_r, queue);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            visit_region(body, region_map, next_r, queue);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                visit_region(arm.handler, region_map, next_r, queue);
            }
            if let Some(def) = default_arm {
                visit_region(def, region_map, next_r, queue);
            }
        }
        _ => {}
    }
}

fn remap_edge_fact(mut fact: EdgeFact, region_map: &[Option<RegionId>]) -> EdgeFact {
    if let AliasClass::Region(old_r) = fact.alias {
        fact.alias = region_map
            .get(old_r.index())
            .copied()
            .flatten()
            .map_or(AliasClass::Unknown, AliasClass::Region);
    }
    fact
}

fn allocate_placeholder_arenas(module: &ZirModule, maps: &CompactMaps, out: &mut ZirModule) {
    for &old_rid in &maps.reachable_regions {
        if let Some(old_reg) = module.regions.get(old_rid) {
            let new_rid = maps.region_map[old_rid.index()].unwrap_or(old_rid);
            let mut new_params = Vec::with_capacity(old_reg.params.len());
            for (idx, &old_p) in old_reg.params.iter().enumerate() {
                let fact = remap_edge_fact(
                    module.edge_fact(old_p).cloned().unwrap_or_default(),
                    &maps.region_map,
                );
                let name = module.values.get(old_p).and_then(|v| v.name);
                let new_v = out.values.push(ValueDef {
                    region: new_rid,
                    origin: ValueOrigin::RegionParam {
                        region: new_rid,
                        index: u32::try_from(idx).unwrap_or(0),
                    },
                    name,
                });
                out.edge_facts.push(fact);
                new_params.push(new_v);
            }
            out.regions.push(Region {
                kind: old_reg.kind,
                params: new_params,
                nodes: Vec::with_capacity(old_reg.nodes.len()),
                results: Vec::with_capacity(old_reg.results.len()),
            });
            for &old_nid in &old_reg.nodes {
                if let Some(new_nid) = maps.node_map[old_nid.index()] {
                    for (idx, &old_v) in module
                        .node_outputs(old_nid)
                        .unwrap_or(&[])
                        .iter()
                        .enumerate()
                    {
                        let fact = remap_edge_fact(
                            module.edge_fact(old_v).cloned().unwrap_or_default(),
                            &maps.region_map,
                        );
                        let name = module.values.get(old_v).and_then(|v| v.name);
                        out.values.push(ValueDef {
                            region: new_rid,
                            origin: ValueOrigin::NodeOutput {
                                node: new_nid,
                                index: u32::try_from(idx).unwrap_or(0),
                            },
                            name,
                        });
                        out.edge_facts.push(fact);
                    }
                }
            }
        }
    }
}

fn materialize_regions_and_nodes(
    module: &ZirModule,
    batch: &ReplayBatch,
    maps: &CompactMaps,
    out: &mut ZirModule,
) {
    let map_val = |v: ValueId| -> ValueId {
        let resolved = batch.subst.get(&v).copied().unwrap_or(v);
        maps.value_map
            .get(resolved.index())
            .copied()
            .flatten()
            .unwrap_or(resolved)
    };
    for &old_rid in &maps.reachable_regions {
        if let Some(old_reg) = module.regions.get(old_rid) {
            let new_rid = maps.region_map[old_rid.index()].unwrap_or(old_rid);
            let new_results: Vec<ValueId> = old_reg.results.iter().copied().map(map_val).collect();
            let mut new_nodes = Vec::with_capacity(old_reg.nodes.len());
            for &old_nid in &old_reg.nodes {
                if maps.node_map[old_nid.index()].is_some()
                    && let Some(old_node) = module.nodes.get(old_nid)
                {
                    let new_kind = remap_node_kind(module, old_nid, old_node.kind, maps, out);
                    let in_start = u32::try_from(out.value_pool.len()).unwrap_or(u32::MAX);
                    if matches!(new_kind, NodeKind::Return) {
                        out.value_pool.extend_from_slice(&new_results);
                    } else {
                        for &inp in module.node_inputs(old_nid).unwrap_or(&[]) {
                            out.value_pool.push(map_val(inp));
                        }
                    }
                    let in_len = u32::try_from(out.value_pool.len())
                        .unwrap_or(0)
                        .saturating_sub(in_start);
                    let out_start = u32::try_from(out.value_pool.len()).unwrap_or(u32::MAX);
                    for &ov in module.node_outputs(old_nid).unwrap_or(&[]) {
                        out.value_pool
                            .push(maps.value_map[ov.index()].unwrap_or(ov));
                    }
                    let out_len = u32::try_from(out.value_pool.len())
                        .unwrap_or(0)
                        .saturating_sub(out_start);
                    let new_nid = out.nodes.push(Node {
                        kind: new_kind,
                        inputs: IdSpan::new(in_start, in_len),
                        outputs: IdSpan::new(out_start, out_len),
                        region: new_rid,
                    });
                    out.node_spans.push(
                        module
                            .node_spans
                            .get(old_nid.index())
                            .copied()
                            .unwrap_or(EMPTY_SPAN),
                    );
                    new_nodes.push(new_nid);
                }
            }
            if let Some(new_reg) = out.regions.get_mut(new_rid) {
                new_reg.nodes = new_nodes;
                new_reg.results = new_results;
            }
        }
    }
}

fn remap_node_kind(
    module: &ZirModule,
    old_nid: NodeId,
    mut kind: NodeKind,
    maps: &CompactMaps,
    out: &mut ZirModule,
) -> NodeKind {
    let map_r = |r: RegionId| maps.region_map[r.index()].unwrap_or(r);
    match &mut kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => *body = map_r(*body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. } => {
            let start = u32::try_from(out.region_pool.len()).unwrap_or(u32::MAX);
            for &br in module.gamma_branches(*branches).unwrap_or(&[]) {
                out.region_pool.push(map_r(br));
            }
            let len = u32::try_from(out.region_pool.len())
                .unwrap_or(0)
                .saturating_sub(start);
            *branches = IdSpan::new(start, len);
        }
        NodeKind::DagSchedule {
            chunks,
            schedule_idx,
            ..
        } => {
            let start = u32::try_from(out.region_pool.len()).unwrap_or(u32::MAX);
            for &br in module.gamma_branches(*chunks).unwrap_or(&[]) {
                out.region_pool.push(map_r(br));
            }
            let len = u32::try_from(out.region_pool.len())
                .unwrap_or(0)
                .saturating_sub(start);
            *chunks = IdSpan::new(start, len);
            *schedule_idx = crate::compact_side_tables::remap_dag_schedule_plan(
                module,
                old_nid,
                *schedule_idx,
                &maps.region_map,
                &maps.node_map,
                out,
            );
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let start = u32::try_from(out.else_arm_pool.len()).unwrap_or(u32::MAX);
            for arm in module.else_arms(*arms).unwrap_or(&[]) {
                out.else_arm_pool.push(ElseArm {
                    atom: arm.atom,
                    handler: map_r(arm.handler),
                });
            }
            let len = u32::try_from(out.else_arm_pool.len())
                .unwrap_or(0)
                .saturating_sub(start);
            *body = map_r(*body);
            *arms = IdSpan::new(start, len);
            *default_arm = default_arm.map(map_r);
        }
        _ => {}
    }
    kind
}

fn remap_metadata(
    module: &ZirModule,
    batch: &ReplayBatch,
    maps: &CompactMaps,
    out: &mut ZirModule,
) {
    let mut seen_remap_node = vec![false; out.nodes.len()];
    for info in &module.remaps {
        if let Some(new_nid) = maps.node_map.get(info.node.index()).copied().flatten()
            && !seen_remap_node[new_nid.index()]
        {
            seen_remap_node[new_nid.index()] = true;
            let mut remapped = info.clone();
            remapped.node = new_nid;
            out.remaps.push(remapped);
        }
    }

    let map_live = |v: ValueId| -> Option<ValueId> {
        let resolved = batch.subst.get(&v).copied().unwrap_or(v);
        maps.value_map.get(resolved.index()).copied().flatten()
    };
    for kp in &module.keypaths {
        let Some(new_val) = maps.value_map.get(kp.value.index()).copied().flatten() else {
            continue;
        };
        let new_src = match kp.source {
            Some(s) => match map_live(s) {
                Some(ns) => Some(ns),
                None => continue,
            },
            None => None,
        };
        let mut steps = Vec::with_capacity(kp.keypath.as_slice().len());
        let mut valid = true;
        for step in kp.keypath.as_slice() {
            if let KeyStep::DynamicKey(v) = *step {
                match map_live(v) {
                    Some(nv) => steps.push(KeyStep::DynamicKey(nv)),
                    None => {
                        valid = false;
                        break;
                    }
                }
            } else {
                steps.push(step.clone());
            }
        }
        if valid {
            out.keypaths.push(ValueKeyPath {
                value: new_val,
                source: new_src,
                transform: kp.transform.clone(),
                keypath: KeyPath::from_steps(steps),
                origin: kp.origin,
            });
        }
    }
    crate::compact_side_tables::preserve_verify_side_tables(
        module,
        &maps.value_map,
        &maps.node_map,
        &map_live,
        out,
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flatten_substitutions_handles_non_monotonic_chains_and_self_loops() {
        // Non-monotonic chain: 0 -> 2 -> 1 -> 3 (hits trail push, done, and self-loop break)
        let mut subst = FxHashMap::default();
        subst.insert(ValueId(0), ValueId(2));
        subst.insert(ValueId(1), ValueId(3));
        subst.insert(ValueId(2), ValueId(1));
        subst.insert(ValueId(4), ValueId(4));
        flatten_substitutions(&mut subst);
        assert_eq!(subst.get(&ValueId(0)), Some(&ValueId(3)));
        assert_eq!(subst.get(&ValueId(1)), Some(&ValueId(3)));
        assert_eq!(subst.get(&ValueId(2)), Some(&ValueId(3)));
        assert_eq!(subst.get(&ValueId(3)), None);
        assert_eq!(subst.get(&ValueId(4)), Some(&ValueId(4)));
    }
}
