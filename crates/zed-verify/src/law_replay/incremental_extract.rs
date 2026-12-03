//! Single-function `O(|F_fid|)` extractor for Tier-2 incremental verification.

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_zir::{
    AliasClass, ApplyTarget, ConstId, EdgeFact, ElseArm, FuncDef, FuncId, IdSpan, KeyPath, KeyStep,
    Node, NodeId, NodeKind, Region, RegionId, ValueDef, ValueId, ValueKeyPath, ValueOrigin,
    ZirModule,
};

use super::btree_seq::RegionNodeTree;
use super::index::{EMPTY_SPAN, ReplayIndex};

type ExtractedOrder = Vec<(RegionId, RegionId, Vec<NodeId>)>;

/// Extracts `fid` and its reachable regions into a standalone 1-function
/// [`ZirModule`] in strictly `O(|F_fid|)` time (`None` if `fid` contains any
/// `Apply { Direct(_) }` call).
pub(crate) fn extract_single_func_module(
    module: &ZirModule,
    idx: &ReplayIndex,
    node_tree: &RegionNodeTree,
    fid: FuncId,
) -> Option<ZirModule> {
    let func = module.funcs.get(fid)?;
    let mut region_map: FxHashMap<RegionId, RegionId> = FxHashMap::default();
    let mut node_map: FxHashMap<NodeId, NodeId> = FxHashMap::default();
    let mut value_map: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    let mut const_map: FxHashMap<ConstId, ConstId> = FxHashMap::default();
    let mut order: ExtractedOrder = Vec::new();
    let mut queue = vec![func.body];
    region_map.insert(func.body, RegionId(0));

    let mut head = 0usize;
    let mut next_r = 1u32;
    let mut next_n = 0u32;
    let mut next_v = 0u32;
    while head < queue.len() {
        let rid = queue[head];
        head += 1;
        let new_rid = region_map.get(&rid).copied().unwrap_or(RegionId(0));
        let reg = module.regions.get(rid)?;
        for &p in &reg.params {
            value_map.insert(p, ValueId(next_v));
            next_v += 1;
        }
        let live_nodes = node_tree.collect_region(rid);
        for &nid in &live_nodes {
            let node = module.nodes.get(nid)?;
            if matches!(
                node.kind,
                NodeKind::Apply {
                    target: ApplyTarget::Direct(_)
                }
            ) {
                return None;
            }
            node_map.insert(nid, NodeId(next_n));
            next_n += 1;
            for &ov in module.node_outputs(nid).unwrap_or(&[]) {
                value_map.insert(ov, ValueId(next_v));
                next_v += 1;
            }
            enqueue_children(module, node.kind, &mut region_map, &mut next_r, &mut queue);
        }
        order.push((rid, new_rid, live_nodes));
    }

    let mut out = ZirModule::new();
    out.funcs.push(FuncDef {
        name: func.name,
        body: RegionId(0),
        exported: func.exported,
        span: func.span,
    });
    populate_extracted_values(module, &order, &region_map, &node_map, &mut out);
    populate_extracted_nodes(
        module,
        idx,
        &order,
        &region_map,
        &value_map,
        &mut const_map,
        &mut out,
    );
    populate_extracted_keypaths(module, idx, &order, &value_map, &mut out);
    Some(out)
}

fn enqueue_children(
    module: &ZirModule,
    kind: NodeKind,
    region_map: &mut FxHashMap<RegionId, RegionId>,
    next_r: &mut u32,
    queue: &mut Vec<RegionId>,
) {
    let mut push = |child: RegionId| {
        if let std::collections::hash_map::Entry::Vacant(e) = region_map.entry(child) {
            e.insert(RegionId(*next_r));
            *next_r += 1;
            queue.push(child);
        }
    };
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => push(body),
        NodeKind::Gamma { branches } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                push(br);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                push(arm.handler);
            }
            if let Some(def) = default_arm {
                push(def);
            }
        }
        _ => {}
    }
}

fn map_rid(region_map: &FxHashMap<RegionId, RegionId>, rid: RegionId) -> RegionId {
    region_map.get(&rid).copied().unwrap_or(RegionId(u32::MAX))
}

fn map_vid(value_map: &FxHashMap<ValueId, ValueId>, vid: ValueId) -> ValueId {
    value_map.get(&vid).copied().unwrap_or(ValueId(u32::MAX))
}

fn populate_extracted_values(
    module: &ZirModule,
    order: &ExtractedOrder,
    region_map: &FxHashMap<RegionId, RegionId>,
    node_map: &FxHashMap<NodeId, NodeId>,
    out: &mut ZirModule,
) {
    let remap_fact = |mut fact: EdgeFact| -> EdgeFact {
        if let AliasClass::Region(r) = fact.alias {
            fact.alias = region_map
                .get(&r)
                .copied()
                .map_or(AliasClass::Unknown, AliasClass::Region);
        }
        fact
    };
    for &(old_rid, new_rid, ref live_nodes) in order {
        let Some(old_reg) = module.regions.get(old_rid) else {
            continue;
        };
        let mut new_params = Vec::with_capacity(old_reg.params.len());
        for (pi, &old_p) in old_reg.params.iter().enumerate() {
            let new_v = out.values.push(ValueDef {
                region: new_rid,
                origin: ValueOrigin::RegionParam {
                    region: new_rid,
                    index: u32::try_from(pi).unwrap_or(0),
                },
                name: module.values.get(old_p).and_then(|v| v.name),
            });
            out.edge_facts.push(remap_fact(
                module.edge_fact(old_p).cloned().unwrap_or_default(),
            ));
            new_params.push(new_v);
        }
        out.regions.push(Region {
            kind: old_reg.kind,
            params: new_params,
            nodes: Vec::with_capacity(live_nodes.len()),
            results: Vec::with_capacity(old_reg.results.len()),
        });
        for &old_nid in live_nodes {
            let new_nid = node_map.get(&old_nid).copied().unwrap_or(NodeId(0));
            for (oi, &old_v) in module
                .node_outputs(old_nid)
                .unwrap_or(&[])
                .iter()
                .enumerate()
            {
                out.values.push(ValueDef {
                    region: new_rid,
                    origin: ValueOrigin::NodeOutput {
                        node: new_nid,
                        index: u32::try_from(oi).unwrap_or(0),
                    },
                    name: module.values.get(old_v).and_then(|v| v.name),
                });
                out.edge_facts.push(remap_fact(
                    module.edge_fact(old_v).cloned().unwrap_or_default(),
                ));
            }
        }
    }
}

fn populate_extracted_nodes(
    module: &ZirModule,
    idx: &ReplayIndex,
    order: &ExtractedOrder,
    region_map: &FxHashMap<RegionId, RegionId>,
    value_map: &FxHashMap<ValueId, ValueId>,
    const_map: &mut FxHashMap<ConstId, ConstId>,
    out: &mut ZirModule,
) {
    for &(old_rid, new_rid, ref live_nodes) in order {
        let Some(old_reg) = module.regions.get(old_rid) else {
            continue;
        };
        let new_results: Vec<ValueId> = old_reg
            .results
            .iter()
            .map(|&v| map_vid(value_map, v))
            .collect();
        let mut new_nodes = Vec::with_capacity(live_nodes.len());
        for &old_nid in live_nodes {
            let Some(old_node) = module.nodes.get(old_nid) else {
                continue;
            };
            let new_kind = remap_kind(module, old_node.kind, region_map, const_map, out);
            let in_start = u32::try_from(out.value_pool.len()).unwrap_or(u32::MAX);
            for &iv in module.node_inputs(old_nid).unwrap_or(&[]) {
                out.value_pool.push(map_vid(value_map, iv));
            }
            let in_len = u32::try_from(out.value_pool.len())
                .unwrap_or(0)
                .saturating_sub(in_start);
            let out_start = u32::try_from(out.value_pool.len()).unwrap_or(u32::MAX);
            for &ov in module.node_outputs(old_nid).unwrap_or(&[]) {
                out.value_pool.push(map_vid(value_map, ov));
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
            if let Some(info) = idx.remap_of(module, old_nid) {
                let mut remapped = info.clone();
                remapped.node = new_nid;
                out.remaps.push(remapped);
            }
            new_nodes.push(new_nid);
        }
        if let Some(new_reg) = out.regions.get_mut(new_rid) {
            new_reg.nodes = new_nodes;
            new_reg.results = new_results;
        }
    }
}

fn populate_extracted_keypaths(
    module: &ZirModule,
    idx: &ReplayIndex,
    order: &ExtractedOrder,
    value_map: &FxHashMap<ValueId, ValueId>,
    out: &mut ZirModule,
) {
    if module.keypaths.is_empty() {
        return;
    }
    for &(old_rid, _, ref live_nodes) in order {
        if let Some(old_reg) = module.regions.get(old_rid) {
            for &p in &old_reg.params {
                copy_keypath(module, idx, p, value_map, out);
            }
        }
        for &old_nid in live_nodes {
            for &ov in module.node_outputs(old_nid).unwrap_or(&[]) {
                copy_keypath(module, idx, ov, value_map, out);
            }
        }
    }
}

fn remap_kind(
    module: &ZirModule,
    kind: NodeKind,
    region_map: &FxHashMap<RegionId, RegionId>,
    const_map: &mut FxHashMap<ConstId, ConstId>,
    out: &mut ZirModule,
) -> NodeKind {
    match kind {
        NodeKind::Const(old_c) => {
            let new_c = if let Some(&mapped) = const_map.get(&old_c) {
                mapped
            } else {
                let cv = module
                    .consts
                    .get(old_c)
                    .cloned()
                    .unwrap_or(zed_zir::ConstVal::Unit);
                let c = out.consts.push(cv);
                const_map.insert(old_c, c);
                c
            };
            NodeKind::Const(new_c)
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => NodeKind::Lambda {
            body: map_rid(region_map, body),
            param_count,
            result_count,
        },
        NodeKind::Theta { body } => NodeKind::Theta {
            body: map_rid(region_map, body),
        },
        NodeKind::Gamma { branches } => {
            let start = u32::try_from(out.region_pool.len()).unwrap_or(u32::MAX);
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                out.region_pool.push(map_rid(region_map, br));
            }
            let len = u32::try_from(out.region_pool.len())
                .unwrap_or(0)
                .saturating_sub(start);
            NodeKind::Gamma {
                branches: IdSpan::new(start, len),
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let start = u32::try_from(out.else_arm_pool.len()).unwrap_or(u32::MAX);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.else_arm_pool.push(ElseArm {
                    atom: arm.atom,
                    handler: map_rid(region_map, arm.handler),
                });
            }
            let len = u32::try_from(out.else_arm_pool.len())
                .unwrap_or(0)
                .saturating_sub(start);
            NodeKind::ElseHandle {
                body: map_rid(region_map, body),
                arms: IdSpan::new(start, len),
                default_arm: default_arm.map(|d| map_rid(region_map, d)),
            }
        }
        other => other,
    }
}

fn copy_keypath(
    module: &ZirModule,
    idx: &ReplayIndex,
    old_vid: ValueId,
    value_map: &FxHashMap<ValueId, ValueId>,
    out: &mut ZirModule,
) {
    let Some(kp) = idx.keypath_of(module, old_vid) else {
        return;
    };
    let Some(&new_val) = value_map.get(&kp.value) else {
        return;
    };
    let new_src = match kp.source {
        Some(s) => match value_map.get(&s).copied() {
            Some(ns) => Some(ns),
            None => return,
        },
        None => None,
    };
    let mut steps = Vec::with_capacity(kp.keypath.as_slice().len());
    for step in kp.keypath.as_slice() {
        if let KeyStep::DynamicKey(v) = *step {
            let Some(&nv) = value_map.get(&v) else {
                return;
            };
            steps.push(KeyStep::DynamicKey(nv));
        } else {
            steps.push(step.clone());
        }
    }
    out.keypaths.push(ValueKeyPath {
        value: new_val,
        source: new_src,
        transform: kp.transform.clone(),
        keypath: KeyPath::from_steps(steps),
        origin: kp.origin,
    });
}
