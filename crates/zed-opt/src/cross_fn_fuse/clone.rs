//! Deep RVSDG region-tree cloning (`Theta`, `Gamma`, `ElseHandle`, `Lambda`,
//! and `NodeRemapInfo`), value-use indexing, and capture-aware intra-region
//! topological ordering for [`super`] (`Wave O24`).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ElseArm, IdSpan, Node, NodeId, NodeKind, Region, RegionId,
    RegionKind, ValueId, ValueOrigin, ZirModule,
};

use crate::inline_small_clone::{alloc_value_pub, push_child_regions};

pub(super) fn sanitize_cloned_fact(fact: Option<&EdgeFact>) -> EdgeFact {
    let mut f = fact.cloned().unwrap_or_default();
    if matches!(f.alias, AliasClass::Region(_) | AliasClass::Unique) {
        f.alias = AliasClass::Unknown;
    }
    f
}

pub(super) fn push_value_slice(module: &mut ZirModule, vals: &[ValueId]) -> IdSpan {
    let start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
    module.value_pool.extend_from_slice(vals);
    let len = u32::try_from(vals.len()).unwrap_or(0);
    IdSpan::new(start, len)
}

/// Deep-clones a top-level function body `src_body` into a fresh detached
/// `RegionKind::Function` region so rollback on miss leaves `src_body` untouched.
pub(super) fn clone_func_body_detached(
    module: &mut ZirModule,
    src_body: RegionId,
) -> Option<RegionId> {
    if module.regions.get(src_body)?.kind != RegionKind::Function {
        return None;
    }
    clone_sub_region_full(module, src_body, &FastHashMap::default())
}

/// Deep-clones any region (`Function`, `GammaBranch`, `ThetaBody`, `Lambda`,
/// `ElseBody`, `ElseHandler`) and its nested descendants under `outer_map`.
pub(super) fn clone_sub_region_full(
    module: &mut ZirModule,
    src_rid: RegionId,
    outer_map: &FastHashMap<ValueId, ValueId>,
) -> Option<RegionId> {
    let (kind, src_params) = {
        let r = module.regions.get(src_rid)?;
        (r.kind, r.params.clone())
    };
    let new_rid = module.regions.push(Region {
        kind,
        params: Vec::with_capacity(src_params.len()),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let mut local_map = outer_map.clone();
    let mut new_params = Vec::with_capacity(src_params.len());
    for (idx, old_p) in src_params.into_iter().enumerate() {
        let fact = sanitize_cloned_fact(module.edge_fact(old_p));
        let name = module.values.get(old_p).and_then(|d| d.name);
        let fresh = alloc_value_pub(
            module,
            new_rid,
            ValueOrigin::RegionParam {
                region: new_rid,
                index: u32::try_from(idx).unwrap_or(0),
            },
            name,
            fact,
        );
        local_map.insert(old_p, fresh);
        new_params.push(fresh);
    }
    let (nodes, results) =
        clone_region_nodes_full(module, src_rid, new_rid, false, &[], &mut local_map)?;
    if let Some(r) = module.regions.get_mut(new_rid) {
        r.params = new_params;
        r.nodes = nodes;
        r.results = results;
    }
    Some(new_rid)
}

pub(super) fn clone_region_nodes_full(
    module: &mut ZirModule,
    src_rid: RegionId,
    dst_rid: RegionId,
    is_top_callee_body: bool,
    top_inputs: &[ValueId],
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> Option<(Vec<NodeId>, Vec<ValueId>)> {
    let (src_nodes, src_results) = {
        let reg = module.regions.get(src_rid)?;
        (reg.nodes.clone(), reg.results.clone())
    };
    let mut created = Vec::with_capacity(src_nodes.len());
    for src_nid in src_nodes {
        let kind = module.nodes.get(src_nid)?.kind;
        if matches!(kind, NodeKind::Return) {
            continue;
        }
        if is_top_callee_body
            && let NodeKind::LoadParam { index } = kind
            && let Some(&arg_vid) = top_inputs.get(index as usize)
            && let Some(&out_vid) = module.node_outputs(src_nid).and_then(|o| o.first())
        {
            val_map.insert(out_vid, arg_vid);
            continue;
        }
        created.push(clone_single_node_full(module, src_nid, dst_rid, val_map)?);
    }
    let mapped_results: Vec<ValueId> = src_results
        .into_iter()
        .map(|r| val_map.get(&r).copied().unwrap_or(r))
        .collect();
    Some((created, mapped_results))
}

pub(super) fn clone_single_node_full(
    module: &mut ZirModule,
    src_nid: NodeId,
    dst_rid: RegionId,
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> Option<NodeId> {
    let src_node = *module.nodes.get(src_nid)?;
    let span = module.node_span(src_nid).unwrap_or_else(Span::synthetic);
    let src_in: Vec<ValueId> = module.node_inputs(src_nid).unwrap_or(&[]).to_vec();
    let src_out: Vec<ValueId> = module.node_outputs(src_nid).unwrap_or(&[]).to_vec();
    let remap_info = module.remap_of(src_nid).cloned();

    let new_kind = clone_node_kind_children(module, src_node.kind, val_map)?;
    let mapped_in: Vec<ValueId> = src_in
        .into_iter()
        .map(|v| val_map.get(&v).copied().unwrap_or(v))
        .collect();
    let in_span = push_value_slice(module, &mapped_in);
    let new_nid = module.nodes.push(Node {
        region: dst_rid,
        kind: new_kind,
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);

    let mut new_outs = Vec::with_capacity(src_out.len());
    for (idx, old_out) in src_out.into_iter().enumerate() {
        let fact = sanitize_cloned_fact(module.edge_fact(old_out));
        let name = module.values.get(old_out).and_then(|d| d.name);
        let fresh = alloc_value_pub(
            module,
            dst_rid,
            ValueOrigin::NodeOutput {
                node: new_nid,
                index: u32::try_from(idx).unwrap_or(0),
            },
            name,
            fact,
        );
        val_map.insert(old_out, fresh);
        new_outs.push(fresh);
    }
    let out_span = push_value_slice(module, &new_outs);
    if let Some(n) = module.nodes.get_mut(new_nid) {
        n.outputs = out_span;
    }
    if let Some(mut info) = remap_info {
        info.node = new_nid;
        module.remaps.push(info);
    }
    Some(new_nid)
}

fn clone_node_kind_children(
    module: &mut ZirModule,
    kind: NodeKind,
    val_map: &FastHashMap<ValueId, ValueId>,
) -> Option<NodeKind> {
    match kind {
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::LoadParam { .. } => Some(kind),
        NodeKind::Theta { body } => Some(NodeKind::Theta {
            body: clone_sub_region_full(module, body, val_map)?,
        }),
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => Some(NodeKind::Lambda {
            body: clone_sub_region_full(module, body, val_map)?,
            param_count,
            result_count,
        }),
        NodeKind::Gamma { branches } => {
            let brs: Vec<RegionId> = module.gamma_branches(branches)?.to_vec();
            let mut new_brs = Vec::with_capacity(brs.len());
            for br in brs {
                new_brs.push(clone_sub_region_full(module, br, val_map)?);
            }
            let start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
            module.region_pool.extend_from_slice(&new_brs);
            Some(NodeKind::Gamma {
                branches: IdSpan::new(start, u32::try_from(new_brs.len()).unwrap_or(0)),
            })
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let new_body = clone_sub_region_full(module, body, val_map)?;
            let src_arms: Vec<ElseArm> = module.else_arms(arms)?.to_vec();
            let mut new_arms = Vec::with_capacity(src_arms.len());
            for arm in src_arms {
                new_arms.push(ElseArm {
                    atom: arm.atom,
                    handler: clone_sub_region_full(module, arm.handler, val_map)?,
                });
            }
            let start = u32::try_from(module.else_arm_pool.len()).unwrap_or(u32::MAX);
            module.else_arm_pool.extend_from_slice(&new_arms);
            let new_def = match default_arm {
                Some(dr) => Some(clone_sub_region_full(module, dr, val_map)?),
                None => None,
            };
            Some(NodeKind::ElseHandle {
                body: new_body,
                arms: IdSpan::new(start, u32::try_from(new_arms.len()).unwrap_or(0)),
                default_arm: new_def,
            })
        }
        NodeKind::PortCall { .. }
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
        | NodeKind::Return => None,
    }
}

pub(super) fn collect_subtree_regions(module: &ZirModule, root: RegionId) -> Vec<RegionId> {
    let mut out = Vec::new();
    let mut work = vec![root];
    while let Some(rid) = work.pop() {
        out.push(rid);
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    push_child_regions(module, node.kind, &mut work);
                }
            }
        }
    }
    out
}

pub(super) fn compute_subtree_uses(
    module: &ZirModule,
    regions: &[RegionId],
) -> FastHashMap<ValueId, u32> {
    let mut uses: FastHashMap<ValueId, u32> = FastHashMap::default();
    for &rid in regions {
        if let Some(reg) = module.regions.get(rid) {
            for &r in &reg.results {
                *uses.entry(r).or_insert(0) += 1;
            }
            for &nid in &reg.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                if matches!(node.kind, NodeKind::Return) {
                    continue;
                }
                if let NodeKind::LoadParam { index } = node.kind
                    && let Some(&pv) = reg.params.get(index as usize)
                {
                    *uses.entry(pv).or_insert(0) += 1;
                }
                for &v in module.node_inputs(nid).unwrap_or(&[]) {
                    *uses.entry(v).or_insert(0) += 1;
                }
            }
        }
    }
    for kp in &module.keypaths {
        *uses.entry(kp.value).or_insert(0) += 1;
        if let Some(src) = kp.source {
            *uses.entry(src).or_insert(0) += 1;
        }
        for step in kp.keypath.as_slice() {
            if let Some(dv) = step.dynamic_value() {
                *uses.entry(dv).or_insert(0) += 1;
            }
        }
    }
    uses
}

pub(super) fn const_bool_of(module: &ZirModule, vid: ValueId) -> Option<bool> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    match module.const_val(cid)? {
        ConstVal::Bool(b) => Some(*b),
        _ => None,
    }
}

pub(super) fn const_i64_of(module: &ZirModule, vid: ValueId) -> Option<i64> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    match module.const_val(cid)? {
        ConstVal::Int(n) => n.to_i64(),
        _ => None,
    }
}

/// Topologically orders `rid.nodes` respecting both direct `node_inputs` and
/// outer values defined in `rid` that are captured inside child control regions.
pub(super) fn topo_reorder_region_nodes(module: &mut ZirModule, rid: RegionId) {
    let nodes = module
        .regions
        .get(rid)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    let k = nodes.len();
    if k <= 1 {
        return;
    }
    let mut idx_of: FastHashMap<NodeId, usize> = FastHashMap::default();
    for (i, &nid) in nodes.iter().enumerate() {
        idx_of.insert(nid, i);
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); k];
    let mut indeg = vec![0usize; k];
    for (u_idx, &nid) in nodes.iter().enumerate() {
        let mut deps: FastHashSet<usize> = FastHashSet::default();
        collect_node_local_producers(module, nid, &idx_of, &mut deps);
        deps.remove(&u_idx);
        indeg[u_idx] = deps.len();
        for d in deps {
            adj[d].push(u_idx);
        }
    }
    let mut ready: VecDeque<usize> = (0..k).filter(|&i| indeg[i] == 0).collect();
    let mut ordered = Vec::with_capacity(k);
    while let Some(u) = ready.pop_front() {
        ordered.push(nodes[u]);
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                ready.push_back(v);
            }
        }
    }
    if ordered.len() == k
        && let Some(reg) = module.regions.get_mut(rid)
    {
        reg.nodes = ordered;
    }
}

fn collect_node_local_producers(
    module: &ZirModule,
    nid: NodeId,
    idx_of: &FastHashMap<NodeId, usize>,
    deps: &mut FastHashSet<usize>,
) {
    let mut record_val = |v: ValueId| {
        if let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(v).map(|d| d.origin)
            && let Some(&di) = idx_of.get(&node)
        {
            deps.insert(di);
        }
    };
    for &iv in module.node_inputs(nid).unwrap_or(&[]) {
        record_val(iv);
    }
    let mut stack = Vec::new();
    if let Some(node) = module.nodes.get(nid) {
        push_child_regions(module, node.kind, &mut stack);
    }
    while let Some(crid) = stack.pop() {
        if let Some(creg) = module.regions.get(crid) {
            for &rv in &creg.results {
                record_val(rv);
            }
            for &cnid in &creg.nodes {
                for &iv in module.node_inputs(cnid).unwrap_or(&[]) {
                    record_val(iv);
                }
                if let Some(cnode) = module.nodes.get(cnid) {
                    push_child_regions(module, cnode.kind, &mut stack);
                }
            }
        }
    }
}

/// Returns `true` when `handler` and its child regions neither execute `LoadParam`
/// nor reference `handler`'s own region parameters.
pub(super) fn handler_is_param_free(module: &ZirModule, handler: RegionId) -> bool {
    let Some(hreg) = module.regions.get(handler) else {
        return false;
    };
    collect_subtree_regions(module, handler)
        .into_iter()
        .all(|r| {
            module.regions.get(r).is_some_and(|reg| {
                !reg.results.iter().any(|v| hreg.params.contains(v))
                    && reg.nodes.iter().all(|&n| {
                        !matches!(
                            module.nodes.get(n).map(|nd| nd.kind),
                            Some(NodeKind::LoadParam { .. })
                        ) && !module
                            .node_inputs(n)
                            .unwrap_or(&[])
                            .iter()
                            .any(|v| hreg.params.contains(v))
                    })
            })
        })
}

/// Inserts `nodes` directly before `target` in `rid`'s node list.
pub(super) fn insert_nodes_before(
    module: &mut ZirModule,
    rid: RegionId,
    target: NodeId,
    nodes: &[NodeId],
) {
    if let Some(reg) = module.regions.get_mut(rid) {
        let pos = reg
            .nodes
            .iter()
            .position(|&n| n == target)
            .unwrap_or(reg.nodes.len());
        reg.nodes.splice(pos..pos, nodes.iter().copied());
    }
}
