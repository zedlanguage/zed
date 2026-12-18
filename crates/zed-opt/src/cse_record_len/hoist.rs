//! Bottom-up non-atom `Theta` invariant projection hoisting for
//! `RecordGet`, `ArrayLen`, `StrLen`, `BytesLen`, and `TupleGet` (§6.1).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::wave_o8_util::{
    alloc_value, collect_used_values_in_region_tree, compute_region_preorder_and_crypto,
    push_value_pool, rewrite_uses_map_in_region_tree,
};

use super::{
    CseRecordLenReport, ProjOp, build_invariant_param_map, classify_proj, compute_region_topo,
};

fn value_may_be_atom(module: &ZirModule, vid: ValueId) -> bool {
    if let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(vid).map(|v| v.origin) {
        match module.nodes.get(node).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::AtomWrap(_))) => return true,
            Some(NodeKind::Const(cid))
                if matches!(module.const_val(cid), Some(ConstVal::Atom(_))) =>
            {
                return true;
            }
            _ => {}
        }
    }
    let Some(fact) = module.edge_fact(vid) else {
        return true;
    };
    let mut stack = vec![&fact.ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Atom(_) | ZirType::Unknown => return true,
            ZirType::Union(elems) => stack.extend(elems.iter()),
            _ => {}
        }
    }
    false
}

fn is_safe_hoist_proj(module: &ZirModule, op: ProjOp, base: ValueId) -> bool {
    if value_may_be_atom(module, base) {
        return false;
    }
    let Some(fact) = module.edge_fact(base) else {
        return false;
    };
    match op {
        ProjOp::ArrayLen => matches!(fact.ty, ZirType::Array(_)),
        ProjOp::BytesLen => matches!(fact.ty, ZirType::Bytes),
        ProjOp::StrLen => matches!(fact.ty, ZirType::Str),
        ProjOp::TupleGet(i) => matches!(&fact.ty, ZirType::Tuple(ts) if (i as usize) < ts.len()),
        ProjOp::RecordGet(s) => {
            matches!(&fact.ty, ZirType::Record(fs) if fs.iter().any(|(k, _)| *k == s))
        }
    }
}

pub(super) fn hoist_invariant_projections(module: &mut ZirModule, report: &mut CseRecordLenReport) {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    for &parent_rid in preorder.iter().rev() {
        let nodes = module
            .regions
            .get(parent_rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        let mut rebuilt: Option<Vec<NodeId>> = None;
        for (idx, &nid) in nodes.iter().enumerate() {
            let hoisted = match module.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Theta { body })
                    if in_crypto[parent_rid.index()] || in_crypto[body.index()] =>
                {
                    report.cryptosafe_skipped += 1;
                    Vec::new()
                }
                Some(NodeKind::Theta { body }) => {
                    hoist_theta_projections(module, parent_rid, nid, body, report)
                }
                _ => Vec::new(),
            };
            if !hoisted.is_empty() {
                rebuilt
                    .get_or_insert_with(|| nodes[..idx].to_vec())
                    .extend_from_slice(&hoisted);
            }
            if let Some(out) = &mut rebuilt {
                out.push(nid);
            }
        }
        if let Some(new_nodes) = rebuilt
            && let Some(preg) = module.regions.get_mut(parent_rid)
        {
            preg.nodes = new_nodes;
        }
    }
}

fn hoist_theta_projections(
    module: &mut ZirModule,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    report: &mut CseRecordLenReport,
) -> Vec<NodeId> {
    let inv_map = build_invariant_param_map(module, theta_nid, body_rid);
    let mut inv_vals: FastHashSet<ValueId> = inv_map.keys().copied().collect();
    let mut hoisted = Vec::new();
    for nid in compute_region_topo(module, body_rid) {
        let Some((op, base, out)) = classify_proj(module, nid) else {
            continue;
        };
        let is_inv = inv_vals.contains(&base)
            || module
                .values
                .get(base)
                .is_some_and(|d| d.region != body_rid);
        if is_inv && is_safe_hoist_proj(module, op, base) {
            hoisted.push(nid);
            inv_vals.insert(out);
        }
    }
    if hoisted.is_empty() {
        return Vec::new();
    }
    let hoisted_set: FastHashSet<NodeId> = hoisted.iter().copied().collect();
    let mut hoisted_outs = Vec::with_capacity(hoisted.len());
    for &nid in &hoisted {
        if let Some(node) = module.nodes.get_mut(nid) {
            node.region = parent_rid;
            if let Some(range) = node.inputs.checked_range(module.value_pool.len()) {
                for slot in &mut module.value_pool[range] {
                    if let Some(&outer_v) = inv_map.get(slot) {
                        *slot = outer_v;
                    }
                }
            }
        }
        for out_v in module.node_outputs(nid).unwrap_or(&[]).to_vec() {
            if let Some(vdef) = module.values.get_mut(out_v) {
                vdef.region = parent_rid;
            }
            hoisted_outs.push(out_v);
        }
    }
    if let Some(breg) = module.regions.get_mut(body_rid) {
        breg.nodes.retain(|n| !hoisted_set.contains(n));
    }
    wire_hoisted_theta_slots(module, parent_rid, theta_nid, body_rid, &hoisted_outs);
    report.loads_hoisted += hoisted.len();
    report.thetas_hoisted += 1;
    hoisted
}

fn wire_hoisted_theta_slots(
    module: &mut ZirModule,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    hoisted_outputs: &[ValueId],
) {
    let used = collect_used_values_in_region_tree(module, body_rid);
    let needed: Vec<ValueId> = hoisted_outputs
        .iter()
        .copied()
        .filter(|v| used.contains(v))
        .collect();
    if needed.is_empty() {
        return;
    }
    let mut t_ins = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let mut t_outs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();
    let mut rmap: FastHashMap<ValueId, ValueId> =
        FastHashMap::with_capacity_and_hasher(needed.len(), Default::default());
    for out_v in needed {
        let Some(fact) = module.edge_fact(out_v).cloned() else {
            continue;
        };
        let slot = u32::try_from(t_ins.len()).unwrap_or(u32::MAX);
        t_ins.push(out_v);
        let to_orig = ValueOrigin::NodeOutput {
            node: theta_nid,
            index: slot,
        };
        t_outs.push(alloc_value(module, parent_rid, to_orig, fact.clone()));
        let bp_orig = ValueOrigin::RegionParam {
            region: body_rid,
            index: slot,
        };
        let bp_v = alloc_value(module, body_rid, bp_orig, fact);
        if let Some(breg) = module.regions.get_mut(body_rid) {
            breg.params.push(bp_v);
            breg.results.push(bp_v);
        }
        rmap.insert(out_v, bp_v);
    }
    let (in_span, out_span) = (
        push_value_pool(module, &t_ins),
        push_value_pool(module, &t_outs),
    );
    if let Some(tnode) = module.nodes.get_mut(theta_nid) {
        tnode.inputs = in_span;
        tnode.outputs = out_span;
    }
    sync_return_node_inputs(module, body_rid);
    rewrite_uses_map_in_region_tree(module, body_rid, &rmap);
}

fn sync_return_node_inputs(module: &mut ZirModule, rid: RegionId) {
    let Some((nodes, results)) = module
        .regions
        .get(rid)
        .map(|r| (r.nodes.clone(), r.results.clone()))
    else {
        return;
    };
    for nid in nodes {
        if matches!(
            module.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Return)
        ) {
            let span = push_value_pool(module, &results);
            if let Some(node) = module.nodes.get_mut(nid) {
                node.inputs = span;
            }
        }
    }
}
