//! Law M2c: Key-preserving Map-to-Map pipeline fusion (`Phase UMP-4`).
//!
//! Fuses `m2 = transform_values(m1)` directly into `m1`'s injective `Theta`
//! builder when `m1` has proven injective keys and no `MapRemove`, eliminating
//! the intermediate map `m1` so the next hoist iteration fuses `m2` with its
//! downstream query or reduction (`0 B` total heap).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;
use zed_zir::{
    EdgeFact, Node, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::inline_small_clone::alloc_value_pub;

use super::clone::{collect_subtree_regions, const_i64_of, push_value_slice};
use super::hoist::{GuardedOuter, region_has_only_consts, subtree_is_pure_no_load_param};
use super::hoist_consumer::collect_body_elem_reads;
use super::hoist_emit::{
    rewrite_guarded_outer, splice_node_inputs, splice_node_outputs, splice_one_for_many,
    splice_region_params,
};
use super::hoist_intra::{find_sole_theta_with_pure_setup, val_used_in_subtree};
use super::hoist_map::{clone_flat_node, collect_map_get_reads};
use super::hoist_map_emit::{CollBuilderProducer, finalize_coll_rewrite};
use super::hoist_map_match::{collect_direct_uses_in_region, mid_escapes_region};
use super::hoist_range::match_consumer_pre_guard;
use super::map_key_injective::prove_theta_keys_injective;

struct MapTransformPlan {
    keys_nid: NodeId,
    pre_len_nid: NodeId,
    pre_cmp_nid: NodeId,
    gamma_nid: NodeId,
    out_val: ValueId,
    out_init_val: ValueId,
    out_fact: EdgeFact,
    k_vals: Vec<ValueId>,
    v_vals: Vec<ValueId>,
    val_expr_nodes: Vec<NodeId>,
    transformed_val: ValueId,
    invariant_map: FastHashMap<ValueId, ValueId>,
}

/// Attempts Law M2c fusion when `prod.mid_val` has exactly two uses in
/// `prod.region`: `ks = MapKeys(mid)` and a guarded `Theta` building `m2`
/// from `(k, MapGet(mid, k))`.
pub(super) fn try_fuse_map_pipeline(
    module: &mut ZirModule,
    root: RegionId,
    regions: &[RegionId],
    prod: &CollBuilderProducer,
    consumers: &[NodeId],
    pure_funcs: &[bool],
) -> bool {
    if prod.has_remove
        || consumers.len() != 2
        || !prove_theta_keys_injective(
            module,
            prod.prod_body,
            &prod.insert_keys,
            prod.max_inserts_per_iter,
        )
        .is_proven()
    {
        return false;
    }
    let (keys_nid, gamma_nid) = match (
        module.nodes.get(consumers[0]).map(|n| n.kind),
        module.nodes.get(consumers[1]).map(|n| n.kind),
    ) {
        (Some(NodeKind::Prim(PrimOp::MapKeys)), Some(NodeKind::Gamma { .. })) => {
            (consumers[0], consumers[1])
        }
        (Some(NodeKind::Gamma { .. }), Some(NodeKind::Prim(PrimOp::MapKeys))) => {
            (consumers[1], consumers[0])
        }
        _ => return false,
    };
    let Some(plan) =
        match_map_transform_consumer(module, regions, prod, keys_nid, gamma_nid, pure_funcs)
    else {
        return false;
    };
    emit_map_pipeline_fusion(module, root, prod, &plan)
}

fn match_map_transform_consumer(
    module: &ZirModule,
    regions: &[RegionId],
    prod: &CollBuilderProducer,
    keys_nid: NodeId,
    gamma_nid: NodeId,
    pure_funcs: &[bool],
) -> Option<MapTransformPlan> {
    let keys_v = module.node_outputs(keys_nid).unwrap_or(&[])[0];
    if mid_escapes_region(module, regions, prod.region, keys_v) {
        return None;
    }
    let NodeKind::Gamma { branches } = module.nodes.as_slice()[gamma_nid.0 as usize].kind else {
        return None;
    };
    let &[br_z, br_r] = module.gamma_branches(branches).unwrap_or(&[]) else {
        return None;
    };
    let (g_ins, g_outs) = (
        module.node_inputs(gamma_nid).unwrap_or(&[]),
        module.node_outputs(gamma_nid).unwrap_or(&[]),
    );
    let (pre_len_nid, pre_cmp_nid, _) =
        match_consumer_pre_guard(module, prod.region, keys_v, g_ins[0])?;
    let keys_uses = collect_direct_uses_in_region(module, prod.region, keys_v)?;
    if !keys_uses
        .iter()
        .all(|&u| u == gamma_nid || u == pre_len_nid)
    {
        return None;
    }
    if !region_has_only_consts(module, br_z) {
        return None;
    }
    let (cons_theta, cons_body) = find_sole_theta_with_pure_setup(module, br_r)?;
    if !subtree_is_pure_no_load_param(module, cons_body, pure_funcs) {
        return None;
    }
    let (zreg, rreg, breg) = (
        &module.regions.as_slice()[br_z.0 as usize],
        &module.regions.as_slice()[br_r.0 as usize],
        &module.regions.as_slice()[cons_body.0 as usize],
    );
    let (t_ins, t_outs) = (
        module.node_inputs(cons_theta).unwrap_or(&[]),
        module.node_outputs(cons_theta).unwrap_or(&[]),
    );
    let g_fwd = &g_ins[1..];
    let res_br = |reg: &zed_zir::Region, v: ValueId| -> ValueId {
        reg.params
            .iter()
            .position(|&p| p == v)
            .and_then(|fi| g_fwd.get(fi).copied())
            .unwrap_or(v)
    };
    if t_ins.len() < 2 || const_i64_of(module, res_br(rreg, t_ins[0])) != Some(0) {
        return None;
    }
    let (g_slot, &out_val) = g_outs.iter().enumerate().find(|(_, v)| {
        matches!(
            module.edge_fact(**v).map(|f| &f.ty),
            Some(ZirType::Map(_, _))
        )
    })?;
    let out_init_val = res_br(zreg, zreg.results[g_slot]);
    let out_t_slot = t_outs
        .iter()
        .position(|&o| o == *rreg.results.get(g_slot).unwrap_or(&o))?;
    let out_fact = module.edge_fact(out_val).cloned().unwrap_or_default();

    let mut keys_aliases: FastHashSet<ValueId> = [keys_v].into_iter().collect();
    let mut mid_aliases: FastHashSet<ValueId> = [prod.mid_val].into_iter().collect();
    let mut invariant_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for s in 1..t_ins.len() {
        if s == out_t_slot {
            continue;
        }
        let (ov, bp) = (res_br(rreg, t_ins[s]), breg.params[s]);
        if breg.results.get(1 + s) != Some(&bp) {
            if val_used_in_subtree(module, cons_body, bp) {
                return None;
            }
            continue;
        }
        if ov == keys_v {
            keys_aliases.insert(bp);
        } else if ov == prod.mid_val {
            mid_aliases.insert(bp);
        } else {
            invariant_map.insert(bp, ov);
        }
    }
    let (k_vals, _) =
        collect_body_elem_reads(module, cons_body, keys_v, breg.params[0], &keys_aliases)?;
    if k_vals.is_empty() {
        return None;
    }
    let k_set: FastHashSet<ValueId> = k_vals.iter().copied().collect();
    let out_next = breg.results[1 + out_t_slot];
    let ValueOrigin::NodeOutput {
        node: set_nid,
        index: 0,
    } = module.values.as_slice()[out_next.0 as usize].origin
    else {
        return None;
    };
    if module.nodes.as_slice()[set_nid.0 as usize].kind != NodeKind::Prim(PrimOp::MapSet) {
        return None;
    }
    let sins = module.node_inputs(set_nid).unwrap_or(&[]);
    if sins.len() != 3 || sins[0] != breg.params[out_t_slot] || !k_set.contains(&sins[1]) {
        return None;
    }
    let v_vals = collect_map_get_reads(module, cons_body, &mid_aliases, &k_set);
    let val_expr_nodes =
        collect_pure_value_slice(module, cons_body, sins[2], &k_set, &v_vals, &invariant_map)?;
    Some(MapTransformPlan {
        keys_nid,
        pre_len_nid,
        pre_cmp_nid,
        gamma_nid,
        out_val,
        out_init_val,
        out_fact,
        k_vals,
        v_vals,
        val_expr_nodes,
        transformed_val: sins[2],
        invariant_map,
    })
}

fn collect_pure_value_slice(
    module: &ZirModule,
    body: RegionId,
    root_val: ValueId,
    k_set: &FastHashSet<ValueId>,
    v_vals: &[ValueId],
    invariant_map: &FastHashMap<ValueId, ValueId>,
) -> Option<Vec<NodeId>> {
    let v_set: FastHashSet<ValueId> = v_vals.iter().copied().collect();
    let mut need: FastHashSet<NodeId> = FastHashSet::default();
    let mut work = vec![root_val];
    let body_regs: FastHashSet<RegionId> =
        collect_subtree_regions(module, body).into_iter().collect();
    while let Some(cur) = work.pop() {
        if k_set.contains(&cur) || v_set.contains(&cur) || invariant_map.contains_key(&cur) {
            continue;
        }
        let vdata = &module.values.as_slice()[cur.0 as usize];
        if !body_regs.contains(&vdata.region) {
            continue;
        }
        let ValueOrigin::NodeOutput { node, .. } = vdata.origin else {
            return None;
        };
        let n = &module.nodes.as_slice()[node.0 as usize];
        if n.region != body || !matches!(n.kind, NodeKind::Const(_) | NodeKind::Prim(_)) {
            return None;
        }
        if need.insert(node) {
            work.extend_from_slice(module.node_inputs(node).unwrap_or(&[]));
        }
    }
    Some(
        module.regions.as_slice()[body.0 as usize]
            .nodes
            .iter()
            .copied()
            .filter(|n| need.contains(n))
            .collect(),
    )
}

fn emit_map_pipeline_fusion(
    module: &mut ZirModule,
    root: RegionId,
    prod: &CollBuilderProducer,
    plan: &MapTransformPlan,
) -> bool {
    let r = &module.regions.as_slice()[prod.prod_body.0 as usize];
    let (old_p, old_out) = (
        r.params[prod.theta_coll_slot],
        r.results[1 + prod.theta_coll_slot],
    );
    let facts = [plan.out_fact.clone()];
    let body_accs = splice_region_params(module, prod.prod_body, prod.theta_coll_slot, &facts)
        .unwrap_or_default();
    let body_next = rewrite_pipeline_tree(
        module,
        prod.prod_body,
        (old_p, old_out),
        body_accs[0],
        &facts,
        plan,
    )
    .unwrap_or(old_out);
    if let Some(breg) = module.regions.get_mut(prod.prod_body) {
        breg.results = splice_one_for_many(&breg.results, 1 + prod.theta_coll_slot, &[body_next]);
    }
    let final_outs = match &prod.guarded {
        Some(g) => {
            let go = GuardedOuter {
                gamma_nid: g.gamma_nid,
                gamma_out_slot: g.gamma_out_slot,
                br_zero: g.br_zero,
                br_run: g.br_run,
                fwd_arr_idx: g.fwd_arr_idx,
            };
            rewrite_guarded_outer(
                module,
                prod.region,
                prod.prod_theta,
                prod.theta_coll_slot,
                go,
                &[plan.out_init_val],
                &facts,
            )
            .unwrap_or_default()
        }
        None => {
            splice_node_inputs(
                module,
                prod.prod_theta,
                prod.theta_coll_slot,
                &[plan.out_init_val],
            );
            splice_node_outputs(
                module,
                prod.region,
                prod.prod_theta,
                prod.theta_coll_slot,
                &facts,
            )
        }
    };
    let mut dead: FastHashSet<NodeId> = [
        prod.init_make_node,
        plan.keys_nid,
        plan.pre_len_nid,
        plan.pre_cmp_nid,
        plan.gamma_nid,
    ]
    .into_iter()
    .collect();
    let kv = module.node_outputs(plan.keys_nid).unwrap_or(&[])[0];
    for u in collect_direct_uses_in_region(module, prod.region, kv).unwrap_or_default() {
        if matches!(
            module.nodes.get(u).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArrayLen))
        ) {
            dead.insert(u);
        }
    }
    let subst: FastHashMap<ValueId, ValueId> =
        [(plan.out_val, final_outs[0])].into_iter().collect();
    finalize_coll_rewrite(
        module,
        (root, prod.region),
        prod.outer_node,
        &[],
        &[],
        &dead,
        &subst,
    );
    true
}

fn rewrite_pipeline_tree(
    module: &mut ZirModule,
    cur_rid: RegionId,
    (old_in, old_out): (ValueId, ValueId),
    cur_map: ValueId,
    facts: &[EdgeFact],
    plan: &MapTransformPlan,
) -> Option<ValueId> {
    if old_in == old_out {
        return Some(cur_map);
    }
    let ValueOrigin::NodeOutput { node, index } =
        module.values.as_slice()[old_out.0 as usize].origin
    else {
        return None;
    };
    match module.nodes.as_slice()[node.0 as usize].kind {
        NodeKind::Prim(PrimOp::MapSet) => {
            let ins = module.node_inputs(node).unwrap_or(&[]).to_vec();
            let prev_m =
                rewrite_pipeline_tree(module, cur_rid, (old_in, ins[0]), cur_map, facts, plan)?;
            splice_pipeline_set(module, cur_rid, node, prev_m, ins[1], ins[2], plan)
        }
        NodeKind::Gamma { branches } => {
            let brs: Vec<RegionId> = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let fwd_idx = module.node_inputs(node).unwrap_or(&[])[1..]
                .iter()
                .position(|&v| v == old_in);
            let g_out_idx = index as usize;
            for br in brs {
                let (b_old_in, b_old_out, b_cur) = if let Some(fi) = fwd_idx {
                    let breg = &module.regions.as_slice()[br.0 as usize];
                    let pair = (breg.params[fi], breg.results[g_out_idx]);
                    (
                        pair.0,
                        pair.1,
                        splice_region_params(module, br, fi, facts).unwrap_or_default()[0],
                    )
                } else {
                    (
                        old_in,
                        module.regions.as_slice()[br.0 as usize].results[g_out_idx],
                        cur_map,
                    )
                };
                let b_next =
                    rewrite_pipeline_tree(module, br, (b_old_in, b_old_out), b_cur, facts, plan)?;
                if let Some(breg) = module.regions.get_mut(br) {
                    breg.results = splice_one_for_many(&breg.results, g_out_idx, &[b_next]);
                }
            }
            if let Some(fi) = fwd_idx {
                splice_node_inputs(module, node, 1 + fi, &[cur_map]);
            }
            Some(splice_node_outputs(module, cur_rid, node, g_out_idx, facts)[0])
        }
        _ => None,
    }
}

fn splice_pipeline_set(
    module: &mut ZirModule,
    cur_rid: RegionId,
    set_nid: NodeId,
    prev_m: ValueId,
    key: ValueId,
    val: ValueId,
    plan: &MapTransformPlan,
) -> Option<ValueId> {
    let mut vmap = plan.invariant_map.clone();
    for &kv in &plan.k_vals {
        vmap.insert(kv, key);
    }
    for &vv in &plan.v_vals {
        vmap.insert(vv, val);
    }
    let mut cloned = Vec::with_capacity(plan.val_expr_nodes.len() + 1);
    for &en in &plan.val_expr_nodes {
        cloned.push(clone_flat_node(module, en, cur_rid, &mut vmap).unwrap_or(zed_zir::NodeId(0)));
    }
    let new_val = vmap
        .get(&plan.transformed_val)
        .copied()
        .unwrap_or(plan.transformed_val);
    let in_span = push_value_slice(module, &[prev_m, key, new_val]);
    let next_nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let out_v = alloc_value_pub(
        module,
        cur_rid,
        ValueOrigin::NodeOutput {
            node: next_nid,
            index: 0,
        },
        None,
        plan.out_fact.clone(),
    );
    let out_span = push_value_slice(module, &[out_v]);
    let new_set = module.nodes.push(Node {
        region: cur_rid,
        kind: NodeKind::Prim(PrimOp::MapSet),
        inputs: in_span,
        outputs: out_span,
    });
    module.node_spans.push(Span::synthetic());
    cloned.push(new_set);
    let orig = module
        .regions
        .get(cur_rid)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    let mut rebuilt = Vec::with_capacity(orig.len() + cloned.len());
    for nid in orig {
        if nid == set_nid {
            rebuilt.extend_from_slice(&cloned);
        } else {
            rebuilt.push(nid);
        }
    }
    if let Some(reg) = module.regions.get_mut(cur_rid) {
        reg.nodes = rebuilt;
    }
    Some(out_v)
}
