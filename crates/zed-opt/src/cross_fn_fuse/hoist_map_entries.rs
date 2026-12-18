//! Law M1/M2a scalar `(k, v)` entry-fold fusion over injective `Map` builders,
//! intra-procedural Map/Set hoisting driver, and shared consumer-region helpers
//! for [`super`] (`Phase UMP-4`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::clone::{collect_subtree_regions, const_i64_of, sanitize_cloned_fact};
use super::hoist::{region_has_only_consts, subtree_is_pure_no_load_param};
use super::hoist_consumer::collect_body_elem_reads;
use super::hoist_intra::{
    emit_entries_fold_fusion, find_sole_theta_with_pure_setup, val_used_in_subtree,
};
use super::hoist_map::collect_map_get_reads;
use super::hoist_map_emit::CollBuilderProducer;
use super::hoist_map_match::{
    collect_direct_uses_in_region, mid_escapes_region, value_available_before,
};
use super::hoist_range::{equal_init_vals, match_consumer_pre_guard};
use super::map_key_injective::prove_theta_keys_injective;

pub(super) struct MapEntriesFoldPlan {
    pub(super) keys_nid: NodeId,
    pub(super) pre_len_nid: NodeId,
    pub(super) pre_cmp_nid: NodeId,
    pub(super) gamma_nid: NodeId,
    pub(super) acc_out: ValueId,
    pub(super) acc_init: ValueId,
    pub(super) acc_param: ValueId,
    pub(super) acc_next: ValueId,
    pub(super) acc_fact: EdgeFact,
    pub(super) k_vals: Vec<ValueId>,
    pub(super) v_vals: Vec<ValueId>,
    pub(super) slice_nodes: Vec<NodeId>,
    pub(super) invariant_map: FastHashMap<ValueId, ValueId>,
}

/// Attempts Law M1/M2a scalar `(k, v)` entry-fold fusion when `prod.mid_val`
/// has exactly two uses in `prod.region`: `ks = MapKeys(mid)` and a guarded
/// `Theta` folding `(k, MapGet(mid, k))` into an associative-commutative scalar
/// accumulator.
pub(super) fn try_fuse_map_entries_fold(
    module: &mut ZirModule,
    root: RegionId,
    regions: &[RegionId],
    uses: &FastHashMap<ValueId, u32>,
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
        module.nodes.as_slice()[consumers[0].0 as usize].kind,
        module.nodes.as_slice()[consumers[1].0 as usize].kind,
    ) {
        (NodeKind::Prim(PrimOp::MapKeys), NodeKind::Gamma { .. }) => (consumers[0], consumers[1]),
        (NodeKind::Gamma { .. }, NodeKind::Prim(PrimOp::MapKeys)) => (consumers[1], consumers[0]),
        _ => return false,
    };
    let Some(plan) =
        match_entries_fold_consumer(module, regions, uses, prod, keys_nid, gamma_nid, pure_funcs)
    else {
        return false;
    };
    emit_entries_fold_fusion(module, root, prod, &plan)
}

fn resolve_branch_val(reg: &zed_zir::Region, g_fwd: &[ValueId], v: ValueId) -> ValueId {
    reg.params
        .iter()
        .position(|&p| p == v)
        .and_then(|fi| g_fwd.get(fi).copied())
        .unwrap_or(v)
}

fn find_single_live_acc(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    prod: &CollBuilderProducer,
    g_ins: &[ValueId],
    g_outs: &[ValueId],
    (zreg, rreg): (&zed_zir::Region, &zed_zir::Region),
    (t_ins, t_outs): (&[ValueId], &[ValueId]),
) -> Option<(ValueId, ValueId, usize)> {
    let g_fwd = &g_ins[1..];
    let mut live_acc = None;
    for (g_slot, &g_out) in g_outs.iter().enumerate() {
        if uses.get(&g_out).copied().unwrap_or(0) == 0 {
            continue;
        }
        if live_acc.is_some() {
            return None;
        }
        let init_z = resolve_branch_val(zreg, g_fwd, zreg.results[g_slot]);
        let rv = rreg.results[g_slot];
        let t_slot = t_outs.iter().position(|&o| o == rv)?;
        if t_slot == 0
            || !value_available_before(module, prod.region, init_z, prod.outer_node)
            || !equal_init_vals(
                module,
                init_z,
                resolve_branch_val(rreg, g_fwd, t_ins[t_slot]),
            )
        {
            return None;
        }
        live_acc = Some((g_out, init_z, t_slot));
    }
    live_acc
}

fn match_entries_gamma_shell(
    module: &ZirModule,
    regions: &[RegionId],
    prod: &CollBuilderProducer,
    keys_nid: NodeId,
    gamma_nid: NodeId,
    pure_funcs: &[bool],
) -> Option<(
    ValueId,
    NodeId,
    NodeId,
    RegionId,
    RegionId,
    NodeId,
    RegionId,
)> {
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
    let g_ins = module.node_inputs(gamma_nid).unwrap_or(&[]);
    let (pre_len_nid, pre_cmp_nid, _) =
        match_consumer_pre_guard(module, prod.region, keys_v, g_ins[0])?;
    let keys_uses = collect_direct_uses_in_region(module, prod.region, keys_v)?;
    if !keys_uses
        .iter()
        .all(|&u| u == gamma_nid || u == pre_len_nid)
        || !region_has_only_consts(module, br_z)
    {
        return None;
    }
    let (cons_theta, cons_body) = find_sole_theta_with_pure_setup(module, br_r)?;
    if !subtree_is_pure_no_load_param(module, cons_body, pure_funcs) {
        return None;
    }
    Some((
        keys_v,
        pre_len_nid,
        pre_cmp_nid,
        br_z,
        br_r,
        cons_theta,
        cons_body,
    ))
}

fn match_entries_fold_consumer(
    module: &ZirModule,
    regions: &[RegionId],
    uses: &FastHashMap<ValueId, u32>,
    prod: &CollBuilderProducer,
    keys_nid: NodeId,
    gamma_nid: NodeId,
    pure_funcs: &[bool],
) -> Option<MapEntriesFoldPlan> {
    let (keys_v, pre_len_nid, pre_cmp_nid, br_z, br_r, cons_theta, cons_body) =
        match_entries_gamma_shell(module, regions, prod, keys_nid, gamma_nid, pure_funcs)?;
    let (g_ins, g_outs) = (
        module.node_inputs(gamma_nid).unwrap_or(&[]),
        module.node_outputs(gamma_nid).unwrap_or(&[]),
    );
    let regs = module.regions.as_slice();
    let (zreg, rreg, breg) = (
        &regs[br_z.0 as usize],
        &regs[br_r.0 as usize],
        &regs[cons_body.0 as usize],
    );
    let (t_ins, t_outs) = (
        module.node_inputs(cons_theta).unwrap_or(&[]),
        module.node_outputs(cons_theta).unwrap_or(&[]),
    );
    if t_ins.len() < 2
        || const_i64_of(module, resolve_branch_val(rreg, &g_ins[1..], t_ins[0])) != Some(0)
    {
        return None;
    }
    let (acc_out, acc_init, acc_t_slot) = find_single_live_acc(
        module,
        uses,
        prod,
        g_ins,
        g_outs,
        (zreg, rreg),
        (t_ins, t_outs),
    )?;
    let (acc_param, acc_next) = (breg.params[acc_t_slot], breg.results[1 + acc_t_slot]);
    let acc_fact = sanitize_cloned_fact(module.edge_fact(acc_param));
    if !matches!(acc_fact.ty, ZirType::Int | ZirType::Bool) {
        return None;
    }
    let (keys_aliases, mid_aliases, invariant_map) = classify_non_acc_slots(
        module,
        cons_body,
        rreg,
        breg,
        (&g_ins[1..], t_ins),
        acc_t_slot,
        (keys_v, prod.mid_val),
    )?;
    let (k_vals, _) =
        collect_body_elem_reads(module, cons_body, keys_v, breg.params[0], &keys_aliases)?;
    if k_vals.is_empty() {
        return None;
    }
    let k_set: FastHashSet<ValueId> = k_vals.iter().copied().collect();
    let v_vals = collect_map_get_reads(module, cons_body, &mid_aliases, &k_set);
    let slice_nodes = verify_assoc_comm_entry_update(
        module,
        cons_body,
        (acc_param, acc_next, &acc_fact.ty),
        (&k_set, &v_vals, &invariant_map),
    )?;
    Some(MapEntriesFoldPlan {
        keys_nid,
        pre_len_nid,
        pre_cmp_nid,
        gamma_nid,
        acc_out,
        acc_init,
        acc_param,
        acc_next,
        acc_fact,
        k_vals,
        v_vals,
        slice_nodes,
        invariant_map,
    })
}

#[expect(
    clippy::type_complexity,
    reason = "returns alias sets and invariant map for Theta slots"
)]
fn classify_non_acc_slots(
    module: &ZirModule,
    cons_body: RegionId,
    rreg: &zed_zir::Region,
    breg: &zed_zir::Region,
    (g_fwd, t_ins): (&[ValueId], &[ValueId]),
    acc_t_slot: usize,
    (keys_v, mid_v): (ValueId, ValueId),
) -> Option<(
    FastHashSet<ValueId>,
    FastHashSet<ValueId>,
    FastHashMap<ValueId, ValueId>,
)> {
    let mut keys_aliases: FastHashSet<ValueId> = [keys_v].into_iter().collect();
    let mut mid_aliases: FastHashSet<ValueId> = [mid_v].into_iter().collect();
    let mut invariant_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for s in 1..t_ins.len() {
        if s == acc_t_slot {
            continue;
        }
        let (ov, bp) = (resolve_branch_val(rreg, g_fwd, t_ins[s]), breg.params[s]);
        if breg.results.get(1 + s) != Some(&bp) {
            if val_used_in_subtree(module, cons_body, bp) {
                return None;
            }
            continue;
        }
        if ov == keys_v {
            keys_aliases.insert(bp);
        } else if ov == mid_v {
            mid_aliases.insert(bp);
        } else {
            invariant_map.insert(bp, ov);
        }
    }
    Some((keys_aliases, mid_aliases, invariant_map))
}

fn verify_assoc_comm_entry_update(
    module: &ZirModule,
    body: RegionId,
    (acc_param, acc_next, acc_ty): (ValueId, ValueId, &ZirType),
    (k_set, v_vals, invariant_map): (
        &FastHashSet<ValueId>,
        &[ValueId],
        &FastHashMap<ValueId, ValueId>,
    ),
) -> Option<Vec<NodeId>> {
    let mut need: FastHashSet<NodeId> = FastHashSet::default();
    let mut chain_op: Option<PrimOp> = None;
    let (mut cur, mut pure_roots, mut steps) = (acc_next, Vec::new(), 0usize);
    while cur != acc_param {
        steps += 1;
        if steps > 8 {
            return None;
        }
        let ValueOrigin::NodeOutput { node, index: 0 } =
            module.values.as_slice()[cur.0 as usize].origin
        else {
            return None;
        };
        let n = module.nodes.as_slice()[node.0 as usize];
        let NodeKind::Prim(op) = n.kind else {
            return None;
        };
        if n.region != body || !is_assoc_comm_op(op, acc_ty) || chain_op.is_some_and(|p| p != op) {
            return None;
        }
        chain_op = Some(op);
        let ins = module.node_inputs(node).unwrap_or(&[]);
        if ins.len() != 2 {
            return None;
        }
        need.insert(node);
        let lhs = expr_depends_on_val(module, body, ins[0], acc_param);
        let rhs = expr_depends_on_val(module, body, ins[1], acc_param);
        match (lhs, rhs) {
            (true, false) => {
                pure_roots.push(ins[1]);
                cur = ins[0];
            }
            (false, true) => {
                pure_roots.push(ins[0]);
                cur = ins[1];
            }
            _ => return None,
        }
    }
    chain_op?;
    collect_pure_entry_deps(
        module,
        body,
        acc_param,
        (k_set, v_vals, invariant_map),
        pure_roots,
        &mut need,
    )
}

fn collect_pure_entry_deps(
    module: &ZirModule,
    body: RegionId,
    acc_param: ValueId,
    (k_set, v_vals, invariant_map): (
        &FastHashSet<ValueId>,
        &[ValueId],
        &FastHashMap<ValueId, ValueId>,
    ),
    mut work: Vec<ValueId>,
    need: &mut FastHashSet<NodeId>,
) -> Option<Vec<NodeId>> {
    let v_set: FastHashSet<ValueId> = v_vals.iter().copied().collect();
    let body_regs: FastHashSet<RegionId> =
        collect_subtree_regions(module, body).into_iter().collect();
    while let Some(v) = work.pop() {
        if v == acc_param {
            return None;
        }
        if k_set.contains(&v) || v_set.contains(&v) || invariant_map.contains_key(&v) {
            continue;
        }
        let vdata = &module.values.as_slice()[v.0 as usize];
        if !body_regs.contains(&vdata.region) {
            continue;
        }
        let ValueOrigin::NodeOutput { node, .. } = vdata.origin else {
            return None;
        };
        let n = module.nodes.as_slice()[node.0 as usize];
        let pure_node = matches!(n.kind, NodeKind::Const(_))
            || matches!(n.kind, NodeKind::Prim(op) if !matches!(
                op,
                PrimOp::MapGet | PrimOp::MapContains | PrimOp::MapKeys | PrimOp::MapValues
                    | PrimOp::MapLen | PrimOp::MapSet | PrimOp::MapRemove | PrimOp::Div | PrimOp::Mod
            ));
        if n.region != body || !pure_node {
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

fn is_assoc_comm_op(op: PrimOp, ty: &ZirType) -> bool {
    match ty {
        ZirType::Int => matches!(
            op,
            PrimOp::Add | PrimOp::Mul | PrimOp::BitAnd | PrimOp::BitOr | PrimOp::BitXor
        ),
        ZirType::Bool => matches!(op, PrimOp::And | PrimOp::Or),
        _ => false,
    }
}

fn expr_depends_on_val(module: &ZirModule, body: RegionId, root: ValueId, target: ValueId) -> bool {
    let (mut work, mut seen) = (vec![root], FastHashSet::default());
    while let Some(v) = work.pop() {
        if v == target {
            return true;
        }
        if !seen.insert(v) {
            continue;
        }
        if let ValueOrigin::NodeOutput { node, .. } = module.values.as_slice()[v.0 as usize].origin
            && module.nodes.as_slice()[node.0 as usize].region == body
        {
            work.extend_from_slice(module.node_inputs(node).unwrap_or(&[]));
        }
    }
    false
}
