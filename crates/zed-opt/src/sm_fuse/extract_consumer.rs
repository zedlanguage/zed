//! Consumer state-machine extraction, early-exit continuation parsing, and
//! non-escape verification for Law M4.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::extract::{
    ConsumerAutomaton, EarlyExitSpec, collect_subtree_regions, defining_node, is_const_bool,
    is_const_int, unwrap_loop_node,
};

/// Attempts to extract a [`ConsumerAutomaton`] consuming `mid_value` from `outer_nid`.
pub(crate) fn extract_consumer(
    module: &ZirModule,
    outer_nid: NodeId,
    mid_value: ValueId,
) -> Option<ConsumerAutomaton> {
    let uw = unwrap_loop_node(module, outer_nid)?;
    let (theta_node, body_region, guard_pred, outer_to_theta_out) =
        (uw.theta_node, uw.body_region, uw.guard_pred, uw.out_map);
    let theta_ins = &uw.init_values;
    let body = module.regions.get(body_region)?;
    if body.params.len() != theta_ins.len() || body.results.len() != theta_ins.len() + 1 {
        return None;
    }

    let (len_nodes, len_vals) = collect_mid_len_nodes(module, mid_value)?;

    // Find idx_slot: initialized to ConstVal::Int(0), updated by idx + 1, used in ArrayGet(mid, idx).
    let (idx_slot, idx_inc_node, idx_next) = find_consumer_index_slot(module, theta_ins, body)?;
    let idx_param = body.params[idx_slot];

    let (item_get_nodes, mut idx_used_in_body) = scan_consumer_uses(
        module,
        theta_node,
        body_region,
        mid_value,
        idx_param,
        idx_inc_node,
    )?;

    // Parse continuation predicate cont_B = body.results[0].
    let cont_val = body.results[0];
    let early_exit =
        parse_consumer_continuation(module, cont_val, idx_next, &len_vals, guard_pred)?;

    if idx_exposed_externally(
        module,
        outer_nid,
        &outer_to_theta_out,
        idx_slot,
        body,
        idx_param,
    ) {
        idx_used_in_body = true;
    }

    let kept_slots = if idx_used_in_body {
        theta_ins.len()
    } else {
        theta_ins.len().saturating_sub(1)
    };
    Some(ConsumerAutomaton {
        outer_node: outer_nid,
        theta_node,
        body_region,
        len_nodes,
        idx_slot,
        idx_used_in_body,
        item_get_nodes,
        idx_inc_node,
        early_exit,
        state_arity: kept_slots as u32,
        outer_to_theta_out,
        init_values: uw.init_values,
        gamma_param_map: uw.gamma_param_map,
    })
}

fn find_consumer_index_slot(
    module: &ZirModule,
    theta_ins: &[ValueId],
    body: &zed_zir::Region,
) -> Option<(usize, NodeId, ValueId)> {
    for (slot, &init_v) in theta_ins.iter().enumerate() {
        if !is_const_int(module, init_v, 0) {
            continue;
        }
        let param = body.params[slot];
        let next_v = body.results[1 + slot];
        let Some(inc_nid) = defining_node(module, next_v) else {
            continue;
        };
        if !matches!(
            module.nodes.get(inc_nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::Add))
        ) {
            continue;
        }
        let ins = module.node_inputs(inc_nid).unwrap_or(&[]);
        if ins.len() == 2
            && ((ins[0] == param && is_const_int(module, ins[1], 1))
                || (ins[1] == param && is_const_int(module, ins[0], 1)))
        {
            return Some((slot, inc_nid, next_v));
        }
    }
    None
}

/// Parses `cont_B` into `Some(None)` (pure bounds check, no early exit),
/// `Some(Some(EarlyExitSpec))` (bounds check + early-exit predicate), or `None` (unrecognized).
fn parse_consumer_continuation(
    module: &ZirModule,
    cont_val: ValueId,
    idx_next: ValueId,
    len_vals: &FastHashSet<ValueId>,
    guard_pred: Option<ValueId>,
) -> Option<Option<EarlyExitSpec>> {
    let cont_nid = defining_node(module, cont_val)?;
    if is_lt_len(module, cont_nid, idx_next, len_vals) {
        return Some(None);
    }
    let cont_node = module.nodes.get(cont_nid)?;
    let ins = module.node_inputs(cont_nid).unwrap_or(&[]);
    let mut cont_only = FastHashSet::default();
    cont_only.insert(cont_nid);

    // Form 1: PrimOp::And(Lt(idx_next, len), alive) or And(alive, Lt(idx_next, len))
    if matches!(cont_node.kind, NodeKind::Prim(PrimOp::And)) && ins.len() == 2 {
        for (a, b) in [(ins[0], ins[1]), (ins[1], ins[0])] {
            if let Some(anid) = defining_node(module, a)
                && is_lt_len(module, anid, idx_next, len_vals)
            {
                cont_only.insert(anid);
                let (init_alive, init_alive_region) =
                    extract_init_alive(module, guard_pred, len_vals);
                return Some(Some(EarlyExitSpec {
                    alive_next: b,
                    alive_region: None,
                    init_alive,
                    init_alive_region,
                    cont_only_nodes: cont_only,
                }));
            }
        }
    }

    // Form 2: Short-circuit Gamma(Lt(idx_next, len), [false, alive])
    //      or Short-circuit Gamma(alive, [false, Lt(idx_next, len)])
    if let NodeKind::Gamma { branches } = cont_node.kind
        && let Some(brs) = module.gamma_branches(branches)
        && brs.len() == 2
        && !ins.is_empty()
        && let (Some(br0), Some(br1)) = (module.regions.get(brs[0]), module.regions.get(brs[1]))
        && br0.results.len() == 1
        && br1.results.len() == 1
        && is_const_bool(module, br0.results[0], false)
        && is_pure_pred_region(module, brs[1])
    {
        if let Some(pnid) = defining_node(module, ins[0])
            && is_lt_len(module, pnid, idx_next, len_vals)
        {
            cont_only.insert(pnid);
            let (init_alive, init_alive_region) = extract_init_alive(module, guard_pred, len_vals);
            let alive_region = (!br1.nodes.is_empty()).then(|| (brs[1], ins[1..].to_vec()));
            return Some(Some(EarlyExitSpec {
                alive_next: br1.results[0],
                alive_region,
                init_alive,
                init_alive_region,
                cont_only_nodes: cont_only,
            }));
        }
        if region_result_is_lt_len(module, br1, &ins[1..], idx_next, len_vals) {
            let (init_alive, init_alive_region) = extract_init_alive(module, guard_pred, len_vals);
            return Some(Some(EarlyExitSpec {
                alive_next: ins[0],
                alive_region: None,
                init_alive,
                init_alive_region,
                cont_only_nodes: cont_only,
            }));
        }
    }
    None
}

fn is_pure_pred_region(module: &ZirModule, rid: RegionId) -> bool {
    let Some(reg) = module.regions.get(rid) else {
        return false;
    };
    reg.nodes.iter().all(|&nid| {
        matches!(
            module.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Const(_) | NodeKind::Prim(_))
        )
    })
}

fn extract_init_alive(
    module: &ZirModule,
    guard_pred: Option<ValueId>,
    len_vals: &FastHashSet<ValueId>,
) -> (Option<ValueId>, Option<(RegionId, Vec<ValueId>)>) {
    let Some(gp) = guard_pred else {
        return (None, None);
    };
    let Some(gnid) = defining_node(module, gp) else {
        return (None, None);
    };
    let Some(gnode) = module.nodes.get(gnid) else {
        return (None, None);
    };
    let ins = module.node_inputs(gnid).unwrap_or(&[]);
    if matches!(gnode.kind, NodeKind::Prim(PrimOp::And)) && ins.len() == 2 {
        for (a, b) in [(ins[0], ins[1]), (ins[1], ins[0])] {
            if defining_node(module, a).is_some_and(|n| is_init_len_guard(module, n, len_vals)) {
                return (Some(b), None);
            }
        }
    }
    if let NodeKind::Gamma { branches } = gnode.kind
        && let Some(brs) = module.gamma_branches(branches)
        && brs.len() == 2
        && !ins.is_empty()
        && let (Some(br0), Some(br1)) = (module.regions.get(brs[0]), module.regions.get(brs[1]))
        && br1.results.len() == 1
        && is_pure_pred_region(module, brs[1])
    {
        if defining_node(module, ins[0]).is_some_and(|n| is_init_len_guard(module, n, len_vals)) {
            let reg = (!br1.nodes.is_empty()).then(|| (brs[1], ins[1..].to_vec()));
            return (Some(br1.results[0]), reg);
        }
        if br0.results.len() == 1
            && is_const_bool(module, br0.results[0], false)
            && region_result_is_init_len_guard(module, br1, &ins[1..], len_vals)
        {
            return (Some(ins[0]), None);
        }
    }
    (None, None)
}

fn resolve_br_val(v: ValueId, br_params: &[ValueId], fwds: &[ValueId]) -> ValueId {
    br_params
        .iter()
        .position(|&p| p == v)
        .and_then(|i| fwds.get(i).copied())
        .unwrap_or(v)
}

fn resolve_br_binary_op(
    module: &ZirModule,
    br: &zed_zir::Region,
    fwds: &[ValueId],
) -> Option<(NodeKind, ValueId, ValueId)> {
    let rv = resolve_br_val(br.results[0], &br.params, fwds);
    let nid = defining_node(module, rv)?;
    let kind = module.nodes.get(nid)?.kind;
    let ins = module.node_inputs(nid).filter(|ins| ins.len() == 2)?;
    Some((
        kind,
        resolve_br_val(ins[0], &br.params, fwds),
        resolve_br_val(ins[1], &br.params, fwds),
    ))
}

fn region_result_is_lt_len(
    module: &ZirModule,
    br: &zed_zir::Region,
    fwds: &[ValueId],
    idx_next: ValueId,
    len_vals: &FastHashSet<ValueId>,
) -> bool {
    resolve_br_binary_op(module, br, fwds)
        .is_some_and(|(k, a, b)| matches_lt_len_kind(k, a, b, idx_next, len_vals))
}

fn region_result_is_init_len_guard(
    module: &ZirModule,
    br: &zed_zir::Region,
    fwds: &[ValueId],
    len_vals: &FastHashSet<ValueId>,
) -> bool {
    resolve_br_binary_op(module, br, fwds)
        .is_some_and(|(k, a, b)| matches_init_len_kind(module, k, a, b, len_vals))
}

fn matches_init_len_kind(
    module: &ZirModule,
    kind: NodeKind,
    a: ValueId,
    b: ValueId,
    len_vals: &FastHashSet<ValueId>,
) -> bool {
    (matches!(kind, NodeKind::Prim(PrimOp::Lt))
        && is_const_int(module, a, 0)
        && len_vals.contains(&b))
        || (matches!(kind, NodeKind::Prim(PrimOp::Gt))
            && len_vals.contains(&a)
            && is_const_int(module, b, 0))
        || (matches!(kind, NodeKind::Prim(PrimOp::Ne))
            && ((len_vals.contains(&a) && is_const_int(module, b, 0))
                || (is_const_int(module, a, 0) && len_vals.contains(&b))))
        || (matches!(kind, NodeKind::Prim(PrimOp::Ge))
            && len_vals.contains(&a)
            && is_const_int(module, b, 1))
        || (matches!(kind, NodeKind::Prim(PrimOp::Le))
            && is_const_int(module, a, 1)
            && len_vals.contains(&b))
}

fn matches_lt_len_kind(
    kind: NodeKind,
    a: ValueId,
    b: ValueId,
    idx_next: ValueId,
    len_vals: &FastHashSet<ValueId>,
) -> bool {
    (matches!(kind, NodeKind::Prim(PrimOp::Lt)) && a == idx_next && len_vals.contains(&b))
        || (matches!(kind, NodeKind::Prim(PrimOp::Gt)) && len_vals.contains(&a) && b == idx_next)
        || (matches!(kind, NodeKind::Prim(PrimOp::Ne))
            && ((a == idx_next && len_vals.contains(&b))
                || (len_vals.contains(&a) && b == idx_next)))
}
fn is_init_len_guard(module: &ZirModule, nid: NodeId, len_vals: &FastHashSet<ValueId>) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return false;
    };
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    ins.len() == 2 && matches_init_len_kind(module, node.kind, ins[0], ins[1], len_vals)
}

fn is_lt_len(
    module: &ZirModule,
    nid: NodeId,
    idx_next: ValueId,
    len_vals: &FastHashSet<ValueId>,
) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return false;
    };
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    ins.len() == 2 && matches_lt_len_kind(node.kind, ins[0], ins[1], idx_next, len_vals)
}

/// Returns `true` iff `ty` is an array/map/set collection type.
fn single_array_get_in_region(
    module: &ZirModule,
    rid: RegionId,
    mid_value: ValueId,
    idx_param: ValueId,
) -> Option<NodeId> {
    let reg = module.regions.get(rid)?;
    if reg.nodes.len() != 1 || reg.results.len() != 1 {
        return None;
    }
    let nid = reg.nodes[0];
    let node = module.nodes.get(nid)?;
    if matches!(node.kind, NodeKind::Prim(PrimOp::ArrayGet))
        && module.node_inputs(nid) == Some(&[mid_value, idx_param])
        && module.node_outputs(nid) == Some(reg.results.as_slice())
    {
        Some(nid)
    } else {
        None
    }
}

fn scan_consumer_uses(
    module: &ZirModule,
    theta_node: NodeId,
    body_region: RegionId,
    mid_value: ValueId,
    idx_param: ValueId,
    idx_inc_node: NodeId,
) -> Option<(FastHashSet<NodeId>, bool)> {
    let mut item_get_nodes = FastHashSet::default();
    let mut wrapped_get_nodes = FastHashSet::default();
    let mut idx_used_in_body = false;
    let mut sub_regions = collect_subtree_regions(module, theta_node);
    sub_regions.push(body_region);
    for reg in sub_regions
        .iter()
        .filter_map(|&rid| module.regions.get(rid))
    {
        for &nid in &reg.nodes {
            if let Some(NodeKind::ElseHandle { body: eh_body, .. }) =
                module.nodes.get(nid).map(|n| n.kind)
                && let Some(get_nid) =
                    single_array_get_in_region(module, eh_body, mid_value, idx_param)
            {
                item_get_nodes.insert(nid);
                wrapped_get_nodes.insert(get_nid);
            }
        }
    }
    for reg in sub_regions
        .iter()
        .filter_map(|&rid| module.regions.get(rid))
    {
        for (nid, node) in reg
            .nodes
            .iter()
            .filter(|n| !wrapped_get_nodes.contains(n))
            .filter_map(|&nid| module.nodes.get(nid).map(|n| (nid, n)))
        {
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if ins.contains(&mid_value) {
                if matches!(node.kind, NodeKind::Prim(PrimOp::ArrayGet))
                    && ins == [mid_value, idx_param]
                {
                    item_get_nodes.insert(nid);
                } else if !(matches!(node.kind, NodeKind::Prim(PrimOp::ArrayLen))
                    && ins == [mid_value])
                {
                    return None;
                }
            }
            if ins.contains(&idx_param) && nid != idx_inc_node && !item_get_nodes.contains(&nid) {
                idx_used_in_body = true;
            }
        }
    }
    if item_get_nodes.is_empty() {
        None
    } else {
        Some((item_get_nodes, idx_used_in_body))
    }
}

fn collect_mid_len_nodes(
    module: &ZirModule,
    mid_value: ValueId,
) -> Option<(Vec<NodeId>, FastHashSet<ValueId>)> {
    let mut len_nodes = Vec::new();
    let mut len_vals = FastHashSet::default();
    for (nid, node) in module.nodes.iter_enumerated() {
        if matches!(node.kind, NodeKind::Prim(PrimOp::ArrayLen))
            && module.node_inputs(nid) == Some(&[mid_value])
        {
            len_nodes.push(nid);
            let _ = module
                .node_outputs(nid)
                .and_then(|o| o.first())
                .map(|&lv| len_vals.insert(lv));
        }
    }
    if len_vals.is_empty() {
        None
    } else {
        Some((len_nodes, len_vals))
    }
}

fn idx_exposed_externally(
    module: &ZirModule,
    outer_nid: NodeId,
    outer_to_theta_out: &[usize],
    idx_slot: usize,
    body: &zed_zir::Region,
    idx_param: ValueId,
) -> bool {
    if let Some(pos) = outer_to_theta_out.iter().position(|&s| s == idx_slot)
        && let Some(&ov) = module.node_outputs(outer_nid).and_then(|o| o.get(pos))
    {
        let used = module.regions.values().any(|r| r.results.contains(&ov))
            || (0..module.nodes.len()).any(|i| {
                let nid = zed_ds::Id::from_u32(i as u32);
                module.node_inputs(nid).is_some_and(|ins| ins.contains(&ov))
            });
        if used {
            return true;
        }
    }
    body.results
        .iter()
        .skip(1)
        .enumerate()
        .any(|(i, &r)| i != idx_slot && r == idx_param)
}
