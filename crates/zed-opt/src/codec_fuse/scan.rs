//! Low-level ZIR structural predicates and use/effect scanners for [`super::graph`].

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::codec_fuse::cert::{CarrierKind, StageRole};
use crate::codec_fuse::graph::ConsumerPlan;
use crate::wave_o8_util::push_child_regions;

/// Checks if `val` is produced by an empty buffer constructor (`BytesMake([])`,
/// `ArrayMake([])`, or `ConstVal::Str("")`).
pub(super) fn empty_buffer_init(module: &ZirModule, val: ValueId) -> Option<(NodeId, CarrierKind)> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(val).map(|v| v.origin)
    else {
        return None;
    };
    let n = *module.nodes.get(node)?;
    match n.kind {
        NodeKind::Prim(PrimOp::BytesMake) if n.inputs.len == 0 => Some((node, CarrierKind::Bytes)),
        NodeKind::Prim(PrimOp::ArrayMake) if n.inputs.len == 0 => Some((node, CarrierKind::Array)),
        NodeKind::Const(cid) => match module.consts.get(cid) {
            Some(ConstVal::Str(s)) if s.is_empty() => Some((node, CarrierKind::Str)),
            _ => None,
        },
        _ => None,
    }
}

/// If `val` is produced by `PrimOp::BytesMake` with 1 element input, returns `(node, elem)`.
pub(super) fn single_byte_make_elem(module: &ZirModule, val: ValueId) -> Option<(NodeId, ValueId)> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(val).map(|v| v.origin)
    else {
        return None;
    };
    let is_make = module
        .nodes
        .get(node)
        .is_some_and(|n| n.kind == NodeKind::Prim(PrimOp::BytesMake));
    let ins = module.node_inputs(node).unwrap_or(&[]);
    (is_make && ins.len() == 1).then(|| (node, ins[0]))
}

/// Returns `true` iff `val` is `ConstVal::Int(0)`.
pub(super) fn is_const_zero(module: &ZirModule, val: ValueId) -> bool {
    module.values.get(val).is_some_and(|v| match v.origin {
        ValueOrigin::NodeOutput { node, .. } => {
            module.nodes.get(node).is_some_and(|n| match n.kind {
                NodeKind::Const(cid) => {
                    matches!(module.consts.get(cid), Some(ConstVal::Int(x)) if x.is_zero())
                }
                _ => false,
            })
        }
        _ => false,
    })
}

/// Returns `true` iff `val` is `ConstVal::Int(1)`.
pub(super) fn is_const_one(module: &ZirModule, val: ValueId) -> bool {
    module.values.get(val).is_some_and(|v| match v.origin {
        ValueOrigin::NodeOutput { node, .. } => {
            module.nodes.get(node).is_some_and(|n| match n.kind {
                NodeKind::Const(cid) => {
                    matches!(module.consts.get(cid), Some(ConstVal::Int(x)) if x.to_i64() == Some(1))
                }
                _ => false,
            })
        }
        _ => false,
    })
}

/// Returns `true` iff `cond_node` computes `len_val > 0`, `0 < len_val`, or `len_val != 0`.
pub(super) fn is_len_gt_zero_guard(
    module: &ZirModule,
    cond_node: NodeId,
    len_val: ValueId,
) -> bool {
    let ins = module.node_inputs(cond_node).unwrap_or(&[]);
    module.nodes.get(cond_node).is_some_and(|n| {
        ins.len() == 2
            && match n.kind {
                NodeKind::Prim(PrimOp::Gt) => ins[0] == len_val && is_const_zero(module, ins[1]),
                NodeKind::Prim(PrimOp::Lt) => is_const_zero(module, ins[0]) && ins[1] == len_val,
                NodeKind::Prim(PrimOp::Ne) => {
                    (ins[0] == len_val && is_const_zero(module, ins[1]))
                        || (is_const_zero(module, ins[0]) && ins[1] == len_val)
                }
                _ => false,
            }
    })
}

/// Recognizes `next_idx == idx_param + 1` and returns its `Add` [`NodeId`].
pub(super) fn find_idx_plus_one(
    module: &ZirModule,
    idx_param: ValueId,
    next_idx: ValueId,
) -> Option<NodeId> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(next_idx).map(|v| v.origin)
    else {
        return None;
    };
    let is_add = module
        .nodes
        .get(node)
        .is_some_and(|n| n.kind == NodeKind::Prim(PrimOp::Add));
    let ins = module.node_inputs(node).unwrap_or(&[]);
    (is_add
        && ins.len() == 2
        && ((ins[0] == idx_param && is_const_one(module, ins[1]))
            || (is_const_one(module, ins[0]) && ins[1] == idx_param)))
        .then_some(node)
}

/// Finds the unique element load `Get(buf_val, idx_param)` in `body` and ensures
/// `idx_param` is only used by `elem_get` and `next_idx_node`.
pub(super) fn find_single_elem_get(
    module: &ZirModule,
    body: RegionId,
    buf_val: ValueId,
    idx_param: ValueId,
    next_idx_node: NodeId,
    carrier: CarrierKind,
) -> Option<(NodeId, ValueId)> {
    let expected_op = match carrier {
        CarrierKind::Bytes => PrimOp::BytesGet,
        CarrierKind::Array => PrimOp::ArrayGet,
        CarrierKind::Str => PrimOp::StrByteAt,
    };
    let mut found: Option<(NodeId, ValueId)> = None;
    let mut stack = vec![(body, false)];
    while let Some((rid, _)) = stack.pop() {
        let nodes = module
            .regions
            .get(rid)
            .map_or(&[][..], |r| r.nodes.as_slice());
        for &nid in nodes {
            let kind = module.nodes.get(nid).map(|n| n.kind);
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if ins.contains(&buf_val) {
                if kind == Some(NodeKind::Prim(expected_op))
                    && ins.len() == 2
                    && ins[0] == buf_val
                    && ins[1] == idx_param
                    && found.is_none()
                    && rid == body
                {
                    let out = *module.node_outputs(nid).unwrap_or(&[]).first()?;
                    found = Some((nid, out));
                } else {
                    return None;
                }
            } else if ins.contains(&idx_param) && nid != next_idx_node {
                return None;
            }
            for &k in kind.as_slice() {
                push_child_regions(module, k, false, &mut stack);
            }
        }
    }
    found
}

/// Parses a consumer `Theta` continuation predicate into `(bound_cmp, early_stop, and_node)`.
pub(super) fn parse_continue_pred(
    module: &ZirModule,
    cont_val: ValueId,
    next_idx_val: ValueId,
    len_val: ValueId,
) -> Option<(NodeId, Option<ValueId>, Option<NodeId>)> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(cont_val).map(|v| v.origin)
    else {
        return None;
    };
    if is_lt_bound(module, node, next_idx_val, len_val) {
        return Some((node, None, None));
    }
    let is_and = module
        .nodes
        .get(node)
        .is_some_and(|n| n.kind == NodeKind::Prim(PrimOp::And));
    let ins = module.node_inputs(node).unwrap_or(&[]);
    if is_and && ins.len() == 2 {
        if let Some(ValueOrigin::NodeOutput { node: l, .. }) =
            module.values.get(ins[0]).map(|v| v.origin)
            && is_lt_bound(module, l, next_idx_val, len_val)
        {
            return Some((l, Some(ins[1]), Some(node)));
        }
        if let Some(ValueOrigin::NodeOutput { node: r, .. }) =
            module.values.get(ins[1]).map(|v| v.origin)
            && is_lt_bound(module, r, next_idx_val, len_val)
        {
            return Some((r, Some(ins[0]), Some(node)));
        }
    }
    None
}

fn is_lt_bound(module: &ZirModule, nid: NodeId, next_idx: ValueId, len_val: ValueId) -> bool {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    module.nodes.get(nid).is_some_and(|n| {
        ins.len() == 2
            && ((n.kind == NodeKind::Prim(PrimOp::Lt) && ins[0] == next_idx && ins[1] == len_val)
                || (n.kind == NodeKind::Prim(PrimOp::Gt)
                    && ins[0] == len_val
                    && ins[1] == next_idx))
    })
}

/// Returns `true` iff `nid` or any nested region inside `nid` references `target`.
pub(super) fn node_tree_uses_val(module: &ZirModule, nid: NodeId, target: ValueId) -> bool {
    if module
        .node_inputs(nid)
        .is_some_and(|ins| ins.contains(&target))
    {
        return true;
    }
    let mut stack = Vec::new();
    for n in module.nodes.get(nid).as_slice() {
        push_child_regions(module, n.kind, false, &mut stack);
    }
    let mut set = FastHashSet::default();
    set.insert(target);
    while let Some((rid, _)) = stack.pop() {
        if region_tree_uses_any(module, rid, &set) {
            return true;
        }
    }
    false
}

/// Returns `true` iff `root` or any nested region references any value in `targets`.
pub(super) fn region_tree_uses_any(
    module: &ZirModule,
    root: RegionId,
    targets: &FastHashSet<ValueId>,
) -> bool {
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            if reg.results.iter().any(|v| targets.contains(v)) {
                return true;
            }
            for &nid in &reg.nodes {
                if module
                    .node_inputs(nid)
                    .is_some_and(|ins| ins.iter().any(|v| targets.contains(v)))
                {
                    return true;
                }
                for n in module.nodes.get(nid).as_slice() {
                    push_child_regions(module, n.kind, false, &mut stack);
                }
            }
        }
    }
    false
}

/// Returns `true` iff `root` contains any `PortCall` or `Apply` (impure / `@fuel` barrier).
pub(super) fn region_tree_has_impure_or_call(module: &ZirModule, root: RegionId) -> bool {
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for n in module.nodes.get(nid).as_slice() {
                    if matches!(n.kind, NodeKind::PortCall { .. } | NodeKind::Apply { .. }) {
                        return true;
                    }
                    push_child_regions(module, n.kind, false, &mut stack);
                }
            }
        }
    }
    false
}

/// Collects sorted failure atoms raised or handled inside `root`.
pub(super) fn collect_fail_atoms(module: &ZirModule, root: RegionId) -> Vec<SymId> {
    let mut atoms = Vec::new();
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for n in module.nodes.get(nid).as_slice() {
                    if let NodeKind::Prim(PrimOp::AtomWrap(sym)) = n.kind {
                        if !atoms.contains(&sym) {
                            atoms.push(sym);
                        }
                    } else if let NodeKind::ElseHandle { arms, .. } = n.kind {
                        for arm in module.else_arms(arms).unwrap_or(&[]) {
                            if !atoms.contains(&arm.atom) {
                                atoms.push(arm.atom);
                            }
                        }
                    }
                    push_child_regions(module, n.kind, false, &mut stack);
                }
            }
        }
    }
    atoms.sort_unstable();
    atoms
}

pub(super) fn recognize_consumer(
    module: &ZirModule,
    buf_val: ValueId,
    carrier: CarrierKind,
    len_node: NodeId,
    len_val: ValueId,
    cons_outer: NodeId,
) -> Option<ConsumerPlan> {
    let Some(NodeKind::Gamma { branches }) = module.nodes.get(cons_outer).map(|n| n.kind) else {
        return None;
    };
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    if brs.len() != 2 {
        return None;
    }
    let guard_cond = *module.node_inputs(cons_outer).unwrap_or(&[]).first()?;
    let Some(ValueOrigin::NodeOutput {
        node: guard_cond_node,
        ..
    }) = module.values.get(guard_cond).map(|v| v.origin)
    else {
        return None;
    };
    if !is_len_gt_zero_guard(module, guard_cond_node, len_val) {
        return None;
    }
    let (f_br, t_br) = (brs[0], brs[1]);
    let t_nodes = module
        .regions
        .get(t_br)
        .map_or(&[][..], |r| r.nodes.as_slice());
    if t_nodes.len() != 1 {
        return None;
    }
    let theta_node = t_nodes[0];
    let Some(NodeKind::Theta { body: theta_body }) = module.nodes.get(theta_node).map(|n| n.kind)
    else {
        return None;
    };
    build_consumer_plan(
        module,
        buf_val,
        carrier,
        len_node,
        len_val,
        cons_outer,
        guard_cond_node,
        f_br,
        t_br,
        theta_node,
        theta_body,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal ZIR stage rewrite helper"
)]
fn build_consumer_plan(
    module: &ZirModule,
    buf_val: ValueId,
    carrier: CarrierKind,
    len_node: NodeId,
    len_val: ValueId,
    outer_node: NodeId,
    guard_cond_node: NodeId,
    f_br: RegionId,
    t_br: RegionId,
    theta_node: NodeId,
    theta_body: RegionId,
) -> Option<ConsumerPlan> {
    let t_ins = module.node_inputs(theta_node).unwrap_or(&[]);
    let t_outs = module.node_outputs(theta_node).unwrap_or(&[]);
    let breg = module.regions.get(theta_body)?;
    if breg.params.len() != t_ins.len() || breg.results.len() != t_ins.len() + 1 {
        return None;
    }
    let idx_slot = t_ins.iter().position(|&v| is_const_zero(module, v))?;
    let idx_param = breg.params[idx_slot];
    let next_idx_val = breg.results[idx_slot + 1];
    let next_idx_node = find_idx_plus_one(module, idx_param, next_idx_val)?;
    let (elem_get_node, elem_val) = find_single_elem_get(
        module,
        theta_body,
        buf_val,
        idx_param,
        next_idx_node,
        carrier,
    )?;
    let (bound_cmp_node, early_stop_pred, cont_and_node) =
        parse_continue_pred(module, breg.results[0], next_idx_val, len_val)?;
    let state_slots: Vec<usize> = (0..t_ins.len()).filter(|&i| i != idx_slot).collect();
    let state_inits: Vec<ValueId> = state_slots.iter().map(|&s| t_ins[s]).collect();
    let f_res = module
        .regions
        .get(f_br)
        .map_or(&[][..], |r| r.results.as_slice());
    let t_res = module
        .regions
        .get(t_br)
        .map_or(&[][..], |r| r.results.as_slice());
    if f_res.len() != t_res.len() {
        return None;
    }
    let mut outer_out_to_state = Vec::with_capacity(t_res.len());
    for (&fv, &tv) in f_res.iter().zip(t_res.iter()) {
        let t_out_idx = t_outs.iter().position(|&o| o == tv)?;
        let st_pos = state_slots.iter().position(|&s| s == t_out_idx)?;
        if fv != state_inits[st_pos] {
            return None;
        }
        outer_out_to_state.push(st_pos);
    }
    let produces_buf = state_inits
        .iter()
        .any(|&v| empty_buffer_init(module, v).is_some());
    let role = if !produces_buf {
        StageRole::TerminalSink
    } else if state_slots.len() <= 2 {
        StageRole::Transform1To1
    } else {
        StageRole::ConsumerNTo1
    };
    Some(ConsumerPlan {
        outer_node,
        guard_cond_node: Some(guard_cond_node),
        len_node,
        theta_body,
        state_slots,
        state_inits,
        elem_get_node,
        elem_val,
        next_idx_node,
        bound_cmp_node,
        early_stop_pred,
        cont_and_node,
        outer_out_to_state,
        role,
        fail_atoms: collect_fail_atoms(module, theta_body),
    })
}
