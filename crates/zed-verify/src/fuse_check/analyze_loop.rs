//! Low-level counted-loop induction, invariance, source-read, structural
//! accumulator, and index-use helpers backing [`super::analyze`] and [`super::roles`].

use zed_hash::FxHashSet;
use zed_zir::{NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ValueOrigin, ZirModule};

use super::FuseCheckError;
use super::analyze::CountedLoop;
use super::guards::{const_i64_val, resolve_region_param_alias};
use super::index::{VerifyIndex, collect_child_regions, node_ins, node_outs};

pub(crate) fn value_is_loop_invariant(
    module: &ZirModule,
    idx: &VerifyIndex,
    body: RegionId,
    v: ValueId,
) -> bool {
    module
        .values
        .get(v)
        .and_then(|vdef| match vdef.origin {
            ValueOrigin::RegionParam { region, .. } => Some(region),
            ValueOrigin::NodeOutput { node, .. } => module.nodes.get(node).map(|n| n.region),
        })
        .is_some_and(|def_reg| !idx.is_in_region_subtree(body, def_reg))
}

pub(crate) fn find_sole_theta_in_region(
    module: &ZirModule,
    reg: &Region,
) -> Option<(NodeId, RegionId)> {
    let mut found = None;
    for &nid in &reg.nodes {
        match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Theta { body }) => {
                if found.is_some() {
                    return None;
                }
                found = Some((nid, body));
            }
            Some(NodeKind::Return | NodeKind::Const(_)) => {}
            _ => return None,
        }
    }
    found
}

pub(crate) fn match_len_positive_guard(
    module: &ZirModule,
    idx: &VerifyIndex,
    cond_nid: NodeId,
) -> Option<ValueId> {
    let ins = node_ins(module, cond_nid);
    if ins.len() != 2 {
        return None;
    }
    match module.nodes.get(cond_nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::Lt)) if const_i64_val(module, idx, ins[0]) == Some(0) => {
            Some(ins[1])
        }
        Some(NodeKind::Prim(PrimOp::Gt)) if const_i64_val(module, idx, ins[1]) == Some(0) => {
            Some(ins[0])
        }
        _ => None,
    }
}

pub(crate) fn match_induction_step(
    module: &ZirModule,
    idx: &VerifyIndex,
    body: RegionId,
    reg: &Region,
    idx_param: ValueId,
) -> Option<(NodeId, Option<NodeId>, NodeId, ValueId)> {
    let cont_v = reg.results[0];
    let next_i_v = reg.results[1];
    let next_i_nid = idx.producer(next_i_v)?;
    let add_ins = node_ins(module, next_i_nid);
    let next_node = module.nodes.get(next_i_nid)?;
    if next_node.region != body
        || !matches!(next_node.kind, NodeKind::Prim(PrimOp::Add))
        || add_ins.len() != 2
    {
        return None;
    }
    let a0 = resolve_region_param_alias(module, idx, body, reg, add_ins[0]);
    let a1 = resolve_region_param_alias(module, idx, body, reg, add_ins[1]);
    let one_val = if a0 == idx_param && const_i64_val(module, idx, add_ins[1]) == Some(1) {
        add_ins[1]
    } else if a1 == idx_param && const_i64_val(module, idx, add_ins[0]) == Some(1) {
        add_ins[0]
    } else {
        return None;
    };
    let one_nid = idx.producer(one_val).filter(|&n| {
        module.nodes.get(n).is_some_and(|x| x.region == body) && idx.is_single_use(one_val)
    });
    let cont_nid = idx.producer(cont_v)?;
    let cont_node = module.nodes.get(cont_nid)?;
    let c_ins = node_ins(module, cont_nid);
    if cont_node.region != body
        || !matches!(cont_node.kind, NodeKind::Prim(PrimOp::Lt))
        || c_ins.len() != 2
        || c_ins[0] != next_i_v
    {
        return None;
    }
    Some((next_i_nid, one_nid, cont_nid, c_ins[1]))
}

pub(crate) fn match_source_read(
    module: &ZirModule,
    idx: &VerifyIndex,
    body: RegionId,
    reg: &Region,
    idx_param: ValueId,
    len_val: ValueId,
) -> Option<(ValueId, NodeId, ValueId, bool, u32)> {
    if !value_is_loop_invariant(module, idx, body, len_val) {
        return None;
    }
    let len_nid = idx.producer(len_val)?;
    let len_ins = node_ins(module, len_nid);
    if len_ins.len() != 1 {
        return None;
    }
    let (expected_get, src, is_range) = match module.nodes.get(len_nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::ArrayLen)) => (PrimOp::ArrayGet, len_ins[0], false),
        Some(NodeKind::Prim(PrimOp::RangeLen)) => (PrimOp::RangeGet, len_ins[0], true),
        _ => return None,
    };
    if !value_is_loop_invariant(module, idx, body, src) {
        return None;
    }
    let mut found = None;
    for &nid in &reg.nodes {
        if module.nodes.get(nid).map(|n| n.kind) == Some(NodeKind::Prim(expected_get)) {
            let ins = node_ins(module, nid);
            if ins.len() == 2
                && ins[0] == src
                && resolve_region_param_alias(module, idx, body, reg, ins[1]) == idx_param
                && let Some(&ov) = node_outs(module, nid).first()
            {
                if found.is_some() {
                    return None;
                }
                found = Some((nid, ov));
            }
        }
    }
    let (elem_get_nid, elem_val) = found?;
    if !is_range
        && idx.use_count(src) == 2
        && let Some(seq_nid) = idx.producer(src)
        && matches!(
            module.nodes.get(seq_nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::SeqOrderedValues))
        )
        && let &[inner_src] = node_ins(module, seq_nid)
        && value_is_loop_invariant(module, idx, body, inner_src)
    {
        return Some((inner_src, elem_get_nid, elem_val, false, 1));
    }
    Some((src, elem_get_nid, elem_val, is_range, 2))
}

pub(crate) fn acc_used_only_structurally(
    module: &ZirModule,
    root_body: RegionId,
    acc_param: ValueId,
    allowed_push: Option<NodeId>,
    allowed_skip_res_region: Option<RegionId>,
    allowed_theta_init: Option<NodeId>,
) -> bool {
    let mut aliases = FxHashSet::default();
    aliases.insert(acc_param);
    if let Some(reg) = module.regions.get(root_body) {
        for &nid in &reg.nodes {
            if matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::LoadParam { index: 1 })
            ) && let Some(&ov) = node_outs(module, nid).first()
            {
                aliases.insert(ov);
            }
        }
    }
    let mut stack = vec![root_body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            return false;
        };
        if reg.results.iter().any(|v| aliases.contains(v))
            && (Some(rid) != allowed_skip_res_region || reg.results.len() != 1)
        {
            return false;
        }
        for &nid in &reg.nodes {
            if !matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Return)
            ) {
                for (slot, iv) in node_ins(module, nid).iter().enumerate() {
                    if aliases.contains(iv)
                        && !((Some(nid) == allowed_push && slot == 0)
                            || (Some(nid) == allowed_theta_init && slot == 1))
                    {
                        return false;
                    }
                }
                collect_child_regions(module, nid, &mut stack);
            }
        }
    }
    true
}

/// Verifies `acc_param` (plus `LoadParam { index: 1 }` and optional `ElseHandle`
/// forwarded aliases) is ONLY used at `slot == 0` of `allowed_slot0_nodes` or
/// forwarded into `allowed_else_forward`, never escaping into results or other ops.
pub(crate) fn acc_used_only_at_sites(
    module: &ZirModule,
    root_body: RegionId,
    acc_param: ValueId,
    allowed_slot0_nodes: &[NodeId],
    allowed_else_forward: Option<NodeId>,
) -> bool {
    let mut aliases = FxHashSet::default();
    aliases.insert(acc_param);
    if let Some(reg) = module.regions.get(root_body) {
        for &nid in &reg.nodes {
            if matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::LoadParam { index: 1 })
            ) && let Some(&ov) = node_outs(module, nid).first()
            {
                aliases.insert(ov);
            }
        }
    }
    if let Some(else_nid) = allowed_else_forward
        && let Some(NodeKind::ElseHandle { body: eb, .. }) =
            module.nodes.get(else_nid).map(|n| n.kind)
        && let Some(eb_reg) = module.regions.get(eb)
    {
        for (pos, iv) in node_ins(module, else_nid).iter().enumerate() {
            if aliases.contains(iv)
                && let Some(&fp) = eb_reg.params.get(pos)
            {
                aliases.insert(fp);
                for &enid in &eb_reg.nodes {
                    if matches!(
                        module.nodes.get(enid).map(|n| n.kind),
                        Some(NodeKind::LoadParam { index }) if index as usize == pos
                    ) && let Some(&ov) = node_outs(module, enid).first()
                    {
                        aliases.insert(ov);
                    }
                }
            }
        }
    }
    let mut stack = vec![root_body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            return false;
        };
        if reg.results.iter().any(|v| aliases.contains(v)) {
            return false;
        }
        for &nid in &reg.nodes {
            if !matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Return)
            ) {
                for (slot, iv) in node_ins(module, nid).iter().enumerate() {
                    if aliases.contains(iv)
                        && !((slot == 0 && allowed_slot0_nodes.contains(&nid))
                            || Some(nid) == allowed_else_forward)
                    {
                        return false;
                    }
                }
                collect_child_regions(module, nid, &mut stack);
            }
        }
    }
    true
}

pub(crate) fn body_uses_idx_outside_skip(
    module: &ZirModule,
    body: RegionId,
    idx_param: ValueId,
    skip_nodes: &[NodeId],
) -> bool {
    let mut load_vals = FxHashSet::default();
    load_vals.insert(idx_param);
    let skip_set: FxHashSet<NodeId> = skip_nodes.iter().copied().collect();
    if let Some(reg) = module.regions.get(body) {
        for &nid in &reg.nodes {
            if matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::LoadParam { index: 0 })
            ) && let Some(&ov) = node_outs(module, nid).first()
            {
                load_vals.insert(ov);
            }
        }
    }
    let mut stack = vec![body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        if rid != body && reg.results.iter().any(|v| load_vals.contains(v)) {
            return true;
        }
        for &nid in &reg.nodes {
            if (rid == body && skip_set.contains(&nid))
                || matches!(
                    module.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::Return)
                )
            {
                continue;
            }
            if node_ins(module, nid).iter().any(|v| load_vals.contains(v)) {
                return true;
            }
            collect_child_regions(module, nid, &mut stack);
        }
    }
    false
}

/// Checks that `cl.len_val` and `cl.guard_val` have no live uses outside `cl`.
pub(crate) fn check_loop_len_guard_exclusive(
    idx: &VerifyIndex,
    cl: &CountedLoop,
) -> Result<(), FuseCheckError> {
    let expected_len = if cl.is_guarded { 2 } else { 1 };
    if idx.use_count(cl.len_val) != expected_len {
        return Err(FuseCheckError::EscapingIntermediate { value: cl.len_val });
    }
    if let Some(gv) = cl.guard_val
        && idx.use_count(gv) != 1
    {
        return Err(FuseCheckError::EscapingIntermediate { value: gv });
    }
    Ok(())
}
