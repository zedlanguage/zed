//! Low-level counted-loop induction, loop-invariance, structural accumulator,
//! source-read, and index-use helpers shared by [`super::analyze`] and
//! [`super::analyze_roles`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    IdSpan, NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ValueOrigin, ZirModule,
};

use crate::fold_plan::{AccumulatorSide, FoldPlan, PolicyRequest, classify_monoid};
use crate::fold_plan_zir::{carrier_of, const_matches_identity, loop_policy, monoid_op_of};
use crate::laws::index::ModuleIndex;

use super::FuseConfig;
use super::guards::const_i64_val;
use super::prune::collect_child_regions;

pub(crate) fn node_ins(module: &ZirModule, nid: NodeId) -> &[ValueId] {
    module.node_inputs(nid).unwrap_or(&[])
}

pub(crate) fn node_outs(module: &ZirModule, nid: NodeId) -> &[ValueId] {
    module.node_outputs(nid).unwrap_or(&[])
}

pub(crate) fn gamma_brs(module: &ZirModule, branches: IdSpan) -> &[RegionId] {
    module.gamma_branches(branches).unwrap_or(&[])
}

/// Returns `true` iff `target` is equal to `root` or nested strictly inside `root`.
pub(crate) fn is_in_region_subtree(idx: &ModuleIndex, root: RegionId, target: RegionId) -> bool {
    let mut cur = Some(target);
    while let Some(rid) = cur {
        if rid == root {
            return true;
        }
        cur = idx.region_parent.get(rid.index()).copied().flatten();
    }
    false
}

/// Returns `true` iff `v` is defined strictly outside `body` and its descendants.
pub(crate) fn value_is_loop_invariant(
    module: &ZirModule,
    idx: &ModuleIndex,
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
        .is_some_and(|def_reg| !is_in_region_subtree(idx, body, def_reg))
}

pub(crate) fn find_sole_theta_in_region(
    module: &ZirModule,
    reg: &Region,
) -> Option<(NodeId, RegionId)> {
    let mut found: Option<(NodeId, RegionId)> = None;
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
    idx: &ModuleIndex,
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

pub(crate) fn resolve_param_alias(
    module: &ZirModule,
    idx: &ModuleIndex,
    reg: &Region,
    v: ValueId,
) -> ValueId {
    if let Some(p) = idx.producer(v)
        && let Some(NodeKind::LoadParam { index }) = module.nodes.get(p).map(|n| n.kind)
        && let Some(&param_v) = reg.params.get(index as usize)
    {
        return param_v;
    }
    v
}

pub(crate) fn match_induction_step(
    module: &ZirModule,
    idx: &ModuleIndex,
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
    let a0 = resolve_param_alias(module, idx, reg, add_ins[0]);
    let a1 = resolve_param_alias(module, idx, reg, add_ins[1]);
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
    if !super::guards::value_exclusively_consumed(idx, next_i_v, 2)
        || !idx.is_single_use(cont_v)
        || cont_node.region != body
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
    idx: &ModuleIndex,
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
    let mut found: Option<(NodeId, ValueId)> = None;
    for &nid in &reg.nodes {
        if module.nodes.get(nid).map(|n| n.kind) == Some(NodeKind::Prim(expected_get)) {
            let ins = node_ins(module, nid);
            if ins.len() == 2
                && ins[0] == src
                && resolve_param_alias(module, idx, reg, ins[1]) == idx_param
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
        && super::guards::value_exclusively_consumed(idx, src, 2)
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

/// Iteratively verifies that `acc_param` (including `LoadParam { index: 1 }`
/// aliases in `root_body`) is referenced ONLY at the allowed structural sites:
/// `ins[0]` of `allowed_push`, the sole result of `allowed_skip_res_region`,
/// or `ins[1]` of `allowed_theta_init`.
pub(crate) fn acc_used_only_structurally(
    module: &ZirModule,
    root_body: RegionId,
    acc_param: ValueId,
    allowed_push: Option<NodeId>,
    allowed_skip_res_region: Option<RegionId>,
    allowed_theta_init: Option<NodeId>,
) -> bool {
    let mut aliases = vec![acc_param];
    if let Some(reg) = module.regions.get(root_body) {
        for &nid in &reg.nodes {
            if matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::LoadParam { index: 1 })
            ) && let Some(&ov) = node_outs(module, nid).first()
            {
                aliases.push(ov);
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
    let mut aliases = vec![acc_param];
    if let Some(reg) = module.regions.get(root_body) {
        for &nid in &reg.nodes {
            if matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::LoadParam { index: 1 })
            ) && let Some(&ov) = node_outs(module, nid).first()
            {
                aliases.push(ov);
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
                aliases.push(fp);
                for &enid in &eb_reg.nodes {
                    if matches!(
                        module.nodes.get(enid).map(|n| n.kind),
                        Some(NodeKind::LoadParam { index }) if index as usize == pos
                    ) && let Some(&ov) = node_outs(module, enid).first()
                    {
                        aliases.push(ov);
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
    let mut load_vals = vec![idx_param];
    if let Some(reg) = module.regions.get(body) {
        for &nid in &reg.nodes {
            if matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::LoadParam { index: 0 })
            ) && let Some(&ov) = node_outs(module, nid).first()
            {
                load_vals.push(ov);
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
            if (rid == body && skip_nodes.contains(&nid))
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

/// Extracts algebraic [`FoldPlan`] entries for each accumulator slot of a `Theta`
/// loop body whose update is a recognized monoid combiner initialized to its identity.
pub(crate) fn extract_theta_fold_plans(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &FuseConfig,
    body: RegionId,
    acc_params: &[ValueId],
    acc_inits: &[ValueId],
    acc_nexts: &[ValueId],
) -> Vec<FoldPlan> {
    let Some(reg) = module.regions.get(body) else {
        return Vec::new();
    };
    let mut plans = Vec::new();
    for ((&param, &init), &next) in acc_params.iter().zip(acc_inits).zip(acc_nexts) {
        let Some(prod) = idx.producer(next) else {
            continue;
        };
        let Some(NodeKind::Prim(prim)) = module.nodes.get(prod).map(|n| n.kind) else {
            continue;
        };
        let ins = node_ins(module, prod);
        let side = match ins {
            [a, b] if resolve_param_alias(module, idx, reg, *a) == param && *b != param => {
                AccumulatorSide::Left
            }
            [a, b] if resolve_param_alias(module, idx, reg, *b) == param && *a != param => {
                AccumulatorSide::Right
            }
            _ => continue,
        };
        let Some(carrier) = module.edge_fact(param).and_then(|f| carrier_of(&f.ty)) else {
            continue;
        };
        let Some(op) = monoid_op_of(prim) else {
            continue;
        };
        if let Ok(spec) = classify_monoid(op, carrier) {
            let matches_id = idx
                .const_of(module, init)
                .is_some_and(|cv| const_matches_identity(cv, spec.identity));
            let policy = loop_policy(&spec, config.determinism);
            if matches_id
                && let Ok(plan) =
                    FoldPlan::from_spec(spec, PolicyRequest::Explicit(policy), config.determinism)
            {
                plans.push(plan.with_shape(side, true));
            }
        }
    }
    plans
}
