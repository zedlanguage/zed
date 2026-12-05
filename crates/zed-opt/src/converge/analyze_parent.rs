//! `O(V + E)` total parent-lookup helper verification for [`crate::converge`].

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::{
    ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::analyze::{def_of, gamma_brs, node_ins, node_kind, peel_load_param, region_nodes};

pub(crate) const GUARD_OOB: u8 = 1;
pub(crate) const GUARD_NOT_FOUND: u8 = 2;

/// Computes which lookup failure atoms an `ElseHandle` catches (`#outOfBounds`,
/// `#notFound`, or both via `default_arm`).
pub(crate) fn else_handle_guard_mask(
    module: &ZirModule,
    arms: zed_zir::IdSpan,
    default_arm: Option<RegionId>,
    oob_sym: Option<SymId>,
    not_found_sym: Option<SymId>,
) -> u8 {
    if default_arm.is_some() {
        return GUARD_OOB | GUARD_NOT_FOUND;
    }
    let mut mask = 0u8;
    for arm in module.else_arms(arms).unwrap_or(&[]) {
        if Some(arm.atom) == oob_sym {
            mask |= GUARD_OOB;
        }
        if Some(arm.atom) == not_found_sym {
            mask |= GUARD_NOT_FOUND;
        }
    }
    mask
}

/// Checks whether pure non-recursive function `fid` is a sound total parent-step
/// function `(par_slot, node_slot)` whose return value on every path is either
/// `params[node_slot]` itself (a fixed point) or `par[node]` guarded by an
/// `ElseHandle` catching the exact lookup atom (`#outOfBounds` for `ArrayGet`
/// or `#notFound` for `MapGet`, or `default_arm`) whose fallback returns
/// `params[node_slot]`. Runs in `O(V + E)` time (no `O(P^2)` param-pair scan).
pub(crate) fn verify_parent_lookup_func(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    fid: FuncId,
    oob_sym: Option<SymId>,
    not_found_sym: Option<SymId>,
) -> Option<(usize, usize)> {
    let fdef = module.funcs.get(fid)?;
    let reg = module
        .regions
        .get(fdef.body)
        .filter(|r| r.results.len() == 1 && r.params.len() >= 2)?;
    if !parent_helper_body_is_pure_total(module, fdef.body, oob_sym, not_found_sym) {
        return None;
    }
    let (par_vid, node_vid) =
        extract_first_lookup_pair(module, def_node, fdef.body, reg.results[0])?;
    let par_idx = reg.params.iter().position(|&p| p == par_vid)?;
    let node_idx = reg.params.iter().position(|&p| p == node_vid)?;
    let mut saw_lookup = false;
    (par_idx != node_idx
        && is_parent_lookup_val(
            module,
            def_node,
            (fdef.body, reg.results[0], par_vid, node_vid),
            (oob_sym, not_found_sym),
            &mut saw_lookup,
        )
        && saw_lookup)
        .then_some((par_idx, node_idx))
}

fn parent_helper_body_is_pure_total(
    module: &ZirModule,
    root: RegionId,
    oob_sym: Option<SymId>,
    not_found_sym: Option<SymId>,
) -> bool {
    let mut stack = vec![(root, 0u8)];
    while let Some((rid, guard_mask)) = stack.pop() {
        for kind in region_nodes(module, rid)
            .iter()
            .filter_map(|&nid| node_kind(module, nid))
        {
            match kind {
                NodeKind::Return | NodeKind::LoadParam { .. } => {}
                NodeKind::Const(cid)
                    if matches!(
                        module.const_val(cid),
                        Some(ConstVal::Int(_) | ConstVal::Bool(_) | ConstVal::Unit)
                    ) => {}
                NodeKind::Prim(
                    PrimOp::Eq
                    | PrimOp::Ne
                    | PrimOp::Lt
                    | PrimOp::Le
                    | PrimOp::Gt
                    | PrimOp::Ge
                    | PrimOp::Add
                    | PrimOp::Sub
                    | PrimOp::Not
                    | PrimOp::And
                    | PrimOp::Or
                    | PrimOp::ArrayLen
                    | PrimOp::MapLen,
                ) => {}
                NodeKind::Prim(PrimOp::ArrayGet) if (guard_mask & GUARD_OOB) != 0 => {}
                NodeKind::Prim(PrimOp::MapGet) if (guard_mask & GUARD_NOT_FOUND) != 0 => {}
                NodeKind::Gamma { branches } => {
                    for &br in gamma_brs(module, branches) {
                        stack.push((br, guard_mask));
                    }
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    let added =
                        else_handle_guard_mask(module, arms, default_arm, oob_sym, not_found_sym);
                    stack.push((body, guard_mask | added));
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push((arm.handler, guard_mask));
                    }
                    if let Some(dr) = default_arm {
                        stack.push((dr, guard_mask));
                    }
                }
                _ => return false,
            }
        }
    }
    true
}

type ChildEnv = Vec<(RegionId, Vec<ValueId>, bool)>;

fn extract_first_lookup_pair(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    rid: RegionId,
    vid: ValueId,
) -> Option<(ValueId, ValueId)> {
    let mut work: Vec<(RegionId, ValueId, ChildEnv)> = vec![(rid, vid, Vec::new())];
    let mut visited = 0usize;
    while let Some((_cur_rid, cur_v, env)) = work.pop() {
        visited += 1;
        if visited > 128 {
            return None;
        }
        let v = resolve_env_chain(module, def_node, cur_v, &env);
        let Some(nid) = def_of(def_node, v) else {
            continue;
        };
        let ins = node_ins(module, nid);
        match node_kind(module, nid) {
            Some(NodeKind::Prim(PrimOp::ArrayGet | PrimOp::MapGet)) if ins.len() == 2 => {
                return Some((
                    resolve_env_chain(module, def_node, ins[0], &env),
                    resolve_env_chain(module, def_node, ins[1], &env),
                ));
            }
            Some(NodeKind::ElseHandle { body, .. }) => {
                if let Some(reg) = module.regions.get(body).filter(|r| r.results.len() == 1) {
                    let mut next = env;
                    next.push((body, ins.to_vec(), false));
                    work.push((body, reg.results[0], next));
                }
            }
            Some(NodeKind::Gamma { branches }) if !ins.is_empty() => {
                let fwd = &ins[1..];
                for &br in gamma_brs(module, branches) {
                    if let Some(reg) = module.regions.get(br).filter(|r| r.results.len() == 1) {
                        let mut next = env.clone();
                        next.push((br, fwd.to_vec(), false));
                        work.push((br, reg.results[0], next));
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn is_parent_lookup_val(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    target: (RegionId, ValueId, ValueId, ValueId),
    syms: (Option<SymId>, Option<SymId>),
    saw_lookup: &mut bool,
) -> bool {
    let (rid, vid, par_vid, node_vid) = target;
    let (oob_sym, not_found_sym) = syms;
    let par_ty = module.edge_facts.get(par_vid.index()).map(|f| &f.ty);
    let node_ty = module.edge_facts.get(node_vid.index()).map(|f| &f.ty);
    let mut work: Vec<(RegionId, ValueId, u8, ChildEnv)> = vec![(rid, vid, 0u8, Vec::new())];
    let mut visited = 0usize;
    while let Some((_cur_rid, cur_v, guard_mask, env)) = work.pop() {
        visited += 1;
        let v = resolve_env_chain(module, def_node, cur_v, &env);
        if v == node_vid {
            continue;
        }
        let Some((nid, kind)) = (visited <= 128)
            .then(|| def_of(def_node, v))
            .flatten()
            .and_then(|nid| node_kind(module, nid).map(|k| (nid, k)))
        else {
            return false;
        };
        let ins = node_ins(module, nid);
        match kind {
            NodeKind::Prim(PrimOp::ArrayGet)
                if (guard_mask & GUARD_OOB) != 0
                    && matches!(par_ty, Some(ZirType::Array(_)))
                    && matches!(node_ty, Some(ZirType::Int))
                    && ins.len() == 2
                    && resolve_env_chain(module, def_node, ins[0], &env) == par_vid
                    && resolve_env_chain(module, def_node, ins[1], &env) == node_vid =>
            {
                *saw_lookup = true;
            }
            NodeKind::Prim(PrimOp::MapGet)
                if (guard_mask & GUARD_NOT_FOUND) != 0
                    && matches!(par_ty, Some(ZirType::Map(_, _)))
                    && matches!(node_ty, Some(ZirType::Int))
                    && ins.len() == 2
                    && resolve_env_chain(module, def_node, ins[0], &env) == par_vid
                    && resolve_env_chain(module, def_node, ins[1], &env) == node_vid =>
            {
                *saw_lookup = true;
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } if push_else_handle_work(
                module,
                (body, arms, default_arm),
                (guard_mask, oob_sym, not_found_sym),
                ins,
                &env,
                &mut work,
            ) => {}
            NodeKind::Gamma { branches }
                if push_gamma_work(module, branches, ins, guard_mask, &env, &mut work) => {}
            _ => return false,
        }
    }
    true
}

fn push_gamma_work(
    module: &ZirModule,
    branches: zed_zir::IdSpan,
    ins: &[ValueId],
    guard_mask: u8,
    env: &ChildEnv,
    work: &mut Vec<(RegionId, ValueId, u8, ChildEnv)>,
) -> bool {
    let brs = gamma_brs(module, branches);
    let fwd = ins.get(1..).unwrap_or(&[]);
    !brs.is_empty()
        && !ins.is_empty()
        && brs
            .iter()
            .all(|&br| push_region_child(module, br, fwd, false, guard_mask, env, work))
}

fn push_else_handle_work(
    module: &ZirModule,
    spec: (RegionId, zed_zir::IdSpan, Option<RegionId>),
    guards: (u8, Option<SymId>, Option<SymId>),
    ins: &[ValueId],
    env: &ChildEnv,
    work: &mut Vec<(RegionId, ValueId, u8, ChildEnv)>,
) -> bool {
    let (body, arms, default_arm) = spec;
    let (cur_mask, oob_sym, not_found_sym) = guards;
    let added = else_handle_guard_mask(module, arms, default_arm, oob_sym, not_found_sym);
    let arm_list = module.else_arms(arms).unwrap_or(&[]);
    added != 0
        && push_region_child(module, body, ins, false, cur_mask | added, env, work)
        && arm_list
            .iter()
            .all(|a| push_region_child(module, a.handler, ins, true, cur_mask, env, work))
        && default_arm
            .is_none_or(|dr| push_region_child(module, dr, ins, true, cur_mask, env, work))
}

fn push_region_child(
    module: &ZirModule,
    rid: RegionId,
    fwd: &[ValueId],
    skip_first: bool,
    guard_mask: u8,
    env: &ChildEnv,
    work: &mut Vec<(RegionId, ValueId, u8, ChildEnv)>,
) -> bool {
    module
        .regions
        .get(rid)
        .filter(|r| r.results.len() == 1)
        .is_some_and(|reg| {
            let mut next_env = env.clone();
            next_env.push((rid, fwd.to_vec(), skip_first));
            work.push((rid, reg.results[0], guard_mask, next_env));
            true
        })
}

fn resolve_env_chain(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    mut vid: ValueId,
    env: &ChildEnv,
) -> ValueId {
    for (rid, fwd, skip_first) in env.iter().rev() {
        vid = resolve_child_val(module, def_node, *rid, vid, fwd, *skip_first);
    }
    peel_load_param(module, def_node, vid)
}

pub(crate) fn resolve_child_val(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    child_rid: RegionId,
    vid: ValueId,
    fwd_inputs: &[ValueId],
    skip_first_param: bool,
) -> ValueId {
    let v = peel_load_param(module, def_node, vid);
    if let Some(vd) = module.values.get(v)
        && let ValueOrigin::RegionParam { region, index } = vd.origin
        && region == child_rid
    {
        let idx = index as usize;
        let mapped = if skip_first_param {
            idx.checked_sub(1).and_then(|i| fwd_inputs.get(i))
        } else {
            fwd_inputs.get(idx)
        };
        if let Some(&m) = mapped {
            return m;
        }
    }
    v
}
