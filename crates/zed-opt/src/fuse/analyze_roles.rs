//! Weld builder role classifiers (`Appender`, `Merger`, `DictMerger`,
//! `GroupMerger`, `VecMerger`) backing [`super::analyze`].

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_zir::{
    AliasClass, Node, NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ZirModule, ZirType,
};

use crate::laws::index::ModuleIndex;

use super::FuseConfig;
use super::analyze::{AppShape, FilterMapShape, FlatMapShape, LoopRole};
use super::analyze_loop::{
    acc_used_only_at_sites, acc_used_only_structurally, extract_theta_fold_plans,
    find_sole_theta_in_region, gamma_brs, match_induction_step, match_len_positive_guard,
    match_source_read, node_ins, node_outs, resolve_param_alias,
};
use super::guards::{const_i64_val, value_exclusively_consumed};

/// `(role, allowed_special_prims, allowed_else_handles, allow_inner_theta)`
pub(crate) type ClassifiedRole = (LoopRole, Vec<NodeId>, Vec<NodeId>, Option<RegionId>);

#[expect(
    clippy::too_many_arguments,
    reason = "role classifier inspects loop body, interner, config, guard flag, and accumulator slots"
)]
pub(crate) fn classify_loop_role(
    module: &ZirModule,
    idx: &ModuleIndex,
    interner: &Interner,
    config: &FuseConfig,
    body: RegionId,
    is_guarded: bool,
    acc_params: &[ValueId],
    acc_inits: &[ValueId],
    acc_nexts: &[ValueId],
) -> Option<ClassifiedRole> {
    let init_uses = if is_guarded { 2 } else { 1 };
    if acc_params.len() == 1
        && let Some(reg) = module.regions.get(body)
        && let Some(prod) = idx.producer(acc_nexts[0])
        && let Some(node) = module.nodes.get(prod)
        && node.region == body
    {
        let (param, init) = (acc_params[0], acc_inits[0]);
        let exclusive_init = value_exclusively_consumed(idx, init, init_uses);
        if is_empty_array_make(module, idx, init)
            && let Some((shape, special, inner_t)) =
                match_appender_shape(module, idx, body, reg, prod, node, param)
        {
            return Some((
                LoopRole::Appender {
                    shape,
                    preserves_unique: exclusive_init,
                },
                special,
                Vec::new(),
                inner_t,
            ));
        }
        if is_empty_map_make(module, idx, init)
            && let Some((is_group, else_nid, get_nid)) =
                match_map_merger_role(module, idx, interner, body, reg, prod, node, param)
        {
            let role = if is_group {
                LoopRole::GroupMerger {
                    preserves_unique: exclusive_init,
                }
            } else {
                LoopRole::DictMerger {
                    preserves_unique: exclusive_init,
                }
            };
            return Some((role, vec![get_nid], vec![else_nid], None));
        }
        if let Some((preserves_unique, special)) = match_vec_merger_role(
            module,
            idx,
            body,
            reg,
            prod,
            node,
            param,
            init,
            exclusive_init,
        ) {
            return Some((
                LoopRole::VecMerger { preserves_unique },
                special,
                Vec::new(),
                None,
            ));
        }
    }
    let fold_plans =
        extract_theta_fold_plans(module, idx, config, body, acc_params, acc_inits, acc_nexts);
    Some((
        LoopRole::Merger { fold_plans },
        Vec::new(),
        Vec::new(),
        None,
    ))
}

fn init_has_unique_alias(module: &ZirModule, init: ValueId) -> bool {
    module
        .edge_fact(init)
        .is_some_and(|f| matches!(f.alias, AliasClass::Unique))
}

fn is_empty_array_make(module: &ZirModule, idx: &ModuleIndex, v: ValueId) -> bool {
    idx.producer(v).is_some_and(|p| {
        matches!(
            module.nodes.get(p).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArrayMake))
        ) && node_ins(module, p).is_empty()
    })
}

fn is_empty_map_make(module: &ZirModule, idx: &ModuleIndex, v: ValueId) -> bool {
    idx.producer(v).is_some_and(|p| {
        matches!(
            module.nodes.get(p).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::MapMake))
        ) && node_ins(module, p).is_empty()
    })
}

fn match_appender_shape(
    module: &ZirModule,
    idx: &ModuleIndex,
    body: RegionId,
    reg: &Region,
    prod: NodeId,
    node: &Node,
    acc_param: ValueId,
) -> Option<(AppShape, Vec<NodeId>, Option<RegionId>)> {
    match node.kind {
        NodeKind::Prim(PrimOp::ArrayPush) => {
            let ins = node_ins(module, prod);
            if ins.len() == 2
                && resolve_param_alias(module, idx, reg, ins[0]) == acc_param
                && acc_used_only_structurally(module, body, acc_param, Some(prod), None, None)
            {
                return Some((
                    AppShape::Map {
                        push_node: prod,
                        yielded: ins[1],
                    },
                    Vec::new(),
                    None,
                ));
            }
            None
        }
        NodeKind::Gamma { branches } => {
            let brs = gamma_brs(module, branches);
            let g_in = node_ins(module, prod);
            if brs.len() != 2 || g_in.len() != 1 {
                return None;
            }
            if let Some(fm) = match_flat_map_gamma(module, idx, body, prod, brs, acc_param) {
                let inner_body = fm.inner_body;
                let inner_get = fm.inner_elem_get;
                return Some((
                    AppShape::FlatMap(Box::new(fm)),
                    vec![inner_get],
                    Some(inner_body),
                ));
            }
            match_filter_map_gamma(module, idx, body, reg, prod, g_in[0], brs, acc_param)
        }
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "filter-map matcher verifies Bool selector, skip/keep branches, and exclusive acc_param use"
)]
fn match_filter_map_gamma(
    module: &ZirModule,
    idx: &ModuleIndex,
    body: RegionId,
    reg: &Region,
    gamma_node: NodeId,
    pred: ValueId,
    brs: &[RegionId],
    acc_param: ValueId,
) -> Option<(AppShape, Vec<NodeId>, Option<RegionId>)> {
    if module.edge_fact(pred).map(|f| &f.ty) != Some(&ZirType::Bool) {
        return None;
    }
    let (b0, b1) = (module.regions.get(brs[0])?, module.regions.get(brs[1])?);
    if b0.results.len() != 1 || b1.results.len() != 1 {
        return None;
    }
    if resolve_param_alias(module, idx, reg, b0.results[0]) == acc_param
        && let Some((push_node, yielded)) = match_branch_push(module, idx, brs[1], acc_param)
        && acc_used_only_structurally(module, body, acc_param, Some(push_node), Some(brs[0]), None)
    {
        return Some((
            AppShape::FilterMap(FilterMapShape {
                gamma_node,
                pred,
                keep_branch: brs[1],
                invert_pred: false,
                push_node,
                yielded,
            }),
            Vec::new(),
            None,
        ));
    }
    if resolve_param_alias(module, idx, reg, b1.results[0]) == acc_param
        && let Some((push_node, yielded)) = match_branch_push(module, idx, brs[0], acc_param)
        && acc_used_only_structurally(module, body, acc_param, Some(push_node), Some(brs[1]), None)
    {
        return Some((
            AppShape::FilterMap(FilterMapShape {
                gamma_node,
                pred,
                keep_branch: brs[0],
                invert_pred: true,
                push_node,
                yielded,
            }),
            Vec::new(),
            None,
        ));
    }
    None
}

fn match_branch_push(
    module: &ZirModule,
    idx: &ModuleIndex,
    br: RegionId,
    acc_param: ValueId,
) -> Option<(NodeId, ValueId)> {
    let reg = module.regions.get(br)?;
    let res = *reg.results.first()?;
    let push_nid = idx.producer(res)?;
    let pnode = module.nodes.get(push_nid)?;
    if pnode.region != br || !matches!(pnode.kind, NodeKind::Prim(PrimOp::ArrayPush)) {
        return None;
    }
    let ins = node_ins(module, push_nid);
    (ins.len() == 2 && ins[0] == acc_param).then_some((push_nid, ins[1]))
}

fn match_flat_map_gamma(
    module: &ZirModule,
    idx: &ModuleIndex,
    outer_body: RegionId,
    gamma_nid: NodeId,
    brs: &[RegionId],
    acc_param: ValueId,
) -> Option<FlatMapShape> {
    let cond_nid = idx.producer(node_ins(module, gamma_nid)[0])?;
    let inner_len_val = match_len_positive_guard(module, idx, cond_nid)?;
    let (empty_br, loop_br) = (module.regions.get(brs[0])?, module.regions.get(brs[1])?);
    if empty_br.results.as_slice() != [acc_param] {
        return None;
    }
    let (inner_theta, inner_body) = find_sole_theta_in_region(module, loop_br)?;
    let (it_in, it_out) = (
        node_ins(module, inner_theta),
        node_outs(module, inner_theta),
    );
    if it_in.len() != 2
        || const_i64_val(module, idx, it_in[0]) != Some(0)
        || it_in[1] != acc_param
        || loop_br.results.as_slice() != [it_out[1]]
    {
        return None;
    }
    if !acc_used_only_structurally(
        module,
        outer_body,
        acc_param,
        None,
        Some(brs[0]),
        Some(inner_theta),
    ) {
        return None;
    }
    match_flat_map_inner_body(module, idx, gamma_nid, cond_nid, inner_body, inner_len_val)
}

fn match_flat_map_inner_body(
    module: &ZirModule,
    idx: &ModuleIndex,
    gamma_nid: NodeId,
    cond_nid: NodeId,
    inner_body: RegionId,
    inner_len_val: ValueId,
) -> Option<FlatMapShape> {
    let ireg = module.regions.get(inner_body)?;
    if ireg.params.len() != 2 || ireg.results.len() != 3 {
        return None;
    }
    let (next_j, one_j, cont_j, len_v) =
        match_induction_step(module, idx, inner_body, ireg, ireg.params[0])?;
    if len_v != inner_len_val
        || !value_exclusively_consumed(idx, len_v, 2)
        || !idx.is_single_use(node_ins(module, gamma_nid)[0])
    {
        return None;
    }
    let (sub_seq, inner_elem_get, inner_elem_val, sub_is_range, _) =
        match_source_read(module, idx, inner_body, ireg, ireg.params[0], inner_len_val)?;
    let push_nid = idx.producer(ireg.results[2])?;
    if !matches!(
        module.nodes.get(push_nid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::ArrayPush))
    ) {
        return None;
    }
    let p_ins = node_ins(module, push_nid);
    if p_ins.len() != 2
        || resolve_param_alias(module, idx, ireg, p_ins[0]) != ireg.params[1]
        || !acc_used_only_structurally(
            module,
            inner_body,
            ireg.params[1],
            Some(push_nid),
            None,
            None,
        )
    {
        return None;
    }
    let mut inner_skip = vec![inner_elem_get, next_j, cont_j, push_nid];
    if let Some(on) = one_j {
        inner_skip.push(on);
    }
    Some(FlatMapShape {
        inner_outer: gamma_nid,
        inner_cond_node: cond_nid,
        inner_len_node: idx.producer(inner_len_val),
        inner_body,
        sub_seq,
        sub_is_range,
        inner_elem_get,
        inner_idx_param: ireg.params[0],
        inner_acc_param: ireg.params[1],
        inner_elem_val,
        inner_yielded: p_ins[1],
        inner_skip_nodes: inner_skip,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "map-merger matcher verifies MapSet, #notFound-guarded MapGet, and structural acc use"
)]
fn match_map_merger_role(
    module: &ZirModule,
    idx: &ModuleIndex,
    interner: &Interner,
    body: RegionId,
    reg: &Region,
    set_nid: NodeId,
    snode: &Node,
    acc_param: ValueId,
) -> Option<(bool, NodeId, NodeId)> {
    if !matches!(snode.kind, NodeKind::Prim(PrimOp::MapSet)) {
        return None;
    }
    let set_ins = node_ins(module, set_nid);
    if set_ins.len() != 3 || resolve_param_alias(module, idx, reg, set_ins[0]) != acc_param {
        return None;
    }
    let (else_nid, get_nid) = find_guarded_map_get(module, idx, interner, reg, acc_param)?;
    if !acc_used_only_at_sites(module, body, acc_param, &[set_nid, get_nid], Some(else_nid)) {
        return None;
    }
    let is_group = idx.producer(set_ins[2]).is_some_and(|p| {
        matches!(
            module.nodes.get(p).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArrayPush))
        )
    });
    Some((is_group, else_nid, get_nid))
}

fn find_guarded_map_get(
    module: &ZirModule,
    idx: &ModuleIndex,
    interner: &Interner,
    reg: &Region,
    acc_param: ValueId,
) -> Option<(NodeId, NodeId)> {
    for &nid in &reg.nodes {
        let Some(NodeKind::ElseHandle {
            body: eb,
            arms,
            default_arm,
        }) = module.nodes.get(nid).map(|n| n.kind)
        else {
            continue;
        };
        let catches_not_found = default_arm.is_some()
            || module
                .else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .any(|arm| interner.resolve(arm.atom) == Some("notFound"));
        if !catches_not_found {
            continue;
        }
        let else_ins = node_ins(module, nid);
        let eb_reg = module.regions.get(eb)?;
        let forwarded_acc = else_ins
            .iter()
            .position(|&v| v == acc_param)
            .and_then(|pos| eb_reg.params.get(pos).copied());
        for &enid in &eb_reg.nodes {
            if matches!(
                module.nodes.get(enid).map(|n| n.kind),
                Some(NodeKind::Prim(PrimOp::MapGet))
            ) {
                let ins = node_ins(module, enid);
                if ins.len() == 2 {
                    let m_arg = resolve_param_alias(module, idx, eb_reg, ins[0]);
                    if m_arg == acc_param || Some(m_arg) == forwarded_acc {
                        return Some((nid, enid));
                    }
                }
            }
        }
    }
    None
}

#[expect(
    clippy::too_many_arguments,
    reason = "vec-merger matcher checks ArraySet/MapSet ownership, structural acc use, and AliasClass::Unique"
)]
fn match_vec_merger_role(
    module: &ZirModule,
    idx: &ModuleIndex,
    body: RegionId,
    reg: &Region,
    upd_nid: NodeId,
    unode: &Node,
    acc_param: ValueId,
    acc_init: ValueId,
    exclusive_init: bool,
) -> Option<(bool, Vec<NodeId>)> {
    let upd_ins = node_ins(module, upd_nid);
    if upd_ins.len() != 3 || resolve_param_alias(module, idx, reg, upd_ins[0]) != acc_param {
        return None;
    }
    // NEVER forge `AliasClass::Unique` from collection type alone! Require exclusive
    // ownership AND either a freshly-allocated `ArrayMake`/`MapMake` or explicit `Unique`.
    let fresh_coll = idx.producer(acc_init).is_some_and(|p| {
        matches!(
            module.nodes.get(p).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArrayMake | PrimOp::MapMake))
        )
    });
    let unique = exclusive_init && (fresh_coll || init_has_unique_alias(module, acc_init));
    let special = match unode.kind {
        NodeKind::Prim(PrimOp::ArraySet) => {
            let mut special = vec![upd_nid];
            for &nid in &reg.nodes {
                if matches!(
                    module.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::Prim(PrimOp::ArrayGet))
                ) && node_ins(module, nid).first().copied() == Some(acc_param)
                {
                    special.push(nid);
                }
            }
            special
        }
        NodeKind::Prim(PrimOp::MapSet) => vec![upd_nid],
        _ => return None,
    };
    if !acc_used_only_at_sites(module, body, acc_param, &special, None) {
        return None;
    }
    Some((unique, special))
}
