//! Independent Weld builder role classifier (`Appender`, `Merger`, `DictMerger`,
//! `GroupMerger`, `VecMerger`).

use zed_intern::Interner;
use zed_zir::{
    AliasClass, Node, NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ZirModule, ZirType,
};

use super::FuseCheckError;
use super::analyze::{AppShape, FilterMapShape, LoopRole};
use super::analyze_loop::{acc_used_only_at_sites, acc_used_only_structurally};
use super::guards::resolve_region_param_alias;
use super::index::{VerifyIndex, gamma_brs, node_ins};
use super::roles_ext::{classify_merger_order, match_flat_map_gamma};

/// `(role, allowed_special_prims, allowed_else_handles, allow_inner_theta)`
pub(crate) type ClassifiedRole = (LoopRole, Vec<NodeId>, Vec<NodeId>, Option<RegionId>);

type AppenderMatch = (AppShape, Vec<NodeId>, Option<RegionId>);

#[expect(
    clippy::too_many_arguments,
    reason = "role classifier inspects loop body, interner, outer node, guard flag, and accumulator slots"
)]
pub(crate) fn classify_loop_role(
    module: &ZirModule,
    idx: &VerifyIndex,
    interner: &Interner,
    outer_node: NodeId,
    body: RegionId,
    is_guarded: bool,
    acc_params: &[ValueId],
    acc_inits: &[ValueId],
    acc_nexts: &[ValueId],
) -> Result<ClassifiedRole, FuseCheckError> {
    let init_uses = if is_guarded { 2 } else { 1 };
    if acc_params.len() == 1
        && let Some(reg) = module.regions.get(body)
        && let Some(prod) = idx.producer(acc_nexts[0])
        && let Some(node) = module.nodes.get(prod)
        && node.region == body
    {
        let (param, init) = (acc_params[0], acc_inits[0]);
        let exclusive_init = idx.use_count(init) == init_uses;
        if is_empty_array_make(module, idx, init)
            && let Some((shape, special, inner_t)) =
                match_appender_shape(module, idx, outer_node, body, reg, prod, node, param)?
        {
            return Ok((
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
            && let Some((is_group, else_nid, get_nid)) = match_map_merger_role(
                module, idx, interner, outer_node, body, reg, prod, node, param,
            )?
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
            return Ok((role, vec![get_nid], vec![else_nid], None));
        }
        if let Some((preserves_unique, special)) = match_vec_merger_role(
            module,
            idx,
            outer_node,
            body,
            reg,
            prod,
            node,
            param,
            init,
            exclusive_init,
        )? {
            return Ok((
                LoopRole::VecMerger { preserves_unique },
                special,
                Vec::new(),
                None,
            ));
        }
    }
    let order = classify_merger_order(module, idx, body, acc_params, acc_inits, acc_nexts);
    Ok((LoopRole::Merger { order }, Vec::new(), Vec::new(), None))
}

fn init_has_unique_alias(module: &ZirModule, init: ValueId) -> bool {
    module
        .edge_fact(init)
        .is_some_and(|f| matches!(f.alias, AliasClass::Unique))
}

fn is_empty_array_make(module: &ZirModule, idx: &VerifyIndex, v: ValueId) -> bool {
    idx.producer(v).is_some_and(|p| {
        matches!(
            module.nodes.get(p).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArrayMake))
        ) && node_ins(module, p).is_empty()
    })
}

fn is_empty_map_make(module: &ZirModule, idx: &VerifyIndex, v: ValueId) -> bool {
    idx.producer(v).is_some_and(|p| {
        matches!(
            module.nodes.get(p).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::MapMake))
        ) && node_ins(module, p).is_empty()
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "appender shape matcher inspects Map, FilterMap, and FlatMap body structures"
)]
fn match_appender_shape(
    module: &ZirModule,
    idx: &VerifyIndex,
    outer_node: NodeId,
    body: RegionId,
    reg: &Region,
    prod: NodeId,
    node: &Node,
    acc_param: ValueId,
) -> Result<Option<AppenderMatch>, FuseCheckError> {
    match node.kind {
        NodeKind::Prim(PrimOp::ArrayPush) => {
            let ins = node_ins(module, prod);
            if ins.len() == 2
                && resolve_region_param_alias(module, idx, body, reg, ins[0]) == acc_param
            {
                if !acc_used_only_structurally(module, body, acc_param, Some(prod), None, None) {
                    return Err(FuseCheckError::NonStructuralAccEscape { node: outer_node });
                }
                return Ok(Some((
                    AppShape::Map {
                        push_node: prod,
                        yielded: ins[1],
                    },
                    Vec::new(),
                    None,
                )));
            }
            Ok(None)
        }
        NodeKind::Gamma { branches } => {
            let brs = gamma_brs(module, branches);
            let g_in = node_ins(module, prod);
            if brs.len() != 2 || g_in.len() != 1 {
                return Ok(None);
            }
            if let Some(fm) =
                match_flat_map_gamma(module, idx, outer_node, body, prod, brs, acc_param)?
            {
                let inner_body = fm.inner_body;
                let inner_get = fm.inner_elem_get;
                return Ok(Some((
                    AppShape::FlatMap(Box::new(fm)),
                    vec![inner_get],
                    Some(inner_body),
                )));
            }
            match_filter_map_gamma(
                module, idx, outer_node, body, reg, prod, g_in[0], brs, acc_param,
            )
        }
        _ => Ok(None),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "filter-map matcher verifies Bool selector, branches, and exclusive acc_param use"
)]
fn match_filter_map_gamma(
    module: &ZirModule,
    idx: &VerifyIndex,
    outer_node: NodeId,
    body: RegionId,
    reg: &Region,
    gamma_node: NodeId,
    pred: ValueId,
    brs: &[RegionId],
    acc_param: ValueId,
) -> Result<Option<AppenderMatch>, FuseCheckError> {
    if module.edge_fact(pred).map(|f| &f.ty) != Some(&ZirType::Bool) {
        return Ok(None);
    }
    let (Some(b0), Some(b1)) = (module.regions.get(brs[0]), module.regions.get(brs[1])) else {
        return Ok(None);
    };
    if b0.results.len() != 1 || b1.results.len() != 1 {
        return Ok(None);
    }
    for (skip_i, keep_i, invert_pred) in [(0usize, 1usize, false), (1usize, 0usize, true)] {
        let skip_res = if skip_i == 0 {
            b0.results[0]
        } else {
            b1.results[0]
        };
        if resolve_region_param_alias(module, idx, body, reg, skip_res) == acc_param
            && let Some((push_node, yielded)) =
                match_branch_push(module, idx, brs[keep_i], acc_param)
        {
            if !acc_used_only_structurally(
                module,
                body,
                acc_param,
                Some(push_node),
                Some(brs[skip_i]),
                None,
            ) {
                return Err(FuseCheckError::NonStructuralAccEscape { node: outer_node });
            }
            return Ok(Some((
                AppShape::FilterMap(FilterMapShape {
                    gamma_node,
                    pred,
                    keep_branch: brs[keep_i],
                    invert_pred,
                    push_node,
                    yielded,
                }),
                Vec::new(),
                None,
            )));
        }
    }
    Ok(None)
}

fn match_branch_push(
    module: &ZirModule,
    idx: &VerifyIndex,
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

#[expect(
    clippy::too_many_arguments,
    reason = "map-merger matcher checks MapSet and #notFound-guarded MapGet inside body"
)]
fn match_map_merger_role(
    module: &ZirModule,
    idx: &VerifyIndex,
    interner: &Interner,
    outer_node: NodeId,
    body: RegionId,
    reg: &Region,
    set_nid: NodeId,
    snode: &Node,
    acc_param: ValueId,
) -> Result<Option<(bool, NodeId, NodeId)>, FuseCheckError> {
    if !matches!(snode.kind, NodeKind::Prim(PrimOp::MapSet)) {
        return Ok(None);
    }
    let set_ins = node_ins(module, set_nid);
    if set_ins.len() != 3
        || resolve_region_param_alias(module, idx, body, reg, set_ins[0]) != acc_param
    {
        return Ok(None);
    }
    let Some((else_nid, get_nid)) = find_guarded_map_get(module, idx, interner, reg, acc_param)?
    else {
        return Ok(None);
    };
    if !acc_used_only_at_sites(module, body, acc_param, &[set_nid, get_nid], Some(else_nid)) {
        return Err(FuseCheckError::NonStructuralAccEscape { node: outer_node });
    }
    let is_group = idx.producer(set_ins[2]).is_some_and(|p| {
        matches!(
            module.nodes.get(p).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArrayPush))
        )
    });
    Ok(Some((is_group, else_nid, get_nid)))
}

fn find_guarded_map_get(
    module: &ZirModule,
    idx: &VerifyIndex,
    interner: &Interner,
    reg: &Region,
    acc_param: ValueId,
) -> Result<Option<(NodeId, NodeId)>, FuseCheckError> {
    for &nid in &reg.nodes {
        let Some(NodeKind::ElseHandle {
            body: eb,
            arms,
            default_arm,
        }) = module.nodes.get(nid).map(|n| n.kind)
        else {
            continue;
        };
        let else_ins = node_ins(module, nid);
        let Some(eb_reg) = module.regions.get(eb) else {
            continue;
        };
        let forwarded_acc = else_ins
            .iter()
            .position(|&v| v == acc_param)
            .and_then(|pos| eb_reg.params.get(pos).copied());
        let map_get = eb_reg.nodes.iter().copied().find(|&enid| {
            matches!(
                module.nodes.get(enid).map(|n| n.kind),
                Some(NodeKind::Prim(PrimOp::MapGet))
            ) && {
                let ins = node_ins(module, enid);
                ins.len() == 2 && {
                    let m_arg = resolve_region_param_alias(module, idx, eb, eb_reg, ins[0]);
                    m_arg == acc_param || Some(m_arg) == forwarded_acc
                }
            }
        });
        if let Some(get_nid) = map_get {
            let catches_not_found = default_arm.is_some()
                || module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .any(|arm| interner.resolve(arm.atom) == Some("notFound"));
            if !catches_not_found {
                return Err(FuseCheckError::MissingNotFoundHandler { node: nid });
            }
            return Ok(Some((nid, get_nid)));
        }
    }
    Ok(None)
}

#[expect(
    clippy::too_many_arguments,
    reason = "vec-merger matcher checks ArraySet/MapSet ownership and strict AliasClass::Unique"
)]
fn match_vec_merger_role(
    module: &ZirModule,
    idx: &VerifyIndex,
    outer_node: NodeId,
    body: RegionId,
    reg: &Region,
    upd_nid: NodeId,
    unode: &Node,
    acc_param: ValueId,
    acc_init: ValueId,
    exclusive_init: bool,
) -> Result<Option<(bool, Vec<NodeId>)>, FuseCheckError> {
    let upd_ins = node_ins(module, upd_nid);
    if upd_ins.len() != 3
        || resolve_region_param_alias(module, idx, body, reg, upd_ins[0]) != acc_param
    {
        return Ok(None);
    }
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
        _ => return Ok(None),
    };
    if !acc_used_only_at_sites(module, body, acc_param, &special, None) {
        return Err(FuseCheckError::NonStructuralAccEscape { node: outer_node });
    }
    Ok(Some((unique, special)))
}
