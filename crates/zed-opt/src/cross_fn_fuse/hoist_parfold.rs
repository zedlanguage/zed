//! `ParFold` (`><`) + `.where` (`Discard`) + `.map` (`Reindex`) stream-consumer
//! matcher backing [`super::hoist`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::par_fold_flags::{ParFoldFlags, carrier as pf_carrier, op as pf_op};
use zed_zir::{
    ConstVal, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::clone::const_i64_of;
use super::hoist::{ArrayPushProducer, subtree_is_pure_no_load_param};
use super::hoist_parfold_emit::rewrite_producer_with_parfold;
use super::role_scan::value_in_keypaths;

#[derive(Clone, Copy)]
pub(super) enum ChainStage {
    Filter(RegionId),
    Map(RegionId),
}

pub(super) struct ParFoldChain {
    pub(super) stages: Vec<ChainStage>,
    pub(super) op: u8,
    pub(super) elem_ty: ZirType,
    pub(super) empty_const: ConstVal,
    pub(super) needs_seen: bool,
    pub(super) terminal_out: ValueId,
    pub(super) dead_nodes: FastHashSet<NodeId>,
}

/// Attempts to hoist a non-escaping `Discard`/`Reindex` + exact associative
/// `ParFold` consumer chain directly into `prod`.
pub(super) fn try_hoist_parfold_chain(
    module: &mut ZirModule,
    root: RegionId,
    uses: &FastHashMap<ValueId, u32>,
    prod: ArrayPushProducer,
    pure_funcs: &[bool],
) -> bool {
    let Some(chain) = match_parfold_chain(module, uses, &prod, pure_funcs) else {
        return false;
    };
    rewrite_producer_with_parfold(module, root, prod, &chain)
}

/// Returns `true` when an `ElseHandle` wraps a `ParFold` directly consuming `mid`.
pub(super) fn is_else_parfold_use(
    module: &ZirModule,
    body: RegionId,
    arms: IdSpan,
    mid: ValueId,
) -> bool {
    module.else_arms(arms).is_some_and(|a| a.len() == 1)
        && module.regions.get(body).is_some_and(|breg| {
            breg.nodes.iter().any(|&nid| {
                module.nodes.get(nid).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::ParFold))
                    && module.node_inputs(nid).and_then(|i| i.first()) == Some(&mid)
            })
        })
}

fn match_parfold_chain(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    prod: &ArrayPushProducer,
    pure_funcs: &[bool],
) -> Option<ParFoldChain> {
    let reg = module.regions.get(prod.region)?;
    let mut cur = prod.mid_val;
    let mut stages = Vec::new();
    let mut dead_nodes = FastHashSet::default();

    for _ in 0..8 {
        if value_in_keypaths(module, cur)
            || reg.results.contains(&cur)
            || uses.get(&cur).copied() != Some(1)
        {
            return None;
        }
        let (user, kind) = find_sole_region_user(module, prod.region, cur)
            .and_then(|u| module.nodes.get(u).map(|n| (u, n.kind)))?;
        let ins = module.node_inputs(user).unwrap_or(&[]);
        match kind {
            NodeKind::Prim(PrimOp::Discard) if ins.len() == 2 && ins[0] == cur => {
                let pred_body = match_pure_unary_lambda(module, ins[1], pure_funcs)?;
                stages.push(ChainStage::Filter(pred_body));
                dead_nodes.insert(user);
                cur = module.node_outputs(user).and_then(|o| o.first().copied())?;
            }
            NodeKind::Prim(PrimOp::Reindex) if ins.len() == 3 && ins[0] == cur => {
                if !is_identity_unary_lambda(module, ins[1]) {
                    return None;
                }
                let val_body = match_pure_unary_lambda(module, ins[2], pure_funcs)?;
                stages.push(ChainStage::Map(val_body));
                dead_nodes.insert(user);
                cur = module.node_outputs(user).and_then(|o| o.first().copied())?;
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm: None,
            } => {
                if !parfold_failure_order_safe(module, prod.prod_body, &stages) {
                    return None;
                }
                dead_nodes.insert(user);
                return match_else_parfold(module, user, body, arms, cur, stages, dead_nodes);
            }
            NodeKind::Prim(PrimOp::ParFold) if ins.len() == 2 && ins[0] == cur => {
                if !parfold_failure_order_safe(module, prod.prod_body, &stages) {
                    return None;
                }
                dead_nodes.insert(user);
                return match_bare_parfold(module, user, cur, ins[1], stages, dead_nodes);
            }
            _ => return None,
        }
    }
    None
}

fn find_sole_region_user(module: &ZirModule, rid: RegionId, val: ValueId) -> Option<NodeId> {
    let reg = module.regions.get(rid)?;
    let mut found = None;
    for (&nid, kind) in reg
        .nodes
        .iter()
        .filter_map(|nid| module.nodes.get(*nid).map(|n| (nid, n.kind)))
    {
        let direct = module.node_inputs(nid).unwrap_or(&[]).contains(&val);
        let in_else = matches!(kind, NodeKind::ElseHandle { body, .. }
        if module.regions.get(body).is_some_and(|r| {
            r.nodes
                .iter()
                .any(|&n| module.node_inputs(n).unwrap_or(&[]).contains(&val))
        }));
        if direct || in_else {
            if found.is_some() {
                return None;
            }
            found = Some(nid);
        }
    }
    found
}

fn match_pure_unary_lambda(
    module: &ZirModule,
    lam_val: ValueId,
    pure_funcs: &[bool],
) -> Option<RegionId> {
    let Some(ValueOrigin::NodeOutput { node, index: 0 }) =
        module.values.get(lam_val).map(|d| d.origin)
    else {
        return None;
    };
    let Some(NodeKind::Lambda {
        body,
        param_count: 1,
        result_count: 1,
    }) = module.nodes.get(node).map(|n| n.kind)
    else {
        return None;
    };
    module
        .regions
        .get(body)
        .is_some_and(|reg| {
            reg.params.len() == 1
                && reg.results.len() == 1
                && subtree_is_pure_no_load_param(module, body, pure_funcs)
        })
        .then_some(body)
}

fn is_identity_unary_lambda(module: &ZirModule, lam_val: ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, index: 0 }) =
        module.values.get(lam_val).map(|d| d.origin)
    else {
        return false;
    };
    let Some(NodeKind::Lambda {
        body,
        param_count: 1,
        result_count: 1,
    }) = module.nodes.get(node).map(|n| n.kind)
    else {
        return false;
    };
    module.regions.get(body).is_some_and(|r| {
        r.params.len() == 1
            && r.results.len() == 1
            && r.results[0] == r.params[0]
            && r.nodes.is_empty()
    })
}

fn match_else_parfold(
    module: &ZirModule,
    else_nid: NodeId,
    body: RegionId,
    arms: IdSpan,
    cur: ValueId,
    stages: Vec<ChainStage>,
    dead_nodes: FastHashSet<NodeId>,
) -> Option<ParFoldChain> {
    let (handler, breg) = module
        .else_arms(arms)
        .filter(|a| a.len() == 1)
        .map(|a| a[0].handler)
        .zip(module.regions.get(body))?;
    let mut pf_flags_val = None;
    let mut pf_out = None;
    for (&nid, kind) in breg
        .nodes
        .iter()
        .filter_map(|nid| module.nodes.get(*nid).map(|n| (nid, n.kind)))
    {
        match kind {
            NodeKind::Const(_) | NodeKind::Return => {}
            NodeKind::Prim(PrimOp::ParFold) => {
                let ins = module.node_inputs(nid).unwrap_or(&[]);
                if pf_flags_val.is_some() || ins.len() != 2 || ins[0] != cur {
                    return None;
                }
                pf_flags_val = Some(ins[1]);
                pf_out = module.node_outputs(nid).and_then(|o| o.first().copied());
            }
            _ => return None,
        }
    }
    if breg.results.len() != 1 || Some(breg.results[0]) != pf_out {
        return None;
    }
    let flags = pf_flags_val
        .and_then(|v| const_i64_of(module, v))
        .and_then(ParFoldFlags::decode)?;
    let empty_const = extract_const_only_region(module, handler)?;
    let elem_ty = infer_exact_elem_ty(module, cur, flags)?;
    validate_and_build_chain(
        elem_ty,
        flags.op,
        empty_const,
        module
            .node_outputs(else_nid)
            .and_then(|o| o.first().copied())?,
        stages,
        dead_nodes,
    )
}

fn match_bare_parfold(
    module: &ZirModule,
    pf_nid: NodeId,
    cur: ValueId,
    flags_val: ValueId,
    stages: Vec<ChainStage>,
    dead_nodes: FastHashSet<NodeId>,
) -> Option<ParFoldChain> {
    let flags = const_i64_of(module, flags_val).and_then(ParFoldFlags::decode)?;
    if flags.empty_returns_atom {
        return None;
    }
    let elem_ty = infer_exact_elem_ty(module, cur, flags)?;
    let empty_const = match (&elem_ty, flags.op) {
        (ZirType::Int, pf_op::ADD | pf_op::BIT_OR | pf_op::BIT_XOR) => ConstVal::Int(Int::from(0)),
        (ZirType::Int, pf_op::MUL) => ConstVal::Int(Int::from(1)),
        (ZirType::Int, pf_op::BIT_AND) => ConstVal::Int(Int::from(-1)),
        (ZirType::Bool, pf_op::AND) => ConstVal::Bool(true),
        (ZirType::Bool, pf_op::OR) => ConstVal::Bool(false),
        _ => return None,
    };
    validate_and_build_chain(
        elem_ty,
        flags.op,
        empty_const,
        module
            .node_outputs(pf_nid)
            .and_then(|o| o.first().copied())?,
        stages,
        dead_nodes,
    )
}

fn extract_const_only_region(module: &ZirModule, rid: RegionId) -> Option<ConstVal> {
    let rv = module
        .regions
        .get(rid)
        .filter(|r| r.results.len() == 1)
        .map(|r| r.results[0])?;
    let Some(ValueOrigin::NodeOutput { node, index: 0 }) = module.values.get(rv).map(|d| d.origin)
    else {
        return None;
    };
    let Some(NodeKind::Const(cid)) = module.nodes.get(node).map(|n| n.kind) else {
        return None;
    };
    module.const_val(cid).cloned()
}

fn infer_exact_elem_ty(module: &ZirModule, coll: ValueId, flags: ParFoldFlags) -> Option<ZirType> {
    let from_fact = match module.edge_fact(coll).map(|f| &f.ty) {
        Some(ZirType::Array(inner)) => Some((**inner).clone()),
        Some(ZirType::Map(_, inner)) => Some((**inner).clone()),
        _ => None,
    };
    match (flags.carrier, from_fact) {
        (pf_carrier::INT, _) | (pf_carrier::AUTO, Some(ZirType::Int)) => Some(ZirType::Int),
        (pf_carrier::BOOL, _) | (pf_carrier::AUTO, Some(ZirType::Bool)) => Some(ZirType::Bool),
        _ => None,
    }
}

fn validate_and_build_chain(
    elem_ty: ZirType,
    op: u8,
    empty_const: ConstVal,
    terminal_out: ValueId,
    stages: Vec<ChainStage>,
    dead_nodes: FastHashSet<NodeId>,
) -> Option<ParFoldChain> {
    let (ok, is_strict_identity) = match (&elem_ty, op, &empty_const) {
        (ZirType::Int, pf_op::ADD, ConstVal::Int(v)) => (true, *v == Int::from(0)),
        (ZirType::Int, pf_op::MUL, ConstVal::Int(v)) => (true, *v == Int::from(1)),
        (ZirType::Int, pf_op::BIT_OR | pf_op::BIT_XOR, ConstVal::Int(v)) => {
            (true, *v == Int::from(0))
        }
        (ZirType::Int, pf_op::BIT_AND, ConstVal::Int(v)) => (true, *v == Int::from(-1)),
        (ZirType::Int, pf_op::MIN | pf_op::MAX, ConstVal::Int(_)) => (true, false),
        (ZirType::Bool, pf_op::AND, ConstVal::Bool(b)) => (true, *b),
        (ZirType::Bool, pf_op::OR, ConstVal::Bool(b)) => (true, !*b),
        _ => (false, false),
    };
    ok.then_some(ParFoldChain {
        stages,
        op,
        elem_ty,
        empty_const,
        needs_seen: !is_strict_identity,
        terminal_out,
        dead_nodes,
    })
}

fn parfold_failure_order_safe(
    module: &ZirModule,
    prod_body: RegionId,
    stages: &[ChainStage],
) -> bool {
    let fallible = usize::from(subtree_may_fail(module, prod_body, None, None))
        + stages
            .iter()
            .filter(|s| {
                let r = match *s {
                    ChainStage::Filter(r) | ChainStage::Map(r) => r,
                };
                subtree_may_fail(module, *r, None, None)
            })
            .count();
    fallible <= 1
}

/// Conservatively returns `true` when any live node in `root`'s region subtree
/// (excluding `ignore_nodes`, such as consumer `mid[j]` reads eliminated by
/// hoisting) may emit a runtime failure atom or trap.
pub(super) fn subtree_may_fail(
    module: &ZirModule,
    root: RegionId,
    ignore_nodes: Option<&FastHashSet<NodeId>>,
    live_root_nodes: Option<&FastHashSet<NodeId>>,
) -> bool {
    let mut stack = vec![(root, live_root_nodes)];
    while let Some((rid, live_filter)) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            if live_filter.is_some_and(|s| !s.contains(&nid))
                || ignore_nodes.is_some_and(|s| s.contains(&nid))
            {
                continue;
            }
            match module.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return) => {}
                Some(NodeKind::Gamma { branches }) => {
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        stack.push((br, None));
                    }
                }
                Some(NodeKind::Theta { body } | NodeKind::Lambda { body, .. }) => {
                    stack.push((body, None));
                }
                Some(NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                }) => {
                    stack.push((body, None));
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push((arm.handler, None));
                    }
                    if let Some(def) = default_arm {
                        stack.push((def, None));
                    }
                }
                Some(NodeKind::Prim(PrimOp::Div | PrimOp::Mod))
                    if module
                        .node_inputs(nid)
                        .and_then(|ins| ins.get(1).copied())
                        .and_then(|rhs| const_i64_of(module, rhs))
                        .is_some_and(|d| d > 0) => {}
                Some(kind) if crate::hoist::is_fallible_kind(kind) => return true,
                Some(_) => {}
                None => return true,
            }
        }
    }
    false
}
