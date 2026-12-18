//! High-ZIR morphism and scan combinator analyzer (`Reindex`, `Discard`,
//! `Group`, `PrefixScan`) backing [`super::analyze`].

use zed_intern::SymId;
use zed_verify::BuilderKind;
use zed_zir::coll_part_win_mode::{WHERE_MAP_1, WHERE_MAP_2};
use zed_zir::{
    ApplyTarget, EdgeFact, NodeId, NodeKind, NodeRemapInfo, PrimOp, Purity, RegionId, ValueId,
    ValueOrigin, ZirModule, ZirRemapOp, ZirType,
};

use crate::laws::guards::{
    is_pure_total_lambda_val, lambda_arity, lambda_body_of, static_failure_atom,
    value_non_atom_pure,
};
use crate::laws::index::ModuleIndex;

use super::FuseConfig;
use super::analyze::{HighNode, HighOp};
use super::analyze_loop::{gamma_brs, node_ins, node_outs};
use super::guards::{
    apply_is_fuse_safe, const_i64_val, fuse_region_cannot_fail, prefix_scan_sound_to_sequentialize,
    prim_is_fuse_safe,
};

pub(crate) fn try_analyze_high_node(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &FuseConfig,
    rid: RegionId,
    nid: NodeId,
) -> Option<HighNode> {
    let Some(NodeKind::Prim(op)) = module.nodes.get(nid).map(|n| n.kind) else {
        return None;
    };
    let ins = node_ins(module, nid);
    let outs = node_outs(module, nid);
    let &[out_val] = outs else {
        return None;
    };
    let out_fact = module.edge_fact(out_val).cloned().unwrap_or_default();
    let high_op = match op {
        PrimOp::Reindex => analyze_high_reindex(module, idx, nid, ins)?,
        PrimOp::Discard => analyze_high_discard(module, idx, nid, ins)?,
        PrimOp::Group => analyze_high_group(module, idx, nid, ins)?,
        PrimOp::PrefixScan => analyze_high_scan(module, idx, config, nid, ins, &out_fact)?,
        PrimOp::CollPartWin => analyze_high_where_map(module, idx, ins)?,
        _ => return None,
    };
    Some(HighNode {
        region: rid,
        node: nid,
        out_val,
        out_fact,
        op: high_op,
    })
}

fn analyze_high_reindex(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    ins: &[ValueId],
) -> Option<HighOp> {
    let info: NodeRemapInfo = idx.remap_of(module, nid)?.clone();
    if !info.is_fusible_logical_op() || ins.len() < 2 || ins.len() > 3 {
        return None;
    }
    if !lambda_pure_non_failing(module, idx, ins[1], 1) {
        return None;
    }
    if let Some(&vf) = ins.get(2)
        && !lambda_pure_non_failing(module, idx, vf, 1)
    {
        return None;
    }
    Some(HighOp::Reindex {
        src: ins[0],
        key_fn: ins[1],
        val_fn: ins.get(2).copied(),
        info,
    })
}

fn analyze_high_discard(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    ins: &[ValueId],
) -> Option<HighOp> {
    let info = idx.remap_of(module, nid)?;
    // Reject `top_down: true` recursive prefix-closed discards; only flat
    // element-wise `Discard { top_down: false }` lowers to a flat filter stage.
    if !info.is_fusible_logical_op()
        || !matches!(info.op, ZirRemapOp::Discard { top_down: false })
        || ins.len() != 2
    {
        return None;
    }
    let (arity, res_c) = lambda_arity(module, idx, ins[1])?;
    let body_is_bool = lambda_body_of(module, idx, ins[1])
        .and_then(|b| module.regions.get(b))
        .and_then(|r| r.results.first().copied())
        .and_then(|v| module.edge_fact(v))
        .is_some_and(|f| matches!(f.ty, ZirType::Bool));
    if res_c != 1
        || !(arity == 1 || arity == 2)
        || !lambda_pure_non_failing(module, idx, ins[1], arity)
        || !body_is_bool
    {
        return None;
    }
    Some(HighOp::Discard {
        src: ins[0],
        pred_fn: ins[1],
        pred_arity: arity,
    })
}

fn analyze_high_group(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    ins: &[ValueId],
) -> Option<HighOp> {
    let info = idx.remap_of(module, nid)?;
    if !info.is_fusible_logical_op() || ins.len() != 2 {
        return None;
    }
    let (arity, res_c) = lambda_arity(module, idx, ins[1])?;
    if res_c != 1
        || !(arity == 1 || arity == 2)
        || !lambda_pure_non_failing(module, idx, ins[1], arity)
    {
        return None;
    }
    Some(HighOp::Group {
        src: ins[0],
        key_fn: ins[1],
        key_arity: arity,
    })
}

fn analyze_high_scan(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &FuseConfig,
    nid: NodeId,
    ins: &[ValueId],
    out_fact: &EdgeFact,
) -> Option<HighOp> {
    // `PrimOp::PrefixScan` ALWAYS produces a sequence (`Array`); never silently
    // lower `Unknown`, `Map`, `Set`, or scalar output facts!
    if ins.len() != 4
        || !matches!(out_fact.ty, ZirType::Array(_))
        || !prefix_scan_sound_to_sequentialize(module, idx, nid, config)
        || !lambda_pure_non_failing(module, idx, ins[2], 2)
        || !value_non_atom_pure(module, idx, ins[3])
    {
        return None;
    }
    let flags = const_i64_val(module, idx, ins[1])?;
    Some(HighOp::PrefixScan {
        src: ins[0],
        step_fn: ins[2],
        init: ins[3],
        exclusive: (flags & 3) == 1,
    })
}

pub(crate) fn lambda_pure_non_failing(
    module: &ZirModule,
    idx: &ModuleIndex,
    lam: ValueId,
    expected_arity: usize,
) -> bool {
    lambda_arity(module, idx, lam) == Some((expected_arity, 1))
        && is_pure_total_lambda_val(module, idx, lam)
        && lambda_body_of(module, idx, lam).is_some_and(|b| fuse_region_cannot_fail(module, idx, b))
}

pub(crate) fn analyze_high_where_map(
    module: &ZirModule,
    idx: &ModuleIndex,
    ins: &[ValueId],
) -> Option<HighOp> {
    if ins.len() != 4 {
        return None;
    }
    let arity = match const_i64_val(module, idx, ins[0])? {
        WHERE_MAP_1 => 1,
        WHERE_MAP_2 => 2,
        _ => return None,
    };
    let skip_sym = static_failure_atom(module, idx, ins[3])?;
    if lambda_arity(module, idx, ins[2]) != Some((arity, 1))
        || !lambda_where_map_safe(module, idx, ins[2], skip_sym)
    {
        return None;
    }
    Some(HighOp::WhereMap {
        src: ins[1],
        map_fn: ins[2],
        map_arity: arity,
        skip_sym,
    })
}

pub(crate) fn type_admits_non_skip_atom(ty: &ZirType, skip_sym: SymId) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Unknown | ZirType::Atom(None) => return true,
            ZirType::Atom(Some(s)) if *s != skip_sym => return true,
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
    false
}

/// Resolves `callee` to a statically known pure lambda body: either a direct
/// `NodeKind::Lambda` or a `Direct` call to a pure single-lambda factory.
fn resolve_lambda_capture(module: &ZirModule, mut val: ValueId) -> ValueId {
    for _ in 0..4 {
        let Some(ValueOrigin::RegionParam { region, index }) =
            module.values.get(val).map(|vd| vd.origin)
        else {
            break;
        };
        let mut next = None;
        for (nid, node) in module.nodes.iter_enumerated() {
            if let NodeKind::Lambda {
                body, param_count, ..
            } = node.kind
                && body == region
            {
                let pc = param_count as usize;
                let idx = index as usize;
                if idx >= pc {
                    next = node_ins(module, nid).get(idx - pc).copied();
                }
                break;
            }
        }
        let Some(captured) = next else {
            break;
        };
        val = captured;
    }
    val
}

pub(crate) fn callee_lambda_body_of(
    module: &ZirModule,
    idx: &ModuleIndex,
    callee: ValueId,
) -> Option<RegionId> {
    let callee = resolve_lambda_capture(module, callee);
    if let Some(body) = lambda_body_of(module, idx, callee) {
        return Some(body);
    }
    let prod = idx.producer(callee)?;
    let NodeKind::Apply {
        target: ApplyTarget::Direct(fid),
    } = module.nodes.get(prod)?.kind
    else {
        return None;
    };
    let f = module.funcs.get(fid)?;
    let reg = module.regions.get(f.body)?;
    if reg.results.len() != 1 || !fuse_region_cannot_fail(module, idx, f.body) {
        return None;
    }
    let lam_nid = idx.producer(reg.results[0])?;
    let lam_node = module.nodes.get(lam_nid)?;
    if lam_node.region != f.body {
        return None;
    }
    match lam_node.kind {
        NodeKind::Lambda { body, .. } => Some(body),
        _ => None,
    }
}

pub(crate) fn lambda_where_map_safe(
    module: &ZirModule,
    idx: &ModuleIndex,
    lam: ValueId,
    skip_sym: SymId,
) -> bool {
    let Some(root) = lambda_body_of(module, idx, lam) else {
        return false;
    };
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            return false;
        };
        for &rv in &reg.results {
            let Some(fact) = module.edge_fact(rv) else {
                return false;
            };
            let is_gamma_out = idx.producer(rv).is_some_and(|p| {
                matches!(
                    module.nodes.get(p).map(|n| n.kind),
                    Some(NodeKind::Gamma { .. })
                )
            });
            if fact.purity != Purity::Pure
                || (!is_gamma_out && type_admits_non_skip_atom(&fact.ty, skip_sym))
                || static_failure_atom(module, idx, rv).is_some_and(|s| s != skip_sym)
            {
                return false;
            }
        }
        for &nid in &reg.nodes {
            if !where_map_node_safe(module, idx, nid, skip_sym, &mut stack) {
                return false;
            }
        }
    }
    true
}

fn where_map_node_safe(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    skip_sym: SymId,
    stack: &mut Vec<RegionId>,
) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return false;
    };
    let is_gamma = matches!(node.kind, NodeKind::Gamma { .. });
    for &ov in node_outs(module, nid) {
        let Some(fact) = module.edge_fact(ov) else {
            return false;
        };
        if fact.purity != Purity::Pure
            || (!is_gamma && type_admits_non_skip_atom(&fact.ty, skip_sym))
            || static_failure_atom(module, idx, ov).is_some_and(|s| s != skip_sym)
        {
            return false;
        }
    }
    match node.kind {
        NodeKind::Return | NodeKind::Const(_) | NodeKind::LoadParam { .. } => true,
        NodeKind::Lambda { body, .. } => {
            stack.push(body);
            true
        }
        NodeKind::Gamma { branches } => {
            stack.extend_from_slice(gamma_brs(module, branches));
            true
        }
        NodeKind::Apply { target } => apply_is_fuse_safe(module, idx, nid, target),
        NodeKind::Prim(op) => prim_is_fuse_safe(module, idx, nid, op),
        _ => false,
    }
}

impl HighOp {
    pub(crate) const fn consumer_builder_kind(&self) -> Option<BuilderKind> {
        match self {
            Self::Reindex { .. } | Self::Discard { .. } => Some(BuilderKind::Appender),
            Self::PrefixScan { .. } => Some(BuilderKind::Merger),
            Self::Group { .. } => Some(BuilderKind::GroupMerger),
            Self::WhereMap { .. } => None,
        }
    }

    pub(crate) const fn src(&self) -> ValueId {
        match self {
            Self::Reindex { src, .. }
            | Self::Discard { src, .. }
            | Self::WhereMap { src, .. }
            | Self::Group { src, .. }
            | Self::PrefixScan { src, .. } => *src,
        }
    }
}
