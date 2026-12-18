//! Independent purity, totality, failure-atom, and region fuse-safety guards.

use zed_ds::Id;
use zed_hash::FxHashSet;
use zed_intern::SymId;
use zed_zir::{
    ApplyTarget, ConstVal, NodeId, NodeKind, PrimOp, Purity, Region, RegionId, ValueId, ZirModule,
    ZirType,
};

use super::FuseCheckError;
use super::index::{VerifyIndex, collect_child_regions, gamma_brs, node_ins, node_outs};
use super::purity_cache::node_pure_total_with_tables;

/// Iteratively returns `true` iff `ty` may hold a failure atom.
pub(crate) fn type_admits_atom(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Unknown | ZirType::Atom(_) => return true,
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
    false
}

/// Returns the static atom symbol if `vid` is produced by `Const(Atom)` or `AtomWrap`.
pub(crate) fn static_failure_atom(
    module: &ZirModule,
    idx: &VerifyIndex,
    vid: ValueId,
) -> Option<SymId> {
    let prod = idx.producer(vid)?;
    match module.nodes.get(prod)?.kind {
        NodeKind::Const(cid) => match module.const_val(cid)? {
            ConstVal::Atom(sym) => Some(*sym),
            _ => None,
        },
        NodeKind::Prim(PrimOp::AtomWrap(sym)) => Some(sym),
        _ => None,
    }
}

/// Returns `true` iff `vid` is statically proved `>= 1` (moved helpers live in `guards_algebra`).
pub(crate) use super::guards_algebra::{const_i64_val, proved_nonzero_int, proved_positive_int};

pub(crate) fn lambda_body_of(
    module: &ZirModule,
    idx: &VerifyIndex,
    val: ValueId,
) -> Option<RegionId> {
    match module.nodes.get(idx.producer(val)?)?.kind {
        NodeKind::Lambda { body, .. } => Some(body),
        _ => None,
    }
}

pub(crate) fn lambda_arity(
    module: &ZirModule,
    idx: &VerifyIndex,
    val: ValueId,
) -> Option<(usize, usize)> {
    match module.nodes.get(idx.producer(val)?)?.kind {
        NodeKind::Lambda {
            param_count,
            result_count,
            ..
        } => Some((param_count as usize, result_count as usize)),
        _ => None,
    }
}

pub(crate) fn value_non_atom_pure(module: &ZirModule, idx: &VerifyIndex, v: ValueId) -> bool {
    static_failure_atom(module, idx, v).is_none()
        && module
            .edge_fact(v)
            .is_some_and(|f| !type_admits_atom(&f.ty))
        && idx
            .producer(v)
            .is_none_or(|p| is_pure_total_node(module, idx, p))
}

pub(crate) fn is_pure_total_node(module: &ZirModule, idx: &VerifyIndex, nid: NodeId) -> bool {
    node_pure_total_with_tables(
        module,
        idx,
        nid,
        &idx.purity.region_pure_total,
        &idx.purity.region_cannot_fail,
    )
}

pub(crate) fn is_pure_total_lambda_val(
    module: &ZirModule,
    idx: &VerifyIndex,
    val: ValueId,
) -> bool {
    lambda_body_of(module, idx, val).is_some_and(|body| region_cannot_fail(module, idx, body))
}

pub(crate) fn region_cannot_fail(_module: &ZirModule, idx: &VerifyIndex, root: RegionId) -> bool {
    idx.purity
        .region_cannot_fail
        .get(root.index())
        .copied()
        .unwrap_or(false)
}

/// Iteratively returns the first `PortCall` or non-`Pure` node inside `root_nid`.
pub(crate) fn first_impure_node(module: &ZirModule, root_nid: NodeId) -> Option<NodeId> {
    let mut regions = Vec::new();
    if single_node_impure(module, root_nid, &mut regions) {
        return Some(root_nid);
    }
    while let Some(rid) = regions.pop() {
        let reg = module.regions.get(rid)?;
        for &nid in &reg.nodes {
            if single_node_impure(module, nid, &mut regions) {
                return Some(nid);
            }
        }
    }
    None
}

/// Returns `true` iff `nid` itself (without recursing into child regions) is a
/// `PortCall` or produces a non-`Purity::Pure` edge (`O(|outputs|)`).
pub(crate) fn is_node_directly_impure(module: &ZirModule, nid: NodeId) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return true;
    };
    matches!(node.kind, NodeKind::PortCall { .. })
        || node_outs(module, nid).iter().any(|&v| {
            module
                .edge_fact(v)
                .is_some_and(|f| f.purity != Purity::Pure)
        })
}

fn single_node_impure(module: &ZirModule, nid: NodeId, child_regions: &mut Vec<RegionId>) -> bool {
    if is_node_directly_impure(module, nid) {
        return true;
    }
    collect_child_regions(module, nid, child_regions);
    false
}

/// Independently verifies that `root` (and all nested child regions) is pure,
/// port-free, and failure-safe for Weld fusion, using `O(1)` memoized answers
/// on every child region free of whitelisted structural nodes.
pub(crate) fn check_region_fuse_safe(
    module: &ZirModule,
    idx: &VerifyIndex,
    root: RegionId,
    allowed_prims: &[NodeId],
    allowed_else: &[NodeId],
    allow_inner_theta: Option<RegionId>,
    step_idx: usize,
) -> Result<(), FuseCheckError> {
    let mut dirty_regions = FxHashSet::default();
    let mut mark_ancestors = |mut rid: RegionId| {
        while dirty_regions.insert(rid) {
            if rid == root {
                break;
            }
            let Some(p) = idx.region_parent.get(rid.index()).copied().flatten() else {
                break;
            };
            rid = p;
        }
    };
    for &nid in allowed_prims.iter().chain(allowed_else.iter()) {
        if let Some(r) = module.nodes.get(nid).map(|n| n.region) {
            mark_ancestors(r);
        }
    }
    if let Some(tb) = allow_inner_theta {
        mark_ancestors(tb);
    }
    let allowed_prims: FxHashSet<NodeId> = allowed_prims.iter().copied().collect();
    let allowed_else: FxHashSet<NodeId> = allowed_else.iter().copied().collect();
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        if !dirty_regions.contains(&rid)
            && idx
                .purity
                .region_plain_fuse_safe
                .get(rid.index())
                .copied()
                .unwrap_or(false)
        {
            continue;
        }
        let Some(reg) = module.regions.get(rid) else {
            return Err(FuseCheckError::ReplayMismatch {
                step: step_idx,
                reason: "missing region during fuse-safety check",
            });
        };
        for &nid in &reg.nodes {
            check_node_fuse_safe(
                module,
                idx,
                nid,
                &allowed_prims,
                &allowed_else,
                allow_inner_theta,
                step_idx,
                &mut stack,
            )?;
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "node fuse-safety check needs module, index, whitelists, step index, and worklist"
)]
fn check_node_fuse_safe(
    module: &ZirModule,
    idx: &VerifyIndex,
    nid: NodeId,
    allowed_prims: &FxHashSet<NodeId>,
    allowed_else: &FxHashSet<NodeId>,
    allow_inner_theta: Option<RegionId>,
    step_idx: usize,
    child_stack: &mut Vec<RegionId>,
) -> Result<(), FuseCheckError> {
    let Some(node) = module.nodes.get(nid) else {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "missing node during fuse-safety check",
        });
    };
    let is_special = allowed_prims.contains(&nid);
    let is_else = allowed_else.contains(&nid);
    for &out_v in node_outs(module, nid) {
        let Some(fact) = module.edge_fact(out_v) else {
            return Err(FuseCheckError::ReplayMismatch {
                step: step_idx,
                reason: "missing edge fact in fused region",
            });
        };
        if !is_special
            && (static_failure_atom(module, idx, out_v).is_some() || type_admits_atom(&fact.ty))
        {
            return Err(FuseCheckError::ReplayMismatch {
                step: step_idx,
                reason: "fused loop body emits unhandled failure atom",
            });
        }
    }
    match node.kind {
        NodeKind::Return | NodeKind::Const(_) | NodeKind::LoadParam { .. } => Ok(()),
        NodeKind::Lambda { body, .. } => {
            child_stack.push(body);
            Ok(())
        }
        NodeKind::Theta { body } if allow_inner_theta == Some(body) => {
            child_stack.push(body);
            Ok(())
        }
        NodeKind::Gamma { branches } => {
            child_stack.extend_from_slice(gamma_brs(module, branches));
            Ok(())
        }
        NodeKind::ElseHandle { .. } if is_else => {
            collect_child_regions(module, nid, child_stack);
            Ok(())
        }
        NodeKind::ElseHandle { .. } => Err(FuseCheckError::MissingNotFoundHandler { node: nid }),
        NodeKind::Apply { target } if apply_is_fuse_safe(module, idx, nid, target) => Ok(()),
        NodeKind::Prim(_) if is_special || is_pure_total_node(module, idx, nid) => Ok(()),
        _ => Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "non-total or unsupported node inside fused loop body",
        }),
    }
}

pub(crate) fn apply_is_fuse_safe(
    module: &ZirModule,
    idx: &VerifyIndex,
    nid: NodeId,
    target: ApplyTarget,
) -> bool {
    match target {
        ApplyTarget::Direct(fid) => module
            .funcs
            .get(fid)
            .is_some_and(|f| region_cannot_fail(module, idx, f.body)),
        ApplyTarget::Indirect => node_ins(module, nid)
            .first()
            .copied()
            .and_then(|callee| super::analyze_high::callee_lambda_body_of(module, idx, callee))
            .is_some_and(|body| region_cannot_fail(module, idx, body)),
    }
}

pub(crate) fn resolve_region_param_alias(
    module: &ZirModule,
    idx: &VerifyIndex,
    reg_id: RegionId,
    reg: &Region,
    v: ValueId,
) -> ValueId {
    if let Some(p) = idx.producer(v)
        && let Some(node) = module.nodes.get(p)
        && node.region == reg_id
        && let NodeKind::LoadParam { index } = node.kind
        && let Some(&param_v) = reg.params.get(index as usize)
    {
        return param_v;
    }
    v
}
