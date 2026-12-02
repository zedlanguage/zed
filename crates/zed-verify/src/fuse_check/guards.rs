//! Independent purity, totality, failure-atom, and region fuse-safety guards.

use zed_hash::FxHashSet;
use zed_intern::SymId;
use zed_zir::{
    ApplyTarget, ConstVal, NodeId, NodeKind, PrimOp, Purity, Region, RegionId, ValueId, ZirModule,
    ZirType,
};

use super::FuseCheckError;
use super::index::{VerifyIndex, collect_child_regions, gamma_brs, node_ins, node_outs};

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
    let mut regions = Vec::new();
    check_node_purity(module, idx, nid, &mut regions)
        && drain_pure_regions(module, idx, &mut regions)
}

pub(crate) fn is_pure_total_region(module: &ZirModule, idx: &VerifyIndex, root: RegionId) -> bool {
    let mut regions = vec![root];
    drain_pure_regions(module, idx, &mut regions)
}

pub(crate) fn is_pure_total_lambda_val(
    module: &ZirModule,
    idx: &VerifyIndex,
    val: ValueId,
) -> bool {
    lambda_body_of(module, idx, val).is_some_and(|body| region_cannot_fail(module, idx, body))
}

pub(crate) fn region_cannot_fail(module: &ZirModule, idx: &VerifyIndex, root: RegionId) -> bool {
    is_pure_total_region(module, idx, root)
        && module.regions.get(root).is_some_and(|reg| {
            reg.results.iter().all(|&v| {
                static_failure_atom(module, idx, v).is_none()
                    && module
                        .edge_fact(v)
                        .is_some_and(|f| !type_admits_atom(&f.ty))
            })
        })
}

fn drain_pure_regions(module: &ZirModule, idx: &VerifyIndex, stack: &mut Vec<RegionId>) -> bool {
    while let Some(rid) = stack.pop() {
        let ok = module.regions.get(rid).is_some_and(|reg| {
            reg.nodes
                .iter()
                .all(|&nid| check_node_purity(module, idx, nid, stack))
        });
        if !ok {
            return false;
        }
    }
    true
}

fn check_node_purity(
    module: &ZirModule,
    idx: &VerifyIndex,
    nid: NodeId,
    child_regions: &mut Vec<RegionId>,
) -> bool {
    let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    if matches!(kind, NodeKind::Return) {
        return true;
    }
    if !node_outs(module, nid).iter().all(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Pure)
    }) {
        return false;
    }
    match kind {
        NodeKind::Return | NodeKind::Const(_) | NodeKind::LoadParam { .. } => true,
        NodeKind::Lambda { body, .. } => {
            child_regions.push(body);
            true
        }
        NodeKind::Gamma { branches } => {
            child_regions.extend_from_slice(gamma_brs(module, branches));
            true
        }
        NodeKind::ElseHandle { .. } => {
            collect_child_regions(module, nid, child_regions);
            true
        }
        NodeKind::Prim(op) => is_pure_total_prim(module, idx, nid, op),
        NodeKind::Apply { .. } | NodeKind::Theta { .. } | NodeKind::PortCall { .. } => false,
    }
}

fn is_always_total_prim(op: PrimOp) -> bool {
    use PrimOp as P;
    matches!(
        op,
        P::Add
            | P::Sub
            | P::Mul
            | P::Neg
            | P::Abs
            | P::Eq
            | P::Ne
            | P::Lt
            | P::Le
            | P::Gt
            | P::Ge
            | P::And
            | P::Or
            | P::Not
            | P::Xor
            | P::BitAnd
            | P::BitOr
            | P::BitXor
            | P::BitNot
            | P::TupleMake
            | P::TupleGet(_)
            | P::RecordMake
            | P::RecordGet(_)
            | P::RecordWith(_)
            | P::AtomWrap(_)
            | P::AtomTag
            | P::AtomPayload
            | P::AtomIs(_)
            | P::IsAnyAtom
            | P::ArrayMake
            | P::ArrayLen
            | P::ArrayPush
            | P::ArrayConcat
            | P::MapMake
            | P::MapSet
            | P::MapRemove
            | P::MapLen
            | P::MapContains
            | P::MapKeys
            | P::MapValues
            | P::MapImage
            | P::SetMake
            | P::SetInsert
            | P::SetRemove
            | P::SetContains
            | P::SetLen
            | P::SetUnion
            | P::SetInter
            | P::SetDiff
            | P::BytesLen
            | P::BytesConcat
            | P::RangeMake { .. }
            | P::RangeMakeOpen
            | P::RangeLen
            | P::RangeContains
            | P::SeqMake
            | P::SeqConcat
            | P::SeqOrderedValues
    )
}

fn is_pure_total_prim(module: &ZirModule, idx: &VerifyIndex, nid: NodeId, op: PrimOp) -> bool {
    if is_always_total_prim(op) {
        return true;
    }
    let inputs = node_ins(module, nid);
    match op {
        PrimOp::Div | PrimOp::Mod => inputs
            .get(1)
            .is_some_and(|&d| proved_nonzero_int(module, idx, d)),
        PrimOp::Reindex | PrimOp::Group | PrimOp::Discard | PrimOp::Classes => {
            idx.remap_of(module, nid)
                .is_some_and(|info| !info.may_collide)
                && inputs
                    .iter()
                    .skip(1)
                    .all(|&f| is_pure_total_lambda_val(module, idx, f))
        }
        PrimOp::Join3 => inputs
            .get(2)
            .and_then(|&fv| const_i64_val(module, idx, fv))
            .is_some_and(|raw| {
                let lp = (raw & 3) as u8;
                let bp = ((raw >> 2) & 3) as u8;
                let rp = ((raw >> 4) & 3) as u8;
                lp != 2 && bp != 2 && rp != 2 && (raw & 1024) == 0
            }),
        PrimOp::SeqSort => inputs
            .get(2)
            .is_none_or(|&kf| is_pure_total_lambda_val(module, idx, kf)),
        _ => false,
    }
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

fn single_node_impure(module: &ZirModule, nid: NodeId, child_regions: &mut Vec<RegionId>) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return true;
    };
    if matches!(node.kind, NodeKind::PortCall { .. }) {
        return true;
    }
    if node_outs(module, nid).iter().any(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity != Purity::Pure)
    }) {
        return true;
    }
    collect_child_regions(module, nid, child_regions);
    false
}

/// Independently verifies that `root` (and all nested child regions) is pure,
/// port-free, and failure-safe for Weld fusion.
pub(crate) fn check_region_fuse_safe(
    module: &ZirModule,
    idx: &VerifyIndex,
    root: RegionId,
    allowed_prims: &[NodeId],
    allowed_else: &[NodeId],
    allow_inner_theta: Option<RegionId>,
    step_idx: usize,
) -> Result<(), FuseCheckError> {
    let allowed_prims: FxHashSet<NodeId> = allowed_prims.iter().copied().collect();
    let allowed_else: FxHashSet<NodeId> = allowed_else.iter().copied().collect();
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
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

fn apply_is_fuse_safe(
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
            .and_then(|callee| lambda_body_of(module, idx, callee))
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
