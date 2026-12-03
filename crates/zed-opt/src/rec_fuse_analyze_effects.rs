//! Strictly `O(V + E)` iterative effect classification, transitive callee purity,
//! strict failure-atom forcing, and intervening caller-node order helpers for
//! `zed-opt::rec_fuse`.

use std::collections::BTreeSet;

use zed_ds::Id;
use zed_zir::rc_liveness::ModuleLiveness;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType,
};

use super::analyze::{OptEffect, collect_children, topo_nodes};

fn type_has_state(root: &ZirType) -> bool {
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::State(_) => return true,
            ZirType::Tuple(ts) | ZirType::Union(ts) => stack.extend(ts.iter()),
            ZirType::Record(fs) => stack.extend(fs.iter().map(|(_, t)| t)),
            ZirType::Array(i) | ZirType::Set(i) | ZirType::Range(i) => stack.push(i),
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Function { params, results } => {
                stack.extend(params.iter());
                stack.extend(results.iter());
            }
            _ => {}
        }
    }
    false
}

/// Precomputes in strictly `O(V + E)` time whether each function directly or
/// transitively performs an impure operation (`State`, `PortCall`, `Return`,
/// or `Apply::Indirect`).
pub(crate) fn compute_func_impure_mask(module: &ZirModule) -> Vec<bool> {
    let fcount = module.funcs.len();
    let mut impure = vec![false; fcount];
    let mut rev_callers: Vec<Vec<usize>> = vec![Vec::new(); fcount];
    let mut stack = Vec::new();
    let mut child_buf = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        let fi = fid.index();
        stack.clear();
        stack.push(func.body);
        while let Some(rid) = stack.pop() {
            let reg = &module.regions.as_slice()[rid.index()];
            if reg.params.iter().any(|&pv| {
                module
                    .edge_fact(pv)
                    .is_some_and(|ef| type_has_state(&ef.ty))
            }) {
                impure[fi] = true;
            }
            for &nid in &reg.nodes {
                let kind = module.nodes.as_slice()[nid.index()].kind;
                match kind {
                    NodeKind::Return
                    | NodeKind::PortCall { .. }
                    | NodeKind::Apply {
                        target: ApplyTarget::Indirect,
                    } => impure[fi] = true,
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(c),
                    } if c != fid => rev_callers[c.index()].push(fi),
                    _ => {}
                }
                child_buf.clear();
                collect_children(module, kind, &mut child_buf);
                stack.extend_from_slice(&child_buf);
            }
        }
    }
    let mut queue: Vec<usize> = (0..fcount).filter(|&i| impure[i]).collect();
    while let Some(callee) = queue.pop() {
        for &caller in &rev_callers[callee] {
            if !impure[caller] {
                impure[caller] = true;
                queue.push(caller);
            }
        }
    }
    impure
}

pub(crate) fn node_effect(
    module: &ZirModule,
    func_impure: &[bool],
    nid: NodeId,
    allowed_self: Option<FuncId>,
    exempt_atoms: &[NodeId],
) -> OptEffect {
    match module.nodes.as_slice()[nid.index()].kind {
        NodeKind::Const(cid) => match module.consts.as_slice()[cid.index()] {
            ConstVal::Atom(_) if !exempt_atoms.contains(&nid) => OptEffect::MayFailPure,
            _ => OptEffect::TotalPure,
        },
        NodeKind::LoadParam { .. }
        | NodeKind::Lambda { .. }
        | NodeKind::Gamma { .. }
        | NodeKind::Theta { .. }
        | NodeKind::ElseHandle { .. } => OptEffect::TotalPure,
        NodeKind::Apply {
            target: ApplyTarget::Direct(c),
        } => {
            if allowed_self == Some(c) {
                OptEffect::TotalPure
            } else if func_impure.get(c.index()).copied().unwrap_or(true) {
                OptEffect::Impure
            } else {
                OptEffect::MayFailPure
            }
        }
        NodeKind::Prim(op) => prim_effect(op),
        NodeKind::Return
        | NodeKind::PortCall { .. }
        | NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => OptEffect::Impure,
    }
}

const fn prim_effect(op: PrimOp) -> OptEffect {
    match op {
        PrimOp::Add
        | PrimOp::Sub
        | PrimOp::Mul
        | PrimOp::Neg
        | PrimOp::Abs
        | PrimOp::Eq
        | PrimOp::Ne
        | PrimOp::Lt
        | PrimOp::Le
        | PrimOp::Gt
        | PrimOp::Ge
        | PrimOp::And
        | PrimOp::Or
        | PrimOp::Not
        | PrimOp::Xor
        | PrimOp::BitAnd
        | PrimOp::BitOr
        | PrimOp::BitXor
        | PrimOp::BitNot
        | PrimOp::TupleMake
        | PrimOp::TupleGet(_)
        | PrimOp::ArrayMake
        | PrimOp::ArrayLen
        | PrimOp::ArrayPush
        | PrimOp::AtomTag
        | PrimOp::AtomPayload
        | PrimOp::AtomIs(_)
        | PrimOp::IsAnyAtom
        | PrimOp::RecordMake
        | PrimOp::MapMake
        | PrimOp::MapLen
        | PrimOp::MapContains
        | PrimOp::MapKeys
        | PrimOp::MapValues
        | PrimOp::SetMake
        | PrimOp::SetLen => OptEffect::TotalPure,
        _ => OptEffect::MayFailPure,
    }
}

pub(crate) fn region_effect(
    module: &ZirModule,
    func_impure: &[bool],
    root: RegionId,
    allowed_self: Option<FuncId>,
    exempt_atoms: &[NodeId],
) -> OptEffect {
    regions_stack_effect(
        module,
        func_impure,
        vec![root],
        allowed_self,
        exempt_atoms,
        OptEffect::TotalPure,
    )
}

pub(crate) fn node_subtree_effect(
    module: &ZirModule,
    func_impure: &[bool],
    nid: NodeId,
    allowed_self: Option<FuncId>,
    exempt_atoms: &[NodeId],
) -> OptEffect {
    let eff = node_effect(module, func_impure, nid, allowed_self, exempt_atoms);
    if eff == OptEffect::Impure {
        return OptEffect::Impure;
    }
    let mut stack = Vec::new();
    collect_children(
        module,
        module.nodes.as_slice()[nid.index()].kind,
        &mut stack,
    );
    regions_stack_effect(module, func_impure, stack, allowed_self, exempt_atoms, eff)
}

fn regions_stack_effect(
    module: &ZirModule,
    func_impure: &[bool],
    mut stack: Vec<RegionId>,
    allowed_self: Option<FuncId>,
    exempt_atoms: &[NodeId],
    mut worst: OptEffect,
) -> OptEffect {
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        let reg = &module.regions.as_slice()[rid.index()];
        if reg.params.iter().any(|&pv| {
            module
                .edge_fact(pv)
                .is_some_and(|ef| type_has_state(&ef.ty))
        }) {
            return OptEffect::Impure;
        }
        for &nid in &reg.nodes {
            let eff = node_effect(module, func_impure, nid, allowed_self, exempt_atoms);
            if eff == OptEffect::Impure {
                return OptEffect::Impure;
            }
            worst = worst.max(eff);
            child_buf.clear();
            collect_children(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            stack.extend_from_slice(&child_buf);
        }
    }
    worst
}

/// Returns `true` iff `src_val` is unconditionally forced in strict atom-bubbling
/// top-level primitive position reaching `target_val` within `region`.
pub(crate) fn is_strictly_forced_in_region(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    region: RegionId,
    src_val: ValueId,
    target_val: ValueId,
) -> bool {
    if src_val == target_val {
        return true;
    }
    let mut forced = BTreeSet::new();
    forced.insert(src_val);
    for &nid in topo_nodes(liveness, region) {
        if let NodeKind::Prim(op) = module.nodes.as_slice()[nid.index()].kind
            && prim_strictly_bubbles_atoms(op)
            && module
                .node_inputs(nid)
                .unwrap_or(&[])
                .iter()
                .any(|v| forced.contains(v))
        {
            for &ov in module.node_outputs(nid).unwrap_or(&[]) {
                forced.insert(ov);
            }
        }
    }
    forced.contains(&target_val)
}

const fn prim_strictly_bubbles_atoms(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Mod
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::Not
            | PrimOp::Xor
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
            | PrimOp::Shl
            | PrimOp::Shr
            | PrimOp::Pow
            | PrimOp::TupleGet(_)
            | PrimOp::ArrayPush
            | PrimOp::ArrayGet
            | PrimOp::ArrayLen
    )
}

pub(crate) fn intervening_order_ok(
    module: &ZirModule,
    func_impure: &[bool],
    order: &[NodeId],
    first: NodeId,
    second: NodeId,
    first_eff: OptEffect,
) -> bool {
    let (i1, i2) = (
        order.iter().position(|&n| n == first),
        order.iter().position(|&n| n == second),
    );
    match (i1, i2) {
        (Some(a), Some(b)) if a < b => {
            first_eff == OptEffect::TotalPure
                || order[a + 1..b].iter().all(|&n| {
                    node_subtree_effect(module, func_impure, n, None, &[]) == OptEffect::TotalPure
                })
        }
        _ => false,
    }
}
