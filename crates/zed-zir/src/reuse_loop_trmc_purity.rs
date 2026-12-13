//! Strictly `O(V + E)` transitive callee impurity and post-call `TotalPure`
//! guards for Value-Hole TRMC detection (`design/05-01 §2.4.3(1)`).

use zed_ds::Id;

use crate::facts::ZirType;
use crate::ir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueOrigin, ZirModule,
};
use crate::rc_liveness::collect_child_regions;
use crate::rc_reuse::{ReuseLayout, alloc_layout};

/// Iteratively checks whether `root` contains any `ZirType::State(_)` at any depth.
pub(crate) fn type_contains_state(root: &ZirType) -> bool {
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::State(_) => return true,
            ZirType::Tuple(ts) | ZirType::Union(ts) => stack.extend(ts.iter()),
            ZirType::Record(fs) => stack.extend(fs.iter().map(|(_, t)| t)),
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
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
/// transitively performs an impure operation (`State` parameter, `Return`,
/// `PortCall`, or opaque `ApplyTarget::Indirect`).
pub(crate) fn compute_func_impure_mask(module: &ZirModule) -> Vec<bool> {
    let fcount = module.funcs.len();
    let mut impure = vec![false; fcount];
    let mut rev_callers: Vec<Vec<usize>> = vec![Vec::new(); fcount];
    let mut stack: Vec<RegionId> = Vec::new();
    let mut child_buf: Vec<RegionId> = Vec::new();

    for (fid, func) in module.funcs.iter_enumerated() {
        let fi = fid.index();
        stack.clear();
        stack.push(func.body);
        while let Some(rid) = stack.pop() {
            let reg = &module.regions.as_slice()[rid.index()];
            if reg.params.iter().any(|&pv| {
                module
                    .edge_fact(pv)
                    .is_some_and(|ef| type_contains_state(&ef.ty))
            }) {
                impure[fi] = true;
            }
            for &nid in &reg.nodes {
                let node = module.nodes.as_slice()[nid.index()];
                match node.kind {
                    NodeKind::Return
                    | NodeKind::PortCall { .. }
                    | NodeKind::Apply {
                        target: ApplyTarget::Indirect,
                    } => impure[fi] = true,
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(callee),
                    } if callee != fid => {
                        rev_callers[callee.index()].push(fi);
                    }
                    _ => {}
                }
                child_buf.clear();
                let _ = collect_child_regions(module, node.kind, &mut child_buf);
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

/// Returns `true` iff `root_nid` and all of its nested child regions contain
/// exclusively total, pure operations that cannot fail, diverge, or perform I/O.
///
/// Used to verify that hoisting nodes located after `recursive_call_node` into
/// Phase 1 cannot reverse observable failure atoms or divergence.
pub(crate) fn node_subtree_is_total_pure(
    module: &ZirModule,
    self_fid: FuncId,
    root_nid: NodeId,
) -> bool {
    if !node_is_total_pure(module, self_fid, root_nid) {
        return false;
    }
    let mut stack: Vec<RegionId> = Vec::new();
    let mut child_buf: Vec<RegionId> = Vec::new();
    let _ = collect_child_regions(
        module,
        module.nodes.as_slice()[root_nid.index()].kind,
        &mut stack,
    );
    while let Some(rid) = stack.pop() {
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            if !node_is_total_pure(module, self_fid, nid) {
                return false;
            }
            child_buf.clear();
            let _ = collect_child_regions(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            stack.extend_from_slice(&child_buf);
        }
    }
    true
}

fn node_is_total_pure(module: &ZirModule, self_fid: FuncId, nid: NodeId) -> bool {
    let node = module.nodes.as_slice()[nid.index()];
    match node.kind {
        NodeKind::Const(cid) => !matches!(module.consts.get(cid), Some(ConstVal::Atom(_))),
        NodeKind::LoadParam { .. }
        | NodeKind::Lambda { .. }
        | NodeKind::Gamma { .. }
        | NodeKind::ElseHandle { .. } => true,
        NodeKind::Apply {
            target: ApplyTarget::Direct(c),
        } => c == self_fid,
        NodeKind::Prim(op) => prim_is_total_pure(module, nid, op),
        NodeKind::Theta { .. }
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
        | NodeKind::Return
        | NodeKind::PortCall { .. }
        | NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => false,
    }
}

fn val_is_const_atom(module: &ZirModule, v: crate::ir::ValueId) -> bool {
    matches!(
        module.values.as_slice()[v.index()].origin,
        ValueOrigin::NodeOutput { node, index: 0 }
            if matches!(
                module.nodes.as_slice()[node.index()].kind,
                NodeKind::Const(cid) if matches!(module.consts.as_slice()[cid.index()], ConstVal::Atom(_))
            )
    )
}

const fn orderable_scalar_tag(ty: &ZirType) -> Option<u8> {
    match ty {
        ZirType::Int => Some(1),
        ZirType::Bool => Some(2),
        ZirType::Str => Some(3),
        _ => None,
    }
}

fn keys_uniform_orderable(module: &ZirModule, ins: &[crate::ir::ValueId], step: usize) -> bool {
    let mut it = ins.iter().step_by(step);
    let Some(&first) = it.next() else {
        return true;
    };
    let tag = |v: crate::ir::ValueId| {
        module
            .edge_fact(v)
            .and_then(|f| orderable_scalar_tag(&f.ty))
    };
    let Some(k0) = tag(first) else {
        return false;
    };
    it.all(|&v| tag(v) == Some(k0))
}

fn prim_is_total_pure(module: &ZirModule, nid: NodeId, op: PrimOp) -> bool {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let ty = |i: usize| {
        ins.get(i)
            .and_then(|&v| module.edge_fact(v))
            .map(|ef| &ef.ty)
    };
    match op {
        PrimOp::TupleMake | PrimOp::ArrayMake | PrimOp::AtomIs(_) | PrimOp::IsAnyAtom => true,
        PrimOp::RecordMake => {
            ins.len().is_multiple_of(2)
                && ins.iter().step_by(2).all(|&v| val_is_const_atom(module, v))
        }
        PrimOp::MapMake => ins.len().is_multiple_of(2) && keys_uniform_orderable(module, ins, 2),
        PrimOp::SetMake => keys_uniform_orderable(module, ins, 1),
        PrimOp::Add | PrimOp::Sub | PrimOp::Mul => {
            ins.len() == 2
                && matches!(ty(0), Some(t @ (ZirType::Int | ZirType::F32 | ZirType::F64)) if ty(1) == Some(t))
        }
        PrimOp::Neg | PrimOp::Abs => {
            ins.len() == 1 && matches!(ty(0), Some(ZirType::Int | ZirType::F32 | ZirType::F64))
        }
        PrimOp::Eq | PrimOp::Ne => {
            ins.len() == 2
                && (matches!(ty(0), Some(ZirType::Atom(_)))
                    || matches!(ty(1), Some(ZirType::Atom(_)))
                    || matches!(ty(0), Some(t @ (ZirType::Int | ZirType::Bool | ZirType::F32 | ZirType::F64 | ZirType::Str | ZirType::Unit)) if ty(1) == Some(t)))
        }
        PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge => {
            ins.len() == 2
                && matches!(ty(0), Some(t @ (ZirType::Int | ZirType::F32 | ZirType::F64 | ZirType::Str)) if ty(1) == Some(t))
        }
        PrimOp::And | PrimOp::Or | PrimOp::Xor => {
            ins.len() == 2 && matches!((ty(0), ty(1)), (Some(ZirType::Bool), Some(ZirType::Bool)))
        }
        PrimOp::Not => ins.len() == 1 && matches!(ty(0), Some(ZirType::Bool)),
        PrimOp::BitAnd | PrimOp::BitOr | PrimOp::BitXor => {
            ins.len() == 2 && matches!((ty(0), ty(1)), (Some(ZirType::Int), Some(ZirType::Int)))
        }
        PrimOp::BitNot => ins.len() == 1 && matches!(ty(0), Some(ZirType::Int)),
        PrimOp::TupleGet(idx) => {
            ins.len() == 1
                && matches!(ty(0), Some(ZirType::Tuple(elems)) if (idx as usize) < elems.len())
        }
        PrimOp::ArrayLen => ins.len() == 1 && matches!(ty(0), Some(ZirType::Array(_))),
        PrimOp::ArrayPush => ins.len() == 2 && matches!(ty(0), Some(ZirType::Array(_))),
        PrimOp::AtomTag => ins.len() == 1 && matches!(ty(0), Some(ZirType::Atom(_))),
        PrimOp::MapLen | PrimOp::MapKeys | PrimOp::MapValues => {
            ins.len() == 1 && matches!(ty(0), Some(ZirType::Map(_, _)))
        }
        PrimOp::MapContains => {
            ins.len() == 2
                && matches!(
                    ty(0),
                    Some(ZirType::Map(k, _))
                        if orderable_scalar_tag(k).is_some() && ty(1) == Some(k.as_ref())
                )
        }
        PrimOp::SetLen => ins.len() == 1 && matches!(ty(0), Some(ZirType::Set(_))),
        _ => false,
    }
}

/// Verifies that a single-pass Value-Hole TRMC lowered function returns directly
/// from its single `theta_node` (no second Phase-2 reconstruction `Theta`) and
/// emits both a layout-matching [`PrimOp::BoxAllocZeroed`] and [`PrimOp::WriteHoleSlot`]
/// inside `theta_body`.
pub(crate) fn verify_trmc_single_pass_structure(
    module: &ZirModule,
    func_body: RegionId,
    theta_node: NodeId,
    theta_body: RegionId,
    expected_layout: ReuseLayout,
    hole_field_index: u32,
) -> bool {
    let Some(freg) = module.regions.get(func_body) else {
        return false;
    };
    if freg.results.len() != 1 {
        return false;
    }
    let ret_val = freg.results[0];
    let ret_from_theta = matches!(
        module.values.get(ret_val).map(|v| v.origin),
        Some(ValueOrigin::NodeOutput { node, .. }) if node == theta_node
    );
    if !ret_from_theta {
        return false;
    }
    let theta_count = freg
        .nodes
        .iter()
        .filter(|&&nid| {
            matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Theta { .. })
            )
        })
        .count();
    if theta_count != 1 {
        return false;
    }
    region_box_allocs_valid(module, theta_body, expected_layout, hole_field_index)
        && region_write_holes_valid(module, theta_body, hole_field_index)
        && region_contains_prim(module, theta_body, |op| op == PrimOp::IsAnyAtom)
}

fn region_contains_prim(module: &ZirModule, root: RegionId, pred: impl Fn(PrimOp) -> bool) -> bool {
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            let kind = module.nodes.as_slice()[nid.index()].kind;
            if let NodeKind::Prim(op) = kind
                && pred(op)
            {
                return true;
            }
            child_buf.clear();
            let _ = collect_child_regions(module, kind, &mut child_buf);
            stack.extend_from_slice(&child_buf);
        }
    }
    false
}

fn region_box_allocs_valid(
    module: &ZirModule,
    root: RegionId,
    expected_layout: ReuseLayout,
    hole_field_index: u32,
) -> bool {
    let hole_slot = 1 + hole_field_index as usize;
    let mut found_matching = false;
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            let kind = module.nodes.as_slice()[nid.index()].kind;
            if kind == NodeKind::Prim(PrimOp::BoxAllocZeroed) {
                let Some(ins) = module.node_inputs(nid) else {
                    return false;
                };
                if !ins
                    .get(hole_slot)
                    .is_some_and(|&v| is_unit_const(module, v))
                {
                    return false;
                }
                if alloc_layout(module, nid) == Some(expected_layout) {
                    found_matching = true;
                }
            }
            child_buf.clear();
            let _ = collect_child_regions(module, kind, &mut child_buf);
            stack.extend_from_slice(&child_buf);
        }
    }
    found_matching
}

fn region_write_holes_valid(module: &ZirModule, root: RegionId, hole_field_index: u32) -> bool {
    let expected_idx = zed_num::Int::from(i64::from(hole_field_index));
    let mut found = false;
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            let kind = module.nodes.as_slice()[nid.index()].kind;
            if kind == NodeKind::Prim(PrimOp::WriteHoleSlot) {
                let Some(ins) = module.node_inputs(nid) else {
                    return false;
                };
                if ins.len() != 3
                    || ins[0] == ins[2]
                    || !is_int_const(module, ins[1], &expected_idx)
                {
                    return false;
                }
                found = true;
            }
            child_buf.clear();
            let _ = collect_child_regions(module, kind, &mut child_buf);
            stack.extend_from_slice(&child_buf);
        }
    }
    found
}

fn is_unit_const(module: &ZirModule, val: crate::ir::ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(val).map(|v| v.origin)
    else {
        return false;
    };
    matches!(
        module.nodes.get(node).map(|n| n.kind),
        Some(NodeKind::Const(cid))
            if matches!(module.consts.get(cid), Some(crate::ir::ConstVal::Unit))
    )
}

fn is_int_const(module: &ZirModule, val: crate::ir::ValueId, expected: &zed_num::Int) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(val).map(|v| v.origin)
    else {
        return false;
    };
    matches!(
        module.nodes.get(node).map(|n| n.kind),
        Some(NodeKind::Const(cid))
            if matches!(module.consts.get(cid), Some(crate::ir::ConstVal::Int(n)) if n == expected)
    )
}
