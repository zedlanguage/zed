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
        NodeKind::Prim(op) => prim_is_total_pure(op),
        NodeKind::Theta { .. }
        | NodeKind::Return
        | NodeKind::PortCall { .. }
        | NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => false,
    }
}

const fn prim_is_total_pure(op: PrimOp) -> bool {
    matches!(
        op,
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
            | PrimOp::SetLen
    )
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
) -> bool {
    let Some(freg) = module.regions.get(func_body) else {
        return false;
    };
    let Some(&ret_val) = freg.results.first() else {
        return false;
    };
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
    region_contains_box_alloc_layout(module, theta_body, expected_layout)
        && region_contains_prim(module, theta_body, |op| op == PrimOp::WriteHoleSlot)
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

fn region_contains_box_alloc_layout(
    module: &ZirModule,
    root: RegionId,
    expected_layout: ReuseLayout,
) -> bool {
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            let kind = module.nodes.as_slice()[nid.index()].kind;
            if kind == NodeKind::Prim(PrimOp::BoxAllocZeroed)
                && alloc_layout(module, nid) == Some(expected_layout)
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
