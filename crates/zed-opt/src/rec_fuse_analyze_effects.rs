//! Strictly `O(V + E)` iterative effect classification, transitive callee purity,
//! backward-slice totality, operand-specific strict failure-atom forcing, and
//! intervening caller-node order helpers for `zed-opt::rec_fuse`.

use std::collections::BTreeSet;

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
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
/// `ParBool`, `ParFork`, `DagSchedule`, or `Apply::Indirect`).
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
                    | NodeKind::ParBool { .. }
                    | NodeKind::ParFork { .. }
                    | NodeKind::DagSchedule { .. }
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
    exempt_total: &[NodeId],
) -> OptEffect {
    match module.nodes.as_slice()[nid.index()].kind {
        NodeKind::Const(cid) => match module.consts.as_slice()[cid.index()] {
            ConstVal::Atom(_) if !exempt_total.contains(&nid) => OptEffect::MayFailPure,
            _ => OptEffect::TotalPure,
        },
        NodeKind::Theta { .. } => {
            if exempt_total.contains(&nid) {
                OptEffect::TotalPure
            } else {
                OptEffect::MayFailPure
            }
        }
        NodeKind::LoadParam { .. }
        | NodeKind::Lambda { .. }
        | NodeKind::Gamma { .. }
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
        NodeKind::Prim(PrimOp::ArrayGet | PrimOp::TupleGet(0 | 1))
            if exempt_total.contains(&nid) =>
        {
            OptEffect::TotalPure
        }
        NodeKind::Prim(PrimOp::Shr | PrimOp::Shl) => {
            if shift_amount_is_safe_const(module, nid) {
                OptEffect::TotalPure
            } else {
                OptEffect::MayFailPure
            }
        }
        NodeKind::Prim(op) => prim_effect(module, nid, op),
        NodeKind::Return
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => OptEffect::Impure,
    }
}

fn shift_amount_is_safe_const(module: &ZirModule, nid: NodeId) -> bool {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    if ins.len() != 2 || !matches!(module.edge_fact(ins[0]).map(|f| &f.ty), Some(ZirType::Int)) {
        return false;
    }
    let ValueOrigin::NodeOutput {
        node: c_nid,
        index: 0,
    } = module.values.as_slice()[ins[1].index()].origin
    else {
        return false;
    };
    let NodeKind::Const(cid) = module.nodes.as_slice()[c_nid.index()].kind else {
        return false;
    };
    matches!(
        &module.consts.as_slice()[cid.index()],
        ConstVal::Int(n) if n.as_small().is_some_and(|s| (0..=63).contains(&s))
    )
}

fn val_is_const_atom(module: &ZirModule, v: ValueId) -> bool {
    matches!(
        module.values.as_slice()[v.index()].origin,
        ValueOrigin::NodeOutput { node, index: 0 }
            if matches!(
                module.nodes.as_slice()[node.index()].kind,
                NodeKind::Const(cid) if matches!(module.consts.as_slice()[cid.index()], ConstVal::Atom(_))
            )
    )
}

fn val_is_const_or_atom(module: &ZirModule, v: ValueId) -> bool {
    matches!(module.edge_fact(v).map(|f| &f.ty), Some(ZirType::Atom(_)))
        || val_is_const_atom(module, v)
}

const fn orderable_scalar_tag(ty: &ZirType) -> Option<u8> {
    match ty {
        ZirType::Int => Some(1),
        ZirType::Bool => Some(2),
        ZirType::Str => Some(3),
        _ => None,
    }
}

fn keys_uniform_orderable(module: &ZirModule, ins: &[ValueId], step: usize) -> bool {
    let mut it = ins.iter().step_by(step);
    let Some(&first) = it.next() else {
        return true;
    };
    let tag = |v: ValueId| {
        module
            .edge_fact(v)
            .and_then(|f| orderable_scalar_tag(&f.ty))
    };
    let Some(k0) = tag(first) else {
        return false;
    };
    it.all(|&v| tag(v) == Some(k0))
}

fn prim_effect(module: &ZirModule, nid: NodeId, op: PrimOp) -> OptEffect {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let ty = |i: usize| ins.get(i).and_then(|&v| module.edge_fact(v)).map(|f| &f.ty);
    let total = match op {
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
                && (val_is_const_or_atom(module, ins[0])
                    || val_is_const_or_atom(module, ins[1])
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
        PrimOp::TupleGet(i) => {
            ins.len() == 1 && matches!(ty(0), Some(ZirType::Tuple(es)) if (i as usize) < es.len())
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
    };
    if total {
        OptEffect::TotalPure
    } else {
        OptEffect::MayFailPure
    }
}

pub(crate) fn region_effect(
    module: &ZirModule,
    func_impure: &[bool],
    root: RegionId,
    allowed_self: Option<FuncId>,
    exempt_total: &[NodeId],
) -> OptEffect {
    regions_stack_effect(
        module,
        func_impure,
        vec![root],
        allowed_self,
        exempt_total,
        OptEffect::TotalPure,
    )
}

pub(crate) fn node_subtree_effect(
    module: &ZirModule,
    func_impure: &[bool],
    nid: NodeId,
    allowed_self: Option<FuncId>,
    exempt_total: &[NodeId],
) -> OptEffect {
    let eff = node_effect(module, func_impure, nid, allowed_self, exempt_total);
    if eff == OptEffect::Impure {
        return OptEffect::Impure;
    }
    let mut stack = Vec::new();
    collect_children(
        module,
        module.nodes.as_slice()[nid.index()].kind,
        &mut stack,
    );
    regions_stack_effect(module, func_impure, stack, allowed_self, exempt_total, eff)
}

fn regions_stack_effect(
    module: &ZirModule,
    func_impure: &[bool],
    mut stack: Vec<RegionId>,
    allowed_self: Option<FuncId>,
    exempt_total: &[NodeId],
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
            let eff = node_effect(module, func_impure, nid, allowed_self, exempt_total);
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

/// Returns `true` iff every node in the intra-region backward slice of `roots`
/// inside `region` (including nested child regions) is `OptEffect::TotalPure`.
pub(crate) fn backward_slice_is_total_pure(
    module: &ZirModule,
    func_impure: &[bool],
    region: RegionId,
    roots: &[ValueId],
    allowed_self: Option<FuncId>,
    exempt_total: &[NodeId],
) -> bool {
    let mut seen_nodes = FastHashSet::default();
    let mut work: Vec<ValueId> = roots.to_vec();
    while let Some(vid) = work.pop() {
        let def = module.values.as_slice()[vid.index()];
        if def.region != region {
            continue;
        }
        if let ValueOrigin::NodeOutput { node: nid, .. } = def.origin
            && seen_nodes.insert(nid)
        {
            if node_subtree_effect(module, func_impure, nid, allowed_self, exempt_total)
                != OptEffect::TotalPure
            {
                return false;
            }
            work.extend_from_slice(module.node_inputs(nid).unwrap_or(&[]));
        }
    }
    true
}

/// Returns `true` iff `src_val` is unconditionally forced in strict atom-bubbling
/// operand position reaching `target_val` within `region`.
pub(crate) fn is_strictly_forced_in_region(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    region: RegionId,
    src_val: ValueId,
    target_val: ValueId,
) -> bool {
    if src_val == target_val {
        return true;
    }
    let mut forced = BTreeSet::new();
    forced.insert(src_val);
    for &nid in topo_nodes(region_orders, region) {
        if let NodeKind::Prim(op) = module.nodes.as_slice()[nid.index()].kind
            && module
                .node_inputs(nid)
                .unwrap_or(&[])
                .iter()
                .enumerate()
                .any(|(idx, v)| forced.contains(v) && prim_strictly_bubbles_operand(op, idx))
        {
            for &ov in module.node_outputs(nid).unwrap_or(&[]) {
                forced.insert(ov);
            }
        }
    }
    forced.contains(&target_val)
}

/// Operand-specific failure-atom bubbling relation.
const fn prim_strictly_bubbles_operand(op: PrimOp, input_idx: usize) -> bool {
    match op {
        PrimOp::Add
        | PrimOp::Sub
        | PrimOp::Mul
        | PrimOp::Div
        | PrimOp::Mod
        | PrimOp::Neg
        | PrimOp::Abs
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
        | PrimOp::ArrayGet
        | PrimOp::ArrayLen => true,
        PrimOp::ArrayPush => input_idx == 0,
        _ => false,
    }
}

/// Enforces that producer pre-`Gamma` header, recursive-call arguments
/// (`next_prod_args`), and post-call nodes are all `TotalPure`.
#[expect(
    clippy::too_many_arguments,
    reason = "checks pre-Gamma header, next_prod_args slice, and post-call totality"
)]
pub(crate) fn trmc_control_paths_total_pure(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    func_impure: &[bool],
    fid: FuncId,
    body: RegionId,
    rec_br: RegionId,
    call_node: NodeId,
    call_pos: usize,
    pred_nil: Option<NodeId>,
    cons_tl: Option<NodeId>,
) -> bool {
    let hdr_exempt: &[NodeId] = match &pred_nil {
        Some(pn) => std::slice::from_ref(pn),
        None => &[],
    };
    let body_order = topo_nodes(region_orders, body);
    let hdr_ok = body_order[..body_order.len().saturating_sub(1)]
        .iter()
        .all(|&n| {
            node_subtree_effect(module, func_impure, n, Some(fid), hdr_exempt)
                == OptEffect::TotalPure
        });
    let call_ins = module.node_inputs(call_node).unwrap_or(&[]);
    let tl_exempt: &[NodeId] = match &cons_tl {
        Some(tn) => std::slice::from_ref(tn),
        None => &[],
    };
    let args_ok =
        backward_slice_is_total_pure(module, func_impure, rec_br, call_ins, Some(fid), tl_exempt);
    let rec_order = topo_nodes(region_orders, rec_br);
    let post_ok = rec_order[call_pos + 1..].iter().all(|&n| {
        node_subtree_effect(module, func_impure, n, Some(fid), &[]) == OptEffect::TotalPure
    });
    hdr_ok && args_ok && post_ok
}
