//! Soundness verification and `O(|V| + |E|)` `ElseHandle` body splicing via [`RewriteBatch`]
//! and [`compact_module`] for [`crate::bounds_elim`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use super::analyze::BoundsCtx;
use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;

/// Verified plan to eliminate a single dead `#outOfBounds` `ElseHandle` wrapper.
pub(super) struct ElidePlan {
    pub(super) parent_rid: RegionId,
    pub(super) eh_nid: NodeId,
    pub(super) body_rid: RegionId,
    pub(super) proved_ops: usize,
    /// Tightened non-atom element types for proved-in-bounds `ArrayGet` outputs inside `body_rid`.
    pub(super) array_get_elem_tys: FastHashMap<ValueId, ZirType>,
}

/// Verifies that `ElseHandle` (`eh_nid`) in `parent_rid` has a flat body whose only
/// potentially-trapping operations are proved-in-bounds `ArrayGet` / `ArraySet` on
/// non-atom `Array` receivers, and cannot return any `Atom` value.
pub(super) fn try_plan_else_elide(
    ctx: &BoundsCtx<'_>,
    parent_rid: RegionId,
    eh_nid: NodeId,
    body_rid: RegionId,
    eh_ins: &[ValueId],
    eh_outs: &[ValueId],
) -> Option<ElidePlan> {
    let m = ctx.module;
    let body_reg = m.regions.get(body_rid)?;
    if body_reg.params.len() != eh_ins.len() || body_reg.results.len() != eh_outs.len() {
        return None;
    }
    let mut proved_ops = 0usize;
    let mut array_get_elem_tys: FastHashMap<ValueId, ZirType> = FastHashMap::default();
    let mut safe_locals: FastHashMap<ValueId, bool> = FastHashMap::default();

    for (&bp, &inp) in body_reg.params.iter().zip(eh_ins) {
        safe_locals.insert(bp, !value_may_be_atom(m, ctx.resolve(inp)));
    }
    for &bnid in &body_reg.nodes {
        check_body_node(
            ctx,
            body_rid,
            bnid,
            eh_ins,
            &mut proved_ops,
            &mut array_get_elem_tys,
            &mut safe_locals,
        )?;
    }
    if proved_ops == 0 {
        return None;
    }
    if !body_reg
        .results
        .iter()
        .all(|&rv| is_known_non_atom(ctx, rv, &safe_locals))
    {
        return None;
    }
    Some(ElidePlan {
        parent_rid,
        eh_nid,
        body_rid,
        proved_ops,
        array_get_elem_tys,
    })
}

fn check_body_node(
    ctx: &BoundsCtx<'_>,
    body_rid: RegionId,
    bnid: NodeId,
    eh_ins: &[ValueId],
    proved_ops: &mut usize,
    array_get_elem_tys: &mut FastHashMap<ValueId, ZirType>,
    safe_locals: &mut FastHashMap<ValueId, bool>,
) -> Option<()> {
    let m = ctx.module;
    let node = m.nodes.get(bnid)?;
    let n_ins = m.node_inputs(bnid).unwrap_or(&[]);
    let n_outs = m.node_outputs(bnid).unwrap_or(&[]);
    match node.kind {
        NodeKind::LoadParam { index } => {
            let &ov = n_outs.first()?;
            let &inp = eh_ins.get(index as usize)?;
            safe_locals.insert(ov, !value_may_be_atom(m, ctx.resolve(inp)));
        }
        NodeKind::Const(cid) => {
            if matches!(m.const_val(cid), None | Some(ConstVal::Atom(_))) {
                return None;
            }
            if let Some(&ov) = n_outs.first() {
                safe_locals.insert(ov, true);
            }
        }
        NodeKind::Prim(PrimOp::ArrayGet) => {
            let ([arr, idx], Some(&ov)) = (n_ins, n_outs.first()) else {
                return None;
            };
            let elem_ty = verify_safe_array_get(ctx, body_rid, *arr, *idx, safe_locals)?;
            array_get_elem_tys.insert(ov, elem_ty);
            safe_locals.insert(ov, true);
            *proved_ops += 1;
        }
        NodeKind::Prim(PrimOp::ArraySet) => {
            let ([arr, idx, val], Some(&ov)) = (n_ins, n_outs.first()) else {
                return None;
            };
            verify_safe_array_set(ctx, body_rid, *arr, *idx, *val, safe_locals)?;
            safe_locals.insert(ov, true);
            *proved_ops += 1;
        }
        NodeKind::Prim(op) if is_total_atom_free_prim(op) => {
            if !n_ins
                .iter()
                .all(|&v| is_known_non_atom(ctx, v, safe_locals))
            {
                return None;
            }
            for &ov in n_outs {
                safe_locals.insert(ov, true);
            }
        }
        _ => return None,
    }
    Some(())
}

fn verify_safe_array_get(
    ctx: &BoundsCtx<'_>,
    body_rid: RegionId,
    arr: ValueId,
    idx: ValueId,
    safe_locals: &FastHashMap<ValueId, bool>,
) -> Option<ZirType> {
    if !is_known_non_atom(ctx, arr, safe_locals) || !is_known_non_atom(ctx, idx, safe_locals) {
        return None;
    }
    let elem_ty = array_elem_type(ctx.module, ctx.resolve(arr))?;
    if type_may_be_atom(&elem_ty) || !is_pure_int(ctx.module, ctx.resolve(idx)) {
        return None;
    }
    ctx.proves_in_bounds(body_rid, arr, idx).then_some(elem_ty)
}

fn verify_safe_array_set(
    ctx: &BoundsCtx<'_>,
    body_rid: RegionId,
    arr: ValueId,
    idx: ValueId,
    val: ValueId,
    safe_locals: &FastHashMap<ValueId, bool>,
) -> Option<()> {
    if !is_known_non_atom(ctx, arr, safe_locals)
        || !is_known_non_atom(ctx, idx, safe_locals)
        || !is_known_non_atom(ctx, val, safe_locals)
    {
        return None;
    }
    let _ = array_elem_type(ctx.module, ctx.resolve(arr))?;
    if !is_pure_int(ctx.module, ctx.resolve(idx)) {
        return None;
    }
    ctx.proves_in_bounds(body_rid, arr, idx).then_some(())
}

fn is_known_non_atom(
    ctx: &BoundsCtx<'_>,
    v: ValueId,
    safe_locals: &FastHashMap<ValueId, bool>,
) -> bool {
    if let Some(&ok) = safe_locals.get(&v) {
        return ok;
    }
    !value_may_be_atom(ctx.module, ctx.resolve(v))
}

fn array_elem_type(m: &ZirModule, v: ValueId) -> Option<ZirType> {
    match &m.edge_fact(v)?.ty {
        ZirType::Array(elem) => Some((**elem).clone()),
        _ => None,
    }
}

fn is_pure_int(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v)
        .is_some_and(|f| f.ty == ZirType::Int && f.purity == Purity::Pure)
}

pub(super) fn value_may_be_atom(m: &ZirModule, vid: ValueId) -> bool {
    if let Some(ValueOrigin::NodeOutput { node, .. }) = m.values.get(vid).map(|v| v.origin) {
        match m.nodes.get(node).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::AtomWrap(_))) => return true,
            Some(NodeKind::Const(cid)) if matches!(m.const_val(cid), Some(ConstVal::Atom(_))) => {
                return true;
            }
            _ => {}
        }
    }
    let Some(fact) = m.edge_fact(vid) else {
        return true;
    };
    type_may_be_atom(&fact.ty)
}

fn type_may_be_atom(root: &ZirType) -> bool {
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Atom(_) | ZirType::Unknown => return true,
            ZirType::Union(elems) => stack.extend(elems.iter()),
            _ => {}
        }
    }
    false
}

const fn is_total_atom_free_prim(op: PrimOp) -> bool {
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
            | PrimOp::ArrayLen
    )
}

/// Applies all verified [`ElidePlan`]s into a single [`RewriteBatch`] and compacts the module.
pub(super) fn apply_elide_plans(module: &mut ZirModule, plans: &[ElidePlan]) -> bool {
    let mut batch = RewriteBatch::new(module, plans.len());
    for plan in plans {
        splice_single_else(module, &mut batch, plan);
    }
    let Ok(compacted) = compact_module(module, &mut batch) else {
        return false;
    };
    *module = compacted;
    true
}

fn splice_single_else(module: &mut ZirModule, batch: &mut RewriteBatch, plan: &ElidePlan) {
    let Some(eh_ins) = module.node_inputs(plan.eh_nid).map(|s| s.to_vec()) else {
        return;
    };
    let Some(eh_outs) = module.node_outputs(plan.eh_nid).map(|s| s.to_vec()) else {
        return;
    };
    let Some((params, body_nodes, body_results)) = module
        .regions
        .get(plan.body_rid)
        .map(|r| (r.params.clone(), r.nodes.clone(), r.results.clone()))
    else {
        return;
    };
    let mut val_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for (&bp, &inp) in params.iter().zip(&eh_ins) {
        val_map.insert(bp, batch.resolve(inp));
    }
    for bnid in body_nodes {
        let Some(kind) = module.nodes.get(bnid).map(|n| n.kind) else {
            continue;
        };
        let n_outs = module.node_outputs(bnid).unwrap_or(&[]).to_vec();
        if let NodeKind::LoadParam { index } = kind {
            if let (Some(&ov), Some(&inp)) = (n_outs.first(), eh_ins.get(index as usize)) {
                val_map.insert(ov, batch.resolve(inp));
            }
            continue;
        }
        let mapped_ins: Vec<ValueId> = module
            .node_inputs(bnid)
            .unwrap_or(&[])
            .iter()
            .map(|&v| val_map.get(&v).copied().unwrap_or_else(|| batch.resolve(v)))
            .collect();
        let out_facts: Vec<EdgeFact> = n_outs
            .iter()
            .map(|&ov| build_spliced_fact(module, ov, plan, &body_results, &eh_outs))
            .collect();
        let span = module
            .node_spans
            .get(bnid.index())
            .copied()
            .unwrap_or_else(zed_span::Span::synthetic);
        let (_, new_outs) = batch.emit_node(
            module,
            plan.parent_rid,
            Some(plan.eh_nid),
            kind,
            &mapped_ins,
            &out_facts,
            span,
        );
        for (old_ov, new_ov) in n_outs.into_iter().zip(new_outs) {
            val_map.insert(old_ov, new_ov);
        }
    }
    for (&eh_out, &body_res) in eh_outs.iter().zip(&body_results) {
        let target = val_map
            .get(&body_res)
            .copied()
            .unwrap_or_else(|| batch.resolve(body_res));
        batch.substitute(eh_out, target);
    }
    batch.mark_dead(plan.eh_nid);
}

fn build_spliced_fact(
    module: &ZirModule,
    ov: ValueId,
    plan: &ElidePlan,
    body_results: &[ValueId],
    eh_outs: &[ValueId],
) -> EdgeFact {
    if let Some(pos) = body_results.iter().position(|&r| r == ov)
        && let Some(&eh_out) = eh_outs.get(pos)
        && let Some(eh_fact) = module.edge_fact(eh_out)
        && !type_may_be_atom(&eh_fact.ty)
    {
        return eh_fact.clone();
    }
    let mut fact = module.edge_fact(ov).cloned().unwrap_or_default();
    if let Some(elem_ty) = plan.array_get_elem_tys.get(&ov)
        && type_may_be_atom(&fact.ty)
    {
        fact.ty = elem_ty.clone();
    }
    fact
}
