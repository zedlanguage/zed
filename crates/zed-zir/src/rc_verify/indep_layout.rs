//! Independent `EdgeFact`-verified heap layout recomputation and reuse
//! cross-checking for [`crate::rc_verify`] (`S4-13`).
//!
//! Derives [`ReuseLayout`]s directly from raw `NodeKind` constructors and
//! `EdgeFact` types without calling [`crate::rc_reuse::infer_value_layouts`] or
//! [`crate::rc_reuse::alloc_layout`], rejecting any `TryReuse` whose source or
//! target `EdgeFact` contradicts its allocation layout or whose planner-assumed
//! layout diverges from the independent derivation.

use zed_ds::DenseMap;

use crate::facts::{EdgeFact, ZirType};
use crate::ir::{NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule};
use crate::rc_model::{ModuleRcPlan, RcPlanError};
use crate::rc_reuse::{RcOp, ReuseLayout};

use super::indep_liveness::IndepLiveness;

/// Independently computes static heap [`ReuseLayout`]s directly from raw
/// `NodeKind` constructors and `EdgeFact` types in `O(V + E)`.
///
/// Any value whose `EdgeFact` contradicts its producer's allocation layout
/// resolves to `None`, preventing unsound `TryReuse` pairing.
pub(super) fn compute_independent_layouts(
    module: &ZirModule,
    indep_live: &IndepLiveness,
) -> DenseMap<ValueId, Option<ReuseLayout>> {
    let mut layouts: DenseMap<ValueId, Option<ReuseLayout>> =
        DenseMap::with_capacity(module.values.len());
    for (vid, def) in module.values.iter_enumerated() {
        let layout = direct_verified_layout(module, vid, def.origin);
        layouts.insert(vid, layout);
    }
    for &rid in indep_live.region_postorder.iter().rev() {
        for &nid in module
            .regions
            .get(rid)
            .map_or(&[][..], |r| r.nodes.as_slice())
        {
            propagate_verified_child_layouts(module, nid, &mut layouts);
        }
    }
    layouts
}

/// Cross-checks every [`RcOp::TryReuse`] against the target node's output
/// `EdgeFact` and against planner-supplied `assumed_layouts`.
pub(super) fn cross_check_reuse_layouts(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    indep_layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    assumed_layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
) -> Result<(), RcPlanError> {
    for (rid, rplan) in plan.regions.iter() {
        for &nid in &rplan.node_order {
            for &op in plan.node(nid).map_or(&[][..], |n| n.pre.as_slice()) {
                let RcOp::TryReuse { from, target_node } = op else {
                    continue;
                };
                let expected_from = indep_layouts.get(from).copied().flatten();
                let got_assumed = assumed_layouts.get(from).copied().flatten();
                if got_assumed != expected_from {
                    return Err(RcPlanError::InvalidReuse {
                        region: rid,
                        node: target_node,
                        from,
                        reason: "assumed source layout disagrees with independent layout verification",
                    });
                }
                let target_fact_ok = indep_alloc_layout(module, target_node).is_some_and(|tl| {
                    module
                        .node_outputs(target_node)
                        .and_then(|outs| outs.first())
                        .and_then(|&out| module.edge_fact(out))
                        .is_some_and(|fact| edge_fact_allows_layout(fact, tl))
                });
                if !target_fact_ok {
                    return Err(RcPlanError::InvalidReuse {
                        region: rid,
                        node: target_node,
                        from,
                        reason: "target output EdgeFact contradicts target allocation layout",
                    });
                }
            }
        }
    }
    Ok(())
}

fn direct_verified_layout(
    module: &ZirModule,
    vid: ValueId,
    origin: ValueOrigin,
) -> Option<ReuseLayout> {
    let fact = module.edge_fact(vid)?;
    if !fact.needs_rc() {
        return None;
    }
    if let ValueOrigin::NodeOutput { node, index: 0 } = origin {
        if let Some(node_layout) = indep_alloc_layout(module, node) {
            return edge_fact_allows_layout(fact, node_layout).then_some(node_layout);
        }
        if is_range_ctor(module, node) {
            return None;
        }
    }
    edge_fact_layout(fact)
}

fn propagate_verified_child_layouts(
    module: &ZirModule,
    nid: NodeId,
    layouts: &mut DenseMap<ValueId, Option<ReuseLayout>>,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    match module.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Gamma { branches }) => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            for (slot, &fwd) in inputs.iter().skip(1).enumerate() {
                let Some(layout) = layouts.get(fwd).copied().flatten() else {
                    continue;
                };
                for &br in brs {
                    if let Some(&param) = module.regions.get(br).and_then(|r| r.params.get(slot)) {
                        fill_verified_if_unknown(module, layouts, param, layout);
                    }
                }
            }
        }
        Some(NodeKind::Theta { body }) => {
            if let Some(body_reg) = module.regions.get(body) {
                for (slot, &init) in inputs.iter().enumerate() {
                    if let Some(init_layout) = layouts.get(init).copied().flatten()
                        && let (Some(&param), Some(&next)) =
                            (body_reg.params.get(slot), body_reg.results.get(slot + 1))
                        && (next == param
                            || layouts.get(next).copied().flatten() == Some(init_layout))
                    {
                        fill_verified_if_unknown(module, layouts, param, init_layout);
                    }
                }
            }
        }
        _ => {}
    }
}

fn fill_verified_if_unknown(
    module: &ZirModule,
    layouts: &mut DenseMap<ValueId, Option<ReuseLayout>>,
    vid: ValueId,
    layout: ReuseLayout,
) {
    if layouts.get(vid).copied().flatten().is_none()
        && module
            .edge_fact(vid)
            .is_some_and(|fact| edge_fact_allows_layout(fact, layout))
    {
        layouts.insert(vid, Some(layout));
    }
}

fn indep_alloc_layout(module: &ZirModule, nid: NodeId) -> Option<ReuseLayout> {
    let node = module.nodes.get(nid)?;
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let in_len = u32::try_from(inputs.len()).unwrap_or(u32::MAX);
    match node.kind {
        NodeKind::Prim(PrimOp::TupleMake) => Some(ReuseLayout::Tuple(in_len)),
        NodeKind::Prim(PrimOp::ArrayMake) => Some(ReuseLayout::Array(in_len)),
        NodeKind::Prim(PrimOp::AtomWrap(_)) if in_len == 1 => Some(ReuseLayout::AtomPayload),
        NodeKind::Prim(PrimOp::BoxAllocZeroed) => indep_box_alloc_layout(module, inputs),
        NodeKind::Prim(PrimOp::RangeMake { .. } | PrimOp::RangeMakeOpen | PrimOp::RangeSlice) => {
            (!indep_range_has_atom_edge(module, nid)).then_some(ReuseLayout::Range)
        }
        NodeKind::Lambda { .. } => Some(ReuseLayout::Closure(in_len)),
        _ => None,
    }
}

fn indep_box_alloc_layout(module: &ZirModule, inputs: &[ValueId]) -> Option<ReuseLayout> {
    let &[desc_val, ref fields @ ..] = inputs else {
        return None;
    };
    let field_count = u32::try_from(fields.len()).unwrap_or(u32::MAX);
    let ValueOrigin::NodeOutput {
        node: desc_nid,
        index: 0,
    } = module.values.get(desc_val)?.origin
    else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(desc_nid)?.kind else {
        return None;
    };
    match module.const_val(cid)? {
        crate::ir::ConstVal::Int(n) if n.is_zero() => Some(ReuseLayout::Tuple(field_count)),
        crate::ir::ConstVal::Int(n) if n.to_i64() == Some(1) => {
            Some(ReuseLayout::Array(field_count))
        }
        crate::ir::ConstVal::Atom(_) if field_count == 1 => Some(ReuseLayout::AtomPayload),
        _ => None,
    }
}

fn edge_fact_layout(fact: &EdgeFact) -> Option<ReuseLayout> {
    match &fact.ty {
        ZirType::Tuple(elems) => u32::try_from(elems.len()).ok().map(ReuseLayout::Tuple),
        ZirType::Range(_) => Some(ReuseLayout::Range),
        ZirType::Union(arms) => indep_union_single_tuple_layout(arms),
        _ => None,
    }
}

fn indep_union_single_tuple_layout(arms: &[ZirType]) -> Option<ReuseLayout> {
    let mut found: Option<ReuseLayout> = None;
    let mut stack: Vec<&ZirType> = arms.iter().collect();
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Union(inner) => stack.extend(inner.iter()),
            _ if !cur.value_repr(None).needs_rc() => {}
            ZirType::Tuple(elems) => {
                if found.is_some() {
                    return None;
                }
                found = u32::try_from(elems.len()).ok().map(ReuseLayout::Tuple);
            }
            _ => return None,
        }
    }
    found
}

fn edge_fact_allows_layout(fact: &EdgeFact, layout: ReuseLayout) -> bool {
    if !fact.needs_rc()
        || (matches!(layout, ReuseLayout::Range) && indep_type_admits_atom(&fact.ty))
    {
        return false;
    }
    let mut stack = vec![&fact.ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Unknown => return true,
            ZirType::Union(arms) => stack.extend(arms.iter()),
            ZirType::Tuple(elems) if matches!(layout, ReuseLayout::Tuple(n) if elems.len() == n as usize) =>
            {
                return true;
            }
            ZirType::Array(_) if matches!(layout, ReuseLayout::Array(_)) => return true,
            ZirType::Range(_) if matches!(layout, ReuseLayout::Range) => return true,
            ZirType::Function { .. } if matches!(layout, ReuseLayout::Closure(_)) => return true,
            ZirType::Atom(None) if matches!(layout, ReuseLayout::AtomPayload) => return true,
            _ => {}
        }
    }
    false
}

fn is_range_ctor(module: &ZirModule, nid: NodeId) -> bool {
    matches!(
        module.nodes.get(nid).map(|n| n.kind),
        Some(NodeKind::Prim(
            PrimOp::RangeMake { .. } | PrimOp::RangeMakeOpen | PrimOp::RangeSlice
        ))
    )
}

fn indep_type_admits_atom(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Atom(_) | ZirType::Unknown => return true,
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
    false
}

fn indep_value_may_be_atom(module: &ZirModule, vid: ValueId) -> bool {
    if let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(vid).map(|v| v.origin) {
        match module.nodes.get(node).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::AtomWrap(_))) => return true,
            Some(NodeKind::Const(cid))
                if matches!(module.const_val(cid), Some(crate::ir::ConstVal::Atom(_))) =>
            {
                return true;
            }
            _ => {}
        }
    }
    module
        .edge_fact(vid)
        .is_none_or(|fact| indep_type_admits_atom(&fact.ty))
}

fn indep_range_has_atom_edge(module: &ZirModule, nid: NodeId) -> bool {
    module
        .node_inputs(nid)
        .unwrap_or(&[])
        .iter()
        .chain(module.node_outputs(nid).unwrap_or(&[]).iter())
        .any(|&v| indep_value_may_be_atom(module, v))
}
