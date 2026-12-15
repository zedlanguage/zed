//! Multi-output `Gamma` tuple scalarization (`Wave O25`).
//!
//! Rewrites 1-output `NodeKind::Gamma` nodes whose branches all return fresh
//! single-use `PrimOp::TupleMake(k)` nodes and whose output is exclusively
//! consumed by `PrimOp::TupleGet(0..k)` projections into direct `k`-output
//! `NodeKind::Gamma` nodes. Eliminates heap tuple allocation/RC traffic and
//! preserves per-element `ZirType` and `IntInterval` `DomainSummary` bounds.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_num::Int;
use zed_zir::{
    ConstId, ConstVal, DomainSummary, EdgeFact, IdSpan, IntInterval, NodeId, NodeKind, PrimOp,
    Purity, RegionId, ValueId, ValueOrigin, ValueRepr, ZirError, ZirModule, ZirType,
    validate_module,
};

use crate::int_interval_prop::{prim_int_bounds, zir_int_closed_i128};
use crate::wave_o8_util::{
    alloc_value, compute_region_preorder_and_crypto, push_child_regions, push_value_pool,
    rewrite_uses_in_region_tree,
};

/// Maximum tuple arity scalarized across a `Gamma` join.
pub const MAX_GAMMA_TUPLE_SPLIT_ARITY: usize = 16;

/// Summary counters returned by [`split_gamma_tuples`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GammaTupleSplitReport {
    /// Number of tuple-returning `Gamma` nodes split into multi-output `Gamma`s.
    pub gammas_split: usize,
    /// Number of branch `TupleMake` nodes eliminated.
    pub tuple_makes_eliminated: usize,
    /// Number of downstream `TupleGet` projections folded directly to `Gamma` outputs.
    pub tuple_gets_folded: usize,
}

#[derive(Clone)]
struct TupleProjSite {
    rid: RegionId,
    nid: NodeId,
    out_vid: ValueId,
    slot: usize,
}

struct SplitPlan {
    gamma_nid: NodeId,
    tup_out: ValueId,
    branches: Vec<RegionId>,
    make_nids: Vec<NodeId>,
    br_elems: Vec<Vec<ValueId>>,
    elem_facts: Vec<EdgeFact>,
    projs: Vec<TupleProjSite>,
}

/// Validates `module`, splits eligible tuple-returning `Gamma` nodes in bottom-up
/// region postorder, and re-validates when any `Gamma` was transformed.
///
/// # Errors
/// Returns [`ZirError`] if the module fails structural validation.
pub fn split_gamma_tuples(module: &mut ZirModule) -> Result<GammaTupleSplitReport, ZirError> {
    validate_module(module)?;
    let report = split_gamma_tuples_validated(module);
    if report.gammas_split > 0 {
        validate_module(module)?;
    }
    Ok(report)
}

/// Runs bottom-up `Gamma` tuple scalarization on an already-validated [`ZirModule`].
pub fn split_gamma_tuples_validated(module: &mut ZirModule) -> GammaTupleSplitReport {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut report = GammaTupleSplitReport::default();
    let mut unit_cid: Option<ConstId> = None;

    for &rid in preorder.iter().rev() {
        if in_crypto[rid.index()] {
            continue;
        }
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            if let Some(plan) = analyze_gamma_tuple(module, rid, nid, &in_crypto) {
                let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
                apply_gamma_split(module, rid, plan, cid, &mut report);
            }
        }
    }
    report
}

const fn repr_conflict(a: ValueRepr, b: ValueRepr) -> bool {
    matches!(
        (a, b),
        (ValueRepr::HeapRc, ValueRepr::UnboxedScalar)
            | (ValueRepr::UnboxedScalar, ValueRepr::HeapRc)
    )
}

fn val_repr(module: &ZirModule, vid: ValueId) -> ValueRepr {
    module
        .edge_fact(vid)
        .map_or(ValueRepr::Mixed, EdgeFact::value_repr)
}

fn count_uses_in_subtree(module: &ZirModule, root: RegionId, needle: ValueId) -> usize {
    let mut count = 0usize;
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        if let Some(reg) = module.regions.get(rid) {
            count += reg.results.iter().filter(|&&v| v == needle).count();
            for &nid in &reg.nodes {
                count += module
                    .node_inputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .filter(|&&v| v == needle)
                    .count();
                if let Some(node) = module.nodes.get(nid) {
                    push_child_regions(module, node.kind, false, &mut stack);
                }
            }
        }
    }
    count
}

fn collect_tuple_get_consumers(
    module: &ZirModule,
    root: RegionId,
    tup_out: ValueId,
    arity: usize,
    in_crypto: &[bool],
) -> Option<Vec<TupleProjSite>> {
    let mut projs = Vec::new();
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        let reg = module.regions.get(rid)?;
        if reg.results.contains(&tup_out) {
            return None;
        }
        for &nid in &reg.nodes {
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if ins.contains(&tup_out) {
                if in_crypto[rid.index()] || ins != [tup_out] {
                    return None;
                }
                let kind = module.nodes.get(nid).map(|n| n.kind);
                let (Some(NodeKind::Prim(PrimOp::TupleGet(idx))), &[out_vid]) =
                    (kind, module.node_outputs(nid).unwrap_or(&[]))
                else {
                    return None;
                };
                let slot = idx as usize;
                if slot >= arity {
                    return None;
                }
                projs.push(TupleProjSite {
                    rid,
                    nid,
                    out_vid,
                    slot,
                });
            }
            if let Some(node) = module.nodes.get(nid) {
                push_child_regions(module, node.kind, false, &mut stack);
            }
        }
    }
    (!projs.is_empty()).then_some(projs)
}

fn elem_int_bounds(module: &ZirModule, vid: ValueId) -> Option<(i128, i128)> {
    zir_int_closed_i128(module, vid).or_else(|| {
        let fact = module.edge_fact(vid)?;
        let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(vid)?.origin else {
            return None;
        };
        match module.nodes.get(node)?.kind {
            NodeKind::Prim(op) if fact.ty == ZirType::Int && fact.purity == Purity::Pure => {
                prim_int_bounds(module, op, module.node_inputs(node)?)
            }
            _ => None,
        }
    })
}

fn build_slot_fact(
    module: &ZirModule,
    ty: &ZirType,
    br_elems: &[Vec<ValueId>],
    k: usize,
) -> EdgeFact {
    let base = EdgeFact::typed(ty.clone());
    if *ty != ZirType::Int {
        return base;
    }
    let hull = br_elems
        .iter()
        .try_fold((i128::MAX, i128::MIN), |(alo, ahi), elems| {
            let (lo, hi) = elem_int_bounds(module, elems[k])?;
            Some((alo.min(lo), ahi.max(hi)))
        })
        .and_then(|(lo, hi)| i64::try_from(lo).ok().zip(i64::try_from(hi).ok()));
    match hull {
        Some((lo, hi)) => base.with_domain(DomainSummary::from_interval(IntInterval::closed(
            Int::from(lo),
            Int::from(hi),
        ))),
        None => base,
    }
}

fn collect_branch_tuples(
    module: &ZirModule,
    brs: &[RegionId],
    arity: usize,
) -> Option<(Vec<NodeId>, Vec<Vec<ValueId>>)> {
    let mut make_nids = Vec::with_capacity(brs.len());
    let mut br_elems = Vec::with_capacity(brs.len());
    for &br in brs {
        let breg = module.regions.get(br)?;
        let &[br_res] = breg.results.as_slice() else {
            return None;
        };
        let def = module.values.get(br_res)?;
        let ValueOrigin::NodeOutput {
            node: make_nid,
            index: 0,
        } = def.origin
        else {
            return None;
        };
        if def.region != br
            || module.nodes.get(make_nid)?.kind != NodeKind::Prim(PrimOp::TupleMake)
            || count_uses_in_subtree(module, br, br_res) != 1
        {
            return None;
        }
        let ins = module.node_inputs(make_nid)?;
        if ins.len() != arity {
            return None;
        }
        make_nids.push(make_nid);
        br_elems.push(ins.to_vec());
    }
    Some((make_nids, br_elems))
}

fn analyze_gamma_tuple(
    module: &ZirModule,
    parent_rid: RegionId,
    gamma_nid: NodeId,
    in_crypto: &[bool],
) -> Option<SplitPlan> {
    let NodeKind::Gamma { branches } = module.nodes.get(gamma_nid)?.kind else {
        return None;
    };
    let &[tup_out] = module.node_outputs(gamma_nid)? else {
        return None;
    };
    let tup_fact = module.edge_fact(tup_out)?;
    if tup_fact.purity != Purity::Pure {
        return None;
    }
    let ZirType::Tuple(elem_tys) = &tup_fact.ty else {
        return None;
    };
    let arity = elem_tys.len();
    if arity == 0 || arity > MAX_GAMMA_TUPLE_SPLIT_ARITY {
        return None;
    }
    let brs = module
        .gamma_branches(branches)
        .filter(|b| !b.is_empty())?
        .to_vec();
    let (make_nids, br_elems) = collect_branch_tuples(module, &brs, arity)?;
    let projs = collect_tuple_get_consumers(module, parent_rid, tup_out, arity, in_crypto)?;
    let elem_facts: Vec<EdgeFact> = (0..arity)
        .map(|k| build_slot_fact(module, &elem_tys[k], &br_elems, k))
        .collect();
    for (k, ef) in elem_facts.iter().enumerate() {
        let out_r = ef.value_repr();
        if br_elems
            .iter()
            .any(|es| repr_conflict(out_r, val_repr(module, es[k])))
        {
            return None;
        }
    }
    if projs
        .iter()
        .any(|p| repr_conflict(elem_facts[p.slot].value_repr(), val_repr(module, p.out_vid)))
    {
        return None;
    }
    Some(SplitPlan {
        gamma_nid,
        tup_out,
        branches: brs,
        make_nids,
        br_elems,
        elem_facts,
        projs,
    })
}

fn set_edge_fact(module: &mut ZirModule, vid: ValueId, fact: EdgeFact) {
    if let Some(ef) = module.edge_facts.get_mut(vid.index()) {
        *ef = fact;
    }
}

fn neutralize_dead_node(module: &mut ZirModule, nid: NodeId, unit_cid: ConstId) {
    let outs: Vec<ValueId> = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    if let Some(node) = module.nodes.get_mut(nid) {
        node.kind = NodeKind::Const(unit_cid);
        node.inputs = IdSpan::new(0, 0);
    }
    for vid in outs {
        set_edge_fact(module, vid, EdgeFact::typed(ZirType::Unit));
    }
}

fn apply_gamma_split(
    module: &mut ZirModule,
    parent_rid: RegionId,
    plan: SplitPlan,
    unit_cid: ConstId,
    report: &mut GammaTupleSplitReport,
) {
    let arity = plan.elem_facts.len();
    let mut new_outs = Vec::with_capacity(arity);
    for (k, fact) in plan.elem_facts.into_iter().enumerate() {
        if k == 0 {
            set_edge_fact(module, plan.tup_out, fact);
            new_outs.push(plan.tup_out);
        } else {
            let vid = alloc_value(
                module,
                parent_rid,
                ValueOrigin::NodeOutput {
                    node: plan.gamma_nid,
                    index: u32::try_from(k).unwrap_or(u32::MAX),
                },
                fact,
            );
            new_outs.push(vid);
        }
    }
    let out_span = push_value_pool(module, &new_outs);
    if let Some(gnode) = module.nodes.get_mut(plan.gamma_nid) {
        gnode.outputs = out_span;
    }
    for ((&br, make_nid), elems) in plan.branches.iter().zip(plan.make_nids).zip(plan.br_elems) {
        if let Some(breg) = module.regions.get_mut(br) {
            breg.results = elems;
        }
        neutralize_dead_node(module, make_nid, unit_cid);
    }
    for proj in &plan.projs {
        neutralize_dead_node(module, proj.nid, unit_cid);
        rewrite_uses_in_region_tree(module, proj.rid, proj.out_vid, new_outs[proj.slot]);
    }
    report.gammas_split += 1;
    report.tuple_makes_eliminated += plan.branches.len();
    report.tuple_gets_folded += plan.projs.len();
}

#[cfg(test)]
#[path = "gamma_tuple_split_tests.rs"]
mod tests;
