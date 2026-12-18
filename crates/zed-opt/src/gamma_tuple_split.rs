//! Multi-output `Gamma` tuple/record scalarization and constant/identical-arm
//! `Gamma` collapsing (`Wave O25` / `Wave P1`).
//!
//! Rewrites 1-output `NodeKind::Gamma` trees (including arbitrarily nested
//! `if / else if / else` chains) whose leaf branches all return fresh single-use
//! `PrimOp::TupleMake` or `PrimOp::RecordMake` nodes and whose root output is
//! exclusively consumed by `PrimOp::TupleGet` / `PrimOp::RecordGet` projections
//! into direct `k`-output `NodeKind::Gamma` trees. Also collapses pure trivial
//! constant-selector and identical-arm `Gamma`s in `O(V + E)` time while
//! propagating per-element `ZirType` and `IntInterval` `DomainSummary` bounds
//! bottom-up across the nested tree.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    ConstId, ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, Purity, RegionId, ValueId, ValueOrigin,
    ZirError, ZirModule, ZirType, validate_module,
};

use crate::wave_o8_util::{
    alloc_value, compute_region_preorder_and_crypto, domain_singleton, push_value_pool,
};

#[path = "gamma_tuple_split_tree.rs"]
mod tree;

use tree::{
    BranchPlan, GammaNodePlan, SplitPlan, UseIndex, analyze_gamma_tuple, repr_conflict,
    resolve_subst, val_repr,
};

/// Maximum tuple/record arity scalarized across a `Gamma` join.
pub const MAX_GAMMA_TUPLE_SPLIT_ARITY: usize = 64;

/// Summary counters returned by [`split_gamma_tuples`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GammaTupleSplitReport {
    /// Number of `Gamma` nodes split into multi-output `Gamma`s or collapsed.
    pub gammas_split: usize,
    /// Number of branch `TupleMake` / `RecordMake` nodes eliminated.
    pub tuple_makes_eliminated: usize,
    /// Number of downstream `TupleGet` / `RecordGet` projections folded directly to `Gamma` outputs.
    pub tuple_gets_folded: usize,
}

/// Validates `module`, splits eligible tuple/record-returning `Gamma` trees and
/// collapses trivial constant/identical-arm `Gamma`s in bottom-up region
/// postorder, and re-validates when any `Gamma` was transformed.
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

/// Runs bottom-up `Gamma` tuple/record scalarization and trivial `Gamma`
/// collapsing on an already-validated [`ZirModule`].
pub fn split_gamma_tuples_validated(module: &mut ZirModule) -> GammaTupleSplitReport {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let uses = UseIndex::build(module, &preorder, &in_crypto);
    let mut subst: Vec<Option<ValueId>> = vec![None; module.values.len()];
    let mut any_subst = false;
    let mut collapsed = false;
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
            if let Some((out_vid, chosen)) = try_collapse_gamma(module, nid, &in_crypto, &subst) {
                let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
                neutralize_dead_node(module, nid, cid);
                subst.resize(module.values.len(), None);
                subst[out_vid.index()] = Some(chosen);
                report.gammas_split += 1;
                any_subst = true;
                collapsed = true;
            } else if let Some(plan) =
                analyze_gamma_tuple(module, rid, nid, &in_crypto, &uses, &subst)
            {
                let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
                apply_gamma_split(module, plan, cid, &mut subst, &mut report);
                any_subst = true;
            }
        }
    }
    if any_subst {
        apply_subst_all(module, &preorder, &subst);
        if collapsed {
            crate::inline_small_clone::commit_inlined_module(module);
        }
    }
    report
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

fn apply_gamma_node(
    module: &mut ZirModule,
    plan: GammaNodePlan,
    unit_cid: ConstId,
    report: &mut GammaTupleSplitReport,
) -> Vec<ValueId> {
    let arity = plan.elem_facts.len();
    let mut new_outs = Vec::with_capacity(arity);
    for (k, fact) in plan.elem_facts.into_iter().enumerate() {
        if k == 0 {
            set_edge_fact(module, plan.tup_out, fact);
            new_outs.push(plan.tup_out);
        } else {
            let vid = alloc_value(
                module,
                plan.parent_rid,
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
    for gnode in module.nodes.get_mut(plan.gamma_nid).as_mut_slice() {
        gnode.outputs = out_span;
    }
    for bp in plan.branches {
        match bp {
            BranchPlan::Make {
                br,
                make_nid,
                mut elems,
            } => {
                for breg in module.regions.get_mut(br).as_mut_slice() {
                    breg.results = std::mem::take(&mut elems);
                }
                neutralize_dead_node(module, make_nid, unit_cid);
                report.tuple_makes_eliminated += 1;
            }
            BranchPlan::Nested { br, child } => {
                let mut child_outs = apply_gamma_node(module, child, unit_cid, report);
                for breg in module.regions.get_mut(br).as_mut_slice() {
                    breg.results = std::mem::take(&mut child_outs);
                }
            }
        }
    }
    report.gammas_split += 1;
    new_outs
}

fn apply_gamma_split(
    module: &mut ZirModule,
    plan: SplitPlan,
    unit_cid: ConstId,
    subst: &mut Vec<Option<ValueId>>,
    report: &mut GammaTupleSplitReport,
) {
    let root_outs = apply_gamma_node(module, plan.root, unit_cid, report);
    subst.resize(module.values.len(), None);
    for proj in &plan.projs {
        neutralize_dead_node(module, proj.nid, unit_cid);
        subst[proj.out_vid.index()] = Some(root_outs[proj.slot]);
    }
    report.tuple_gets_folded += plan.projs.len();
}

fn apply_subst_all(module: &mut ZirModule, preorder: &[RegionId], subst: &[Option<ValueId>]) {
    for &rid in preorder {
        let mut nodes = Vec::new();
        for reg in module.regions.get_mut(rid).as_mut_slice() {
            for rv in &mut reg.results {
                *rv = resolve_subst(subst, *rv);
            }
            nodes = reg.nodes.clone();
        }
        for nid in nodes {
            for &node in module.nodes.get(nid).as_slice() {
                for range in node
                    .inputs
                    .checked_range(module.value_pool.len())
                    .as_slice()
                {
                    for slot in &mut module.value_pool[range.clone()] {
                        *slot = resolve_subst(subst, *slot);
                    }
                }
            }
        }
    }
}

fn resolve_trivial_arm_result(
    module: &ZirModule,
    gamma_ins: &[ValueId],
    br: RegionId,
    subst: &[Option<ValueId>],
) -> Option<ValueId> {
    let breg = module.regions.get(br)?;
    if !breg.nodes.is_empty() || breg.results.len() != 1 {
        return None;
    }
    let res = breg.results[0];
    let def = module.values.get(res)?;
    let mapped = if def.region == br {
        match def.origin {
            ValueOrigin::RegionParam { index, .. } => *gamma_ins.get(index as usize + 1)?,
            _ => return None,
        }
    } else {
        res
    };
    Some(resolve_subst(subst, mapped))
}

fn static_bool_choice(module: &ZirModule, sel: ValueId) -> Option<usize> {
    if let Some(ValueOrigin::NodeOutput { node, index: 0 }) =
        module.values.get(sel).map(|v| v.origin)
        && let Some(NodeKind::Const(cid)) = module.nodes.get(node).map(|n| n.kind)
        && let Some(ConstVal::Bool(b)) = module.const_val(cid)
    {
        return Some(usize::from(*b));
    }
    match module
        .edge_fact(sel)
        .and_then(|f| f.domain.as_ref())
        .and_then(domain_singleton)
    {
        Some(0) => Some(0),
        Some(1) => Some(1),
        _ => None,
    }
}

/// Collapses a pure 1-output `Gamma` whose selector is statically known or
/// whose branches are all trivial and return the exact same dominating value.
fn try_collapse_gamma(
    module: &ZirModule,
    gamma_nid: NodeId,
    in_crypto: &[bool],
    subst: &[Option<ValueId>],
) -> Option<(ValueId, ValueId)> {
    let Some(NodeKind::Gamma { branches }) = module.nodes.get(gamma_nid).map(|n| n.kind) else {
        return None;
    };
    let &[out_vid] = module.node_outputs(gamma_nid)? else {
        return None;
    };
    let ins = module.node_inputs(gamma_nid)?;
    let &sel = ins.first()?;
    if module
        .edge_fact(sel)
        .is_some_and(|f| f.purity != Purity::Pure)
        || module
            .edge_fact(out_vid)
            .is_some_and(|f| f.purity != Purity::Pure)
    {
        return None;
    }
    let brs = module.gamma_branches(branches).filter(|b| !b.is_empty())?;
    if brs
        .iter()
        .any(|b| in_crypto.get(b.index()).copied().unwrap_or(true))
    {
        return None;
    }
    let chosen = if brs.len() == 2
        && let Some(idx) = static_bool_choice(module, resolve_subst(subst, sel))
    {
        resolve_trivial_arm_result(module, ins, brs[idx], subst)?
    } else {
        let first = resolve_trivial_arm_result(module, ins, brs[0], subst)?;
        if brs[1..]
            .iter()
            .all(|&b| resolve_trivial_arm_result(module, ins, b, subst) == Some(first))
        {
            first
        } else {
            return None;
        }
    };
    if repr_conflict(val_repr(module, out_vid), val_repr(module, chosen)) {
        return None;
    }
    Some((out_vid, chosen))
}

#[cfg(test)]
#[path = "gamma_tuple_split_tests.rs"]
mod tests;
