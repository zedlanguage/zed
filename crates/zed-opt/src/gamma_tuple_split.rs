//! Multi-output `Gamma` tuple scalarization (`Wave O25` / `Wave P1`).
//!
//! Rewrites 1-output `NodeKind::Gamma` trees (including arbitrarily nested
//! `if / else if / else` chains) whose leaf branches all return fresh single-use
//! `PrimOp::TupleMake(k)` nodes and whose root output is exclusively consumed by
//! `PrimOp::TupleGet(0..k)` projections into direct `k`-output `NodeKind::Gamma`
//! trees. Eliminates heap tuple allocation/RC traffic in `O(V + E)` time and
//! propagates per-element `ZirType` and `IntInterval` `DomainSummary` bounds
//! bottom-up across the nested tree.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    ConstId, ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, RegionId, ValueId, ValueOrigin,
    ZirError, ZirModule, ZirType, validate_module,
};

use crate::wave_o8_util::{alloc_value, compute_region_preorder_and_crypto, push_value_pool};

#[path = "gamma_tuple_split_tree.rs"]
mod tree;

use tree::{BranchPlan, GammaNodePlan, SplitPlan, UseIndex, analyze_gamma_tuple, resolve_subst};

/// Maximum tuple arity scalarized across a `Gamma` join.
pub const MAX_GAMMA_TUPLE_SPLIT_ARITY: usize = 64;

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

/// Validates `module`, splits eligible tuple-returning `Gamma` trees in bottom-up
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
    let uses = UseIndex::build(module, &preorder, &in_crypto);
    let mut subst: Vec<Option<ValueId>> = vec![None; module.values.len()];
    let mut any_subst = false;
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
            if let Some(plan) = analyze_gamma_tuple(module, rid, nid, &in_crypto, &uses, &subst) {
                let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
                apply_gamma_split(module, plan, cid, &mut subst, &mut report);
                any_subst = true;
            }
        }
    }
    if any_subst {
        apply_subst_all(module, &preorder, &subst);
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

#[cfg(test)]
#[path = "gamma_tuple_split_tests.rs"]
mod tests;
