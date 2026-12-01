//! Verification of published §2.4.1 outcome and callee-restitution tables
//! (`ModuleRcPlan::outcomes`, `ModuleRcPlan::callee_restitute`) against
//! independently derived analyses.

use std::collections::BTreeMap;

use crate::ir::{NodeId, RegionId, ValueId, ZirModule};
use crate::rc_model::{ModuleRcPlan, RcPlanError};
use crate::rc_outcomes::{CalleeRestituteMap, ModuleOutcomes};
use crate::rc_verify_ext::VerifyExt;
use crate::rc_verify_ops::rest_err;

use super::calls::verify_published_restituted_calls;

/// Independently verifies that `plan.outcomes`, `plan.restituted_calls`, and
/// `plan.callee_restitute` match the independently derived tables and verified
/// restitution operations.
pub(super) fn verify_published_tables(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    outcomes: &ModuleOutcomes,
    ext: &VerifyExt,
) -> Result<(), RcPlanError> {
    verify_published_outcomes(module, plan, outcomes)?;
    verify_published_restituted_calls(module, plan, outcomes, ext)?;
    verify_published_callee_restitute(module, plan, &ext.callee_restitute)
}

fn verify_published_outcomes(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    expected: &ModuleOutcomes,
) -> Result<(), RcPlanError> {
    if plan.outcomes == *expected {
        return Ok(());
    }
    let region = expected
        .funcs
        .iter()
        .find(|&(fid, exp)| plan.outcomes.func_summary(fid) != Some(exp))
        .and_then(|(fid, _)| module.funcs.get(fid))
        .map_or(RegionId(0), |f| f.body);
    Err(rest_err(
        region,
        None,
        ValueId(0),
        "published plan.outcomes disagrees with independently derived outcomes",
    ))
}

fn verify_published_callee_restitute(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    expected: &CalleeRestituteMap,
) -> Result<(), RcPlanError> {
    let actual = &plan.callee_restitute;
    if let Some((rid, vid)) = first_map_diff_key(&actual.guarded_drops, &expected.guarded_drops) {
        return Err(rest_err(
            rid,
            None,
            vid,
            "published callee_restitute.guarded_drops disagrees with derived table",
        ));
    }
    if let Some((rid, vid, _)) = first_map_diff_key(
        &actual.guarded_unhandled_drops,
        &expected.guarded_unhandled_drops,
    ) {
        return Err(rest_err(
            rid,
            None,
            vid,
            "published callee_restitute.guarded_unhandled_drops disagrees with derived table",
        ));
    }
    if let Some((nid, slot)) =
        first_map_diff_key(&actual.propagated_calls, &expected.propagated_calls)
    {
        return Err(rest_err(
            node_region(module, nid),
            Some(nid),
            node_slot_val(module, nid, slot),
            "published callee_restitute.propagated_calls disagrees with derived table",
        ));
    }
    if let Some((nid, slot, _)) = first_map_diff_key(
        &actual.extra_callee_tag_drops,
        &expected.extra_callee_tag_drops,
    ) {
        return Err(rest_err(
            node_region(module, nid),
            Some(nid),
            node_slot_val(module, nid, slot),
            "published callee_restitute.extra_callee_tag_drops disagrees with derived table",
        ));
    }
    if let Some(&(rid, vid)) = actual
        .restitutable_values
        .symmetric_difference(&expected.restitutable_values)
        .next()
    {
        return Err(rest_err(
            rid,
            None,
            vid,
            "published callee_restitute.restitutable_values disagrees with derived table",
        ));
    }
    Ok(())
}

fn first_map_diff_key<K: Ord + Copy, V: PartialEq>(
    a: &BTreeMap<K, V>,
    b: &BTreeMap<K, V>,
) -> Option<K> {
    a.iter()
        .find(|&(k, v)| b.get(k) != Some(v))
        .or_else(|| b.iter().find(|&(k, _)| !a.contains_key(k)))
        .map(|(&k, _)| k)
}

pub(super) fn node_region(module: &ZirModule, nid: NodeId) -> RegionId {
    module.nodes.get(nid).map_or(RegionId(0), |n| n.region)
}

pub(super) fn node_slot_val(module: &ZirModule, nid: NodeId, slot: u32) -> ValueId {
    module
        .node_inputs(nid)
        .and_then(|ins| ins.get(slot as usize))
        .copied()
        .unwrap_or(ValueId(0))
}
