//! Independent verification of §2.4.1 [`RcOp::Restitute`] edges on `Gamma`
//! tag guards and `ElseHandle` failure handlers.

use std::collections::BTreeSet;

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::rc_liveness::ModuleLiveness;
use crate::rc_model::{ModuleRcPlan, RcPlanError};
use crate::rc_outcomes::{ModuleOutcomes, detect_gamma_tag_guard};
use crate::rc_restitute_gamma::RegionUseIndex;
use crate::rc_reuse::RcOp;
use crate::rc_verify_ext::{
    VerifyExt, else_body_result_node, outer_live_contains, single_owned_call_slot,
    value_used_after_node_in_region,
};
use crate::rc_verify_modes::check_rc_target;
use crate::rc_verify_ops::{resolve_else_body_value, rest_err};

/// Independently validates every Shape 2 `Gamma` tag-guard `Restitute` edge in `plan`.
pub(crate) fn verify_gamma_restitutions_ext(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    liveness: &ModuleLiveness,
    outcomes: &ModuleOutcomes,
    ext: &mut VerifyExt,
) -> Result<(), RcPlanError> {
    let mut use_indices: FastHashMap<RegionId, RegionUseIndex> = FastHashMap::default();
    for (nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::Gamma { branches } = node.kind else {
            continue;
        };
        let brs = module.gamma_branches(branches).unwrap_or(&[]);
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let parent_rid = node.region;
        let Some(parent_order) = plan.region(parent_rid).map(|r| r.node_order.as_slice()) else {
            continue;
        };

        for (br_idx, &br_rid) in brs.iter().enumerate() {
            let Some(rplan) = plan.region(br_rid) else {
                continue;
            };
            for &op in &rplan.entry_ops {
                if let RcOp::Restitute {
                    value,
                    source_node,
                    tag,
                } = op
                {
                    let use_idx = use_indices
                        .entry(parent_rid)
                        .or_insert_with(|| RegionUseIndex::build(module, parent_order));
                    verify_single_gamma_restitute(
                        module,
                        plan,
                        liveness,
                        outcomes,
                        parent_rid,
                        use_idx,
                        nid,
                        branches,
                        brs,
                        br_idx,
                        br_rid,
                        inputs,
                        value,
                        source_node,
                        tag,
                        ext,
                    )?;
                }
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "independently validates Shape 2 Gamma tag-guard restitution and non-interference"
)]
fn verify_single_gamma_restitute(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    liveness: &ModuleLiveness,
    outcomes: &ModuleOutcomes,
    parent_rid: RegionId,
    use_idx: &mut RegionUseIndex,
    gamma_nid: NodeId,
    branches: crate::ir::IdSpan,
    brs: &[RegionId],
    br_idx: usize,
    br_rid: RegionId,
    gamma_inputs: &[ValueId],
    value: ValueId,
    source_node: NodeId,
    tag: SymId,
    ext: &mut VerifyExt,
) -> Result<(), RcPlanError> {
    let Some(guard) = detect_gamma_tag_guard(module, outcomes, gamma_nid, branches) else {
        return Err(rest_err(
            br_rid,
            Some(gamma_nid),
            value,
            "Gamma Restitute without valid tag-guard discriminator",
        ));
    };
    if guard.source_node != source_node || guard.tag != tag || guard.matched_branch != br_idx {
        return Err(rest_err(
            br_rid,
            Some(gamma_nid),
            value,
            "Gamma Restitute source_node, tag, or branch does not match guard",
        ));
    }
    let other_br = brs[guard.other_branch];
    let (v_parent, fwd_slot) = resolve_gamma_restitute_parent(module, br_rid, gamma_inputs, value)?;
    let Some(src_slot) = single_owned_call_slot(module, plan, source_node, v_parent) else {
        return Err(rest_err(
            br_rid,
            Some(source_node),
            value,
            "Gamma Restitute value is not a unique Owned input of source_node",
        ));
    };
    if outcomes.node_untouched_tags(module, source_node, src_slot) != vec![tag] {
        return Err(rest_err(
            br_rid,
            Some(source_node),
            value,
            "source_node outcome summary does not prove sole untouched tag for Gamma Restitute",
        ));
    }
    if !ext
        .gamma_restituted_sources
        .insert((source_node, v_parent, tag))
    {
        return Err(rest_err(
            br_rid,
            Some(gamma_nid),
            value,
            "duplicate Gamma Restitute for the same (source_node, value, tag)",
        ));
    }
    check_gamma_schedule_and_non_interference(
        liveness,
        parent_rid,
        use_idx,
        source_node,
        gamma_nid,
        br_rid,
        gamma_inputs,
        value,
        v_parent,
    )?;
    record_gamma_dead_on_entry(
        module,
        liveness,
        gamma_nid,
        br_rid,
        other_br,
        gamma_inputs,
        value,
        v_parent,
        fwd_slot,
        ext,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks source_node precedes Gamma and value is unused in between"
)]
fn check_gamma_schedule_and_non_interference(
    liveness: &ModuleLiveness,
    parent_rid: RegionId,
    use_idx: &mut RegionUseIndex,
    source_node: NodeId,
    gamma_nid: NodeId,
    br_rid: RegionId,
    gamma_inputs: &[ValueId],
    value: ValueId,
    v_parent: ValueId,
) -> Result<(), RcPlanError> {
    let (Some(src_pos), Some(g_pos)) = (use_idx.pos_of(source_node), use_idx.pos_of(gamma_nid))
    else {
        return Err(rest_err(
            br_rid,
            Some(gamma_nid),
            value,
            "Gamma Restitute source_node not in parent region schedule",
        ));
    };
    let between_used = src_pos >= g_pos
        || use_idx.used_strictly_between(parent_rid, liveness, v_parent, src_pos, g_pos);
    if between_used || gamma_inputs.first() == Some(&v_parent) {
        return Err(rest_err(
            parent_rid,
            Some(gamma_nid),
            value,
            "Gamma Restitute value used between source_node and Gamma",
        ));
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks branch exclusivity and records dead_on_entry for Gamma Shape 2 restitution"
)]
fn record_gamma_dead_on_entry(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    gamma_nid: NodeId,
    br_rid: RegionId,
    other_br: RegionId,
    gamma_inputs: &[ValueId],
    value: ValueId,
    v_parent: ValueId,
    fwd_slot: Option<usize>,
    ext: &mut VerifyExt,
) -> Result<(), RcPlanError> {
    if let Some(fslot) = fwd_slot {
        let dup_slot = gamma_inputs[1..].iter().filter(|&&v| v == v_parent).count() != 1;
        let other_used = liveness
            .region(other_br)
            .is_some_and(|r| r.live_in_params.contains(fslot));
        if dup_slot
            || other_used
            || outer_live_contains(liveness, br_rid, v_parent)
            || outer_live_contains(liveness, other_br, v_parent)
        {
            return Err(rest_err(
                br_rid,
                Some(gamma_nid),
                value,
                "forwarded Gamma Restitute value aliases other branch or outer capture",
            ));
        }
        ext.dead_on_entry.entry(br_rid).or_default().insert(value);
        if let Some(&op) = module
            .regions
            .get(other_br)
            .and_then(|r| r.params.get(fslot))
        {
            ext.dead_on_entry.entry(other_br).or_default().insert(op);
        }
    } else {
        if gamma_inputs.contains(&v_parent) || outer_live_contains(liveness, other_br, v_parent) {
            return Err(rest_err(
                br_rid,
                Some(gamma_nid),
                value,
                "outer Gamma Restitute value is also live in other branch or inputs",
            ));
        }
        ext.dead_on_entry
            .entry(br_rid)
            .or_default()
            .insert(v_parent);
        ext.dead_on_entry
            .entry(other_br)
            .or_default()
            .insert(v_parent);
    }
    ext.gamma_consumed_by_source
        .entry(gamma_nid)
        .or_default()
        .insert(v_parent);
    Ok(())
}

fn resolve_gamma_restitute_parent(
    module: &ZirModule,
    br_rid: RegionId,
    gamma_inputs: &[ValueId],
    value: ValueId,
) -> Result<(ValueId, Option<usize>), RcPlanError> {
    if let Some(def) = module.values.get(value)
        && def.region == br_rid
    {
        if let ValueOrigin::RegionParam { index, .. } = def.origin
            && let Some(&vp) = gamma_inputs.get(index as usize + 1)
        {
            return Ok((vp, Some(index as usize)));
        }
        return Err(rest_err(
            br_rid,
            None,
            value,
            "local Gamma Restitute value is not a forwarded branch parameter",
        ));
    }
    Ok((value, None))
}

/// Independently verifies an [`RcOp::Restitute`] op in `rid`'s `entry_ops`.
#[expect(
    clippy::too_many_arguments,
    reason = "independently validates Restitute site against owner region, outcomes, and duplicate guard"
)]
pub(crate) fn verify_restitute_op(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    liveness: &ModuleLiveness,
    outcomes: &ModuleOutcomes,
    ext: &VerifyExt,
    rid: RegionId,
    in_entry_ops: bool,
    value: ValueId,
    source_node: NodeId,
    tag: SymId,
    seen_restituted: &mut BTreeSet<ValueId>,
) -> Result<(), RcPlanError> {
    check_rc_target(
        module,
        rid,
        value,
        RcOp::Restitute {
            value,
            source_node,
            tag,
        },
    )?;
    if !in_entry_ops {
        return Err(rest_err(
            rid,
            Some(source_node),
            value,
            "Restitute is only valid in region entry_ops",
        ));
    }
    if !seen_restituted.insert(value) {
        return Err(rest_err(
            rid,
            Some(source_node),
            value,
            "duplicate Restitute for the same value in region entry_ops",
        ));
    }
    let Some(owner_nid) = liveness.region_owner.get(rid).copied().flatten() else {
        return Err(rest_err(
            rid,
            None,
            value,
            "Restitute in top-level region without enclosing Gamma or ElseHandle",
        ));
    };
    let Some(owner) = module.nodes.get(owner_nid) else {
        return Err(RcPlanError::MissingNodePlan { node: owner_nid });
    };
    match owner.kind {
        NodeKind::Gamma { .. } => Ok(()),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => verify_else_handler_restitute(
            module,
            plan,
            liveness,
            outcomes,
            ext,
            owner_nid,
            body,
            arms,
            default_arm,
            rid,
            value,
            source_node,
            tag,
        ),
        _ => Err(rest_err(
            rid,
            Some(owner_nid),
            value,
            "Restitute is only valid inside a Gamma branch or ElseHandle handler",
        )),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies ElseHandle arm/default Restitute against body call and outcome summary"
)]
fn verify_else_handler_restitute(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    liveness: &ModuleLiveness,
    outcomes: &ModuleOutcomes,
    ext: &VerifyExt,
    eh_nid: NodeId,
    body: RegionId,
    arms: crate::ir::IdSpan,
    default_arm: Option<RegionId>,
    rid: RegionId,
    value: ValueId,
    source_node: NodeId,
    tag: SymId,
) -> Result<(), RcPlanError> {
    if else_body_result_node(module, body) != Some(source_node) {
        return Err(rest_err(
            rid,
            Some(source_node),
            value,
            "ElseHandle Restitute source_node is not the ElseBody result producer",
        ));
    }
    let arm_slice = module.else_arms(arms).unwrap_or(&[]);
    let is_explicit = arm_slice.iter().any(|a| a.handler == rid && a.atom == tag);
    let is_default = default_arm == Some(rid);
    if !is_explicit && !is_default {
        return Err(rest_err(
            rid,
            Some(eh_nid),
            value,
            "ElseHandle Restitute tag does not match handler arm discriminant",
        ));
    }
    let v_body = resolve_else_body_value(module, plan, ext, eh_nid, body, rid, value)?;
    let Some(call_slot) = single_owned_call_slot(module, plan, source_node, v_body) else {
        return Err(rest_err(
            rid,
            Some(source_node),
            value,
            "ElseHandle Restitute value is not a unique Owned input of body call",
        ));
    };
    if value_used_after_node_in_region(module, plan, liveness, body, source_node, v_body) {
        return Err(rest_err(
            rid,
            Some(source_node),
            value,
            "ElseHandle Restitute value is used after body call",
        ));
    }
    if is_default {
        verify_default_else_restitute(
            module,
            outcomes,
            arm_slice,
            rid,
            source_node,
            call_slot,
            value,
            tag,
        )?;
    } else if !outcomes.is_node_slot_untouched(module, source_node, call_slot, tag) {
        return Err(rest_err(
            rid,
            Some(source_node),
            value,
            "outcome analysis does not prove value untouched on this failure tag",
        ));
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks all uncaught failure atoms for ElseHandle default_arm restitution"
)]
fn verify_default_else_restitute(
    module: &ZirModule,
    outcomes: &ModuleOutcomes,
    arm_slice: &[crate::ir::ElseArm],
    rid: RegionId,
    source_node: NodeId,
    call_slot: usize,
    value: ValueId,
    tag: SymId,
) -> Result<(), RcPlanError> {
    let (all_atoms, unknown) = outcomes.node_possible_atoms(module, source_node);
    let uncaught: Vec<SymId> = all_atoms
        .into_iter()
        .filter(|a| !arm_slice.iter().any(|arm| arm.atom == *a))
        .collect();
    let all_untouched = !unknown
        && !uncaught.is_empty()
        && uncaught.contains(&tag)
        && uncaught
            .iter()
            .all(|&u| outcomes.is_node_slot_untouched(module, source_node, call_slot, u));
    if !all_untouched {
        return Err(rest_err(
            rid,
            Some(source_node),
            value,
            "ElseHandle default_arm may receive spent or unknown failure atoms",
        ));
    }
    Ok(())
}
