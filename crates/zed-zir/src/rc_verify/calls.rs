//! Verification of published `ModuleRcPlan::restituted_calls` against verified
//! `Gamma` / `ElseHandle` `RcOp::Restitute` edges and unmatched-tag cleanup.

use std::collections::{BTreeMap, BTreeSet};

use zed_intern::SymId;

use crate::ir::{IdSpan, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::rc_borrow::value_needs_rc;
use crate::rc_model::{ModuleRcPlan, RcPlanError};
use crate::rc_outcomes::{ModuleOutcomes, RestitutedCallSite};
use crate::rc_reuse::RcOp;
use crate::rc_verify_ext::{VerifyExt, else_body_result_node, single_owned_call_slot};
use crate::rc_verify_ops::{resolve_else_body_value, rest_err};

use super::tables::{node_region, node_slot_val};

#[derive(Clone, Copy)]
struct ElseCallOwner {
    eh_nid: NodeId,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
}

#[derive(Clone, Copy)]
enum ElseSlotKind {
    Direct(ValueId),
    Forwarded { slot: usize, parent_val: ValueId },
}

impl ElseSlotKind {
    fn handler_value(self, module: &ZirModule, h_rid: RegionId) -> ValueId {
        match self {
            Self::Direct(v) => v,
            Self::Forwarded { slot, parent_val } => module
                .regions
                .get(h_rid)
                .and_then(|r| r.params.get(slot + 1))
                .copied()
                .unwrap_or(parent_val),
        }
    }

    const fn unhandled_value(self) -> ValueId {
        match self {
            Self::Direct(v) => v,
            Self::Forwarded { parent_val, .. } => parent_val,
        }
    }
}

struct ObservedRestitutions {
    gamma_slots: BTreeSet<(NodeId, usize)>,
    else_required_slots: BTreeSet<(NodeId, usize)>,
    else_owner_of_call: BTreeMap<NodeId, ElseCallOwner>,
}

/// Verifies every `(call, slot, tag)` relation in `plan.restituted_calls`
/// against verified `RcOp::Restitute` edges, outcomes, and unmatched `ElseHandle` tags.
pub(super) fn verify_published_restituted_calls(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    outcomes: &ModuleOutcomes,
    ext: &VerifyExt,
) -> Result<(), RcPlanError> {
    let obs = collect_observed_restitutions(module, plan, ext);
    for &(call_nid, slot) in obs.gamma_slots.union(&obs.else_required_slots) {
        let present = plan
            .restituted_call(call_nid)
            .is_some_and(|site| slot < 64 && (site.slot_mask & (1u64 << slot)) != 0);
        if !present {
            return Err(rest_err(
                node_region(module, call_nid),
                Some(call_nid),
                node_slot_val(module, call_nid, slot as u32),
                "published restituted_calls omits an actively restituted call slot",
            ));
        }
    }
    for (&call_nid, site) in &plan.restituted_calls {
        verify_single_restituted_call(module, plan, outcomes, ext, &obs, call_nid, site)?;
    }
    Ok(())
}

fn collect_observed_restitutions(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    ext: &VerifyExt,
) -> ObservedRestitutions {
    let mut obs = ObservedRestitutions {
        gamma_slots: BTreeSet::new(),
        else_required_slots: BTreeSet::new(),
        else_owner_of_call: BTreeMap::new(),
    };
    for (nid, node) in module.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::Gamma { branches } => {
                collect_gamma_observed(module, plan, nid, branches, &mut obs.gamma_slots);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                if let Some(call_nid) = else_body_result_node(module, body) {
                    let owner = ElseCallOwner {
                        eh_nid: nid,
                        body,
                        arms,
                        default_arm,
                    };
                    obs.else_owner_of_call.insert(call_nid, owner);
                    collect_else_observed(
                        module,
                        plan,
                        ext,
                        owner,
                        call_nid,
                        &mut obs.else_required_slots,
                    );
                }
            }
            _ => {}
        }
    }
    obs
}

fn collect_gamma_observed(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    gamma_nid: NodeId,
    branches: IdSpan,
    gamma_slots: &mut BTreeSet<(NodeId, usize)>,
) {
    let gamma_inputs = module.node_inputs(gamma_nid).unwrap_or(&[]);
    for &br_rid in module.gamma_branches(branches).unwrap_or(&[]) {
        for &op in plan
            .region(br_rid)
            .map_or(&[][..], |r| r.entry_ops.as_slice())
        {
            if let RcOp::Restitute {
                value, source_node, ..
            } = op
                && let Some(v_parent) = gamma_restitute_parent(module, br_rid, gamma_inputs, value)
                && let Some(slot) = single_owned_call_slot(module, plan, source_node, v_parent)
            {
                gamma_slots.insert((source_node, slot));
            }
        }
    }
}

fn gamma_restitute_parent(
    module: &ZirModule,
    br_rid: RegionId,
    gamma_inputs: &[ValueId],
    value: ValueId,
) -> Option<ValueId> {
    if let Some(def) = module.values.get(value)
        && def.region == br_rid
    {
        return match def.origin {
            ValueOrigin::RegionParam { index, .. } => gamma_inputs.get(index as usize + 1).copied(),
            _ => None,
        };
    }
    Some(value)
}

fn collect_else_observed(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    ext: &VerifyExt,
    owner: ElseCallOwner,
    call_nid: NodeId,
    else_required_slots: &mut BTreeSet<(NodeId, usize)>,
) {
    let handlers = module
        .else_arms(owner.arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| a.handler)
        .chain(owner.default_arm);
    for h_rid in handlers {
        for &op in plan
            .region(h_rid)
            .map_or(&[][..], |r| r.entry_ops.as_slice())
        {
            if let RcOp::Restitute { value, .. } = op
                && let Ok(v_body) = resolve_else_body_value(
                    module,
                    plan,
                    ext,
                    owner.eh_nid,
                    owner.body,
                    h_rid,
                    value,
                )
                && let Some(slot) = single_owned_call_slot(module, plan, call_nid, v_body)
            {
                else_required_slots.insert((call_nid, slot));
            }
        }
    }
}

fn verify_single_restituted_call(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    outcomes: &ModuleOutcomes,
    ext: &VerifyExt,
    obs: &ObservedRestitutions,
    call_nid: NodeId,
    site: &RestitutedCallSite,
) -> Result<(), RcPlanError> {
    let call_reg = node_region(module, call_nid);
    if module.nodes.get(call_nid).is_none() || site.slot_mask == 0 {
        return Err(rest_err(
            call_reg,
            Some(call_nid),
            ValueId(0),
            "published restituted_calls contains unknown node or empty slot_mask",
        ));
    }
    let inputs = module.node_inputs(call_nid).unwrap_or(&[]);
    let mut expected_tags = BTreeSet::new();
    let mut expected_unhandled = BTreeSet::new();
    let mut rem = site.slot_mask;
    while rem != 0 {
        let slot = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        verify_restituted_call_slot(
            module,
            plan,
            outcomes,
            ext,
            obs,
            call_nid,
            inputs,
            slot,
            &mut expected_tags,
            &mut expected_unhandled,
        )?;
    }
    let actual_tags: BTreeSet<SymId> = site.tags.iter().copied().collect();
    if actual_tags.len() != site.tags.len() || actual_tags != expected_tags {
        return Err(rest_err(
            call_reg,
            Some(call_nid),
            ValueId(0),
            "published restituted_calls.tags disagrees with verified untouched tags",
        ));
    }
    let actual_unhandled: BTreeSet<(ValueId, SymId)> =
        site.unhandled_drops.iter().copied().collect();
    if actual_unhandled.len() != site.unhandled_drops.len()
        || actual_unhandled != expected_unhandled
    {
        return Err(rest_err(
            call_reg,
            Some(call_nid),
            ValueId(0),
            "published restituted_calls.unhandled_drops disagrees with unmatched ElseHandle tags",
        ));
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies one restituted_calls slot bit against outcomes and enclosing Gamma/ElseHandle"
)]
fn verify_restituted_call_slot(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    outcomes: &ModuleOutcomes,
    ext: &VerifyExt,
    obs: &ObservedRestitutions,
    call_nid: NodeId,
    inputs: &[ValueId],
    slot: usize,
    expected_tags: &mut BTreeSet<SymId>,
    expected_unhandled: &mut BTreeSet<(ValueId, SymId)>,
) -> Result<(), RcPlanError> {
    let call_reg = node_region(module, call_nid);
    let Some(&v_arg) = inputs.get(slot) else {
        return Err(rest_err(
            call_reg,
            Some(call_nid),
            ValueId(0),
            "published restituted_calls slot exceeds node arity",
        ));
    };
    if !value_needs_rc(module, v_arg)
        || single_owned_call_slot(module, plan, call_nid, v_arg) != Some(slot)
    {
        return Err(rest_err(
            call_reg,
            Some(call_nid),
            v_arg,
            "published restituted_calls slot is not a unique Owned RC input",
        ));
    }
    let slot_tags = outcomes.node_untouched_tags(module, call_nid, slot);
    if slot_tags.is_empty() {
        return Err(rest_err(
            call_reg,
            Some(call_nid),
            v_arg,
            "published restituted_calls slot has no proven untouched failure tags",
        ));
    }
    expected_tags.extend(slot_tags.iter().copied());
    if obs.gamma_slots.contains(&(call_nid, slot)) {
        return Ok(());
    }
    let Some(&owner) = obs.else_owner_of_call.get(&call_nid) else {
        return Err(rest_err(
            call_reg,
            Some(call_nid),
            v_arg,
            "published restituted_calls slot has no matching Gamma or ElseHandle consumer",
        ));
    };
    verify_else_call_slot_coverage(
        module,
        plan,
        ext,
        owner,
        call_nid,
        v_arg,
        &slot_tags,
        expected_unhandled,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks every untouched tag of an ElseBody restituted call slot against arm/default Restitute or unhandled drops"
)]
fn verify_else_call_slot_coverage(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    ext: &VerifyExt,
    owner: ElseCallOwner,
    call_nid: NodeId,
    v_body: ValueId,
    slot_tags: &[SymId],
    expected_unhandled: &mut BTreeSet<(ValueId, SymId)>,
) -> Result<(), RcPlanError> {
    let Some(slot_kind) = classify_else_body_slot(module, plan, ext, owner, v_body) else {
        return Err(rest_err(
            owner.body,
            Some(call_nid),
            v_body,
            "published restituted_calls slot is not a restitutable ElseHandle input or shell",
        ));
    };
    let arm_slice = module.else_arms(owner.arms).unwrap_or(&[]);
    for &tag in slot_tags {
        let mut matched_arm = false;
        for arm in arm_slice.iter().filter(|a| a.atom == tag) {
            matched_arm = true;
            let expected_val = slot_kind.handler_value(module, arm.handler);
            if !handler_has_restitute(plan, arm.handler, expected_val, call_nid, Some(tag)) {
                return Err(rest_err(
                    arm.handler,
                    Some(call_nid),
                    expected_val,
                    "ElseHandle arm omits Restitute for active restituted_calls slot",
                ));
            }
        }
        if !matched_arm {
            if let Some(def_rid) = owner.default_arm {
                let expected_val = slot_kind.handler_value(module, def_rid);
                if !handler_has_restitute(plan, def_rid, expected_val, call_nid, None) {
                    return Err(rest_err(
                        def_rid,
                        Some(call_nid),
                        expected_val,
                        "ElseHandle default_arm omits Restitute for active restituted_calls slot",
                    ));
                }
            } else {
                expected_unhandled.insert((slot_kind.unhandled_value(), tag));
            }
        }
    }
    Ok(())
}

fn handler_has_restitute(
    plan: &ModuleRcPlan,
    h_rid: RegionId,
    expected_val: ValueId,
    call_nid: NodeId,
    exact_tag: Option<SymId>,
) -> bool {
    plan.region(h_rid).is_some_and(|rp| {
        rp.entry_ops.iter().any(|op| {
            matches!(
                op,
                RcOp::Restitute {
                    value,
                    source_node,
                    tag,
                } if *value == expected_val
                    && *source_node == call_nid
                    && exact_tag.is_none_or(|t| t == *tag)
            )
        })
    })
}

fn classify_else_body_slot(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    ext: &VerifyExt,
    owner: ElseCallOwner,
    v_body: ValueId,
) -> Option<ElseSlotKind> {
    if plan.moved_outer_values(owner.eh_nid).contains(&v_body)
        || ext
            .else_shells_for_node(owner.eh_nid)
            .is_some_and(|shs| shs.values().any(|s| s.body_dst == v_body))
    {
        return Some(ElseSlotKind::Direct(v_body));
    }
    let def = module.values.get(v_body)?;
    if def.region == owner.body
        && let ValueOrigin::RegionParam { index, .. } = def.origin
    {
        let slot = index as usize;
        if ext.is_else_owned_fwd(owner.eh_nid, slot)
            && let Some(&parent_val) = module
                .node_inputs(owner.eh_nid)
                .and_then(|ins| ins.get(slot))
        {
            return Some(ElseSlotKind::Forwarded { slot, parent_val });
        }
    }
    None
}
