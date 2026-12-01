//! Independent verification setup for §2.4.1 (`Restitute` / `moved_outer`) and
//! §2.4.2 (`DismantleTake` / `DropResidual` / `ShellRefill`) RC invariants.

use std::collections::{BTreeMap, BTreeSet};

use zed_ds::Id;
use zed_intern::SymId;

use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::rc_borrow::{BorrowPlan, value_needs_rc};
use crate::rc_dismantle_layout::value_ownership_layout;
use crate::rc_liveness::ModuleLiveness;
use crate::rc_model::{ModuleRcPlan, RcPlanError};
use crate::rc_outcomes::{
    CalleeRestituteMap, ModuleOutcomes, compute_callee_restitute_map_with_calls,
};
use crate::rc_plan::OwnershipMode;
use crate::rc_restitute_plan::node_children_mention;
use crate::rc_reuse::RcOp;
use crate::rc_verify_restitute::verify_gamma_restitutions_ext;

/// Verified outer-shell dismantle state carried across an `ElseHandle` node (§2.4.2 + §2.4.1).
#[derive(Clone, Copy, Debug)]
pub(crate) struct ElseShellInfo {
    pub(crate) agg: ValueId,
    pub(crate) field_index: u32,
    pub(crate) taken_mask: u64,
    pub(crate) full_mask: u64,
    pub(crate) body_dst: ValueId,
}

/// Precomputed, independently verified §2.4.1 and §2.4.2 tables for `verify_rc_balance`.
pub(crate) struct VerifyExt {
    pub(crate) region_moved_outer: BTreeMap<RegionId, Vec<ValueId>>,
    pub(crate) dead_on_entry: BTreeMap<RegionId, BTreeSet<ValueId>>,
    pub(crate) gamma_consumed_by_source: BTreeMap<NodeId, BTreeSet<ValueId>>,
    pub(crate) else_shells: BTreeMap<NodeId, ElseShellInfo>,
    pub(crate) region_else_shell: BTreeMap<RegionId, (ElseShellInfo, bool)>,
    pub(crate) else_owned_fwd: BTreeMap<NodeId, BTreeSet<usize>>,
    pub(crate) callee_restitute: CalleeRestituteMap,
}

impl VerifyExt {
    pub(crate) fn moved_outer_for(&self, rid: RegionId) -> &[ValueId] {
        self.region_moved_outer.get(&rid).map_or(&[], Vec::as_slice)
    }

    pub(crate) fn is_moved_outer_in(&self, rid: RegionId, vid: ValueId) -> bool {
        self.moved_outer_for(rid).contains(&vid)
    }

    pub(crate) fn is_dead_on_entry(&self, rid: RegionId, vid: ValueId) -> bool {
        self.dead_on_entry
            .get(&rid)
            .is_some_and(|s| s.contains(&vid))
    }

    pub(crate) fn is_gamma_consumed(&self, nid: NodeId, vid: ValueId) -> bool {
        self.gamma_consumed_by_source
            .get(&nid)
            .is_some_and(|s| s.contains(&vid))
    }

    pub(crate) fn else_shell_for_node(&self, nid: NodeId) -> Option<ElseShellInfo> {
        self.else_shells.get(&nid).copied()
    }

    pub(crate) fn else_shell_for_region(&self, rid: RegionId) -> Option<(ElseShellInfo, bool)> {
        self.region_else_shell.get(&rid).copied()
    }

    pub(crate) fn is_else_owned_fwd(&self, nid: NodeId, slot: usize) -> bool {
        self.else_owned_fwd
            .get(&nid)
            .is_some_and(|s| s.contains(&slot))
    }
}

/// Builds and independently verifies `moved_outer`, Shape 1/Shape 2 restitution
/// eligibility, and Version 2 `ElseHandle` outer-shell dismantles.
pub(crate) fn build_verify_ext(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    liveness: &ModuleLiveness,
    borrows: &BorrowPlan,
    outcomes: &ModuleOutcomes,
) -> Result<VerifyExt, RcPlanError> {
    let callee_restitute =
        compute_callee_restitute_map_with_calls(module, borrows, outcomes, &plan.restituted_calls);
    let mut ext = VerifyExt {
        region_moved_outer: BTreeMap::new(),
        dead_on_entry: BTreeMap::new(),
        gamma_consumed_by_source: BTreeMap::new(),
        else_shells: BTreeMap::new(),
        region_else_shell: BTreeMap::new(),
        else_owned_fwd: BTreeMap::new(),
        callee_restitute,
    };
    for &rid in plan.refill_sites.keys() {
        if module.regions.get(rid).is_none() {
            return Err(RcPlanError::MissingRegionPlan { region: rid });
        }
    }
    verify_moved_outer_table(module, plan, liveness, &mut ext)?;
    verify_else_nodes_ext(module, plan, liveness, outcomes, &mut ext)?;
    verify_gamma_restitutions_ext(module, plan, liveness, outcomes, &mut ext)?;
    Ok(ext)
}

fn verify_moved_outer_table(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    liveness: &ModuleLiveness,
    ext: &mut VerifyExt,
) -> Result<(), RcPlanError> {
    for (&nid, moved) in &plan.moved_outer {
        let Some(node) = module.nodes.get(nid) else {
            return Err(RcPlanError::MissingNodePlan { node: nid });
        };
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let mut seen = BTreeSet::new();
        for &ov in moved {
            if !seen.insert(ov) || ov.index() >= module.values.len() || !value_needs_rc(module, ov)
            {
                return Err(RcPlanError::InvalidRestitution {
                    region: node.region,
                    node: Some(nid),
                    value: ov,
                    reason: "invalid or duplicate value in moved_outer",
                });
            }
            if inputs.contains(&ov) {
                return Err(RcPlanError::InvalidRestitution {
                    region: node.region,
                    node: Some(nid),
                    value: ov,
                    reason: "moved_outer value cannot also be a direct node input",
                });
            }
            match node.kind {
                NodeKind::Gamma { branches } => {
                    let brs = module.gamma_branches(branches).unwrap_or(&[]);
                    if !brs.iter().any(|&b| outer_live_contains(liveness, b, ov)) {
                        return Err(RcPlanError::InvalidRestitution {
                            region: node.region,
                            node: Some(nid),
                            value: ov,
                            reason: "Gamma moved_outer value is not live in any branch",
                        });
                    }
                    for &br in brs {
                        ext.region_moved_outer.entry(br).or_default().push(ov);
                    }
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    if !outer_live_contains(liveness, body, ov) {
                        return Err(RcPlanError::InvalidRestitution {
                            region: node.region,
                            node: Some(nid),
                            value: ov,
                            reason: "ElseHandle moved_outer value is not live in body",
                        });
                    }
                    ext.region_moved_outer.entry(body).or_default().push(ov);
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        ext.dead_on_entry.entry(arm.handler).or_default().insert(ov);
                    }
                    if let Some(def_rid) = default_arm {
                        ext.dead_on_entry.entry(def_rid).or_default().insert(ov);
                    }
                }
                _ => {
                    return Err(RcPlanError::InvalidRestitution {
                        region: node.region,
                        node: Some(nid),
                        value: ov,
                        reason: "moved_outer is only valid on Gamma or ElseHandle nodes",
                    });
                }
            }
        }
    }
    Ok(())
}

fn verify_else_nodes_ext(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    liveness: &ModuleLiveness,
    outcomes: &ModuleOutcomes,
    ext: &mut VerifyExt,
) -> Result<(), RcPlanError> {
    for (nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } = node.kind
        else {
            continue;
        };
        record_else_owned_fwd(
            module,
            plan,
            liveness,
            outcomes,
            nid,
            body,
            arms,
            default_arm,
            ext,
        )?;
        record_else_outer_shell(module, plan, nid, body, arms, default_arm, ext)?;
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "independently validates forwarded Owned slots on ElseHandle nodes"
)]
fn record_else_owned_fwd(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    liveness: &ModuleLiveness,
    outcomes: &ModuleOutcomes,
    nid: NodeId,
    body: RegionId,
    arms: crate::ir::IdSpan,
    default_arm: Option<RegionId>,
    ext: &mut VerifyExt,
) -> Result<(), RcPlanError> {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let (Some(nops), Some(breg), Some(bplan)) =
        (plan.node(nid), module.regions.get(body), plan.region(body))
    else {
        return Ok(());
    };
    let arm_list: Vec<(SymId, RegionId)> = module
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| (a.atom, a.handler))
        .collect();

    for (k, &inp) in inputs.iter().enumerate() {
        let in_owned = nops.input_modes.get(k).copied() == Some(OwnershipMode::Owned);
        let bp_owned = bplan.param_modes.get(k).copied() == Some(OwnershipMode::Owned);
        if !in_owned && !bp_owned {
            continue;
        }
        let Some(&v_body) = breg.params.get(k) else {
            return Err(mode_err(body, nid, k));
        };
        let outer_captured = outer_live_contains(liveness, body, inp)
            || arm_list
                .iter()
                .any(|&(_, h_rid)| outer_live_contains(liveness, h_rid, inp))
            || default_arm.is_some_and(|d| outer_live_contains(liveness, d, inp));
        let valid = in_owned
            && bp_owned
            && value_needs_rc(module, inp)
            && inputs.iter().filter(|&&x| x == inp).count() == 1
            && !outer_captured
            && check_else_restitute_body_call(
                module,
                plan,
                liveness,
                outcomes,
                body,
                v_body,
                &arm_list,
                default_arm,
            );
        if !valid {
            return Err(mode_err(node_region(module, nid), nid, k));
        }
        ext.else_owned_fwd.entry(nid).or_default().insert(k);
        for &(_, h_rid) in &arm_list {
            if let Some(&hp) = module.regions.get(h_rid).and_then(|r| r.params.get(k + 1)) {
                ext.dead_on_entry.entry(h_rid).or_default().insert(hp);
            }
        }
        if let Some(def_rid) = default_arm
            && let Some(&dp) = module
                .regions
                .get(def_rid)
                .and_then(|r| r.params.get(k + 1))
        {
            ext.dead_on_entry.entry(def_rid).or_default().insert(dp);
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks single-consumer ElseBody outcome restitution eligibility"
)]
fn check_else_restitute_body_call(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    liveness: &ModuleLiveness,
    outcomes: &ModuleOutcomes,
    body: RegionId,
    v_body: ValueId,
    arm_list: &[(SymId, RegionId)],
    default_arm: Option<RegionId>,
) -> bool {
    let Some(call_nid) = else_body_result_node(module, body) else {
        return false;
    };
    let Some(call_slot) = single_owned_call_slot(module, plan, call_nid, v_body) else {
        return false;
    };
    let tags = outcomes.node_untouched_tags(module, call_nid, call_slot);
    if tags.is_empty() {
        return false;
    }
    if default_arm.is_some() && !tags.iter().all(|t| arm_list.iter().any(|&(a, _)| a == *t)) {
        return false;
    }
    !value_used_after_node_in_region(module, plan, liveness, body, call_nid, v_body)
}

fn record_else_outer_shell(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    nid: NodeId,
    body: RegionId,
    arms: crate::ir::IdSpan,
    default_arm: Option<RegionId>,
    ext: &mut VerifyExt,
) -> Result<(), RcPlanError> {
    let Some(breg) = module.regions.get(body) else {
        return Ok(());
    };
    let mut found: Option<ElseShellInfo> = None;
    let call_nid = else_body_result_node(module, body);
    for &bnid in &breg.nodes {
        let Some(nops) = plan.node(bnid) else {
            continue;
        };
        for &op in &nops.pre {
            if let RcOp::DismantleTake {
                agg,
                field_index,
                slot_mask,
                dst,
            } = op
                && module.values.get(agg).is_some_and(|d| d.region != body)
                && !ext.is_moved_outer_in(body, agg)
            {
                let Some(layout) = value_ownership_layout(module, agg) else {
                    return Err(RcPlanError::InvalidDismantle {
                        region: body,
                        node: Some(bnid),
                        agg,
                        reason: "ElseBody DismantleTake target has no aggregate ownership layout",
                    });
                };
                let Some(_cn) = call_nid else {
                    return Err(RcPlanError::InvalidDismantle {
                        region: body,
                        node: Some(bnid),
                        agg,
                        reason: "ElseBody outer DismantleTake requires a result call node",
                    });
                };
                if found.is_some()
                    || module
                        .node_inputs(nid)
                        .is_some_and(|ins| ins.contains(&agg))
                {
                    return Err(RcPlanError::InvalidDismantle {
                        region: body,
                        node: Some(bnid),
                        agg,
                        reason: "multiple or forwarded outer DismantleTake ops in ElseBody",
                    });
                }
                found = Some(ElseShellInfo {
                    agg,
                    field_index,
                    taken_mask: slot_mask,
                    full_mask: layout.full_mask,
                    body_dst: dst,
                });
            }
        }
    }
    if let Some(info) = found {
        ext.else_shells.insert(nid, info);
        ext.region_else_shell.insert(body, (info, true));
        for arm in module.else_arms(arms).unwrap_or(&[]) {
            ext.region_else_shell.insert(arm.handler, (info, false));
        }
        if let Some(def_rid) = default_arm {
            ext.region_else_shell.insert(def_rid, (info, false));
        }
    }
    Ok(())
}

pub(crate) fn outer_live_contains(liveness: &ModuleLiveness, rid: RegionId, vid: ValueId) -> bool {
    liveness
        .region(rid)
        .is_some_and(|r| r.outer_live_in.binary_search(&vid).is_ok())
}

pub(crate) fn else_body_result_node(module: &ZirModule, body: RegionId) -> Option<NodeId> {
    let breg = module.regions.get(body)?;
    if breg.results.len() != 1 {
        return None;
    }
    let res = breg.results[0];
    let def = module.values.get(res)?;
    if def.region != body {
        return None;
    }
    match def.origin {
        ValueOrigin::NodeOutput { node, index: 0 } => Some(node),
        _ => None,
    }
}

pub(crate) fn single_owned_call_slot(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    call_nid: NodeId,
    val: ValueId,
) -> Option<usize> {
    let inputs = module.node_inputs(call_nid)?;
    let modes = &plan.node(call_nid)?.input_modes;
    let mut found: Option<usize> = None;
    for (slot, &inp) in inputs.iter().enumerate() {
        if inp == val {
            if found.is_some()
                || slot >= 64
                || modes.get(slot).copied() != Some(OwnershipMode::Owned)
            {
                return None;
            }
            found = Some(slot);
        }
    }
    found
}

pub(crate) fn value_used_after_node_in_region(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    liveness: &ModuleLiveness,
    rid: RegionId,
    target_nid: NodeId,
    val: ValueId,
) -> bool {
    let Some(order) = plan.region(rid).map(|r| r.node_order.as_slice()) else {
        return true;
    };
    let Some(pos) = order.iter().position(|&n| n == target_nid) else {
        return true;
    };
    order[pos + 1..].iter().any(|&nid| {
        module
            .node_inputs(nid)
            .is_some_and(|ins| ins.contains(&val))
            || node_children_mention(module, liveness, nid, val)
    })
}

fn node_region(module: &ZirModule, nid: NodeId) -> RegionId {
    module.nodes.get(nid).map_or(RegionId(0), |n| n.region)
}

const fn mode_err(region: RegionId, node: NodeId, slot: usize) -> RcPlanError {
    RcPlanError::ModeMismatch {
        region,
        node,
        slot,
        expected: OwnershipMode::Borrowed,
        got: OwnershipMode::Owned,
    }
}
