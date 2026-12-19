//! Static aliasing refinement (`Unique`, `Borrowed`, `Shared`) for Perceus RC plans.
//!
//! Runs two `O(V + E)` passes over the region forest:
//! 1. Preorder pass marking freshly-allocated values `Unique`, borrowed parameters
//!    `Borrowed`, duplicated values `Shared`, and forwarding `Unique` across owned
//!    `Gamma`/`ElseHandle` inputs.
//! 2. Postorder pass proving `Unique` on `Gamma`/`ElseHandle` outputs when every
//!    contributing branch yields a statically unique value.

use std::collections::BTreeSet;

use zed_ds::{BitSet, DenseMap, Id};

use crate::facts::{AliasClass, EdgeFact};
use crate::ir::{NodeKind, PortOp, RegionId, ValueId, ZirModule};
use crate::prim_meta::prim_produces_unique;
use crate::rc_borrow::{BorrowPlan, value_needs_rc};
use crate::rc_liveness::ModuleLiveness;
use crate::rc_model::{ModuleRcPlan, RegionRcPlan};
use crate::rc_plan::OwnershipMode;

/// Sanitizes an untrusted input [`EdgeFact`]'s alias class (`PB10 P1-3`):
/// `Unique` must be proven by alias refinement rather than trusted from input IR.
#[inline]
pub(crate) const fn input_alias(f: &EdgeFact) -> AliasClass {
    match f.alias {
        AliasClass::Unique => AliasClass::Unknown,
        other => other,
    }
}

/// Writes proven static [`AliasClass`] refinements (`Unique`, `Borrowed`, `Shared`)
/// from `plan` onto `module.edge_facts`, clearing any unverified input `Unique` claim.
pub fn apply_alias_facts(module: &mut ZirModule, plan: &ModuleRcPlan) {
    for (idx, fact) in module.edge_facts.iter_mut().enumerate() {
        let vid = ValueId(u32::try_from(idx).unwrap_or(u32::MAX));
        let alias = plan.alias(vid);
        if alias != AliasClass::Unknown || fact.alias == AliasClass::Unique {
            fact.alias = alias;
        }
    }
}

pub(crate) fn refine_all_aliases(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    borrows: &BorrowPlan,
    regions: &DenseMap<RegionId, RegionRcPlan>,
    was_duped: &BitSet,
    aliases: &mut DenseMap<ValueId, AliasClass>,
) {
    for &rid in liveness.region_postorder.iter().rev() {
        if let Some(rplan) = regions.get(rid) {
            refine_region_local_aliases(
                module,
                rid,
                &rplan.param_modes,
                &rplan.entry_ops,
                was_duped,
                aliases,
            );
            propagate_unique_to_children(module, rid, borrows, was_duped, aliases);
        }
    }
    for &rid in &liveness.region_postorder {
        for &nid in module
            .regions
            .get(rid)
            .map_or(&[][..], |r| r.nodes.as_slice())
        {
            if let Some(node) = module.nodes.get(nid) {
                for (out_idx, &out) in module.node_outputs(nid).unwrap_or(&[]).iter().enumerate() {
                    if value_needs_rc(module, out)
                        && !was_duped.contains(out.index())
                        && node_produces_unique(module, node.kind, out_idx, aliases)
                    {
                        aliases.insert(out, AliasClass::Unique);
                    }
                }
            }
        }
    }
}

fn refine_region_local_aliases(
    module: &ZirModule,
    rid: RegionId,
    param_modes: &[OwnershipMode],
    regions_entry_ops: &[crate::rc_reuse::RcOp],
    was_duped: &BitSet,
    aliases: &mut DenseMap<ValueId, AliasClass>,
) {
    if let Some(region) = module.regions.get(rid) {
        let restituted_set: BTreeSet<ValueId> = regions_entry_ops
            .iter()
            .filter_map(|op| match *op {
                crate::rc_reuse::RcOp::Restitute { value, .. } => Some(value),
                _ => None,
            })
            .collect();
        for (idx, &p) in region.params.iter().enumerate() {
            if !value_needs_rc(module, p) {
                continue;
            }
            let cur = aliases.get(p).copied().unwrap_or(AliasClass::Unknown);
            let is_restituted = restituted_set.contains(&p);
            let refined = if param_modes.get(idx).copied() == Some(OwnershipMode::Borrowed)
                && !is_restituted
            {
                AliasClass::Borrowed
            } else if was_duped.contains(p.index()) {
                AliasClass::Shared
            } else {
                cur
            };
            aliases.insert(p, refined);
        }

        for &nid in &region.nodes {
            if let Some(node) = module.nodes.get(nid) {
                for (out_idx, &out) in module.node_outputs(nid).unwrap_or(&[]).iter().enumerate() {
                    if !value_needs_rc(module, out) {
                        continue;
                    }
                    let refined = if was_duped.contains(out.index())
                        || matches!(node.kind, NodeKind::Const(_))
                    {
                        AliasClass::Shared
                    } else if node_produces_unique(module, node.kind, out_idx, aliases) {
                        AliasClass::Unique
                    } else {
                        module
                            .edge_fact(out)
                            .map_or(AliasClass::Unknown, input_alias)
                    };
                    aliases.insert(out, refined);
                }
            }
        }
    }
}

fn propagate_unique_to_children(
    module: &ZirModule,
    rid: RegionId,
    borrows: &BorrowPlan,
    was_duped: &BitSet,
    aliases: &mut DenseMap<ValueId, AliasClass>,
) {
    for &nid in module
        .regions
        .get(rid)
        .map_or(&[][..], |r| r.nodes.as_slice())
    {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        if let NodeKind::Gamma { branches } = node.kind {
            let inputs = module.node_inputs(nid).unwrap_or(&[]);
            let modes = borrows.node_inputs(nid);
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            for (slot, &fwd) in inputs.iter().skip(1).enumerate() {
                if modes.get(slot + 1).copied() != Some(OwnershipMode::Owned) {
                    continue;
                }
                let fwd_alias = aliases.get(fwd).copied().unwrap_or(AliasClass::Unknown);
                let propagated =
                    if was_duped.contains(fwd.index()) || fwd_alias == AliasClass::Shared {
                        Some(AliasClass::Shared)
                    } else if fwd_alias == AliasClass::Unique {
                        Some(AliasClass::Unique)
                    } else {
                        None
                    };
                if let Some(alias) = propagated {
                    for &br in brs {
                        mark_param_alias(module, br, slot, alias, was_duped, aliases);
                    }
                }
            }
        } else if let NodeKind::Theta { body } = node.kind {
            propagate_theta_param_aliases(module, nid, body, was_duped, aliases);
        }
    }
}

fn propagate_theta_param_aliases(
    module: &ZirModule,
    nid: crate::ir::NodeId,
    body: RegionId,
    was_duped: &BitSet,
    aliases: &mut DenseMap<ValueId, AliasClass>,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let Some(breg) = module.regions.get(body) else {
        return;
    };
    for (slot, &init) in inputs.iter().enumerate() {
        let Some(&param) = breg.params.get(slot) else {
            continue;
        };
        if !value_needs_rc(module, param) || was_duped.contains(param.index()) {
            continue;
        }
        let init_alias = aliases.get(init).copied().unwrap_or(AliasClass::Unknown);
        if was_duped.contains(init.index()) || init_alias == AliasClass::Shared {
            aliases.insert(param, AliasClass::Shared);
            continue;
        }
        if init_alias == AliasClass::Unique
            && let Some(&next) = breg.results.get(slot + 1)
            && (next == param
                || !value_needs_rc(module, next)
                || aliases.get(next).copied() == Some(AliasClass::Unique))
        {
            aliases.insert(param, AliasClass::Unique);
        }
    }
}

fn mark_param_alias(
    module: &ZirModule,
    rid: RegionId,
    slot: usize,
    alias: AliasClass,
    was_duped: &BitSet,
    aliases: &mut DenseMap<ValueId, AliasClass>,
) {
    if let Some(&p) = module.regions.get(rid).and_then(|r| r.params.get(slot))
        && (alias == AliasClass::Shared || !was_duped.contains(p.index()))
    {
        aliases.insert(p, alias);
    }
}

fn node_produces_unique(
    module: &ZirModule,
    kind: NodeKind,
    out_idx: usize,
    aliases: &DenseMap<ValueId, AliasClass>,
) -> bool {
    match kind {
        NodeKind::Lambda { .. } => true,
        NodeKind::Const(_) => false,
        NodeKind::Prim(op) => prim_produces_unique(op),
        NodeKind::PortCall {
            op: PortOp::Read | PortOp::Sync,
            ..
        } => true,
        NodeKind::Gamma { branches } => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            !brs.is_empty()
                && brs
                    .iter()
                    .all(|&br| region_result_unique(module, br, out_idx, aliases))
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            region_result_unique(module, body, out_idx, aliases)
                && module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .all(|arm| region_result_unique(module, arm.handler, out_idx, aliases))
                && default_arm.is_none_or(|d| region_result_unique(module, d, out_idx, aliases))
        }
        NodeKind::Apply { .. }
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
        | NodeKind::Theta { .. }
        | NodeKind::PortCall {
            op: PortOp::Push, ..
        }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => false,
    }
}

fn region_result_unique(
    module: &ZirModule,
    rid: RegionId,
    out_idx: usize,
    aliases: &DenseMap<ValueId, AliasClass>,
) -> bool {
    module
        .regions
        .get(rid)
        .and_then(|r| r.results.get(out_idx))
        .is_some_and(|&v| {
            !value_needs_rc(module, v) || aliases.get(v).copied() == Some(AliasClass::Unique)
        })
}
