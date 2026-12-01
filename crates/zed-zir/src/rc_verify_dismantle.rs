//! Independent verification of §2.4.2 residual-shell dismantle invariants
//! (`DismantleTake`, `DropResidual`, `ShellRefill`, and `RecordWith` refill chains).

use std::collections::BTreeMap;

use zed_ds::Id;

use crate::ir::{IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};
use crate::rc_dismantle_layout::{AggregateOwnershipLayout, value_ownership_layout};
use crate::rc_model::{ModuleRcPlan, RcPlanError};
use crate::rc_outcomes::ShellRefill;
use crate::rc_reuse::RcOp;
use crate::rc_verify::VerifyState;
use crate::rc_verify_ext::{ElseShellInfo, VerifyExt, else_body_result_node};
use crate::rc_verify_modes::check_rc_target;

/// Applies and validates an [`RcOp::DismantleTake`] in `pre_ops` of a projection node.
#[expect(
    clippy::too_many_arguments,
    reason = "validates projection layout, ownership, and updates residual slot bitmask"
)]
pub(crate) fn verify_dismantle_take_op(
    module: &ZirModule,
    ext: &VerifyExt,
    rid: RegionId,
    current_node: Option<NodeId>,
    allow_pre: bool,
    agg: ValueId,
    field_index: u32,
    slot_mask: u64,
    dst: ValueId,
    st: &mut VerifyState,
) -> Result<(), RcPlanError> {
    let (true, Some(nid)) = (allow_pre, current_node) else {
        return Err(dis_err(
            rid,
            current_node,
            agg,
            "DismantleTake is only valid in pre_ops of its projection node",
        ));
    };
    let layout =
        validate_dismantle_take_target(module, rid, nid, agg, field_index, slot_mask, dst)?;
    if ext.callee_restitute.is_restitutable_value(rid, agg) {
        return Err(dis_err(
            rid,
            current_node,
            agg,
            "DismantleTake is forbidden on a restitutable callee parameter",
        ));
    }
    let is_else_shell = ext
        .else_shells_for_region(rid)
        .is_some_and(|(shs, _)| shs.contains_key(&agg));
    if !is_else_shell && st.owned[agg.index()] != 1 {
        return Err(dis_err(
            rid,
            current_node,
            agg,
            "DismantleTake requires unique owned credit (owned == 1) on aggregate",
        ));
    }
    let cur_mask = st.residual_mask[agg.index()].unwrap_or(layout.full_mask);
    if (cur_mask & slot_mask) != slot_mask {
        return Err(dis_err(
            rid,
            current_node,
            agg,
            "DismantleTake targets an already-taken slot (double take)",
        ));
    }
    st.set_residual(agg, Some(cur_mask & !slot_mask));
    st.step_taken_field = Some((agg, slot_mask));
    Ok(())
}

/// Applies and validates an [`RcOp::DropResidual`] against the exact remaining slot mask.
pub(crate) fn verify_drop_residual_op(
    module: &ZirModule,
    rid: RegionId,
    current_node: Option<NodeId>,
    agg: ValueId,
    remaining_mask: u64,
    st: &mut VerifyState,
) -> Result<(), RcPlanError> {
    check_rc_target(
        module,
        rid,
        agg,
        RcOp::DropResidual {
            agg,
            remaining_mask,
        },
    )?;
    if st.owned[agg.index()] == 0 {
        return Err(RcPlanError::DoubleFreeOrDropUnowned {
            region: rid,
            value: agg,
            node: current_node,
        });
    }
    let Some(actual) = st.residual_mask[agg.index()] else {
        return Err(dis_err(
            rid,
            current_node,
            agg,
            "DropResidual on aggregate that has no dismantled residual shell",
        ));
    };
    if actual != remaining_mask {
        return Err(dis_err(
            rid,
            current_node,
            agg,
            "DropResidual remaining_mask disagrees with un-taken ownership slots",
        ));
    }
    st.owned[agg.index()] -= 1;
    st.residual_mask[agg.index()] = None;
    Ok(())
}

/// Validates and applies `plan.region_refills(rid)` immediately after `entry_ops`.
pub(crate) fn verify_region_refills(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    ext: &VerifyExt,
    rid: RegionId,
    st: &mut VerifyState,
) -> Result<(), RcPlanError> {
    for rf in plan.region_refills(rid) {
        let full_mask = validate_shell_refill_entry(module, ext, rid, rf)?;
        if st.owned[rf.value.index()] == 0 {
            return Err(dis_err(
                rid,
                None,
                rf.agg,
                "ShellRefill lacks ownership credit on restituted field value",
            ));
        }
        let Some(cur) = st.residual_mask[rf.agg.index()] else {
            return Err(dis_err(
                rid,
                None,
                rf.agg,
                "ShellRefill targets aggregate that is not a residual shell",
            ));
        };
        if (cur & rf.slot_mask) != 0 {
            return Err(dis_err(
                rid,
                None,
                rf.agg,
                "ShellRefill attempts to refill an already-occupied slot",
            ));
        }
        st.owned[rf.value.index()] -= 1;
        let restored = cur | rf.slot_mask;
        st.set_residual(rf.agg, (restored != full_mask).then_some(restored));
    }
    Ok(())
}

/// Validates a node operand `inp` when `st.residual_mask[inp]` is `Some(rem)`.
/// Returns `Some(next_out_mask)` when a `RecordWith(sym)` refills `inp` and its
/// output remains an incomplete residual shell along a multi-field refill chain.
pub(crate) fn verify_residual_input_use(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    slot: usize,
    inp: ValueId,
    st: &mut VerifyState,
) -> Result<Option<u64>, RcPlanError> {
    let Some(rem) = st.residual_mask[inp.index()] else {
        return Ok(None);
    };
    match kind {
        NodeKind::Prim(op @ (PrimOp::RecordGet(_) | PrimOp::TupleGet(_))) if slot == 0 => {
            let (_, info) = require_residual_field(module, rid, nid, inp, op)?;
            let ok = info.slot_count == 0
                || (rem & info.mask) == info.mask
                || st.step_taken_field == Some((inp, info.mask));
            if !ok {
                return Err(dis_err(
                    rid,
                    Some(nid),
                    inp,
                    "read of already-taken field from residual shell",
                ));
            }
            Ok(None)
        }
        NodeKind::Prim(op @ PrimOp::RecordWith(_)) if slot == 0 => {
            let (layout, info) = require_residual_field(module, rid, nid, inp, op)?;
            st.residual_mask[inp.index()] = None;
            let next = rem | info.mask;
            Ok((next != layout.full_mask).then_some(next))
        }
        _ => Err(dis_err(
            rid,
            Some(nid),
            inp,
            "incomplete residual shell passed to non-refill consumer",
        )),
    }
}

fn require_residual_field(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    inp: ValueId,
    op: PrimOp,
) -> Result<(AggregateOwnershipLayout, crate::FieldSlotInfo), RcPlanError> {
    let Some(layout) = value_ownership_layout(module, inp) else {
        return Err(dis_err(
            rid,
            Some(nid),
            inp,
            "residual shell op lacks aggregate layout",
        ));
    };
    let Some(info) = layout.field_for_op(op) else {
        return Err(dis_err(
            rid,
            Some(nid),
            inp,
            "residual shell op references invalid field",
        ));
    };
    Ok((layout, info))
}

/// Validates and applies parent-region `ElseHandle` outer-shell dismantle transitions.
pub(crate) fn verify_else_shell_parent_step(
    ext: &VerifyExt,
    rid: RegionId,
    nid: NodeId,
    st: &mut VerifyState,
) -> Result<(), RcPlanError> {
    let Some(shells) = ext.else_shells_for_node(nid) else {
        return Ok(());
    };
    for shell in shells.values() {
        if st.owned[shell.agg.index()] != 1 {
            return Err(dis_err(
                rid,
                Some(nid),
                shell.agg,
                "ElseHandle outer-shell dismantle requires unique owned aggregate in parent",
            ));
        }
        let cur = st.residual_mask[shell.agg.index()].unwrap_or(shell.full_mask);
        if (cur & shell.taken_mask) != shell.taken_mask {
            return Err(dis_err(
                rid,
                Some(nid),
                shell.agg,
                "ElseHandle outer-shell dismantle targets already-taken slot",
            ));
        }
        st.set_residual(shell.agg, Some(cur & !shell.taken_mask));
    }
    Ok(())
}

fn validate_dismantle_take_target(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    agg: ValueId,
    field_index: u32,
    slot_mask: u64,
    dst: ValueId,
) -> Result<AggregateOwnershipLayout, RcPlanError> {
    let op = RcOp::DismantleTake {
        agg,
        field_index,
        slot_mask,
        dst,
    };
    check_rc_target(module, rid, agg, op)?;
    check_rc_target(module, rid, dst, op)?;
    let Some(node) = module.nodes.get(nid) else {
        return Err(RcPlanError::MissingNodePlan { node: nid });
    };
    let NodeKind::Prim(pop @ (PrimOp::RecordGet(_) | PrimOp::TupleGet(_))) = node.kind else {
        return Err(dis_err(
            rid,
            Some(nid),
            agg,
            "DismantleTake target node must be RecordGet or TupleGet",
        ));
    };
    if module.node_inputs(nid).and_then(|i| i.first()) != Some(&agg)
        || module.node_outputs(nid).and_then(|o| o.first()) != Some(&dst)
    {
        return Err(dis_err(
            rid,
            Some(nid),
            agg,
            "DismantleTake agg/dst does not match projection node input/output",
        ));
    }
    let Some(layout) = value_ownership_layout(module, agg) else {
        return Err(dis_err(
            rid,
            Some(nid),
            agg,
            "DismantleTake target is not a dismantle-eligible Record or Tuple",
        ));
    };
    let Some(info) = layout.field_for_op(pop) else {
        return Err(dis_err(
            rid,
            Some(nid),
            agg,
            "DismantleTake field does not exist in aggregate layout",
        ));
    };
    if info.field_index != field_index || info.mask != slot_mask || slot_mask == 0 {
        return Err(dis_err(
            rid,
            Some(nid),
            agg,
            "DismantleTake field_index or slot_mask disagrees with layout",
        ));
    }
    Ok(layout)
}

fn validate_shell_refill_entry(
    module: &ZirModule,
    ext: &VerifyExt,
    rid: RegionId,
    rf: &ShellRefill,
) -> Result<u64, RcPlanError> {
    let Some((shells, false)) = ext.else_shells_for_region(rid) else {
        return Err(dis_err(
            rid,
            None,
            rf.agg,
            "ShellRefill is only valid on an ElseHandle handler matching an ElseBody dismantle",
        ));
    };
    let Some(layout) = value_ownership_layout(module, rf.agg) else {
        return Err(dis_err(
            rid,
            None,
            rf.agg,
            "ShellRefill target has no aggregate ownership layout",
        ));
    };
    let field_ok = layout
        .fields
        .get(rf.field_index as usize)
        .is_some_and(|f| f.field_name == rf.field_name && f.mask == rf.slot_mask);
    let shell_ok = shells.get(&rf.agg).is_some_and(|shell| {
        shell.body_dst == rf.value
            && shell.field_index == rf.field_index
            && shell.taken_mask == rf.slot_mask
    });
    if !field_ok || !shell_ok {
        return Err(dis_err(
            rid,
            None,
            rf.agg,
            "ShellRefill descriptor disagrees with ElseBody DismantleTake",
        ));
    }
    Ok(layout.full_mask)
}

/// Records every independent outer-aggregate `DismantleTake` shell inside an
/// `ElseHandle` body, keyed by `(ElseHandle, agg)`, and propagates the shell
/// map to the body, explicit handler arms, and optional `default_arm`.
pub(crate) fn record_else_outer_shell(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    nid: NodeId,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    ext: &mut VerifyExt,
) -> Result<(), RcPlanError> {
    let Some(breg) = module.regions.get(body) else {
        return Ok(());
    };
    let mut found: BTreeMap<ValueId, ElseShellInfo> = BTreeMap::new();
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
                    return Err(dis_err(
                        body,
                        Some(bnid),
                        agg,
                        "ElseBody DismantleTake target has no aggregate ownership layout",
                    ));
                };
                if call_nid.is_none() {
                    return Err(dis_err(
                        body,
                        Some(bnid),
                        agg,
                        "ElseBody outer DismantleTake requires a result call node",
                    ));
                }
                if found.contains_key(&agg)
                    || module
                        .node_inputs(nid)
                        .is_some_and(|ins| ins.contains(&agg))
                {
                    return Err(dis_err(
                        body,
                        Some(bnid),
                        agg,
                        "duplicate or forwarded outer DismantleTake for aggregate in ElseBody",
                    ));
                }
                found.insert(
                    agg,
                    ElseShellInfo {
                        agg,
                        field_index,
                        taken_mask: slot_mask,
                        full_mask: layout.full_mask,
                        body_dst: dst,
                    },
                );
            }
        }
    }
    if !found.is_empty() {
        register_else_shells(module, nid, body, arms, default_arm, found, ext);
    }
    Ok(())
}

fn register_else_shells(
    module: &ZirModule,
    nid: NodeId,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    found: BTreeMap<ValueId, ElseShellInfo>,
    ext: &mut VerifyExt,
) {
    ext.else_shells.insert(nid, found.clone());
    ext.region_else_shells.insert(body, (found.clone(), true));
    for arm in module.else_arms(arms).unwrap_or(&[]) {
        ext.region_else_shells
            .insert(arm.handler, (found.clone(), false));
    }
    if let Some(def_rid) = default_arm {
        ext.region_else_shells.insert(def_rid, (found, false));
    }
}

const fn dis_err(
    region: RegionId,
    node: Option<NodeId>,
    agg: ValueId,
    reason: &'static str,
) -> RcPlanError {
    RcPlanError::InvalidDismantle {
        region,
        node,
        agg,
        reason,
    }
}
