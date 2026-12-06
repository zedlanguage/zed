//! Cross-region ABI, function-table, and operand ownership-mode verification.

use zed_ds::Id;

use crate::error::ZirError;
use crate::ir::{
    ApplyTarget, NodeId, NodeKind, PortOp, PrimOp, Region, RegionId, ValueId, ZirModule,
};
use crate::prim_meta::prim_consumes_slot;
use crate::rc_borrow::value_needs_rc;
use crate::rc_model::{ModuleRcPlan, RcPlanError, RegionRcPlan};
use crate::rc_plan::OwnershipMode;
use crate::rc_reuse::RcOp;

/// Validates that an [`RcOp`] targets an in-bounds, RC-tracked [`ValueId`].
pub(crate) fn check_rc_target(
    module: &ZirModule,
    rid: RegionId,
    vid: ValueId,
    op: RcOp,
) -> Result<(), RcPlanError> {
    if vid.index() >= module.values.len() {
        return Err(RcPlanError::InvalidZir(ZirError::ValueOutOfBounds {
            value: vid,
            count: module.values.len(),
        }));
    }
    if !value_needs_rc(module, vid) {
        return Err(RcPlanError::RcOpOnScalar {
            region: rid,
            value: vid,
            op,
        });
    }
    Ok(())
}

/// Verifies `func_param_modes`, scalar parameter modes, and every node operand
/// and child-region parameter ownership contract across `module`.
pub(crate) fn verify_cross_region_modes(
    module: &ZirModule,
    plan: &ModuleRcPlan,
) -> Result<(), RcPlanError> {
    verify_func_and_scalar_param_modes(module, plan)?;
    for (rid, region) in module.regions.iter_enumerated() {
        for &nid in &region.nodes {
            if let Some(node) = module.nodes.get(nid) {
                let nops = plan
                    .node(nid)
                    .ok_or(RcPlanError::MissingNodePlan { node: nid })?;
                let inputs = module.node_inputs(nid).unwrap_or(&[]);
                verify_node_modes(module, plan, rid, nid, node.kind, inputs, &nops.input_modes)?;
            }
        }
    }
    Ok(())
}

fn verify_func_and_scalar_param_modes(
    module: &ZirModule,
    plan: &ModuleRcPlan,
) -> Result<(), RcPlanError> {
    for (fid, func) in module.funcs.iter_enumerated() {
        let body_plan = plan
            .region(func.body)
            .ok_or(RcPlanError::MissingRegionPlan { region: func.body })?;
        if plan.func_param_modes.get(fid) != Some(&body_plan.param_modes) {
            return Err(RcPlanError::FuncParamModesMismatch {
                func: fid,
                region: func.body,
            });
        }
    }
    for (rid, region) in module.regions.iter_enumerated() {
        let rplan = plan
            .region(rid)
            .ok_or(RcPlanError::MissingRegionPlan { region: rid })?;
        for (slot, (&param, &mode)) in region
            .params
            .iter()
            .zip(rplan.param_modes.iter())
            .enumerate()
        {
            if !value_needs_rc(module, param) && mode != OwnershipMode::Borrowed {
                return Err(RcPlanError::ModeMismatch {
                    region: rid,
                    node: NodeId(0),
                    slot,
                    expected: OwnershipMode::Borrowed,
                    got: mode,
                });
            }
        }
    }
    Ok(())
}

fn region_and_plan<'a>(
    module: &'a ZirModule,
    plan: &'a ModuleRcPlan,
    rid: RegionId,
) -> Result<(&'a Region, &'a RegionRcPlan), RcPlanError> {
    let reg = module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
        region: rid,
        count: module.regions.len(),
    })?;
    let rplan = plan
        .region(rid)
        .ok_or(RcPlanError::MissingRegionPlan { region: rid })?;
    Ok((reg, rplan))
}

fn verify_node_modes(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    inputs: &[ValueId],
    in_modes: &[OwnershipMode],
) -> Result<(), RcPlanError> {
    // Every unboxed scalar input slot must always be Borrowed.
    for (slot, (&inp, &mode)) in inputs.iter().zip(in_modes.iter()).enumerate() {
        if !value_needs_rc(module, inp) && mode != OwnershipMode::Borrowed {
            return Err(RcPlanError::ModeMismatch {
                region: rid,
                node: nid,
                slot,
                expected: OwnershipMode::Borrowed,
                got: mode,
            });
        }
    }

    match kind {
        NodeKind::Prim(op) => verify_prim_modes(module, rid, nid, op, inputs, in_modes),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            if let Some(func) = module.funcs.get(fid) {
                check_forwarded_modes(module, plan, rid, nid, func.body, inputs, in_modes, 0, 0)?;
            }
            Ok(())
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        }
        | NodeKind::PortCall {
            op: PortOp::Push | PortOp::Sync,
            ..
        } => {
            expect_borrowed_range(rid, nid, in_modes, 0..1.min(in_modes.len()))?;
            expect_rc_owned_slots(module, rid, nid, inputs, in_modes, 1)
        }
        NodeKind::Gamma { branches } => {
            expect_borrowed_range(rid, nid, in_modes, 0..1.min(in_modes.len()))?;
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                check_forwarded_modes(module, plan, rid, nid, br, inputs, in_modes, 1, 0)?;
            }
            Ok(())
        }
        NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            expect_borrowed_range(rid, nid, in_modes, 0..in_modes.len())?;
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                let (_, bplan) = region_and_plan(module, plan, br)?;
                expect_borrowed_range(br, nid, &bplan.param_modes, 0..bplan.param_modes.len())?;
            }
            Ok(())
        }
        NodeKind::Theta { body } => {
            verify_theta_modes(module, plan, rid, nid, body, inputs, in_modes)
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => verify_else_modes(module, plan, nid, body, arms, default_arm),
        NodeKind::Lambda {
            body, param_count, ..
        } => verify_lambda_modes(module, plan, rid, nid, body, param_count, inputs, in_modes),
        NodeKind::Const(_)
        | NodeKind::PortCall {
            op: PortOp::Read, ..
        }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => expect_borrowed_range(rid, nid, in_modes, 0..in_modes.len()),
    }
}

fn verify_prim_modes(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
    in_modes: &[OwnershipMode],
) -> Result<(), RcPlanError> {
    for (slot, (&inp, &got)) in inputs.iter().zip(in_modes.iter()).enumerate() {
        let expected = if value_needs_rc(module, inp) && prim_consumes_slot(op, slot) {
            OwnershipMode::Owned
        } else {
            OwnershipMode::Borrowed
        };
        if got != expected {
            return Err(RcPlanError::ModeMismatch {
                region: rid,
                node: nid,
                slot,
                expected,
                got,
            });
        }
    }
    Ok(())
}

fn expect_borrowed_range(
    rid: RegionId,
    nid: NodeId,
    modes: &[OwnershipMode],
    range: std::ops::Range<usize>,
) -> Result<(), RcPlanError> {
    for slot in range {
        if modes[slot] != OwnershipMode::Borrowed {
            return Err(RcPlanError::ModeMismatch {
                region: rid,
                node: nid,
                slot,
                expected: OwnershipMode::Borrowed,
                got: modes[slot],
            });
        }
    }
    Ok(())
}

fn expect_rc_owned_slots(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    inputs: &[ValueId],
    in_modes: &[OwnershipMode],
    start: usize,
) -> Result<(), RcPlanError> {
    for (offset, &inp) in inputs.iter().skip(start).enumerate() {
        let slot = start + offset;
        if value_needs_rc(module, inp) && in_modes[slot] != OwnershipMode::Owned {
            return Err(RcPlanError::ModeMismatch {
                region: rid,
                node: nid,
                slot,
                expected: OwnershipMode::Owned,
                got: in_modes[slot],
            });
        }
    }
    Ok(())
}

fn verify_theta_modes(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    inputs: &[ValueId],
    in_modes: &[OwnershipMode],
) -> Result<(), RcPlanError> {
    expect_rc_owned_slots(module, rid, nid, inputs, in_modes, 0)?;
    let (breg, bplan) = region_and_plan(module, plan, body)?;
    for (slot, &param) in breg.params.iter().enumerate() {
        if value_needs_rc(module, param) && bplan.param_modes[slot] != OwnershipMode::Owned {
            return Err(RcPlanError::ModeMismatch {
                region: body,
                node: nid,
                slot,
                expected: OwnershipMode::Owned,
                got: bplan.param_modes[slot],
            });
        }
    }
    check_forwarded_modes(module, plan, rid, nid, body, inputs, in_modes, 0, 0)
}

/// Validates `ElseHandle` child region plans and handler parameter modes
/// (forwarded `in_modes` and `body.param_modes` are already verified against
/// `VerifyExt::else_owned_fwd` in `rc_verify_ext::record_else_owned_fwd`).
fn verify_else_modes(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    nid: NodeId,
    body: RegionId,
    arms: crate::ir::IdSpan,
    default_arm: Option<RegionId>,
) -> Result<(), RcPlanError> {
    let _ = region_and_plan(module, plan, body)?;
    for arm in module.else_arms(arms).unwrap_or(&[]) {
        verify_handler_modes(module, plan, nid, arm.handler)?;
    }
    if let Some(def_rid) = default_arm {
        verify_handler_modes(module, plan, nid, def_rid)?;
    }
    Ok(())
}

fn verify_handler_modes(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    nid: NodeId,
    handler: RegionId,
) -> Result<(), RcPlanError> {
    let (hreg, hplan) = region_and_plan(module, plan, handler)?;
    if let Some(&atom_p) = hreg.params.first()
        && value_needs_rc(module, atom_p)
        && hplan.param_modes[0] != OwnershipMode::Owned
    {
        return Err(RcPlanError::ModeMismatch {
            region: handler,
            node: nid,
            slot: 0,
            expected: OwnershipMode::Owned,
            got: hplan.param_modes[0],
        });
    }
    expect_borrowed_range(handler, nid, &hplan.param_modes, 1..hplan.param_modes.len())
}

#[expect(
    clippy::too_many_arguments,
    reason = "Lambda ABI verifier checks individual owned captures, owned call params, and borrowed env params"
)]
fn verify_lambda_modes(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    param_count: u32,
    inputs: &[ValueId],
    in_modes: &[OwnershipMode],
) -> Result<(), RcPlanError> {
    expect_rc_owned_slots(module, rid, nid, inputs, in_modes, 0)?;
    let (lam_reg, lam_plan) = region_and_plan(module, plan, body)?;
    let p_cnt = param_count as usize;
    for (idx, (&param, &mode)) in lam_reg
        .params
        .iter()
        .zip(lam_plan.param_modes.iter())
        .enumerate()
    {
        if idx < p_cnt {
            if value_needs_rc(module, param) && mode != OwnershipMode::Owned {
                return Err(RcPlanError::ModeMismatch {
                    region: body,
                    node: nid,
                    slot: idx,
                    expected: OwnershipMode::Owned,
                    got: mode,
                });
            }
        } else if mode != OwnershipMode::Borrowed {
            return Err(RcPlanError::ModeMismatch {
                region: body,
                node: nid,
                slot: idx,
                expected: OwnershipMode::Borrowed,
                got: mode,
            });
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks input-to-child-region parameter ownership agreement for Direct Apply/Gamma/Theta"
)]
fn check_forwarded_modes(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    rid: RegionId,
    nid: NodeId,
    child: RegionId,
    inputs: &[ValueId],
    in_modes: &[OwnershipMode],
    input_offset: usize,
    param_offset: usize,
) -> Result<(), RcPlanError> {
    let (creg, cplan) = region_and_plan(module, plan, child)?;
    for (k, &inp) in inputs.iter().skip(input_offset).enumerate() {
        let p_slot = k + param_offset;
        if let Some(&param) = creg.params.get(p_slot)
            && value_needs_rc(module, inp)
            && value_needs_rc(module, param)
        {
            let expected = cplan.param_modes[p_slot];
            let got = in_modes[k + input_offset];
            if got != expected {
                return Err(RcPlanError::ModeMismatch {
                    region: rid,
                    node: nid,
                    slot: k + input_offset,
                    expected,
                    got,
                });
            }
        }
    }
    Ok(())
}
