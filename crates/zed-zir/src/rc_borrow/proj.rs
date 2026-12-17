//! Projected-field ownership demand propagation and [`BorrowPlan`]
//! materialization for Perceus borrow inference.
//!
//! When a record or tuple parameter has a projected field (`RecordGet` /
//! `TupleGet`) that flows—directly or across nested projections, `Theta`
//! loop-carried variables, `Gamma` branches, `ElseHandle` regions, or direct
//! call chains—into a copy-on-write container mutator (`prim_is_cow_mutator`)
//! or an `Owned` callee parameter, this pass promotes the enclosing container
//! parameter to [`OwnershipMode::Owned`] so Perceus dismantles the projected
//! field at `rc == 1` without a CoW copy.
//!
//! Read-only projections never seed demand, so read-only struct parameters stay
//! [`OwnershipMode::Borrowed`] with zero extra `Dup`s.

use zed_ds::{BitSet, DenseMap, Id};

use crate::ir::{
    ApplyTarget, FuncId, IdSpan, NodeId, NodeKind, PortOp, PrimOp, RegionId, ValueId, ZirModule,
};
use crate::prim_meta::{prim_consumes_slot, prim_is_cow_mutator};
use crate::rc_plan::OwnershipMode;

use super::{BorrowCtx, BorrowPlan, value_needs_rc};

#[inline]
const fn is_field_projection(op: PrimOp) -> bool {
    matches!(op, PrimOp::RecordGet(_) | PrimOp::TupleGet(_))
}

/// Collects projection-mutation demand seeds and backward dataflow edges for
/// one RVSDG node in `O(deg(nid))` time.
pub(super) fn collect_proj_node(
    ctx: &mut BorrowCtx<'_>,
    nid: NodeId,
    kind: NodeKind,
    inputs: &[ValueId],
) {
    match kind {
        NodeKind::Prim(op) => collect_proj_prim(ctx, nid, op, inputs),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => collect_proj_direct_apply(ctx, fid, inputs),
        NodeKind::Theta { body } => collect_proj_theta(ctx, nid, body, inputs),
        NodeKind::Gamma { branches } => collect_proj_gamma(ctx, nid, branches, inputs),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => collect_proj_else(ctx, nid, body, arms, default_arm, inputs),
        _ => {}
    }
}

fn collect_proj_prim(ctx: &mut BorrowCtx<'_>, nid: NodeId, op: PrimOp, inputs: &[ValueId]) {
    if prim_is_cow_mutator(op)
        && let Some(&container) = inputs.first()
        && value_needs_rc(ctx.module, container)
    {
        ctx.seed_demand(container);
    }
    if is_field_projection(op)
        && let Some(&container) = inputs.first()
        && let Some(&out) = ctx.module.node_outputs(nid).and_then(|outs| outs.first())
        && value_needs_rc(ctx.module, container)
        && value_needs_rc(ctx.module, out)
    {
        ctx.add_demand_edge(out, container);
    }
}

fn collect_proj_direct_apply(ctx: &mut BorrowCtx<'_>, fid: FuncId, inputs: &[ValueId]) {
    let Some(func) = ctx.module.funcs.get(fid) else {
        return;
    };
    let Some(callee) = ctx.module.regions.get(func.body) else {
        return;
    };
    for (&inp, &param) in inputs.iter().zip(callee.params.iter()) {
        if !ctx.fixed_borrowed.contains(param.index()) && value_needs_rc(ctx.module, inp) {
            ctx.add_own_to_demand_edge(param, inp);
        }
    }
}

fn collect_proj_theta(ctx: &mut BorrowCtx<'_>, nid: NodeId, body: RegionId, inputs: &[ValueId]) {
    let Some(body_reg) = ctx.module.regions.get(body) else {
        return;
    };
    for (&inp, &param) in inputs.iter().zip(body_reg.params.iter()) {
        if value_needs_rc(ctx.module, inp) && value_needs_rc(ctx.module, param) {
            ctx.add_demand_edge(param, inp);
        }
    }
    let outputs = ctx.module.node_outputs(nid).unwrap_or(&[]);
    for (&out, &res) in outputs.iter().zip(body_reg.results.iter().skip(1)) {
        if value_needs_rc(ctx.module, out) && value_needs_rc(ctx.module, res) {
            ctx.add_demand_edge(out, res);
        }
    }
}

fn collect_proj_gamma(ctx: &mut BorrowCtx<'_>, nid: NodeId, branches: IdSpan, inputs: &[ValueId]) {
    let br_ids = ctx.module.gamma_branches(branches).unwrap_or(&[]);
    let outputs = ctx.module.node_outputs(nid).unwrap_or(&[]);
    for &br in br_ids {
        let Some(br_reg) = ctx.module.regions.get(br) else {
            continue;
        };
        for (&fwd, &param) in inputs.iter().skip(1).zip(br_reg.params.iter()) {
            if value_needs_rc(ctx.module, fwd) && value_needs_rc(ctx.module, param) {
                ctx.add_demand_edge(param, fwd);
            }
        }
        for (&out, &res) in outputs.iter().zip(br_reg.results.iter()) {
            if value_needs_rc(ctx.module, out) && value_needs_rc(ctx.module, res) {
                ctx.add_demand_edge(out, res);
            }
        }
    }
}

fn collect_proj_else(
    ctx: &mut BorrowCtx<'_>,
    nid: NodeId,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    inputs: &[ValueId],
) {
    let outputs = ctx.module.node_outputs(nid).unwrap_or(&[]);
    if let Some(body_reg) = ctx.module.regions.get(body) {
        for (&inp, &param) in inputs.iter().zip(body_reg.params.iter()) {
            if value_needs_rc(ctx.module, inp) && value_needs_rc(ctx.module, param) {
                ctx.add_demand_edge(param, inp);
            }
        }
        for (&out, &res) in outputs.iter().zip(body_reg.results.iter()) {
            if value_needs_rc(ctx.module, out) && value_needs_rc(ctx.module, res) {
                ctx.add_demand_edge(out, res);
            }
        }
    }
    let handlers: Vec<RegionId> = ctx
        .module
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| a.handler)
        .chain(default_arm)
        .collect();
    for hr in handlers {
        let Some(hr_reg) = ctx.module.regions.get(hr) else {
            continue;
        };
        for (&inp, &param) in inputs.iter().zip(hr_reg.params.iter().skip(1)) {
            if value_needs_rc(ctx.module, inp) && value_needs_rc(ctx.module, param) {
                ctx.add_demand_edge(param, inp);
            }
        }
        for (&out, &res) in outputs.iter().zip(hr_reg.results.iter()) {
            if value_needs_rc(ctx.module, out) && value_needs_rc(ctx.module, res) {
                ctx.add_demand_edge(out, res);
            }
        }
    }
}

pub(super) fn materialize_borrow_plan(module: &ZirModule, must_own: &BitSet) -> BorrowPlan {
    let mut region_param_modes = DenseMap::with_capacity(module.regions.len());
    for (rid, r) in module.regions.iter_enumerated() {
        let modes = r
            .params
            .iter()
            .map(|&p| mode_of(must_own.contains(p.index())))
            .collect();
        region_param_modes.insert(rid, modes);
    }
    let mut func_param_modes = DenseMap::with_capacity(module.funcs.len());
    for (fid, f) in module.funcs.iter_enumerated() {
        func_param_modes.insert(
            fid,
            region_param_modes.get(f.body).cloned().unwrap_or_default(),
        );
    }
    let mut node_input_modes = DenseMap::with_capacity(module.nodes.len());
    for (nid, node) in module.nodes.iter_enumerated() {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        node_input_modes.insert(
            nid,
            compute_node_input_modes(module, node.kind, ins, &region_param_modes),
        );
    }
    BorrowPlan {
        func_param_modes,
        region_param_modes,
        node_input_modes,
    }
}

fn compute_node_input_modes(
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    region_param_modes: &DenseMap<RegionId, Vec<OwnershipMode>>,
) -> Vec<OwnershipMode> {
    let reg_mode = |rid: RegionId, slot: usize| -> Option<OwnershipMode> {
        region_param_modes
            .get(rid)
            .and_then(|m| m.get(slot))
            .copied()
    };
    inputs
        .iter()
        .enumerate()
        .map(|(slot, &inp)| {
            if !value_needs_rc(module, inp) {
                return OwnershipMode::Borrowed;
            }
            match kind {
                NodeKind::Prim(op) => mode_of(prim_consumes_slot(op, slot)),
                NodeKind::Lambda { .. } => OwnershipMode::Owned,
                NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                } => module
                    .funcs
                    .get(fid)
                    .and_then(|f| reg_mode(f.body, slot))
                    .unwrap_or(OwnershipMode::Owned),
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                }
                | NodeKind::PortCall {
                    op: PortOp::Push | PortOp::Sync,
                    ..
                } => mode_of(slot > 0),
                NodeKind::Gamma { branches } => {
                    let any_owned = slot > 0
                        && module
                            .gamma_branches(branches)
                            .unwrap_or(&[])
                            .iter()
                            .any(|&br| reg_mode(br, slot - 1) == Some(OwnershipMode::Owned));
                    mode_of(any_owned)
                }
                NodeKind::Theta { body } => reg_mode(body, slot).unwrap_or(OwnershipMode::Owned),
                NodeKind::Const(_)
                | NodeKind::ParBool { .. }
                | NodeKind::ParFork { .. }
                | NodeKind::DagSchedule { .. }
                | NodeKind::ElseHandle { .. }
                | NodeKind::PortCall {
                    op: PortOp::Read, ..
                }
                | NodeKind::LoadParam { .. }
                | NodeKind::Return => OwnershipMode::Borrowed,
            }
        })
        .collect()
}

#[inline]
const fn mode_of(owned: bool) -> OwnershipMode {
    if owned {
        OwnershipMode::Owned
    } else {
        OwnershipMode::Borrowed
    }
}
