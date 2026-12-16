//! Boundary runtime-representation soundness validation (`ValueRepr`) for [`ZirModule`].
//!
//! Ensures no cross-region or call boundary pairs an [`ValueRepr::UnboxedScalar`]
//! (zero Perceus RC) directly against a [`ValueRepr::HeapRc`] (always heap-allocated
//! RC object). [`ValueRepr::Mixed`] remains compatible with both sides because the
//! 16-byte tagged runtime `Word` carries a discriminant tag and `zed_rt_{inc,dec}_rc`
//! is a no-op on inline scalar tags.

use crate::error::ZirError;
use crate::facts::{EdgeFact, ValueRepr, ZirType};
use crate::ir::{ApplyTarget, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::par_fork::{DagInputSource, ForkMode, JoinMode};

/// Verifies boundary [`ValueRepr`] compatibility across every call and structural
/// region boundary in `module` in strictly `O(V + E)` time with zero recursion.
pub(crate) fn check_boundary_reprs(module: &ZirModule) -> Result<(), ZirError> {
    for (rid, region) in module.regions.iter_enumerated() {
        for &nid in &region.nodes {
            if let Some(node) = module.nodes.get(nid) {
                let inputs = module.node_inputs(nid).unwrap_or(&[]);
                let outputs = module.node_outputs(nid).unwrap_or(&[]);
                check_node_boundary(module, rid, nid, node.kind, inputs, outputs)?;
            }
        }
    }
    Ok(())
}

#[inline]
const fn repr_conflict(outer: ValueRepr, inner: ValueRepr) -> bool {
    matches!(
        (outer, inner),
        (ValueRepr::HeapRc, ValueRepr::UnboxedScalar)
            | (ValueRepr::UnboxedScalar, ValueRepr::HeapRc)
    )
}

#[inline]
fn val_repr(module: &ZirModule, vid: ValueId) -> ValueRepr {
    module
        .edge_fact(vid)
        .map_or(ValueRepr::Mixed, EdgeFact::value_repr)
}

#[inline]
fn check_repr_pair(
    region: RegionId,
    node: NodeId,
    role: &'static str,
    slot: usize,
    outer: ValueRepr,
    inner: ValueRepr,
) -> Result<(), ZirError> {
    if repr_conflict(outer, inner) {
        return Err(ZirError::BoundaryReprMismatch {
            region,
            node,
            role,
            slot,
            outer,
            inner,
        });
    }
    Ok(())
}

fn check_val_slices(
    module: &ZirModule,
    region: RegionId,
    node: NodeId,
    role: &'static str,
    outer_vals: &[ValueId],
    inner_vals: &[ValueId],
) -> Result<(), ZirError> {
    for (slot, (&ov, &iv)) in outer_vals.iter().zip(inner_vals.iter()).enumerate() {
        check_repr_pair(
            region,
            node,
            role,
            slot,
            val_repr(module, ov),
            val_repr(module, iv),
        )?;
    }
    Ok(())
}

fn check_node_boundary(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    match kind {
        NodeKind::Apply { target } => check_apply_reprs(module, rid, nid, target, inputs, outputs),
        NodeKind::Lambda {
            body, param_count, ..
        } => {
            if let Some(breg) = module.regions.get(body) {
                let cap_params = breg.params.get(param_count as usize..).unwrap_or(&[]);
                check_val_slices(module, rid, nid, "lambda-capture", inputs, cap_params)?;
            }
            Ok(())
        }
        NodeKind::Gamma { branches } => {
            let fwd = inputs.get(1..).unwrap_or(&[]);
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                if let Some(breg) = module.regions.get(br) {
                    check_val_slices(module, rid, nid, "gamma-param", fwd, &breg.params)?;
                    check_val_slices(module, rid, nid, "gamma-result", outputs, &breg.results)?;
                }
            }
            Ok(())
        }
        NodeKind::Theta { body } => check_theta_reprs(module, rid, nid, body, inputs, outputs),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => check_else_reprs(module, rid, nid, body, arms, default_arm, inputs, outputs),
        NodeKind::ParBool { branches, .. } => {
            for &br in module.par_bool_branches(branches).unwrap_or(&[]) {
                if let Some(breg) = module.regions.get(br) {
                    check_val_slices(module, rid, nid, "par-bool-param", inputs, &breg.params)?;
                    check_val_slices(module, rid, nid, "par-bool-result", outputs, &breg.results)?;
                }
            }
            Ok(())
        }
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            branches,
            ..
        } => check_par_fork_reprs(
            module, rid, nid, join_mode, fork_mode, branches, inputs, outputs,
        ),
        NodeKind::DagSchedule {
            fork_mode,
            schedule_idx,
            ..
        } => check_dag_reprs(module, rid, nid, fork_mode, schedule_idx, inputs, outputs),
        NodeKind::LoadParam { index } => {
            let param_v = module
                .regions
                .get(rid)
                .and_then(|r| r.params.get(index as usize).copied());
            check_val_pair_opt(
                module,
                rid,
                nid,
                "load-param",
                index as usize,
                param_v,
                outputs.first().copied(),
            )
        }
        NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::PortCall { .. } | NodeKind::Return => {
            Ok(())
        }
    }
}

fn check_val_pair_opt(
    module: &ZirModule,
    region: RegionId,
    node: NodeId,
    role: &'static str,
    slot: usize,
    outer_v: Option<ValueId>,
    inner_v: Option<ValueId>,
) -> Result<(), ZirError> {
    if let (Some(ov), Some(iv)) = (outer_v, inner_v) {
        check_repr_pair(
            region,
            node,
            role,
            slot,
            val_repr(module, ov),
            val_repr(module, iv),
        )?;
    }
    Ok(())
}

fn check_apply_reprs(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    target: ApplyTarget,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    match target {
        ApplyTarget::Direct(fid) => {
            if let Some(breg) = module
                .funcs
                .get(fid)
                .and_then(|f| module.regions.get(f.body))
            {
                check_val_slices(module, rid, nid, "apply-arg", inputs, &breg.params)?;
                check_val_slices(module, rid, nid, "apply-result", outputs, &breg.results)?;
            }
            Ok(())
        }
        ApplyTarget::Indirect => {
            if let Some((&callee_val, args)) = inputs.split_first() {
                check_indirect_apply_reprs(module, rid, nid, callee_val, args, outputs)?;
            }
            Ok(())
        }
    }
}

fn check_indirect_apply_reprs(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    callee_val: ValueId,
    args: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    if let Some(fact) = module.edge_fact(callee_val)
        && let ZirType::Function { params, results } = &fact.ty
    {
        for (slot, (&arg, pty)) in args.iter().zip(params.iter()).enumerate() {
            check_repr_pair(
                rid,
                nid,
                "indirect-apply-arg",
                slot,
                val_repr(module, arg),
                pty.value_repr(None),
            )?;
        }
        for (slot, (&out, rty)) in outputs.iter().zip(results.iter()).enumerate() {
            check_repr_pair(
                rid,
                nid,
                "indirect-apply-result",
                slot,
                val_repr(module, out),
                rty.value_repr(None),
            )?;
        }
    }
    if let Some(def) = module.values.get(callee_val)
        && let ValueOrigin::NodeOutput { node: lam_nid, .. } = def.origin
        && let Some(lam_node) = module.nodes.get(lam_nid)
        && let NodeKind::Lambda {
            body, param_count, ..
        } = lam_node.kind
        && let Some(breg) = module.regions.get(body)
    {
        let call_params = breg.params.get(..param_count as usize).unwrap_or(&[]);
        check_val_slices(module, rid, nid, "indirect-apply-arg", args, call_params)?;
        check_val_slices(
            module,
            rid,
            nid,
            "indirect-apply-result",
            outputs,
            &breg.results,
        )?;
    }
    Ok(())
}

fn check_theta_reprs(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    if let Some(breg) = module.regions.get(body) {
        let carried_res = breg.results.get(1..).unwrap_or(&[]);
        check_val_slices(module, rid, nid, "theta-init", inputs, &breg.params)?;
        check_val_slices(
            module,
            rid,
            nid,
            "theta-backedge",
            carried_res,
            &breg.params,
        )?;
        check_val_slices(module, rid, nid, "theta-result", outputs, carried_res)?;
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "ElseHandle boundary check inspects body, arms, default arm, inputs, and outputs"
)]
fn check_else_reprs(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    arms: crate::ir::IdSpan,
    default_arm: Option<RegionId>,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    let arm_slice = module.else_arms(arms).unwrap_or(&[]);
    if let Some(breg) = module.regions.get(body) {
        check_val_slices(module, rid, nid, "else-body-param", inputs, &breg.params)?;
        for (slot, (&ov, &iv)) in outputs.iter().zip(breg.results.iter()).enumerate() {
            // Slot 0 of an `ElseHandle` body may fold via staging/PE to a known failure atom
            // (`ZirType::Atom(Some(atom))`, `UnboxedScalar`) that is always intercepted by a
            // matching arm or `default_arm` and never flows to the `HeapRc` outer output.
            let caught_atom = slot == 0
                && matches!(
                    module.edge_fact(iv).map(|f| &f.ty),
                    Some(ZirType::Atom(Some(atom)))
                        if default_arm.is_some() || arm_slice.iter().any(|a| a.atom == *atom)
                );
            if !caught_atom {
                check_repr_pair(
                    rid,
                    nid,
                    "else-body-result",
                    slot,
                    val_repr(module, ov),
                    val_repr(module, iv),
                )?;
            }
        }
    }
    for arm in arm_slice {
        check_else_handler_reprs(module, rid, nid, arm.handler, inputs, outputs)?;
    }
    if let Some(def_rid) = default_arm {
        check_else_handler_reprs(module, rid, nid, def_rid, inputs, outputs)?;
    }
    Ok(())
}

fn check_else_handler_reprs(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    handler: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    if let Some(hreg) = module.regions.get(handler) {
        let fwd_params = hreg.params.get(1..).unwrap_or(&[]);
        check_val_slices(module, rid, nid, "else-arm-param", inputs, fwd_params)?;
        check_val_slices(module, rid, nid, "else-arm-result", outputs, &hreg.results)?;
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "ParFork boundary check handles JoinMode, ForkMode guard offset, branches, inputs, and outputs"
)]
fn check_par_fork_reprs(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    join_mode: JoinMode,
    fork_mode: ForkMode,
    branches: crate::ir::IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    let fwd_off = usize::from(matches!(fork_mode, ForkMode::Guarded));
    let fwd = inputs.get(fwd_off..).unwrap_or(&[]);
    let br_ids = module.par_fork_branches(branches).unwrap_or(&[]);
    for &br in br_ids {
        if let Some(breg) = module.regions.get(br) {
            check_val_slices(module, rid, nid, "par-fork-param", fwd, &breg.params)?;
        }
    }
    match join_mode {
        JoinMode::All => {
            for (slot, (&out_v, &br)) in outputs.iter().zip(br_ids.iter()).enumerate() {
                let res_v = module
                    .regions
                    .get(br)
                    .and_then(|r| r.results.first().copied());
                check_val_pair_opt(
                    module,
                    rid,
                    nid,
                    "par-fork-result",
                    slot,
                    Some(out_v),
                    res_v,
                )?;
            }
        }
        JoinMode::CancelOnFalse | JoinMode::CancelOnTrue | JoinMode::SpeculativeSelect => {
            let skip = usize::from(matches!(join_mode, JoinMode::SpeculativeSelect));
            for &br in br_ids.iter().skip(skip) {
                let res_v = module
                    .regions
                    .get(br)
                    .and_then(|r| r.results.first().copied());
                check_val_pair_opt(
                    module,
                    rid,
                    nid,
                    "par-fork-result",
                    0,
                    outputs.first().copied(),
                    res_v,
                )?;
            }
        }
    }
    Ok(())
}

fn check_dag_reprs(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    fork_mode: ForkMode,
    schedule_idx: u32,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    let Some(plan) = module.dag_schedule_plan(schedule_idx) else {
        return Ok(());
    };
    let fwd_off = usize::from(matches!(fork_mode, ForkMode::Guarded));
    let fwd = inputs.get(fwd_off..).unwrap_or(&[]);
    for meta in &plan.chunks {
        let params = module
            .regions
            .get(meta.region)
            .map_or(&[][..], |r| &r.params);
        for (p_idx, (&src, &param_v)) in meta.input_sources.iter().zip(params.iter()).enumerate() {
            let (role, src_v) = match src {
                DagInputSource::OuterInput(slot) => {
                    ("dag-chunk-param", fwd.get(slot as usize).copied())
                }
                DagInputSource::ChunkOutput { chunk, result_idx } => (
                    "dag-chunk-edge",
                    plan.chunks
                        .get(chunk as usize)
                        .and_then(|m| module.regions.get(m.region))
                        .and_then(|r| r.results.get(result_idx as usize).copied()),
                ),
            };
            check_val_pair_opt(module, rid, nid, role, p_idx, src_v, Some(param_v))?;
        }
    }
    for (out_idx, (&out_v, &(chunk, ridx))) in
        outputs.iter().zip(plan.output_sources.iter()).enumerate()
    {
        let res_v = plan
            .chunks
            .get(chunk as usize)
            .and_then(|m| module.regions.get(m.region))
            .and_then(|r| r.results.get(ridx as usize).copied());
        check_val_pair_opt(
            module,
            rid,
            nid,
            "dag-schedule-result",
            out_idx,
            Some(out_v),
            res_v,
        )?;
    }
    Ok(())
}
