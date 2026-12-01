//! RC operation dispatch, reuse validation, and region schedule verification
//! helpers for [`crate::rc_verify`].

use std::collections::BTreeSet;

use zed_ds::{DenseMap, Id};

use crate::ir::{NodeId, NodeKind, Region, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::rc_borrow::value_needs_rc;
use crate::rc_liveness::{ModuleLiveness, for_each_local_producer};
use crate::rc_model::{ModuleRcPlan, RcPlanError, RegionRcPlan};
use crate::rc_reuse::{RcOp, ReuseLayout, alloc_layout};
use crate::rc_verify::{VerifyCtx, VerifyState};
use crate::rc_verify_dismantle::{verify_dismantle_take_op, verify_drop_residual_op};
use crate::rc_verify_ext::VerifyExt;
use crate::rc_verify_modes::check_rc_target;
use crate::rc_verify_restitute::verify_restitute_op;

/// Rejects any `NodeKind::Lambda` whose body (or nested child region) directly
/// references an outer value rather than capturing it explicitly in `Lambda.inputs`.
pub(crate) fn check_no_uncaptured_lambda_refs(
    module: &ZirModule,
    liveness: &ModuleLiveness,
) -> Result<(), RcPlanError> {
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Lambda { body, .. } = node.kind
            && let Some(&value) = liveness.region(body).and_then(|r| r.outer_live_in.first())
        {
            return Err(RcPlanError::UncapturedLambdaOuterRef {
                region: body,
                node: nid,
                value,
            });
        }
    }
    Ok(())
}

/// Validates that `rplan.node_order` is a valid topological schedule covering `region.nodes`.
pub(crate) fn verify_node_schedule(
    module: &ZirModule,
    region: &Region,
    rplan: &RegionRcPlan,
    rid: RegionId,
    liveness: &ModuleLiveness,
    pos_of: &mut [u32],
    child_buf: &mut Vec<RegionId>,
) -> Result<(), RcPlanError> {
    for (pos, &nid) in rplan.node_order.iter().enumerate() {
        let idx = nid.index();
        if idx >= pos_of.len() || pos_of[idx] != u32::MAX {
            clear_pos(pos_of, &rplan.node_order);
            return Err(RcPlanError::NodeOrderMismatch {
                region: rid,
                node: nid,
            });
        }
        pos_of[idx] = u32::try_from(pos).unwrap_or(u32::MAX);
    }
    for &nid in &region.nodes {
        if pos_of[nid.index()] == u32::MAX {
            clear_pos(pos_of, &rplan.node_order);
            return Err(RcPlanError::NodeOrderMismatch {
                region: rid,
                node: nid,
            });
        }
    }
    if rplan.node_order.len() != region.nodes.len() {
        let extra = rplan.node_order.first().copied().unwrap_or(NodeId(0));
        clear_pos(pos_of, &rplan.node_order);
        return Err(RcPlanError::NodeOrderMismatch {
            region: rid,
            node: extra,
        });
    }
    for (u_pos, &nid) in rplan.node_order.iter().enumerate() {
        let mut bad_order = false;
        for_each_local_producer(module, rid, nid, &liveness.regions, child_buf, |def_nid| {
            if (pos_of[def_nid.index()] as usize) >= u_pos {
                bad_order = true;
            }
        })?;
        if bad_order {
            clear_pos(pos_of, &rplan.node_order);
            return Err(RcPlanError::NodeOrderMismatch {
                region: rid,
                node: nid,
            });
        }
    }
    clear_pos(pos_of, &rplan.node_order);
    Ok(())
}

fn clear_pos(pos_of: &mut [u32], nodes: &[NodeId]) {
    for &nid in nodes {
        if let Some(slot) = pos_of.get_mut(nid.index()) {
            *slot = u32::MAX;
        }
    }
}

/// Validates target-node match, uniqueness, non-aliasing, output RC tracking,
/// and layout compatibility for [`RcOp::TryReuse`] (caller decrements `owned[from]`).
pub(crate) fn validate_reuse_op(
    module: &ZirModule,
    rid: RegionId,
    current_node: Option<NodeId>,
    from: ValueId,
    target_node: NodeId,
    saw_reuse: bool,
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
) -> Result<(), RcPlanError> {
    if current_node != Some(target_node) {
        return Err(reuse_err(
            rid,
            target_node,
            from,
            "TryReuse must appear in pre_ops of its target_node",
        ));
    }
    if saw_reuse {
        return Err(reuse_err(
            rid,
            target_node,
            from,
            "multiple TryReuse ops targeting the same allocation node",
        ));
    }
    if module
        .node_inputs(target_node)
        .is_some_and(|ins| ins.contains(&from))
    {
        return Err(reuse_err(
            rid,
            target_node,
            from,
            "cannot reuse a value that is also an input of target_node",
        ));
    }
    let Some(target_layout) = alloc_layout(module, target_node) else {
        return Err(reuse_err(
            rid,
            target_node,
            from,
            "target_node is not a reuse-eligible allocation",
        ));
    };
    let target_out_rc = module
        .node_outputs(target_node)
        .and_then(|outs| outs.first())
        .is_some_and(|&out| value_needs_rc(module, out));
    if !target_out_rc {
        return Err(reuse_err(
            rid,
            target_node,
            from,
            "target_node output is not RC-tracked",
        ));
    }
    let Some(from_layout) = layouts.get(from).copied().flatten() else {
        return Err(reuse_err(
            rid,
            target_node,
            from,
            "source value has no statically known reuse layout",
        ));
    };
    if !from_layout.is_compatible(target_layout) {
        return Err(reuse_err(
            rid,
            target_node,
            from,
            "source and target allocation layouts are incompatible",
        ));
    }
    Ok(())
}

/// Applies and validates a slice of [`RcOp`]s against `st`.
#[expect(
    clippy::too_many_arguments,
    reason = "RC op verifier dispatches all six Perceus/§2.4.1/§2.4.2 variants against state"
)]
pub(crate) fn apply_ops(
    ctx: &VerifyCtx<'_>,
    rid: RegionId,
    current_node: Option<NodeId>,
    allow_pre: bool,
    in_entry_ops: bool,
    ops: &[RcOp],
    st: &mut VerifyState,
    seen_rest: &mut BTreeSet<ValueId>,
) -> Result<(), RcPlanError> {
    let mut saw_reuse = false;
    for &op in ops {
        match op {
            RcOp::Dup(v) => apply_dup_op(ctx.module, rid, current_node, v, st)?,
            RcOp::Drop(v) => apply_drop_op(ctx.module, rid, current_node, v, st)?,
            RcOp::TryReuse { from, target_node } => {
                apply_reuse_op(
                    ctx,
                    rid,
                    current_node,
                    allow_pre,
                    from,
                    target_node,
                    &mut saw_reuse,
                    st,
                )?;
            }
            RcOp::Restitute {
                value,
                source_node,
                tag,
            } => {
                verify_restitute_op(
                    ctx.module,
                    ctx.plan,
                    ctx.liveness,
                    ctx.outcomes,
                    ctx.ext,
                    rid,
                    in_entry_ops,
                    value,
                    source_node,
                    tag,
                    seen_rest,
                )?;
                st.give_owned(value);
            }
            RcOp::DismantleTake {
                agg,
                field_index,
                slot_mask,
                dst,
            } => {
                verify_dismantle_take_op(
                    ctx.module,
                    ctx.ext,
                    rid,
                    current_node,
                    allow_pre,
                    agg,
                    field_index,
                    slot_mask,
                    dst,
                    st,
                )?;
            }
            RcOp::DropResidual {
                agg,
                remaining_mask,
            } => {
                verify_drop_residual_op(ctx.module, rid, current_node, agg, remaining_mask, st)?;
            }
        }
    }
    Ok(())
}

fn apply_dup_op(
    module: &ZirModule,
    rid: RegionId,
    current_node: Option<NodeId>,
    v: ValueId,
    st: &mut VerifyState,
) -> Result<(), RcPlanError> {
    check_rc_target(module, rid, v, RcOp::Dup(v))?;
    if st.residual_mask[v.index()].is_some() {
        return Err(RcPlanError::InvalidDismantle {
            region: rid,
            node: current_node,
            agg: v,
            reason: "cannot Dup a dismantled residual shell",
        });
    }
    if !st.borrowed[v.index()] && st.owned[v.index()] == 0 {
        return Err(RcPlanError::UseAfterDrop {
            region: rid,
            value: v,
            node: current_node,
        });
    }
    st.give_owned(v);
    Ok(())
}

fn apply_drop_op(
    module: &ZirModule,
    rid: RegionId,
    current_node: Option<NodeId>,
    v: ValueId,
    st: &mut VerifyState,
) -> Result<(), RcPlanError> {
    check_rc_target(module, rid, v, RcOp::Drop(v))?;
    if st.residual_mask[v.index()].is_some() {
        return Err(RcPlanError::InvalidDismantle {
            region: rid,
            node: current_node,
            agg: v,
            reason: "dismantled residual shell must use DropResidual, not Drop",
        });
    }
    if st.owned[v.index()] == 0 {
        return Err(RcPlanError::DoubleFreeOrDropUnowned {
            region: rid,
            value: v,
            node: current_node,
        });
    }
    st.owned[v.index()] -= 1;
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies TryReuse pre-op placement, layout compatibility, and consumes ownership"
)]
fn apply_reuse_op(
    ctx: &VerifyCtx<'_>,
    rid: RegionId,
    current_node: Option<NodeId>,
    allow_pre: bool,
    from: ValueId,
    target_node: NodeId,
    saw_reuse: &mut bool,
    st: &mut VerifyState,
) -> Result<(), RcPlanError> {
    check_rc_target(ctx.module, rid, from, RcOp::TryReuse { from, target_node })?;
    if !allow_pre {
        return Err(reuse_err(
            rid,
            target_node,
            from,
            "TryReuse is only valid in pre_ops of its target_node",
        ));
    }
    if ctx.ext.callee_restitute.is_restitutable_value(rid, from) {
        return Err(reuse_err(
            rid,
            target_node,
            from,
            "TryReuse cannot consume a restitutable callee parameter",
        ));
    }
    validate_reuse_op(
        ctx.module,
        rid,
        current_node,
        from,
        target_node,
        *saw_reuse,
        ctx.layouts,
    )?;
    if st.owned[from.index()] == 0 {
        return Err(RcPlanError::DoubleFreeOrDropUnowned {
            region: rid,
            value: from,
            node: Some(target_node),
        });
    }
    st.owned[from.index()] -= 1;
    st.residual_mask[from.index()] = None;
    *saw_reuse = true;
    Ok(())
}

const fn reuse_err(
    region: RegionId,
    node: NodeId,
    from: ValueId,
    reason: &'static str,
) -> RcPlanError {
    RcPlanError::InvalidReuse {
        region,
        node,
        from,
        reason,
    }
}

/// Resolves an `ElseHandle` handler `Restitute` value back to its corresponding
/// `ElseBody` value (via `moved_outer`, dismantled shell field, or owned forwarded param).
pub(crate) fn resolve_else_body_value(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    ext: &VerifyExt,
    eh_nid: NodeId,
    body: RegionId,
    h_rid: RegionId,
    value: ValueId,
) -> Result<ValueId, RcPlanError> {
    if plan.moved_outer_values(eh_nid).contains(&value) {
        return Ok(value);
    }
    if let Some(shells) = ext.else_shells_for_node(eh_nid)
        && shells.values().any(|shell| shell.body_dst == value)
    {
        return Ok(value);
    }
    if let Some(def) = module.values.get(value)
        && def.region == h_rid
        && let ValueOrigin::RegionParam { index, .. } = def.origin
        && index >= 1
    {
        let k = (index - 1) as usize;
        if ext.is_else_owned_fwd(eh_nid, k)
            && let Some(&bp) = module.regions.get(body).and_then(|r| r.params.get(k))
        {
            return Ok(bp);
        }
    }
    Err(rest_err(
        h_rid,
        Some(eh_nid),
        value,
        "ElseHandle Restitute value is neither moved_outer, owned forwarded param, nor dismantled shell field",
    ))
}

/// Constructs an [`RcPlanError::InvalidRestitution`] witness.
pub(crate) const fn rest_err(
    region: RegionId,
    node: Option<NodeId>,
    value: ValueId,
    reason: &'static str,
) -> RcPlanError {
    RcPlanError::InvalidRestitution {
        region,
        node,
        value,
        reason,
    }
}
