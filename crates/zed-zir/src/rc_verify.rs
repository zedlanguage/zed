//! Static Perceus RC balance and ownership-conservation verifier (`O(V + E)`).
//!
//! Verifies that a [`ModuleRcPlan`] conserves ownership on every region and path
//! of a [`ZirModule`]: zero leaks, zero double-frees, zero use-after-drops, exact
//! `LoadParam` transfers, rejection of uncaptured `Lambda` outer references, valid
//! region `node_order`, scalar RC elision, cross-region mode agreement, sound
//! [`crate::RcOp::TryReuse`] layout/aliasing, §2.4.1 [`crate::RcOp::Restitute`],
//! and §2.4.2 residual-shell bitmask conservation.

use std::collections::{BTreeMap, BTreeSet};

use zed_ds::{DenseMap, Id};

use crate::error::ZirError;
use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::rc_borrow::{infer_borrows_with_liveness, value_needs_rc};
use crate::rc_liveness::{ModuleLiveness, analyze_liveness};
use crate::rc_model::{ModuleRcPlan, NodeRcOps, RcPlanError};
use crate::rc_outcomes::{ModuleOutcomes, analyze_outcomes};
use crate::rc_plan::OwnershipMode;
use crate::rc_reuse::{ReuseLayout, infer_value_layouts};
use crate::rc_verify_dismantle::{
    verify_else_shell_parent_step, verify_region_refills, verify_residual_input_use,
};
use crate::rc_verify_ext::{VerifyExt, build_verify_ext};
use crate::rc_verify_modes::verify_cross_region_modes;
pub(crate) use crate::rc_verify_ops::check_no_uncaptured_lambda_refs;
use crate::rc_verify_ops::{apply_ops, verify_node_schedule};
use crate::validate::validate_module;

mod calls;
mod indep_layout;
mod indep_liveness;
mod state;
mod tables;

pub(crate) use state::VerifyState;

/// Verifies ownership conservation, mode agreement, scalar elision, schedule
/// topology, reuse soundness, §2.4.1 restitution, and §2.4.2 residual shells.
///
/// Independently derives outer-reference liveness and `EdgeFact`-verified reuse
/// layouts directly from `module` without relying solely on the planner's
/// analyses.
pub fn verify_rc_balance(module: &ZirModule, plan: &ModuleRcPlan) -> Result<(), RcPlanError> {
    validate_module(module)?;
    let liveness = analyze_liveness(module)?;
    let layouts = infer_value_layouts(module, &liveness);
    verify_rc_balance_checked(module, plan, &liveness, &layouts)
}

/// Verifies `plan` while explicitly cross-checking caller-supplied
/// `assumed_liveness` and `assumed_layouts` against independent verifier
/// derivations (`S4-13`).
pub fn verify_rc_balance_with_assumptions(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    assumed_liveness: &ModuleLiveness,
    assumed_layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
) -> Result<(), RcPlanError> {
    validate_module(module)?;
    verify_rc_balance_checked(module, plan, assumed_liveness, assumed_layouts)
}

fn verify_rc_balance_checked(
    module: &ZirModule,
    plan: &ModuleRcPlan,
    assumed_liveness: &ModuleLiveness,
    assumed_layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
) -> Result<(), RcPlanError> {
    let indep_live = indep_liveness::IndepLiveness::compute(module);
    indep_live.check_no_uncaptured_lambda_refs(module)?;
    indep_live.cross_check_liveness(assumed_liveness)?;
    let borrows = infer_borrows_with_liveness(module, assumed_liveness)?;
    let outcomes = analyze_outcomes(module, assumed_liveness, &borrows)?;
    let indep_layouts = indep_layout::compute_independent_layouts(module, &indep_live);
    let ext = build_verify_ext(module, plan, assumed_liveness, &borrows, &outcomes)?;

    let ctx = VerifyCtx {
        module,
        plan,
        liveness: assumed_liveness,
        indep_live: &indep_live,
        outcomes: &outcomes,
        layouts: &indep_layouts,
        ext: &ext,
    };
    let mut state = VerifyState::new(module.values.len());
    let mut child_buf: Vec<RegionId> = Vec::new();
    let mut pos_of = vec![u32::MAX; module.nodes.len()];

    for &rid in &indep_live.region_postorder {
        verify_region(&ctx, rid, &mut state, &mut child_buf, &mut pos_of)?;
    }
    indep_layout::cross_check_reuse_layouts(module, plan, &indep_layouts, assumed_layouts)?;
    verify_cross_region_modes(module, plan)?;
    tables::verify_published_tables(module, plan, &outcomes, &ext)
}

pub(crate) struct VerifyCtx<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) plan: &'a ModuleRcPlan,
    pub(crate) liveness: &'a ModuleLiveness,
    indep_live: &'a indep_liveness::IndepLiveness,
    pub(crate) outcomes: &'a ModuleOutcomes,
    pub(crate) layouts: &'a DenseMap<ValueId, Option<ReuseLayout>>,
    pub(crate) ext: &'a VerifyExt,
}

fn verify_region(
    ctx: &VerifyCtx<'_>,
    rid: RegionId,
    st: &mut VerifyState,
    child_buf: &mut Vec<RegionId>,
    pos_of: &mut [u32],
) -> Result<(), RcPlanError> {
    let region = ctx
        .module
        .regions
        .get(rid)
        .ok_or(ZirError::RegionOutOfBounds {
            region: rid,
            count: ctx.module.regions.len(),
        })?;
    let rplan = ctx
        .plan
        .region(rid)
        .ok_or(RcPlanError::MissingRegionPlan { region: rid })?;
    if rplan.param_modes.len() != region.params.len() {
        return Err(RcPlanError::MissingRegionPlan { region: rid });
    }
    verify_node_schedule(
        ctx.module,
        region,
        rplan,
        rid,
        ctx.liveness,
        pos_of,
        child_buf,
    )?;

    seed_region_entry_state(
        ctx,
        rid,
        &region.params,
        &rplan.param_modes,
        ctx.indep_live.outer_live_in(rid),
        st,
    );

    let mut seen_rest = BTreeSet::new();
    apply_ops(
        ctx,
        rid,
        None,
        false,
        true,
        &rplan.entry_ops,
        st,
        &mut seen_rest,
    )?;
    verify_region_refills(ctx.module, ctx.plan, ctx.ext, rid, st)?;
    verify_region_body(ctx, rid, rplan, st, child_buf, &mut seen_rest)?;
    apply_ops(
        ctx,
        rid,
        None,
        false,
        false,
        &rplan.exit_ops,
        st,
        &mut seen_rest,
    )?;
    verify_region_exit(ctx, rid, &region.results, st)
}

fn verify_region_body(
    ctx: &VerifyCtx<'_>,
    rid: RegionId,
    rplan: &crate::rc_model::RegionRcPlan,
    st: &mut VerifyState,
    child_buf: &mut Vec<RegionId>,
    seen_rest: &mut BTreeSet<ValueId>,
) -> Result<(), RcPlanError> {
    let moved_child_uses =
        ctx.indep_live
            .region_tracked_child_uses(ctx.module, ctx.ext, rid, &rplan.entry_ops);
    for &nid in &rplan.node_order {
        let nops = ctx
            .plan
            .node(nid)
            .ok_or(RcPlanError::MissingNodePlan { node: nid })?;
        verify_node_step(
            ctx,
            rid,
            nid,
            nops,
            &moved_child_uses,
            st,
            child_buf,
            seen_rest,
        )?;
    }
    Ok(())
}

fn seed_region_entry_state(
    ctx: &VerifyCtx<'_>,
    rid: RegionId,
    params: &[ValueId],
    param_modes: &[OwnershipMode],
    outer_live_in: &[ValueId],
    st: &mut VerifyState,
) {
    for (idx, &param) in params.iter().enumerate() {
        if value_needs_rc(ctx.module, param) && !ctx.ext.is_dead_on_entry(rid, param) {
            match param_modes[idx] {
                OwnershipMode::Owned => st.give_owned(param),
                OwnershipMode::Borrowed => st.set_borrowed(param),
            }
        }
    }
    for &ov in ctx.ext.moved_outer_for(rid) {
        if value_needs_rc(ctx.module, ov) {
            st.give_owned(ov);
        }
    }
    for &ov in outer_live_in {
        if value_needs_rc(ctx.module, ov)
            && !ctx.ext.is_moved_outer_in(rid, ov)
            && !ctx.ext.is_dead_on_entry(rid, ov)
        {
            st.set_borrowed(ov);
        }
    }
    if let Some((shells, false)) = ctx.ext.else_shells_for_region(rid) {
        for shell in shells.values() {
            st.set_residual(shell.agg, Some(shell.full_mask & !shell.taken_mask));
        }
    }
}

fn verify_region_exit(
    ctx: &VerifyCtx<'_>,
    rid: RegionId,
    results: &[ValueId],
    st: &mut VerifyState,
) -> Result<(), RcPlanError> {
    for (slot, &res) in results.iter().enumerate() {
        if !value_needs_rc(ctx.module, res) {
            continue;
        }
        if st.residual_mask[res.index()].is_some() {
            st.reset();
            return Err(RcPlanError::InvalidDismantle {
                region: rid,
                node: None,
                agg: res,
                reason: "incomplete residual shell returned from region",
            });
        }
        if st.owned[res.index()] == 0 {
            st.reset();
            return Err(RcPlanError::ReturnUnownedValue {
                region: rid,
                value: res,
                result_slot: slot,
            });
        }
        st.owned[res.index()] -= 1;
    }
    let expected_shells = ctx.ext.else_shells_for_region(rid).map(|(shs, _)| shs);
    for &vid in &st.touched {
        let rem = st.owned[vid.index()];
        if rem > 0 {
            st.reset();
            return Err(RcPlanError::LeakedValue {
                region: rid,
                value: vid,
                remaining_copies: rem,
            });
        }
        let expected_mask = expected_shells
            .and_then(|shs| shs.get(&vid))
            .map(|sh| sh.full_mask & !sh.taken_mask);
        if st.residual_mask[vid.index()] != expected_mask {
            st.reset();
            return Err(RcPlanError::InvalidDismantle {
                region: rid,
                node: None,
                agg: vid,
                reason: "unreleased or inconsistent residual shell at region exit",
            });
        }
    }
    st.reset();
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "node step verifier threads per-region sparse moved-outer child uses and scratch"
)]
fn verify_node_step(
    ctx: &VerifyCtx<'_>,
    rid: RegionId,
    nid: NodeId,
    nops: &NodeRcOps,
    moved_child_uses: &BTreeMap<RegionId, Vec<ValueId>>,
    st: &mut VerifyState,
    child_buf: &mut Vec<RegionId>,
    seen_rest: &mut BTreeSet<ValueId>,
) -> Result<(), RcPlanError> {
    let node = ctx.module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
        node: nid,
        count: ctx.module.nodes.len(),
    })?;
    st.step_taken_field = None;
    apply_ops(ctx, rid, Some(nid), true, false, &nops.pre, st, seen_rest)?;
    let out_residual = verify_node_inputs(
        ctx,
        rid,
        nid,
        node.kind,
        nops,
        moved_child_uses,
        st,
        child_buf,
    )?;
    st.step_taken_field = None;
    let outputs = ctx.module.node_outputs(nid).unwrap_or(&[]);
    for &out in outputs {
        if value_needs_rc(ctx.module, out) {
            st.give_owned(out);
        }
    }
    if let (Some(rem), Some(&out0)) = (out_residual, outputs.first()) {
        st.set_residual(out0, Some(rem));
    }
    apply_ops(ctx, rid, Some(nid), false, false, &nops.post, st, seen_rest)
}

#[expect(
    clippy::too_many_arguments,
    reason = "node input verifier threads moved-outer child uses and reusable scratch"
)]
fn verify_node_inputs(
    ctx: &VerifyCtx<'_>,
    rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    nops: &NodeRcOps,
    moved_child_uses: &BTreeMap<RegionId, Vec<ValueId>>,
    st: &mut VerifyState,
    child_buf: &mut Vec<RegionId>,
) -> Result<Option<u64>, RcPlanError> {
    let inputs = ctx.module.node_inputs(nid).unwrap_or(&[]);
    if nops.input_modes.len() != inputs.len() {
        return Err(RcPlanError::MissingNodePlan { node: nid });
    }
    let mut out_residual = None;
    for (slot, &inp) in inputs.iter().enumerate() {
        if value_needs_rc(ctx.module, inp) && !ctx.ext.is_gamma_consumed(nid, inp) {
            if let Some(next_rem) =
                verify_residual_input_use(ctx.module, rid, nid, kind, slot, inp, st)?
            {
                out_residual = Some(next_rem);
            }
            if nops.input_modes[slot] == OwnershipMode::Owned {
                if st.owned[inp.index()] == 0 {
                    return Err(RcPlanError::OwnedUseWithoutOwnership {
                        region: rid,
                        node: nid,
                        slot,
                        value: inp,
                    });
                }
                st.owned[inp.index()] -= 1;
            }
        }
    }
    verify_moved_outer_inputs(ctx, rid, nid, st)?;
    for (slot, &inp) in inputs.iter().enumerate() {
        if value_needs_rc(ctx.module, inp)
            && !ctx.ext.is_gamma_consumed(nid, inp)
            && nops.input_modes[slot] == OwnershipMode::Borrowed
            && !st.borrowed[inp.index()]
            && st.owned[inp.index()] == 0
        {
            return Err(RcPlanError::UseAfterDrop {
                region: rid,
                value: inp,
                node: Some(nid),
            });
        }
    }
    if let NodeKind::LoadParam { index } = kind
        && let Some(&param_vid) = ctx
            .module
            .regions
            .get(rid)
            .and_then(|r| r.params.get(index as usize))
        && value_needs_rc(ctx.module, param_vid)
    {
        if st.owned[param_vid.index()] == 0 {
            return Err(RcPlanError::OwnedUseWithoutOwnership {
                region: rid,
                node: nid,
                slot: index as usize,
                value: param_vid,
            });
        }
        st.owned[param_vid.index()] -= 1;
    }
    verify_node_child_captures(ctx, rid, nid, kind, moved_child_uses, st, child_buf)?;
    Ok(out_residual)
}

fn verify_moved_outer_inputs(
    ctx: &VerifyCtx<'_>,
    rid: RegionId,
    nid: NodeId,
    st: &mut VerifyState,
) -> Result<(), RcPlanError> {
    for &ov in ctx.plan.moved_outer_values(nid) {
        if st.residual_mask[ov.index()].is_some() {
            return Err(RcPlanError::InvalidDismantle {
                region: rid,
                node: Some(nid),
                agg: ov,
                reason: "cannot move incomplete residual shell via moved_outer",
            });
        }
        if st.owned[ov.index()] == 0 {
            if !st.borrowed[ov.index()] {
                return Err(RcPlanError::UseAfterDrop {
                    region: rid,
                    value: ov,
                    node: Some(nid),
                });
            }
            return Err(RcPlanError::OwnedUseWithoutOwnership {
                region: rid,
                node: nid,
                slot: 0,
                value: ov,
            });
        }
        st.owned[ov.index()] -= 1;
    }
    Ok(())
}

fn verify_node_child_captures(
    ctx: &VerifyCtx<'_>,
    rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    moved_child_uses: &BTreeMap<RegionId, Vec<ValueId>>,
    st: &mut VerifyState,
    child_buf: &mut Vec<RegionId>,
) -> Result<(), RcPlanError> {
    verify_else_shell_parent_step(ctx.ext, rid, nid, st)?;
    let moved_outer = ctx.plan.moved_outer_values(nid);
    st.stamp_moved(moved_outer);
    let node_shells = ctx.ext.else_shells_for_node(nid);
    child_buf.clear();
    indep_liveness::push_direct_children(ctx.module, kind, child_buf);
    for &child in child_buf.iter() {
        let extra = moved_child_uses.get(&child).map_or(&[][..], Vec::as_slice);
        for &ov in ctx.indep_live.top_captures(child).iter().chain(extra) {
            if !value_needs_rc(ctx.module, ov)
                || st.is_moved(ov)
                || ctx.ext.is_gamma_consumed(nid, ov)
                || node_shells.is_some_and(|shs| shs.contains_key(&ov))
            {
                continue;
            }
            if st.residual_mask[ov.index()].is_some() {
                return Err(RcPlanError::InvalidDismantle {
                    region: rid,
                    node: Some(nid),
                    agg: ov,
                    reason: "incomplete residual shell borrowed by child region",
                });
            }
            if !st.borrowed[ov.index()] && st.owned[ov.index()] == 0 {
                return Err(RcPlanError::UseAfterDrop {
                    region: rid,
                    value: ov,
                    node: Some(nid),
                });
            }
        }
    }
    Ok(())
}
