//! Independent fail-closed verifier for [`ReuseLoopPlan`] (`O(V + E)`).
//!
//! Independently verifies:
//! 1. Structural ZIR validity (`validate_module`) and exact Perceus RC balance
//!    (`verify_rc_balance`),
//! 2. Every [`ReuseSitePlan`] (valid region/node/layout, non-aliasing, non-restitutable,
//!    non-`FrameCallable`, and independently proved `AliasClass::Unique` for every
//!    `StaticUnconditionalInPlace` site),
//! 3. Every 64-bit `nonescaping_fn_params` bitmask and `FrameCallable` closure
//!    (independently recomputing the greatest-fixpoint escape graph and failing
//!    closed if any `FrameCallable` can escape or carries the wrong sentinel),
//! 4. Every [`TrmcLoweredFunc`] (valid `Theta`, hole slot bounds, zero remaining
//!    direct self-calls, honest `FrameStackCapture` + `ReverseReconstruct` pure-SSA
//!    structure matching `constructor_layout`, and `abort_drop_safe`),
//! 5. Exact [`ReuseLoopStats`] consistency and α-invariant BLAKE3 digest.

use zed_ds::Id;
use zed_intern::Interner;

use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::rc_liveness::analyze_liveness;
use crate::rc_model::ModuleRcPlan;
use crate::rc_reuse::{RcOp, ReuseLayout, alloc_layout, infer_value_layouts};
use crate::rc_verify::verify_rc_balance;
use crate::validate::validate_module;

use super::codec::compute_reuse_loop_digest;
use super::escape::{build_func_escape_summaries, compute_escape_fixpoint};
use super::pair::{
    collect_dismantled_values, compute_region_restituted_mask, compute_region_scopes,
    prove_static_uniqueness,
};
use super::trmc::region_has_self_call;
use super::trmc_purity::verify_trmc_single_pass_structure;
use super::{
    ClosureAllocMode, FrameCallableSite, MAX_NONESCAPING_PARAM_BITS, REFCOUNT_FRAME,
    ReuseDispatchKind, ReuseLoopError, ReuseLoopPlan, ReuseSitePlan, TrmcHoleOp, TrmcLoweredFunc,
    compute_stats, layout_arity,
};

/// Independently verifies every soundness invariant of `plan` and `rc_plan`
/// against `module`, failing closed on any violation.
pub fn verify_reuse_loop_plan(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    plan: &ReuseLoopPlan,
    interner: &Interner,
) -> Result<(), ReuseLoopError> {
    validate_module(module)?;
    verify_rc_balance(module, rc_plan)?;

    let escapes = compute_escape_fixpoint(module);
    verify_escape_summaries(module, &escapes, plan)?;
    verify_closure_sites(module, rc_plan, &escapes, &plan.closure_sites)?;

    let liveness = analyze_liveness(module)?;
    let layouts = infer_value_layouts(module, &liveness);
    verify_reuse_sites(module, rc_plan, &layouts, plan)?;
    verify_trmc_funcs(module, &plan.trmc_funcs)?;

    let expected_stats = compute_stats(&plan.reuse_sites, &plan.trmc_funcs, &plan.closure_sites);
    if plan.stats != expected_stats {
        return Err(ReuseLoopError::StatsMismatch {
            reason: "plan.stats disagrees with verified site/closure/trmc counts",
        });
    }
    let expected_digest = compute_reuse_loop_digest(plan, module, interner)?;
    if plan.digest != expected_digest {
        return Err(ReuseLoopError::DigestMismatch);
    }
    Ok(())
}

fn verify_escape_summaries(
    module: &ZirModule,
    escapes: &[bool],
    plan: &ReuseLoopPlan,
) -> Result<(), ReuseLoopError> {
    let verified = build_func_escape_summaries(module, escapes);
    if plan.func_escapes.len() != verified.len() {
        return Err(ReuseLoopError::StatsMismatch {
            reason: "func_escapes length does not match module.funcs.len()",
        });
    }
    for (claimed, exact) in plan.func_escapes.iter().zip(verified.iter()) {
        if claimed.func != exact.func || claimed.param_count != exact.param_count {
            return Err(ReuseLoopError::ForgedNonEscapingMask {
                func: claimed.func,
                claimed: claimed.nonescaping_fn_params,
                verified: exact.nonescaping_fn_params,
            });
        }
        let valid_bits = if (exact.param_count as usize) >= MAX_NONESCAPING_PARAM_BITS {
            u64::MAX
        } else if exact.param_count == 0 {
            0
        } else {
            (1u64 << exact.param_count) - 1
        };
        if (claimed.nonescaping_fn_params & !valid_bits) != 0
            || (claimed.nonescaping_fn_params & !exact.nonescaping_fn_params) != 0
        {
            return Err(ReuseLoopError::ForgedNonEscapingMask {
                func: exact.func,
                claimed: claimed.nonescaping_fn_params,
                verified: exact.nonescaping_fn_params,
            });
        }
    }
    Ok(())
}

fn verify_closure_sites(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    escapes: &[bool],
    sites: &[FrameCallableSite],
) -> Result<(), ReuseLoopError> {
    let mut seen = vec![false; module.nodes.len()];
    let mut frame_vals = vec![false; module.values.len()];
    for cs in sites {
        verify_one_closure_site(module, escapes, cs, &mut seen, &mut frame_vals)?;
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        if matches!(node.kind, NodeKind::Lambda { .. }) && !seen[nid.index()] {
            return Err(ReuseLoopError::EscapingFrameCallable {
                lambda_node: nid,
                reason: "Lambda node missing from closure_sites",
            });
        }
    }
    for (_, nops) in rc_plan.node_ops.iter() {
        for &op in &nops.pre {
            if let RcOp::TryReuse { from, .. } = op
                && frame_vals.get(from.index()).copied().unwrap_or(false)
            {
                let mut lam = NodeId(0);
                for s in sites {
                    if s.lambda_value == from {
                        lam = s.lambda_node;
                        break;
                    }
                }
                return Err(ReuseLoopError::EscapingFrameCallable {
                    lambda_node: lam,
                    reason: "FrameCallable closure cannot be a TryReuse heap source",
                });
            }
        }
    }
    Ok(())
}

fn verify_one_closure_site(
    module: &ZirModule,
    escapes: &[bool],
    cs: &FrameCallableSite,
    seen: &mut [bool],
    frame_vals: &mut [bool],
) -> Result<(), ReuseLoopError> {
    let bad = |reason| ReuseLoopError::EscapingFrameCallable {
        lambda_node: cs.lambda_node,
        reason,
    };
    let node = module
        .nodes
        .get(cs.lambda_node)
        .ok_or_else(|| bad("lambda_node out of bounds"))?;
    if !matches!(node.kind, NodeKind::Lambda { .. }) || node.region != cs.region {
        return Err(bad("node is not a Lambda in the claimed region"));
    }
    if seen[cs.lambda_node.index()] {
        return Err(bad("duplicate closure classification entry"));
    }
    seen[cs.lambda_node.index()] = true;
    let expected_v = module
        .node_outputs(cs.lambda_node)
        .and_then(|o| o.first().copied());
    if expected_v != Some(cs.lambda_value) {
        return Err(bad("lambda_value does not match Lambda output ValueId"));
    }
    match cs.alloc_mode {
        ClosureAllocMode::FrameCallable => {
            if cs.refcount_sentinel != Some(REFCOUNT_FRAME) {
                return Err(bad("FrameCallable missing REFCOUNT_FRAME sentinel"));
            }
            if escapes
                .get(cs.lambda_value.index())
                .copied()
                .unwrap_or(true)
            {
                return Err(bad("FrameCallable closure may escape its caller frame"));
            }
            frame_vals[cs.lambda_value.index()] = true;
        }
        ClosureAllocMode::HeapRc => {
            if cs.refcount_sentinel.is_some() {
                return Err(bad(
                    "HeapRc closure must not carry a FrameCallable sentinel",
                ));
            }
        }
    }
    Ok(())
}

fn verify_reuse_sites(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    layouts: &zed_ds::DenseMap<ValueId, Option<ReuseLayout>>,
    plan: &ReuseLoopPlan,
) -> Result<(), ReuseLoopError> {
    let static_unique = prove_static_uniqueness(module, rc_plan, layouts, &plan.closure_sites);
    let region_scopes = compute_region_scopes(module);
    let dismantled = collect_dismantled_values(rc_plan);
    let region_restituted = compute_region_restituted_mask(module, rc_plan);
    let mut frame_vals = vec![false; module.values.len()];
    for cs in &plan.closure_sites {
        if cs.alloc_mode == ClosureAllocMode::FrameCallable
            && let Some(slot) = frame_vals.get_mut(cs.lambda_value.index())
        {
            *slot = true;
        }
    }
    let mut seen_targets = vec![false; module.nodes.len()];

    for site in &plan.reuse_sites {
        verify_one_reuse_site(
            module,
            rc_plan,
            layouts,
            &static_unique,
            &region_scopes,
            &dismantled,
            &region_restituted,
            &frame_vals,
            &mut seen_targets,
            site,
        )?;
    }
    for (_, nops) in rc_plan.node_ops.iter() {
        for &op in &nops.pre {
            if let RcOp::TryReuse { target_node, .. } = op
                && !seen_targets
                    .get(target_node.index())
                    .copied()
                    .unwrap_or(false)
            {
                let region = module
                    .nodes
                    .get(target_node)
                    .map_or(RegionId(0), |n| n.region);
                return Err(ReuseLoopError::InvalidReuseSite {
                    region,
                    target_node,
                    reason: "RcOp::TryReuse in rc_plan missing from ReuseLoopPlan.reuse_sites",
                });
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-site verifier validates layout, RC pairing, restitution, dismantle, scope, and uniqueness"
)]
fn verify_one_reuse_site(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    layouts: &zed_ds::DenseMap<ValueId, Option<ReuseLayout>>,
    static_unique: &[bool],
    region_scopes: &[super::ReuseScope],
    dismantled: &[bool],
    region_restituted: &[bool],
    frame_vals: &[bool],
    seen_targets: &mut [bool],
    site: &ReuseSitePlan,
) -> Result<(), ReuseLoopError> {
    let bad = |reason| ReuseLoopError::InvalidReuseSite {
        region: site.region,
        target_node: site.target_node,
        reason,
    };
    let node = module
        .nodes
        .get(site.target_node)
        .ok_or_else(|| bad("target_node out of bounds"))?;
    if node.region != site.region {
        return Err(bad("target_node does not belong to claimed region"));
    }
    if seen_targets[site.target_node.index()] {
        return Err(bad("duplicate ReuseSitePlan for target_node"));
    }
    seen_targets[site.target_node.index()] = true;

    let has_rc_pair = rc_plan.node(site.target_node).is_some_and(|nops| {
        nops.pre.contains(&RcOp::TryReuse {
            from: site.from,
            target_node: site.target_node,
        })
    });
    if !has_rc_pair {
        return Err(bad("missing matching RcOp::TryReuse in rc_plan.node_ops"));
    }
    if frame_vals.get(site.from.index()).copied().unwrap_or(false) {
        return Err(bad("cannot reuse a FrameCallable stack closure"));
    }
    if rc_plan
        .callee_restitute
        .is_restitutable_value(site.region, site.from)
    {
        return Err(bad("cannot reuse a §2.4.1 restitutable value"));
    }
    if module
        .node_inputs(site.target_node)
        .is_some_and(|ins| ins.contains(&site.from))
    {
        return Err(bad("reuse source aliases an input of target_node"));
    }
    verify_site_layout_and_dispatch(
        module,
        layouts,
        static_unique,
        region_scopes,
        dismantled,
        region_restituted,
        site,
    )
}

fn verify_site_layout_and_dispatch(
    module: &ZirModule,
    layouts: &zed_ds::DenseMap<ValueId, Option<ReuseLayout>>,
    static_unique: &[bool],
    region_scopes: &[super::ReuseScope],
    dismantled: &[bool],
    region_restituted: &[bool],
    site: &ReuseSitePlan,
) -> Result<(), ReuseLoopError> {
    let bad = |reason| ReuseLoopError::InvalidReuseSite {
        region: site.region,
        target_node: site.target_node,
        reason,
    };
    let Some(actual_from_layout) = layouts.get(site.from).copied().flatten() else {
        return Err(bad("reuse source lacks a static ReuseLayout"));
    };
    let Some(actual_target_layout) = alloc_layout(module, site.target_node) else {
        return Err(bad("target_node is not an allocation"));
    };
    if actual_from_layout != site.from_layout
        || actual_target_layout != site.target_layout
        || !actual_from_layout.is_compatible(actual_target_layout)
        || actual_from_layout.size_class() != site.size_class
    {
        return Err(bad(
            "incompatible or mismatched ReuseLayout / ReuseSizeClass",
        ));
    }
    let expected_scope = region_scopes
        .get(site.region.index())
        .copied()
        .unwrap_or(super::ReuseScope::AcyclicRegion);
    if site.scope != expected_scope {
        return Err(bad(
            "claimed ReuseScope disagrees with module control structure",
        ));
    }
    if site.composes_with_dismantle != dismantled.get(site.from.index()).copied().unwrap_or(false) {
        return Err(bad("composes_with_dismantle disagrees with rc_plan"));
    }
    if site.respects_restitution
        != region_restituted
            .get(site.region.index())
            .copied()
            .unwrap_or(false)
    {
        return Err(bad("respects_restitution disagrees with rc_plan"));
    }
    if site.dispatch == ReuseDispatchKind::StaticUnconditionalInPlace
        && !static_unique
            .get(site.from.index())
            .copied()
            .unwrap_or(false)
    {
        return Err(ReuseLoopError::ForgedUniqueReuse {
            value: site.from,
            target_node: site.target_node,
            reason: "value is not statically proved AliasClass::Unique across all callers/iterations",
        });
    }
    Ok(())
}

fn verify_trmc_funcs(
    module: &ZirModule,
    trmc_funcs: &[TrmcLoweredFunc],
) -> Result<(), ReuseLoopError> {
    let mut seen = vec![false; module.funcs.len()];
    for tf in trmc_funcs {
        let bad = |reason| ReuseLoopError::InvalidTrmcPlan {
            func: tf.func,
            reason,
        };
        let func = module
            .funcs
            .get(tf.func)
            .ok_or_else(|| bad("TRMC func out of bounds"))?;
        if seen[tf.func.index()] {
            return Err(bad("duplicate TRMC entry for function"));
        }
        seen[tf.func.index()] = true;
        let theta = module
            .nodes
            .get(tf.theta_node)
            .ok_or_else(|| bad("TRMC theta_node out of bounds"))?;
        let NodeKind::Theta { body: tb1 } = theta.kind else {
            return Err(bad("TRMC theta_node is not a Theta in func.body"));
        };
        if theta.region != func.body {
            return Err(bad("TRMC theta_node is not a Theta in func.body"));
        }
        if tf.hole_field_index >= layout_arity(tf.constructor_layout) {
            return Err(bad("hole_field_index out of range for constructor_layout"));
        }
        if tf.zero_init_op != TrmcHoleOp::BoxAllocZeroed
            || tf.write_hole_op != TrmcHoleOp::WriteHoleSlot
            || !tf.abort_drop_safe
        {
            return Err(bad(
                "single-pass Value-Hole TRMC must record BoxAllocZeroed, WriteHoleSlot, and abort_drop_safe",
            ));
        }
        if !verify_trmc_single_pass_structure(
            module,
            func.body,
            tf.theta_node,
            tb1,
            tf.constructor_layout,
            tf.hole_field_index,
        ) {
            return Err(bad(
                "TRMC lowered body does not match single-pass BoxAllocZeroed and WriteHoleSlot layout",
            ));
        }
        if region_has_self_call(module, tf.func, func.body) {
            return Err(bad(
                "lowered TRMC function still contains a direct self-recursive call",
            ));
        }
    }
    Ok(())
}
