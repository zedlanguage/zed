#![forbid(unsafe_code)]

//! Independent `O(V + E)` scoped `StreamPlan` validator (exact `EnterScope`/`LeaveScope`
//! discipline, stage kind invariants, and top-down Tarjan SCC peeling `Δ(C) > 0`) for
//! [`crate::trace_order::verify_trace_order_cert`].

use zed_zir::{
    FusedChainStep, FusedTerminalFold, KeyExtractorOp, StreamEffect, StreamMapOp, StreamPlan,
    StreamStage, StreamStageKind, stage_inputs,
};

use crate::trace_order::TraceOrderError;
use crate::trace_order_stream_peel::check_stream_cycles_delta_positive;

/// Independently validates every attached [`StreamPlan`] for dense stage IDs,
/// balanced `EnterScope`/`LeaveScope` nesting, exact same-scope matching on
/// non-scope-changing stages, stage operator/effect invariants, and strictly
/// positive directed-cycle progress (`Δ(C) > 0` at every outermost scope `m(C)`).
pub(crate) fn verify_all_stream_plans(plans: &[StreamPlan]) -> Result<(), TraceOrderError> {
    for (plan_index, plan) in plans.iter().enumerate() {
        verify_single_stream_plan(plan_index, plan)?;
    }
    Ok(())
}

/// Returns the positive delay/feedback step of `kind`, if it advances wave time.
#[inline]
pub(crate) const fn stage_positive_delay(kind: &StreamStageKind) -> Option<u32> {
    match kind {
        StreamStageKind::Delay { depth, .. } if *depth >= 1 => Some(*depth),
        StreamStageKind::NestedFixFeedback { step_inc, .. } if *step_inc >= 1 => Some(*step_inc),
        _ => None,
    }
}

const MAX_WAVE_SCOPE_DEPTH: u16 = 64;

fn verify_single_stream_plan(plan_index: usize, plan: &StreamPlan) -> Result<(), TraceOrderError> {
    let n = plan.stages.len();
    let mut has_back_edge = false;
    for (idx, stage) in plan.stages.iter().enumerate() {
        if stage.scope.0 > MAX_WAVE_SCOPE_DEPTH {
            return Err(TraceOrderError::InvalidStreamScope {
                plan_index,
                stage: stage.id.0,
                detail: "wave scope depth exceeds 64",
            });
        }
        if stage.id.index() != idx {
            return Err(TraceOrderError::InvalidStreamScope {
                plan_index,
                stage: stage.id.0,
                detail: "stage id does not match dense index",
            });
        }
        let delay = stage_positive_delay(&stage.kind);
        for inp in stage_inputs(&stage.kind).into_iter().flatten() {
            if inp.index() >= n {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: stage.id.0,
                    detail: "stage input index out of bounds",
                });
            }
            if inp.index() >= idx {
                if delay.is_none() {
                    return Err(TraceOrderError::InvalidStreamScope {
                        plan_index,
                        stage: stage.id.0,
                        detail: "non-delay stage carries cyclic back-edge",
                    });
                }
                has_back_edge = true;
            }
        }
    }
    for stage in &plan.stages {
        check_stage_scope(plan_index, stage, &plan.stages)?;
        check_stage_invariants(plan_index, stage, &plan.stages)?;
    }
    for out in &plan.outputs {
        if out.index() >= n {
            return Err(TraceOrderError::InvalidStreamScope {
                plan_index,
                stage: out.0,
                detail: "stream plan output stage index out of bounds",
            });
        }
    }
    if has_back_edge {
        check_stream_cycles_delta_positive(plan_index, &plan.stages)?;
    }
    Ok(())
}

fn check_stage_scope(
    plan_index: usize,
    stage: &StreamStage,
    stages: &[StreamStage],
) -> Result<(), TraceOrderError> {
    let sid = stage.id.0;
    match &stage.kind {
        StreamStageKind::EnterScope { input, inner_scope } => {
            if stages[input.index()].scope.0.checked_add(1) != Some(stage.scope.0)
                || *inner_scope != stage.scope.0
            {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "EnterScope must increment wave scope depth by exactly 1",
                });
            }
        }
        StreamStageKind::LeaveScope { input } => {
            let in_scope = stages[input.index()].scope.0;
            if in_scope == 0 || in_scope - 1 != stage.scope.0 {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "LeaveScope must decrement non-zero wave scope depth by exactly 1",
                });
            }
        }
        StreamStageKind::StreamJoin { left, right, .. }
        | StreamStageKind::StreamSemijoin { left, right, .. } => {
            if stages[left.index()].scope != stage.scope
                || stages[right.index()].scope != stage.scope
            {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "stream join/semijoin inputs must match stage wave scope depth",
                });
            }
        }
        StreamStageKind::Delay { input, depth } => {
            if *depth == 0 || stages[input.index()].scope != stage.scope {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "Delay requires depth >= 1 and matching input wave scope",
                });
            }
        }
        StreamStageKind::NestedFixFeedback { input, step_inc } => {
            if *step_inc == 0 || stage.scope.0 == 0 || stages[input.index()].scope != stage.scope {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "NestedFixFeedback requires step_inc >= 1 and nested scope >= 1",
                });
            }
        }
        _ => {
            for inp in stage_inputs(&stage.kind).into_iter().flatten() {
                if stage.scope != stages[inp.index()].scope {
                    return Err(TraceOrderError::InvalidStreamScope {
                        plan_index,
                        stage: sid,
                        detail: "wave scope depth must match input scope without EnterScope/LeaveScope",
                    });
                }
            }
        }
    }
    Ok(())
}

fn check_stage_invariants(
    plan_index: usize,
    stage: &StreamStage,
    stages: &[StreamStage],
) -> Result<(), TraceOrderError> {
    let sid = stage.id.0;
    match &stage.kind {
        StreamStageKind::Map { op, .. } | StreamStageKind::FlatMap { op, .. } => {
            check_map_op_invariant(plan_index, sid, *op, stage.effect)?;
        }
        StreamStageKind::Arrangement {
            key_extractor,
            order,
            scope,
            ..
        } => {
            if *order != stage.order || *scope != stage.scope {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "arrangement order/scope metadata must match enclosing stage",
                });
            }
            if let KeyExtractorOp::ModBucket { modulus } = *key_extractor
                && modulus <= 0
            {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "arrangement ModBucket modulus must be >= 1",
                });
            }
        }
        StreamStageKind::StreamJoin {
            right,
            one_sided_left_ephemeral: true,
            ..
        }
        | StreamStageKind::StreamSemijoin {
            right,
            one_sided_left_ephemeral: true,
            ..
        } => {
            if !matches!(
                stages[right.index()].kind,
                StreamStageKind::Arrangement { .. }
            ) {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "one-sided stream join/semijoin requires indexed right Arrangement",
                });
            }
        }
        StreamStageKind::TumblingWindow {
            width,
            allowed_lateness,
            ..
        } => {
            if *width <= 0 || *allowed_lateness < 0 {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "tumbling window requires width >= 1 and allowed_lateness >= 0",
                });
            }
        }
        StreamStageKind::FusedPushPull {
            steps,
            terminal_fold,
            ..
        } => {
            check_fused_stage_invariant(plan_index, stage, steps, *terminal_fold)?;
        }
        _ => {}
    }
    Ok(())
}

fn check_map_op_invariant(
    plan_index: usize,
    stage: u32,
    op: StreamMapOp,
    effect: StreamEffect,
) -> Result<(), TraceOrderError> {
    if let StreamMapOp::KeyMod { modulus } = op
        && modulus <= 0
    {
        return Err(TraceOrderError::InvalidStreamScope {
            plan_index,
            stage,
            detail: "KeyMod modulus must be >= 1",
        });
    }
    if let StreamMapOp::ExternalPort { port_id } = op
        && effect != (StreamEffect::Impure { port_id })
    {
        return Err(TraceOrderError::InvalidStreamScope {
            plan_index,
            stage,
            detail: "ExternalPort map requires matching StreamEffect::Impure port",
        });
    }
    Ok(())
}

fn check_fused_stage_invariant(
    plan_index: usize,
    stage: &StreamStage,
    steps: &[FusedChainStep],
    terminal_fold: Option<FusedTerminalFold>,
) -> Result<(), TraceOrderError> {
    let sid = stage.id.0;
    if steps.is_empty() || stage.effect.is_impure() {
        return Err(TraceOrderError::InvalidStreamScope {
            plan_index,
            stage: sid,
            detail: "FusedPushPull requires non-empty non-impure chain",
        });
    }
    let mut active_may_fail: Option<StreamEffect> = None;
    for step in steps {
        if step.effect().is_impure() {
            return Err(TraceOrderError::InvalidStreamScope {
                plan_index,
                stage: sid,
                detail: "FusedPushPull cannot contain StreamEffect::Impure steps",
            });
        }
        if let FusedChainStep::Map { op, .. } = step {
            check_map_op_invariant(plan_index, sid, *op, step.effect())?;
        }
        if step.effect().may_fail() {
            if active_may_fail.is_some() {
                return Err(TraceOrderError::InvalidStreamScope {
                    plan_index,
                    stage: sid,
                    detail: "FusedPushPull cannot fuse multiple MayFailPure steps",
                });
            }
            active_may_fail = Some(step.effect());
        }
    }
    if let Some(fold) = terminal_fold {
        if fold.effect.is_impure() || (fold.effect.may_fail() && active_may_fail.is_some()) {
            return Err(TraceOrderError::InvalidStreamScope {
                plan_index,
                stage: sid,
                detail: "FusedPushPull terminal fold effect conflicts with chain",
            });
        }
        if fold.effect.may_fail() {
            active_may_fail = Some(fold.effect);
        }
    }
    let expected = active_may_fail.unwrap_or(StreamEffect::Pure);
    if stage.effect != expected {
        return Err(TraceOrderError::InvalidStreamScope {
            plan_index,
            stage: sid,
            detail: "FusedPushPull stage effect must match combined chain effect",
        });
    }
    Ok(())
}
