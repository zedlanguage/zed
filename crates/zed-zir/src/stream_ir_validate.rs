//! `O(V + E)` structural validator for [`StreamPlan`] (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use crate::stream_ir::{
    FusedChainStep, FusedTerminalFold, KeyExtractorOp, StreamEffect, StreamIrError, StreamMapOp,
    StreamPlan, StreamStage, StreamStageKind, stage_inputs,
};
use crate::stream_ir_cycles::{is_positive_delay_stage, validate_stream_cycles};

// The cyclic validator peels at most one SCC layer per wave scope.
const MAX_WAVE_SCOPE_DEPTH: u16 = 64;
// Upper bounds preventing unbounded OOM pre-allocation in `stream_fuse_eval`.
const MAX_FLATMAP_FANOUT: u32 = 65_536;
const MAX_DELAY_DEPTH: u32 = 65_536;

/// Validates structural well-formedness, dense stage numbering, `EnterScope`/`LeaveScope`
/// wave-scope stack alignment, join/semijoin scope matching, operator parameter invariants,
/// nesting through wave depth 64, effect barrier legality, and `O(V + E)` directed cycle positivity (`Δ(C) > 0`).
pub fn validate_stream_plan(plan: &StreamPlan) -> Result<(), StreamIrError> {
    let n = plan.stages.len();
    let mut has_back_edge = false;
    for (idx, stage) in plan.stages.iter().enumerate() {
        // Top-down SCC peeling revisits each edge at most once per scope level.
        if stage.scope.0 > MAX_WAVE_SCOPE_DEPTH {
            return Err(StreamIrError::InvalidStageConfig {
                stage: stage.id.0,
                reason: "wave scope depth exceeds 64",
            });
        }
        if stage.id.index() != idx {
            return Err(StreamIrError::StageIdMismatch {
                index: idx,
                found: stage.id.0,
            });
        }
        let allows_back_edge = is_positive_delay_stage(&stage.kind);
        for inp in stage_inputs(&stage.kind).into_iter().flatten() {
            if inp.index() >= n {
                return Err(StreamIrError::InvalidStageInput {
                    stage: stage.id.0,
                    input: inp.0,
                });
            }
            if inp.index() >= idx {
                if !allows_back_edge {
                    return Err(StreamIrError::InvalidStageInput {
                        stage: stage.id.0,
                        input: inp.0,
                    });
                }
                has_back_edge = true;
            }
        }
    }
    for stage in &plan.stages {
        validate_stage_kind(stage, &plan.stages)?;
        validate_stage_scope(stage, &plan.stages)?;
    }
    for out in &plan.outputs {
        if out.index() >= n {
            return Err(StreamIrError::InvalidOutput { stage: out.0 });
        }
    }
    validate_stream_cycles(plan, has_back_edge)
}

fn validate_stage_scope(stage: &StreamStage, stages: &[StreamStage]) -> Result<(), StreamIrError> {
    let sid = stage.id.0;
    match &stage.kind {
        StreamStageKind::EnterScope { input, inner_scope } => {
            let in_scope = stages[input.index()].scope.0;
            if in_scope.checked_add(1) != Some(stage.scope.0) || *inner_scope != stage.scope.0 {
                return Err(StreamIrError::InvalidStageConfig {
                    stage: sid,
                    reason: "EnterScope must increment wave scope depth by exactly 1",
                });
            }
        }
        StreamStageKind::LeaveScope { input } => {
            let in_scope = stages[input.index()].scope.0;
            if in_scope == 0 || in_scope - 1 != stage.scope.0 {
                return Err(StreamIrError::InvalidStageConfig {
                    stage: sid,
                    reason: "LeaveScope must decrement non-zero wave scope depth by exactly 1",
                });
            }
        }
        StreamStageKind::StreamJoin { left, right, .. }
        | StreamStageKind::StreamSemijoin { left, right, .. } => {
            let ls = stages[left.index()].scope;
            let rs = stages[right.index()].scope;
            if ls != stage.scope || rs != stage.scope {
                return Err(StreamIrError::InvalidStageConfig {
                    stage: sid,
                    reason: "stream join/semijoin inputs must match stage wave scope depth",
                });
            }
        }
        StreamStageKind::Delay { input, .. } => {
            if stages[input.index()].scope != stage.scope {
                return Err(StreamIrError::InvalidStageConfig {
                    stage: sid,
                    reason: "Delay input wave scope depth must match Delay stage scope",
                });
            }
        }
        StreamStageKind::NestedFixFeedback { input, .. } => {
            if stage.scope.0 == 0 || stages[input.index()].scope != stage.scope {
                return Err(StreamIrError::InvalidStageConfig {
                    stage: sid,
                    reason: "NestedFixFeedback requires nested wave scope >= 1 matching input scope",
                });
            }
        }
        _ => {
            for inp in stage_inputs(&stage.kind).into_iter().flatten() {
                if stage.scope != stages[inp.index()].scope {
                    return Err(StreamIrError::InvalidStageConfig {
                        stage: sid,
                        reason: "wave scope depth must match input scope without EnterScope/LeaveScope",
                    });
                }
            }
        }
    }
    Ok(())
}

fn validate_stage_kind(stage: &StreamStage, stages: &[StreamStage]) -> Result<(), StreamIrError> {
    let sid = stage.id.0;
    match &stage.kind {
        StreamStageKind::Map { op, .. } => {
            validate_map_op_and_effect(sid, *op, stage.effect)?;
        }
        StreamStageKind::FlatMap {
            op, fanout_bound, ..
        } => {
            if fanout_bound.is_some_and(|b| b > MAX_FLATMAP_FANOUT) {
                return Err(StreamIrError::InvalidStageConfig {
                    stage: sid,
                    reason: "FlatMap fanout_bound exceeds 65536",
                });
            }
            validate_map_op_and_effect(sid, *op, stage.effect)?;
        }
        StreamStageKind::Delay { depth, .. } if *depth == 0 || *depth > MAX_DELAY_DEPTH => {
            return Err(StreamIrError::InvalidStageConfig {
                stage: sid,
                reason: "delay depth must be in 1..=65536",
            });
        }
        StreamStageKind::NestedFixFeedback { step_inc, .. } if *step_inc == 0 => {
            return Err(StreamIrError::InvalidStageConfig {
                stage: sid,
                reason: "nested fix feedback step_inc must be >= 1",
            });
        }
        StreamStageKind::Arrangement {
            key_extractor,
            order,
            scope,
            ..
        } => {
            validate_arrangement_stage(stage, *key_extractor, *order, *scope)?;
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
                return Err(StreamIrError::InvalidStageConfig {
                    stage: sid,
                    reason: "one-sided stream join/semijoin requires indexed right Arrangement",
                });
            }
        }
        StreamStageKind::TumblingWindow {
            width,
            allowed_lateness,
            ..
        } => {
            if *width <= 0 || *allowed_lateness < 0 {
                return Err(StreamIrError::InvalidStageConfig {
                    stage: sid,
                    reason: "tumbling window requires width >= 1 and allowed_lateness >= 0",
                });
            }
        }
        StreamStageKind::FusedPushPull {
            steps,
            terminal_fold,
            ..
        } => {
            validate_fused_stage(stage, steps, *terminal_fold)?;
        }
        _ => {}
    }
    Ok(())
}

fn validate_arrangement_stage(
    stage: &StreamStage,
    key_extractor: KeyExtractorOp,
    order: crate::stream_ir::OrderTag,
    scope: crate::stream_ir::WaveScopeDepth,
) -> Result<(), StreamIrError> {
    let sid = stage.id.0;
    if order != stage.order || scope != stage.scope {
        return Err(StreamIrError::InvalidStageConfig {
            stage: sid,
            reason: "arrangement order/scope metadata must match enclosing stage",
        });
    }
    if let KeyExtractorOp::ModBucket { modulus } = key_extractor
        && modulus <= 0
    {
        return Err(StreamIrError::InvalidStageConfig {
            stage: sid,
            reason: "arrangement ModBucket modulus must be >= 1",
        });
    }
    Ok(())
}

fn validate_map_op_and_effect(
    stage: u32,
    op: StreamMapOp,
    effect: StreamEffect,
) -> Result<(), StreamIrError> {
    if let StreamMapOp::KeyMod { modulus } = op
        && modulus <= 0
    {
        return Err(StreamIrError::InvalidStageConfig {
            stage,
            reason: "KeyMod modulus must be >= 1",
        });
    }
    if let StreamMapOp::ExternalPort { port_id } = op
        && effect != (StreamEffect::Impure { port_id })
    {
        return Err(StreamIrError::InvalidStageConfig {
            stage,
            reason: "ExternalPort map requires a matching impure port ID",
        });
    }
    Ok(())
}

fn validate_fused_stage(
    stage: &StreamStage,
    steps: &[FusedChainStep],
    terminal_fold: Option<FusedTerminalFold>,
) -> Result<(), StreamIrError> {
    let sid = stage.id.0;
    if steps.is_empty() {
        return Err(StreamIrError::InvalidStageConfig {
            stage: sid,
            reason: "FusedPushPull stage must contain at least one step",
        });
    }
    if stage.effect.is_impure() {
        return Err(StreamIrError::InvalidStageConfig {
            stage: sid,
            reason: "FusedPushPull stage cannot carry StreamEffect::Impure",
        });
    }
    let mut active_may_fail: Option<StreamEffect> = None;
    for step in steps {
        if step.effect().is_impure() {
            return Err(StreamIrError::InvalidStageConfig {
                stage: sid,
                reason: "FusedPushPull cannot fuse across StreamEffect::Impure steps",
            });
        }
        if let FusedChainStep::Map { op, .. } = step {
            validate_map_op_and_effect(sid, *op, StreamEffect::Pure)?;
        }
        if step.effect().may_fail() {
            if active_may_fail.is_some() {
                return Err(StreamIrError::InvalidStageConfig {
                    stage: sid,
                    reason: "FusedPushPull cannot fuse multiple MayFailPure stages",
                });
            }
            active_may_fail = Some(step.effect());
        }
    }
    if let Some(fold) = terminal_fold {
        if fold.effect.is_impure() {
            return Err(StreamIrError::InvalidStageConfig {
                stage: sid,
                reason: "FusedPushPull terminal fold cannot carry StreamEffect::Impure",
            });
        }
        if fold.effect.may_fail() {
            if active_may_fail.is_some() {
                return Err(StreamIrError::InvalidStageConfig {
                    stage: sid,
                    reason: "FusedPushPull cannot fuse multiple MayFailPure stages",
                });
            }
            active_may_fail = Some(fold.effect);
        }
    }
    let expected_effect = active_may_fail.unwrap_or(StreamEffect::Pure);
    if stage.effect != expected_effect {
        return Err(StreamIrError::InvalidStageConfig {
            stage: sid,
            reason: "FusedPushPull stage effect must match combined chain effect",
        });
    }
    Ok(())
}
