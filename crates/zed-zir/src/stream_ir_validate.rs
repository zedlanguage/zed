//! `O(V + E)` structural validator for [`StreamPlan`] (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use crate::stream_ir::{
    FusedChainStep, FusedTerminalFold, KeyExtractorOp, StreamEffect, StreamIrError, StreamMapOp,
    StreamPlan, StreamStage, StreamStageKind, stage_inputs,
};

/// Validates structural acyclicity, dense topological numbering, operator parameter
/// invariants, effect barrier legality, and one-sided join arrangement preconditions
/// in a single `O(V + E)` pass.
pub fn validate_stream_plan(plan: &StreamPlan) -> Result<(), StreamIrError> {
    for (idx, stage) in plan.stages.iter().enumerate() {
        if stage.id.index() != idx {
            return Err(StreamIrError::StageIdMismatch {
                index: idx,
                found: stage.id.0,
            });
        }
        for inp in stage_inputs(&stage.kind).into_iter().flatten() {
            if inp.index() >= idx {
                return Err(StreamIrError::InvalidStageInput {
                    stage: stage.id.0,
                    input: inp.0,
                });
            }
        }
        validate_stage_kind(stage, &plan.stages)?;
    }
    for out in &plan.outputs {
        if out.index() >= plan.stages.len() {
            return Err(StreamIrError::InvalidOutput { stage: out.0 });
        }
    }
    Ok(())
}

fn validate_stage_kind(stage: &StreamStage, stages: &[StreamStage]) -> Result<(), StreamIrError> {
    let sid = stage.id.0;
    match &stage.kind {
        StreamStageKind::Map { op, .. } | StreamStageKind::FlatMap { op, .. } => {
            validate_map_op_and_effect(sid, *op, stage.effect.is_impure())?;
        }
        StreamStageKind::Delay { depth, .. } if *depth == 0 => {
            return Err(StreamIrError::InvalidStageConfig {
                stage: sid,
                reason: "delay depth must be >= 1",
            });
        }
        StreamStageKind::Arrangement {
            key_extractor,
            order,
            scope,
            ..
        } => {
            if *order != stage.order || *scope != stage.scope {
                return Err(StreamIrError::InvalidStageConfig {
                    stage: sid,
                    reason: "arrangement order/scope metadata must match enclosing stage",
                });
            }
            if let KeyExtractorOp::ModBucket { modulus } = key_extractor
                && *modulus <= 0
            {
                return Err(StreamIrError::InvalidStageConfig {
                    stage: sid,
                    reason: "arrangement ModBucket modulus must be >= 1",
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

fn validate_map_op_and_effect(
    stage: u32,
    op: StreamMapOp,
    is_impure: bool,
) -> Result<(), StreamIrError> {
    if let StreamMapOp::KeyMod { modulus } = op
        && modulus <= 0
    {
        return Err(StreamIrError::InvalidStageConfig {
            stage,
            reason: "KeyMod modulus must be >= 1",
        });
    }
    if matches!(op, StreamMapOp::ExternalPort { .. }) && !is_impure {
        return Err(StreamIrError::InvalidStageConfig {
            stage,
            reason: "ExternalPort map requires StreamEffect::Impure",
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
            validate_map_op_and_effect(sid, *op, false)?;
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
