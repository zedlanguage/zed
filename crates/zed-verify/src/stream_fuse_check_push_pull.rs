//! Independent Phase-4 (`PushPullFuse`) soundness verification and deterministic
//! replay for [`crate::StreamFuseCert`] (`R5-02a/stream-fuse`).
//!
//! Independently verifies single-use intermediate stages, matching region/scope/order,
//! `Impure` barriers, dual-`MayFailPure` and `Pure`-fallible/non-default-`MayFailPure`
//! failure-atom barriers, non-pair-injective Z-set cancellation barriers, and
//! multi-stage `FusedPushPull` flattening within `MAX_FUSED_CHAIN_STEPS`.

#![forbid(unsafe_code)]

use zed_zir::{
    FusedChainStep, FusedTerminalFold, STREAM_DEFAULT_OVERFLOW_ATOM, StreamEffect, StreamPlan,
    StreamStage, StreamStageId, StreamStageKind, remap_stage_inputs, stage_use_counts,
};

use super::codec::MAX_FUSED_CHAIN_STEPS;
use super::{StreamFuseCheckError, StreamFuseStep, StreamFuseStepKind};

pub(super) fn replay_phase_push_pull(
    plan: &StreamPlan,
    steps: &[StreamFuseStep],
    base_idx: usize,
) -> Result<StreamPlan, StreamFuseCheckError> {
    let n = plan.stages.len();
    let uses = stage_use_counts(plan);
    let mut is_output = vec![false; n];
    for out in &plan.outputs {
        is_output[out.index()] = true;
    }

    let mut updated = plan.clone();
    let mut eliminated = vec![false; n];
    let mut claimed = vec![false; n];

    for (offset, step) in steps.iter().enumerate() {
        let chain = verify_push_pull_step(
            plan,
            &uses,
            &is_output,
            &mut claimed,
            step,
            base_idx + offset,
        )?;
        for &sid in &chain.intermediate_ids {
            eliminated[sid.index()] = true;
        }
        let last = &mut updated.stages[chain.target_idx];
        last.effect = chain.combined_effect;
        last.kind = StreamStageKind::FusedPushPull {
            input: chain.chain_input,
            steps: chain.fused_steps,
            terminal_fold: chain.terminal_fold,
        };
    }
    Ok(compact_eliminated(&updated, &eliminated))
}

struct VerifiedFusedChain {
    target_idx: usize,
    chain_input: StreamStageId,
    combined_effect: StreamEffect,
    fused_steps: Vec<FusedChainStep>,
    terminal_fold: Option<FusedTerminalFold>,
    intermediate_ids: Vec<StreamStageId>,
}

struct ChainVerifyCtx<'a> {
    plan: &'a StreamPlan,
    uses: &'a [u32],
    is_output: &'a [bool],
    head: &'a StreamStage,
    has_terminal_fold: bool,
    step_idx: usize,
}

struct ChainAccum {
    active_may_fail: Option<StreamEffect>,
    seen_pure_fallible: bool,
    seen_non_pair_injective: bool,
    fused_steps: Vec<FusedChainStep>,
    terminal_fold: Option<FusedTerminalFold>,
}

fn is_non_default_may_fail(effect: StreamEffect) -> bool {
    matches!(
        effect,
        StreamEffect::MayFailPure { failure_tag } if failure_tag != STREAM_DEFAULT_OVERFLOW_ATOM
    )
}

fn verify_step_effect(
    accum: &mut ChainAccum,
    effect: StreamEffect,
    op_can_fail: bool,
    step_idx: usize,
) -> Result<(), StreamFuseCheckError> {
    if effect.is_impure() {
        return Err(StreamFuseCheckError::InvalidPushPullFuse {
            step: step_idx,
            reason: "cannot fuse across StreamEffect::Impure port barrier",
        });
    }
    if effect.may_fail() {
        if accum.active_may_fail.is_some()
            || (is_non_default_may_fail(effect) && accum.seen_pure_fallible)
        {
            return Err(StreamFuseCheckError::InvalidPushPullFuse {
                step: step_idx,
                reason: "cannot fuse multiple potentially-failing stages with distinct failure tags",
            });
        }
        accum.active_may_fail = Some(effect);
    } else if op_can_fail {
        if accum.active_may_fail.is_some_and(is_non_default_may_fail) {
            return Err(StreamFuseCheckError::InvalidPushPullFuse {
                step: step_idx,
                reason: "cannot fuse Pure fallible op with non-default MayFailPure stage",
            });
        }
        accum.seen_pure_fallible = true;
    }
    Ok(())
}

fn append_verified_step(
    accum: &mut ChainAccum,
    step: FusedChainStep,
    step_idx: usize,
) -> Result<(), StreamFuseCheckError> {
    if accum.seen_non_pair_injective {
        return Err(StreamFuseCheckError::InvalidPushPullFuse {
            step: step_idx,
            reason: "cannot append stages after non-pair-injective Map (Z-set cancellation risk)",
        });
    }
    if accum.fused_steps.len() >= MAX_FUSED_CHAIN_STEPS {
        return Err(StreamFuseCheckError::InvalidPushPullFuse {
            step: step_idx,
            reason: "flattened fused chain exceeds MAX_FUSED_CHAIN_STEPS",
        });
    }
    match step {
        FusedChainStep::Map { op, effect } => {
            verify_step_effect(accum, effect, op.can_fail_stage(), step_idx)?;
            if !op.is_pair_injective() {
                accum.seen_non_pair_injective = true;
            }
        }
        FusedChainStep::Where { pred, effect } => {
            verify_step_effect(accum, effect, pred.can_fail(), step_idx)?;
        }
    }
    accum.fused_steps.push(step);
    Ok(())
}

fn verify_push_pull_step(
    plan: &StreamPlan,
    uses: &[u32],
    is_output: &[bool],
    claimed: &mut [bool],
    step: &StreamFuseStep,
    step_idx: usize,
) -> Result<VerifiedFusedChain, StreamFuseCheckError> {
    let n = plan.stages.len();
    let StreamFuseStepKind::PushPullFuse {
        stage_ids,
        has_terminal_fold,
    } = &step.kind
    else {
        return Err(StreamFuseCheckError::OutOfOrderPhase { step: step_idx });
    };
    if stage_ids.len() < 2 || stage_ids[0].index() >= n {
        return Err(StreamFuseCheckError::InvalidPushPullFuse {
            step: step_idx,
            reason: "push-pull fusion chain requires >= 2 valid stages",
        });
    }
    let head = &plan.stages[stage_ids[0].index()];
    let chain_input = match head.kind {
        StreamStageKind::Map { input, .. }
        | StreamStageKind::Where { input, .. }
        | StreamStageKind::FusedPushPull {
            input,
            terminal_fold: None,
            ..
        } => input,
        _ => {
            return Err(StreamFuseCheckError::InvalidPushPullFuse {
                step: step_idx,
                reason: "push-pull chain must start with Map, Where, or non-fold FusedPushPull",
            });
        }
    };

    let ctx = ChainVerifyCtx {
        plan,
        uses,
        is_output,
        head,
        has_terminal_fold: *has_terminal_fold,
        step_idx,
    };
    let mut accum = ChainAccum {
        active_may_fail: None,
        seen_pure_fallible: false,
        seen_non_pair_injective: false,
        fused_steps: Vec::with_capacity(stage_ids.len()),
        terminal_fold: None,
    };
    for (pos, &sid) in stage_ids.iter().enumerate() {
        let is_last = pos + 1 == stage_ids.len();
        let expected_in = if pos == 0 {
            chain_input
        } else {
            stage_ids[pos - 1]
        };
        check_chain_stage(&ctx, claimed, sid, pos, expected_in, is_last, &mut accum)?;
        claimed[sid.index()] = true;
    }

    Ok(VerifiedFusedChain {
        target_idx: stage_ids[stage_ids.len() - 1].index(),
        chain_input,
        combined_effect: accum.active_may_fail.unwrap_or(StreamEffect::Pure),
        fused_steps: accum.fused_steps,
        terminal_fold: accum.terminal_fold,
        intermediate_ids: stage_ids[..stage_ids.len() - 1].to_vec(),
    })
}

fn check_chain_stage(
    ctx: &ChainVerifyCtx<'_>,
    claimed: &[bool],
    sid: StreamStageId,
    pos: usize,
    expected_in: StreamStageId,
    is_last: bool,
    accum: &mut ChainAccum,
) -> Result<(), StreamFuseCheckError> {
    let si = sid.index();
    let step_idx = ctx.step_idx;
    if si >= ctx.plan.stages.len() || claimed[si] || (pos > 0 && sid <= expected_in) {
        return Err(StreamFuseCheckError::InvalidPushPullFuse {
            step: step_idx,
            reason: "chain stage id out of bounds, non-ascending, or overlapping",
        });
    }
    let st = &ctx.plan.stages[si];
    if st.region_id != ctx.head.region_id
        || st.scope != ctx.head.scope
        || st.order != ctx.head.order
    {
        return Err(StreamFuseCheckError::InvalidPushPullFuse {
            step: step_idx,
            reason: "fused stages must share region, wave scope, and order tag",
        });
    }
    if st.effect.is_impure() {
        return Err(StreamFuseCheckError::InvalidPushPullFuse {
            step: step_idx,
            reason: "cannot fuse across StreamEffect::Impure port barrier",
        });
    }
    if !is_last && (ctx.uses[si] != 1 || ctx.is_output[si]) {
        return Err(StreamFuseCheckError::InvalidPushPullFuse {
            step: step_idx,
            reason: "intermediate fused stage must be single-use and non-output",
        });
    }
    check_chain_stage_kind(ctx, st, expected_in, is_last, accum)
}

fn check_chain_stage_kind(
    ctx: &ChainVerifyCtx<'_>,
    st: &StreamStage,
    expected_in: StreamStageId,
    is_last: bool,
    accum: &mut ChainAccum,
) -> Result<(), StreamFuseCheckError> {
    let step_idx = ctx.step_idx;
    match &st.kind {
        StreamStageKind::Map { input, op, .. } if *input == expected_in => {
            if is_last && ctx.has_terminal_fold {
                return Err(StreamFuseCheckError::InvalidPushPullFuse {
                    step: step_idx,
                    reason: "witness declared terminal fold but final stage is Map",
                });
            }
            append_verified_step(
                accum,
                FusedChainStep::Map {
                    op: *op,
                    effect: st.effect,
                },
                step_idx,
            )?;
        }
        StreamStageKind::Where { input, pred } if *input == expected_in => {
            if is_last && ctx.has_terminal_fold {
                return Err(StreamFuseCheckError::InvalidPushPullFuse {
                    step: step_idx,
                    reason: "witness declared terminal fold but final stage is Where",
                });
            }
            append_verified_step(
                accum,
                FusedChainStep::Where {
                    pred: *pred,
                    effect: st.effect,
                },
                step_idx,
            )?;
        }
        StreamStageKind::Fold { input, op }
            if is_last && ctx.has_terminal_fold && *input == expected_in =>
        {
            if accum.seen_non_pair_injective {
                return Err(StreamFuseCheckError::InvalidPushPullFuse {
                    step: step_idx,
                    reason: "cannot fold after non-pair-injective Map (Z-set cancellation risk)",
                });
            }
            verify_step_effect(accum, st.effect, op.can_fail(), step_idx)?;
            accum.terminal_fold = Some(FusedTerminalFold {
                op: *op,
                effect: st.effect,
            });
        }
        StreamStageKind::FusedPushPull {
            input,
            steps,
            terminal_fold,
        } if *input == expected_in && !steps.is_empty() => {
            check_fused_subchain(ctx, steps, *terminal_fold, is_last, accum)?;
        }
        _ => {
            return Err(StreamFuseCheckError::InvalidPushPullFuse {
                step: step_idx,
                reason: "stage kind or producer link breaks push-pull chain",
            });
        }
    }
    Ok(())
}

fn check_fused_subchain(
    ctx: &ChainVerifyCtx<'_>,
    steps: &[FusedChainStep],
    terminal_fold: Option<FusedTerminalFold>,
    is_last: bool,
    accum: &mut ChainAccum,
) -> Result<(), StreamFuseCheckError> {
    let step_idx = ctx.step_idx;
    if terminal_fold.is_some() && !is_last {
        return Err(StreamFuseCheckError::InvalidPushPullFuse {
            step: step_idx,
            reason: "fold-terminated FusedPushPull cannot appear before final stage",
        });
    }
    if is_last && (terminal_fold.is_some() != ctx.has_terminal_fold) {
        return Err(StreamFuseCheckError::InvalidPushPullFuse {
            step: step_idx,
            reason: "FusedPushPull terminal_fold disagrees with witness has_terminal_fold",
        });
    }
    for &inner in steps {
        append_verified_step(accum, inner, step_idx)?;
    }
    if let Some(fold) = terminal_fold {
        if accum.seen_non_pair_injective {
            return Err(StreamFuseCheckError::InvalidPushPullFuse {
                step: step_idx,
                reason: "cannot fold after non-pair-injective Map (Z-set cancellation risk)",
            });
        }
        verify_step_effect(accum, fold.effect, fold.op.can_fail(), step_idx)?;
        accum.terminal_fold = Some(fold);
    }
    Ok(())
}

fn compact_eliminated(plan: &StreamPlan, eliminated: &[bool]) -> StreamPlan {
    let n = plan.stages.len();
    let mut new_id = vec![StreamStageId(0); n];
    let mut kept: Vec<StreamStage> = Vec::with_capacity(n);
    for (idx, stage) in plan.stages.iter().enumerate() {
        if eliminated[idx] {
            continue;
        }
        let assigned = StreamStageId(kept.len() as u32);
        new_id[idx] = assigned;
        let mut cloned = stage.clone();
        cloned.id = assigned;
        kept.push(cloned);
    }
    for stage in &mut kept {
        remap_stage_inputs(&mut stage.kind, &new_id);
    }
    let outputs = plan.outputs.iter().map(|o| new_id[o.index()]).collect();
    StreamPlan {
        stages: kept,
        outputs,
    }
}
