//! Independent Phase-3 (`ElideDistinct`) and Phase-4 (`PushPullFuse`) soundness
//! verification and deterministic replay for [`crate::StreamFuseCert`]
//! (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use zed_zir::{
    FusedChainStep, FusedTerminalFold, STREAM_DEFAULT_OVERFLOW_ATOM, StreamEffect, StreamPlan,
    StreamStage, StreamStageId, StreamStageKind, preserves_key_uniqueness, remap_stage_inputs,
    stage_use_counts,
};

use super::replay::compact_with_redirects;
use super::{StreamFuseCheckError, StreamFuseStep, StreamFuseStepKind};

pub(super) fn replay_phase_elide_distinct(
    plan: &StreamPlan,
    steps: &[StreamFuseStep],
    base_idx: usize,
) -> Result<StreamPlan, StreamFuseCheckError> {
    let distinct_flags = compute_independent_distinct_flags(plan);
    let mut redirect: Vec<Option<StreamStageId>> = vec![None; plan.stages.len()];
    for (offset, step) in steps.iter().enumerate() {
        let (d_i, upstream) =
            verify_elide_distinct_step(plan, &distinct_flags, &redirect, step, base_idx + offset)?;
        redirect[d_i] = Some(upstream);
    }
    Ok(compact_with_redirects(plan, &redirect))
}

fn verify_elide_distinct_step(
    plan: &StreamPlan,
    guaranteed_distinct: &[(bool, Option<StreamStageId>)],
    redirect: &[Option<StreamStageId>],
    step: &StreamFuseStep,
    step_idx: usize,
) -> Result<(usize, StreamStageId), StreamFuseCheckError> {
    let n = plan.stages.len();
    let StreamFuseStepKind::ElideDistinct {
        distinct_stage,
        upstream_stage,
        witness_stage,
        witness,
    } = &step.kind
    else {
        return Err(StreamFuseCheckError::OutOfOrderPhase { step: step_idx });
    };
    let d_i = distinct_stage.index();
    let u_i = upstream_stage.index();
    if d_i >= n || u_i >= n || redirect[d_i].is_some() {
        return Err(StreamFuseCheckError::InvalidDistinctElision {
            step: step_idx,
            reason: "distinct or upstream stage id out of bounds or already elided",
        });
    }
    if plan.stages[d_i].effect.is_impure()
        || !matches!(
            plan.stages[d_i].kind,
            StreamStageKind::Distinct { input } if input == *upstream_stage
        )
    {
        return Err(StreamFuseCheckError::InvalidDistinctElision {
            step: step_idx,
            reason: "target stage is impure or not Distinct over upstream_stage",
        });
    }
    let (is_distinct, chain_wit) = guaranteed_distinct[u_i];
    if !is_distinct {
        return Err(StreamFuseCheckError::InvalidDistinctElision {
            step: step_idx,
            reason: "upstream stage is not provably distinct under remap conservation",
        });
    }
    if let Some(w_id) = witness_stage {
        let w_i = w_id.index();
        let valid_map = chain_wit == Some(*w_id)
            && w_i <= u_i
            && !plan.stages[w_i].effect.is_impure()
            && match &plan.stages[w_i].kind {
                StreamStageKind::Map {
                    op,
                    invertibility,
                    witness: stage_wit,
                    ..
                } => {
                    op.is_pair_injective()
                        && preserves_key_uniqueness(*invertibility)
                        && stage_wit.as_ref() == witness.as_ref()
                        && stage_wit
                            .as_ref()
                            .is_some_and(|w| w.is_sound_for_distinct_elision())
                }
                _ => false,
            };
        if !valid_map {
            return Err(StreamFuseCheckError::InvalidDistinctElision {
                step: step_idx,
                reason: "witness_stage is off-chain or lacks a sound pair-injective witness",
            });
        }
    } else if witness.is_some() {
        return Err(StreamFuseCheckError::InvalidDistinctElision {
            step: step_idx,
            reason: "witness provided without witness_stage",
        });
    }
    Ok((d_i, *upstream_stage))
}

fn compute_independent_distinct_flags(plan: &StreamPlan) -> Vec<(bool, Option<StreamStageId>)> {
    let mut distinct = vec![(false, None); plan.stages.len()];
    for (idx, stage) in plan.stages.iter().enumerate() {
        distinct[idx] = match &stage.kind {
            StreamStageKind::Source {
                initially_distinct, ..
            } => (*initially_distinct, None),
            StreamStageKind::Distinct { .. } => (true, None),
            StreamStageKind::Where { input, .. } | StreamStageKind::Delay { input, .. } => {
                if !stage.effect.is_impure() && input.index() < idx {
                    distinct[input.index()]
                } else {
                    (false, None)
                }
            }
            StreamStageKind::Map {
                input,
                op,
                invertibility,
                witness,
            } => {
                if distinct[input.index()].0
                    && !stage.effect.is_impure()
                    && op.is_pair_injective()
                    && preserves_key_uniqueness(*invertibility)
                    && witness
                        .as_ref()
                        .is_some_and(|w| w.is_sound_for_distinct_elision())
                {
                    (true, Some(stage.id))
                } else {
                    (false, None)
                }
            }
            StreamStageKind::StreamSemijoin { .. }
            | StreamStageKind::FlatMap { .. }
            | StreamStageKind::Integrate { .. }
            | StreamStageKind::Differentiate { .. }
            | StreamStageKind::Arrangement { .. }
            | StreamStageKind::StreamJoin { .. }
            | StreamStageKind::TumblingWindow { .. }
            | StreamStageKind::Fold { .. }
            | StreamStageKind::FusedPushPull { .. }
            | StreamStageKind::EnterScope { .. }
            | StreamStageKind::LeaveScope { .. }
            | StreamStageKind::NestedFixFeedback { .. } => (false, None),
        };
    }
    distinct
}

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

fn stage_op_can_fail(kind: &StreamStageKind) -> bool {
    match kind {
        StreamStageKind::Map { op, .. } => op.can_fail_stage(),
        StreamStageKind::Where { pred, .. } => pred.can_fail(),
        StreamStageKind::Fold { op, .. } => op.can_fail(),
        _ => false,
    }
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
        StreamStageKind::Map { input, .. } | StreamStageKind::Where { input, .. } => input,
        _ => {
            return Err(StreamFuseCheckError::InvalidPushPullFuse {
                step: step_idx,
                reason: "push-pull chain must start with a Map or Where stage",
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
    if accum.seen_non_pair_injective {
        return Err(StreamFuseCheckError::InvalidPushPullFuse {
            step: step_idx,
            reason: "cannot append stages after non-pair-injective Map (Z-set cancellation risk)",
        });
    }
    let op_can_fail = stage_op_can_fail(&st.kind);
    if st.effect.may_fail() {
        if accum.active_may_fail.is_some()
            || (is_non_default_may_fail(st.effect) && accum.seen_pure_fallible)
        {
            return Err(StreamFuseCheckError::InvalidPushPullFuse {
                step: step_idx,
                reason: "cannot fuse multiple potentially-failing stages with distinct failure tags",
            });
        }
        accum.active_may_fail = Some(st.effect);
    } else if op_can_fail {
        if accum.active_may_fail.is_some_and(is_non_default_may_fail) {
            return Err(StreamFuseCheckError::InvalidPushPullFuse {
                step: step_idx,
                reason: "cannot fuse Pure fallible op with non-default MayFailPure stage",
            });
        }
        accum.seen_pure_fallible = true;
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
            if !op.is_pair_injective() {
                accum.seen_non_pair_injective = true;
            }
            accum.fused_steps.push(FusedChainStep::Map {
                op: *op,
                effect: st.effect,
            });
        }
        StreamStageKind::Where { input, pred } if *input == expected_in => {
            if is_last && ctx.has_terminal_fold {
                return Err(StreamFuseCheckError::InvalidPushPullFuse {
                    step: step_idx,
                    reason: "witness declared terminal fold but final stage is Where",
                });
            }
            accum.fused_steps.push(FusedChainStep::Where {
                pred: *pred,
                effect: st.effect,
            });
        }
        StreamStageKind::Fold { input, op }
            if is_last && ctx.has_terminal_fold && *input == expected_in =>
        {
            accum.terminal_fold = Some(FusedTerminalFold {
                op: *op,
                effect: st.effect,
            });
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
