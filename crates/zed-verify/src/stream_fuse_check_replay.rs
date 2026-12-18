//! Independent `O(V + E)` soundness verifier and deterministic plan replayer
//! for [`StreamFuseCert`] (`R5-02a/stream-fuse`).
//!
//! Independently re-derives α-invariant arrangement keys, consumer reference
//! counts, distinctness conservation proofs, and effect/failure-order barriers
//! directly from `before`, replays all certified steps across the 4 monotonic
//! phases (`ShareArrangement -> OneSidedJoin -> ElideDistinct -> PushPullFuse`),
//! and requires the replayed plan digest to match `after` bit-for-bit.

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_zir::{
    KeyExtractorOp, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
    compute_arrangement_key, compute_stage_alpha_digests, compute_stream_plan_digest,
    remap_stage_inputs, stage_use_counts, validate_stream_plan,
};

use crate::Grade;

use super::codec::{compute_stream_fuse_cert_digest, compute_stream_fuse_step_digest};
use super::fuse_replay::replay_phase_elide_distinct;
use super::push_pull_replay::replay_phase_push_pull;
use super::{
    StreamFuseAuditReport, StreamFuseCert, StreamFuseCheckError, StreamFuseStep, StreamFuseStepKind,
};

/// Independently verifies `cert` connecting `before` to `after` in `O(V + E + |steps|)`.
///
/// # Errors
/// Returns [`StreamFuseCheckError`] on any structural invalidity, digest/chain
/// tampering, phase-ordering violation, unsound optimization step, or replay
/// mismatch.
pub fn verify_stream_fuse_cert(
    before: &StreamPlan,
    after: &StreamPlan,
    cert: &StreamFuseCert,
) -> Result<StreamFuseAuditReport, StreamFuseCheckError> {
    validate_stream_plan(before)?;
    validate_stream_plan(after)?;

    if compute_stream_fuse_cert_digest(cert) != cert.cert_digest {
        return Err(StreamFuseCheckError::CertDigestMismatch);
    }
    let before_digest = compute_stream_plan_digest(before);
    if cert.before_digest != before_digest {
        return Err(StreamFuseCheckError::BeforeDigestMismatch);
    }
    let after_digest = compute_stream_plan_digest(after);
    if cert.after_digest != after_digest {
        return Err(StreamFuseCheckError::AfterDigestMismatch);
    }

    verify_step_chain_and_phases(before_digest, cert)?;

    let mut cur = before.clone();
    let mut cursor = 0usize;

    let cse_end = phase_slice_end(&cert.steps, cursor, 0);
    if cse_end > cursor {
        cur = replay_phase_cse(&cur, &cert.steps[cursor..cse_end], cursor)?;
    }
    let arrangements_shared = cse_end - cursor;
    cursor = cse_end;

    let join_end = phase_slice_end(&cert.steps, cursor, 1);
    if join_end > cursor {
        cur = replay_phase_one_sided(&cur, &cert.steps[cursor..join_end], cursor)?;
    }
    let one_sided_joins = join_end - cursor;
    cursor = join_end;

    let dist_end = phase_slice_end(&cert.steps, cursor, 2);
    if dist_end > cursor {
        cur = replay_phase_elide_distinct(&cur, &cert.steps[cursor..dist_end], cursor)?;
    }
    let distincts_elided = dist_end - cursor;
    cursor = dist_end;

    let fuse_end = phase_slice_end(&cert.steps, cursor, 3);
    if fuse_end > cursor {
        cur = replay_phase_push_pull(&cur, &cert.steps[cursor..fuse_end], cursor)?;
    }
    let chains_fused = fuse_end - cursor;

    if compute_stream_plan_digest(&cur) != after_digest {
        return Err(StreamFuseCheckError::ReplayDigestMismatch);
    }
    Ok(StreamFuseAuditReport {
        grade: Grade::Proved,
        arrangements_shared,
        one_sided_joins,
        distincts_elided,
        chains_fused,
    })
}

fn verify_step_chain_and_phases(
    before_digest: Digest,
    cert: &StreamFuseCert,
) -> Result<(), StreamFuseCheckError> {
    let mut running = before_digest;
    let mut prev_phase = 0u8;
    for (idx, step) in cert.steps.iter().enumerate() {
        let phase = step.kind.phase_order();
        if phase < prev_phase {
            return Err(StreamFuseCheckError::OutOfOrderPhase { step: idx });
        }
        prev_phase = phase;
        if step.before_chain_digest != running {
            return Err(StreamFuseCheckError::BrokenStepChain { step: idx });
        }
        let expected_after = compute_stream_fuse_step_digest(running, &step.kind);
        if step.after_chain_digest != expected_after {
            return Err(StreamFuseCheckError::BrokenStepChain { step: idx });
        }
        running = expected_after;
    }
    if cert.final_chain_digest != running {
        return Err(StreamFuseCheckError::BrokenStepChain {
            step: cert.steps.len(),
        });
    }
    Ok(())
}

fn phase_slice_end(steps: &[StreamFuseStep], start: usize, phase: u8) -> usize {
    let mut end = start;
    while end < steps.len() && steps[end].kind.phase_order() == phase {
        end += 1;
    }
    end
}

fn replay_phase_cse(
    plan: &StreamPlan,
    steps: &[StreamFuseStep],
    base_idx: usize,
) -> Result<StreamPlan, StreamFuseCheckError> {
    let alpha_digests = compute_stage_alpha_digests(plan);
    let mut redirect: Vec<Option<StreamStageId>> = vec![None; plan.stages.len()];
    for (offset, step) in steps.iter().enumerate() {
        let (dup_i, canon) =
            verify_cse_step(plan, &alpha_digests, &redirect, step, base_idx + offset)?;
        redirect[dup_i] = Some(canon);
    }
    Ok(compact_with_redirects(plan, &redirect))
}

type ArrFields = (
    StreamStageId,
    KeyExtractorOp,
    zed_zir::OrderTag,
    zed_zir::WaveScopeDepth,
);

fn extract_arrangement_info(stage: &StreamStage) -> Option<ArrFields> {
    match stage.kind {
        StreamStageKind::Arrangement {
            input,
            key_extractor,
            order,
            scope,
        } => Some((input, key_extractor, order, scope)),
        _ => None,
    }
}

fn verify_cse_step(
    plan: &StreamPlan,
    alpha_digests: &[Digest],
    redirect: &[Option<StreamStageId>],
    step: &StreamFuseStep,
    step_idx: usize,
) -> Result<(usize, StreamStageId), StreamFuseCheckError> {
    let n = plan.stages.len();
    let StreamFuseStepKind::ShareArrangement {
        duplicate_stage,
        canonical_stage,
        arrangement_key,
        region_id,
        scope,
        order,
    } = &step.kind
    else {
        return Err(StreamFuseCheckError::OutOfOrderPhase { step: step_idx });
    };
    let (dup_i, can_i) = (duplicate_stage.index(), canonical_stage.index());
    if dup_i >= n
        || can_i >= n
        || can_i >= dup_i
        || redirect[dup_i].is_some()
        || redirect[can_i].is_some()
    {
        return Err(StreamFuseCheckError::InvalidArrangementShare {
            step: step_idx,
            reason: "invalid arrangement ids or duplicate/chained redirect",
        });
    }
    let (dup_s, can_s) = (&plan.stages[dup_i], &plan.stages[can_i]);
    let (Some((dup_in, dup_ke, dup_ord, dup_sc)), Some((can_in, can_ke, can_ord, can_sc))) = (
        extract_arrangement_info(dup_s),
        extract_arrangement_info(can_s),
    ) else {
        return Err(StreamFuseCheckError::InvalidArrangementShare {
            step: step_idx,
            reason: "both stages in ShareArrangement must be Arrangement nodes",
        });
    };
    if dup_s.effect.is_impure()
        || can_s.effect.is_impure()
        || dup_s.effect != can_s.effect
        || dup_s.region_id != *region_id
        || can_s.region_id != *region_id
        || dup_sc != *scope
        || can_sc != *scope
        || dup_ord != *order
        || can_ord != *order
        || dup_ke != can_ke
    {
        return Err(StreamFuseCheckError::InvalidArrangementShare {
            step: step_idx,
            reason: "arrangement effect, region, wave scope, order tag, or key extractor mismatch",
        });
    }
    let expected_key = compute_arrangement_key(
        *region_id,
        *scope,
        *order,
        dup_s.effect,
        dup_ke,
        alpha_digests[dup_in.index()],
    );
    if alpha_digests[dup_in.index()] != alpha_digests[can_in.index()]
        || expected_key != *arrangement_key
    {
        return Err(StreamFuseCheckError::InvalidArrangementShare {
            step: step_idx,
            reason: "arrangement α-invariant key mismatch",
        });
    }
    Ok((dup_i, *canonical_stage))
}

struct OneSidedCtx<'a> {
    plan: &'a StreamPlan,
    uses: &'a [u32],
    is_output: &'a [bool],
    redirect: &'a [Option<StreamStageId>],
}

fn replay_phase_one_sided(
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
    let mut redirect: Vec<Option<StreamStageId>> = vec![None; n];
    let mut touched_join = vec![false; n];

    for (offset, step) in steps.iter().enumerate() {
        let ctx = OneSidedCtx {
            plan,
            uses: &uses,
            is_output: &is_output,
            redirect: &redirect,
        };
        let (j_i, opt_elim) = verify_one_sided_step(&ctx, &touched_join, step, base_idx + offset)?;
        if let Some((a_i, eph)) = opt_elim {
            redirect[a_i] = Some(eph);
        }
        match &mut updated.stages[j_i].kind {
            StreamStageKind::StreamJoin {
                one_sided_left_ephemeral,
                ..
            }
            | StreamStageKind::StreamSemijoin {
                one_sided_left_ephemeral,
                ..
            } => *one_sided_left_ephemeral = true,
            _ => {}
        }
        touched_join[j_i] = true;
    }
    Ok(compact_with_redirects(&updated, &redirect))
}

fn verify_one_sided_step(
    ctx: &OneSidedCtx<'_>,
    touched_join: &[bool],
    step: &StreamFuseStep,
    step_idx: usize,
) -> Result<(usize, Option<(usize, StreamStageId)>), StreamFuseCheckError> {
    let n = ctx.plan.stages.len();
    let StreamFuseStepKind::OneSidedJoin {
        join_stage,
        is_semijoin,
        ephemeral_stream,
        indexed_arrangement,
        eliminated_arrangement,
    } = &step.kind
    else {
        return Err(StreamFuseCheckError::OutOfOrderPhase { step: step_idx });
    };
    let (j_i, r_i, e_i) = (
        join_stage.index(),
        indexed_arrangement.index(),
        ephemeral_stream.index(),
    );
    if j_i >= n || r_i >= n || e_i >= n || touched_join[j_i] {
        return Err(StreamFuseCheckError::InvalidOneSidedJoin {
            step: step_idx,
            reason: "join or operand stage out of bounds or already rewritten",
        });
    }
    if !matches!(
        ctx.plan.stages[r_i].kind,
        StreamStageKind::Arrangement { .. }
    ) {
        return Err(StreamFuseCheckError::InvalidOneSidedJoin {
            step: step_idx,
            reason: "right operand must be an indexed Arrangement",
        });
    }
    let (left_id, right_id, already_one_sided) = match ctx.plan.stages[j_i].kind {
        StreamStageKind::StreamJoin {
            left,
            right,
            one_sided_left_ephemeral,
        } if !*is_semijoin => (left, right, one_sided_left_ephemeral),
        StreamStageKind::StreamSemijoin {
            left,
            right,
            one_sided_left_ephemeral,
        } if *is_semijoin => (left, right, one_sided_left_ephemeral),
        _ => {
            return Err(StreamFuseCheckError::InvalidOneSidedJoin {
                step: step_idx,
                reason: "target stage kind does not match OneSidedJoin witness",
            });
        }
    };
    if already_one_sided || right_id != *indexed_arrangement {
        return Err(StreamFuseCheckError::InvalidOneSidedJoin {
            step: step_idx,
            reason: "join already one-sided or right arrangement id mismatch",
        });
    }
    let elim = verify_one_sided_left(
        ctx,
        j_i,
        (left_id, right_id),
        *ephemeral_stream,
        *eliminated_arrangement,
        step_idx,
    )?;
    Ok((j_i, elim))
}

fn is_stateful_stage_kind(kind: &StreamStageKind) -> bool {
    matches!(
        kind,
        StreamStageKind::Arrangement { .. }
            | StreamStageKind::Integrate { .. }
            | StreamStageKind::Delay { .. }
            | StreamStageKind::EnterScope { .. }
            | StreamStageKind::LeaveScope { .. }
            | StreamStageKind::NestedFixFeedback { .. }
    )
}

fn verify_one_sided_left(
    ctx: &OneSidedCtx<'_>,
    j_i: usize,
    operands: (StreamStageId, StreamStageId),
    ephemeral_stream: StreamStageId,
    eliminated_arrangement: Option<StreamStageId>,
    step_idx: usize,
) -> Result<Option<(usize, StreamStageId)>, StreamFuseCheckError> {
    let (left_id, right_id) = operands;
    let n = ctx.plan.stages.len();
    let join_s = &ctx.plan.stages[j_i];
    let eph_s = &ctx.plan.stages[ephemeral_stream.index()];
    if let Some(arr_id) = eliminated_arrangement {
        let a_i = arr_id.index();
        let arr_ok = a_i < n
            && arr_id == left_id
            && arr_id != right_id
            && ctx.uses[a_i] == 1
            && !ctx.is_output[a_i]
            && ctx.redirect[a_i].is_none()
            && !is_stateful_stage_kind(&eph_s.kind)
            && {
                let arr_s = &ctx.plan.stages[a_i];
                arr_s.region_id == join_s.region_id
                    && arr_s.scope == join_s.scope
                    && arr_s.order == join_s.order
                    && !arr_s.effect.is_impure()
                    && matches!(
                        arr_s.kind,
                        StreamStageKind::Arrangement {
                            input,
                            key_extractor: KeyExtractorOp::IdentityKey,
                            ..
                        } if input == ephemeral_stream
                    )
            };
        if !arr_ok {
            return Err(StreamFuseCheckError::InvalidOneSidedJoin {
                step: step_idx,
                reason: "eliminated left arrangement must be non-impure single-use IdentityKey \
                    in same region/scope/order over non-stateful stream",
            });
        }
        return Ok(Some((a_i, ephemeral_stream)));
    }
    let e_i = ephemeral_stream.index();
    let direct_ok = left_id == ephemeral_stream
        && ctx.uses[e_i] == 1
        && !ctx.is_output[e_i]
        && eph_s.region_id == join_s.region_id
        && eph_s.scope == join_s.scope
        && !is_stateful_stage_kind(&eph_s.kind);
    if !direct_ok {
        return Err(StreamFuseCheckError::InvalidOneSidedJoin {
            step: step_idx,
            reason: "direct ephemeral left stream must be single-use, same region/scope, and non-stateful",
        });
    }
    Ok(None)
}

pub(super) fn compact_with_redirects(
    plan: &StreamPlan,
    redirect: &[Option<StreamStageId>],
) -> StreamPlan {
    let n = plan.stages.len();
    let mut resolved = Vec::with_capacity(n);
    for (idx, red) in redirect.iter().enumerate() {
        let target = match red {
            Some(prev) => resolved[prev.index()],
            None => StreamStageId(idx as u32),
        };
        resolved.push(target);
    }
    let mut new_id = vec![StreamStageId(0); n];
    let mut kept: Vec<StreamStage> = Vec::with_capacity(n);
    for (idx, stage) in plan.stages.iter().enumerate() {
        if redirect[idx].is_some() {
            new_id[idx] = new_id[resolved[idx].index()];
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
