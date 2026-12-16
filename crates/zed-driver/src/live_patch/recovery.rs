//! Deterministic 4-tier stack wind-back / wind-forward recovery ladder
//! (`design/05-08 §4.3`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::Digest;
use zed_rt::{OwnedWord, RtHeap};

use crate::live_patch::code_table::LiveCodeTable;
use crate::live_patch::reconcile::release_word;
use crate::live_patch::stack_osr::{
    LiveFrame, LiveStackSnapshot, LocalBinding, OsrLocalSpec, OsrTargetSpec, PortReplayEntry,
    PreservedIdempotentWrites, WaveCheckpoint, find_outermost_overlap,
};
use crate::live_patch::types::{
    Epoch, FieldTypeTag, FnSlotId, IrreversibleEffectPolicy, LivePatchError, LivePatchReport,
    RecoveryTier, SandboxedReplayHost,
};

/// Optional callback driving deterministic wind-forward port replay (`design/05-08 §4.3`).
pub type WindForwardFn<'a> =
    &'a dyn Fn(FnSlotId, &[PortReplayEntry]) -> Result<usize, LivePatchError>;

/// Optional callback evaluating a newly introduced pure OSR local initializer.
pub type OsrInitFn<'a> =
    &'a dyn Fn(FnSlotId, &str, i64, &mut RtHeap) -> Result<OwnedWord, LivePatchError>;

/// Bundled read-only recovery inputs for [`recover_paused_stack`].
pub struct RecoveryContext<'a> {
    /// Function slots changed or removed by this patch.
    pub changed_slots: &'a BTreeSet<FnSlotId>,
    /// Stale closure IDs invalidated by this patch.
    pub stale_closures: &'a BTreeSet<u64>,
    /// Incompatible structural schema IDs detected during reconciliation.
    pub incompatible_schemas: &'a BTreeSet<u64>,
    /// Static Tier-1 OSR proofs keyed by function slot.
    pub osr_targets: &'a BTreeMap<FnSlotId, OsrTargetSpec>,
    /// Idempotent `(port_op, arg_digest)` writes preserved in the patched version (`design/05-09 §4(3)`).
    pub preserved_idempotent_writes: &'a PreservedIdempotentWrites,
    /// Deterministic port read log for Tier-2 / Policy B wind-forward replay.
    pub replay_log: &'a [PortReplayEntry],
    /// Policy governing Tier-3 frames with non-idempotent or deleted external writes.
    pub policy: IrreversibleEffectPolicy,
    /// Optional wave checkpoint for Tier-3 Policy B sandboxed replay.
    pub wave_checkpoint: Option<&'a WaveCheckpoint>,
    /// Sandbox witness authorizing Tier-3 Policy B wave-checkpoint replay (`None` defers fail-closed).
    pub policy_b_sandbox: Option<&'a SandboxedReplayHost>,
    /// Optional wind-forward executor replaying recorded port reads for Tier 2 / Policy B.
    pub wind_forward: Option<WindForwardFn<'a>>,
    /// Optional initializer computing `OsrLocalSpec::NewPure` locals for Tier 1 OSR.
    pub osr_init: Option<OsrInitFn<'a>>,
}

/// Executes Phase 3 deterministic 4-tier stack recovery over `stack` (`design/05-08 §4.3`, `design/05-09 §4(3)`).
pub fn recover_paused_stack(
    heap: &mut RtHeap,
    code: &mut LiveCodeTable,
    stack: &mut LiveStackSnapshot,
    ctx: &RecoveryContext<'_>,
    report: &mut LivePatchReport,
) -> Result<RecoveryTier, LivePatchError> {
    let Some(k_star) = find_outermost_overlap(
        stack,
        ctx.changed_slots,
        ctx.stale_closures,
        ctx.incompatible_schemas,
    ) else {
        report.selected_tier = RecoveryTier::Tier0ZeroRewind;
        return Ok(RecoveryTier::Tier0ZeroRewind);
    };

    if let Some(targets) = collect_tier1_osr_targets(
        code,
        &stack.frames[k_star..],
        ctx.osr_targets,
        ctx.stale_closures,
        ctx.incompatible_schemas,
        ctx.osr_init.is_some(),
    ) {
        apply_tier1_osr(
            heap,
            &mut stack.frames[k_star..],
            &targets,
            ctx.osr_init,
            report,
        )?;
        report.selected_tier = RecoveryTier::Tier1StructuralOsr;
        return Ok(RecoveryTier::Tier1StructuralOsr);
    }

    if let Some((promoted, root_alpha, root_epoch)) = classify_tier2_eligibility(
        code,
        &stack.frames[k_star..],
        stack.port_log_cursor,
        ctx.replay_log.len(),
        ctx.preserved_idempotent_writes,
        ctx.wind_forward.is_some(),
    ) {
        report.idempotent_tier2_promotions += promoted;
        apply_tier2_rewind_replay(
            heap,
            stack,
            k_star,
            (root_alpha, root_epoch),
            ctx.replay_log,
            ctx.wind_forward,
            report,
        )?;
        report.selected_tier = RecoveryTier::Tier2PureRewindReplay;
        return Ok(RecoveryTier::Tier2PureRewindReplay);
    }

    match ctx.policy {
        IrreversibleEffectPolicy::DeferToSafepointBoundary => {
            apply_tier3_policy_a_defer(code, stack, k_star, report);
            report.selected_tier = RecoveryTier::Tier3DeferToBoundary;
            Ok(RecoveryTier::Tier3DeferToBoundary)
        }
        IrreversibleEffectPolicy::ReplayFromWaveCheckpoint => {
            if ctx.policy_b_sandbox.is_none() {
                apply_tier3_policy_a_defer(code, stack, k_star, report);
                report.selected_tier = RecoveryTier::Tier3DeferToBoundary;
                return Ok(RecoveryTier::Tier3DeferToBoundary);
            }
            apply_tier3_policy_b_checkpoint(heap, code, stack, k_star, ctx, report)?;
            report.selected_tier = RecoveryTier::Tier3WaveCheckpoint;
            Ok(RecoveryTier::Tier3WaveCheckpoint)
        }
    }
}

fn classify_tier2_eligibility(
    code: &LiveCodeTable,
    suffix: &[LiveFrame],
    stack_cursor: usize,
    replay_len: usize,
    preserved_idempotent_writes: &PreservedIdempotentWrites,
    has_wind_forward: bool,
) -> Option<(usize, Digest, Epoch)> {
    let root_frame = suffix.first()?;
    let root_slot = code.resolve_callable(root_frame.fn_slot).ok()?;
    if stack_cursor > replay_len || root_frame.port_log_cursor > stack_cursor {
        return None;
    }
    if stack_cursor > root_frame.port_log_cursor && !has_wind_forward {
        return None;
    }
    let mut promoted = 0usize;
    for frame in suffix {
        if frame.has_committed_external_write {
            return None;
        }
        if frame.committed_external_writes.is_empty() {
            continue;
        }
        let root_preserved = preserved_idempotent_writes.get(&root_frame.fn_slot)?;
        for rec in &frame.committed_external_writes {
            if !rec.idempotent_write
                || !root_preserved.contains(&(rec.port_op.clone(), rec.arg_digest))
            {
                return None;
            }
        }
        promoted += 1;
    }
    Some((promoted, root_slot.alpha_hash, root_slot.epoch))
}

fn collect_tier1_osr_targets<'a>(
    code: &LiveCodeTable,
    suffix: &[LiveFrame],
    osr_targets: &'a BTreeMap<FnSlotId, OsrTargetSpec>,
    stale_closures: &BTreeSet<u64>,
    incompatible_schemas: &BTreeSet<u64>,
    has_osr_init: bool,
) -> Option<Vec<(&'a OsrTargetSpec, Digest, Epoch)>> {
    let mut matched = Vec::with_capacity(suffix.len());
    for frame in suffix {
        if !frame.active_closures.is_disjoint(stale_closures)
            || !frame.incompatible_schemas.is_disjoint(incompatible_schemas)
        {
            return None;
        }
        let slot_ref = code.resolve_callable(frame.fn_slot).ok()?;
        let target = osr_targets.get(&frame.fn_slot)?;
        if frame.region_skeleton_hash != target.region_skeleton_hash
            || frame.prefix_effects_hash != target.prefix_effects_hash
            || frame.must_consume_handles != target.expected_handles
        {
            return None;
        }
        for (name, spec) in &target.required_locals {
            match spec {
                OsrLocalSpec::Surviving { ty, slice_hash } => {
                    let existing = frame.live_locals.get(name)?;
                    if !existing.ty.is_subtype_of(ty) || existing.slice_hash != *slice_hash {
                        return None;
                    }
                }
                OsrLocalSpec::NewPure { ty, .. } => {
                    if !has_osr_init || !FieldTypeTag::Int.is_subtype_of(ty) {
                        return None;
                    }
                }
            }
        }
        matched.push((target, slot_ref.alpha_hash, slot_ref.epoch));
    }
    Some(matched)
}

fn eval_tier1_osr_inits(
    heap: &mut RtHeap,
    suffix: &[LiveFrame],
    targets: &[(&OsrTargetSpec, Digest, Epoch)],
    osr_init: Option<OsrInitFn<'_>>,
) -> Result<Vec<BTreeMap<String, OwnedWord>>, LivePatchError> {
    let mut all_inits: Vec<BTreeMap<String, OwnedWord>> = Vec::with_capacity(suffix.len());
    for (frame, &(target, _, _)) in suffix.iter().zip(targets.iter()) {
        let mut init_values = BTreeMap::new();
        for (name, spec) in &target.required_locals {
            if let OsrLocalSpec::NewPure { init_val, .. } = spec {
                let Some(cb) = osr_init else {
                    return Err(LivePatchError::IntegrityViolation {
                        reason: format!("missing osr_init callback for NewPure local `{name}`"),
                    });
                };
                match cb(frame.fn_slot, name, *init_val, heap) {
                    Ok(w) => {
                        init_values.insert(name.clone(), w);
                    }
                    Err(e) => {
                        for (_, w) in all_inits.into_iter().flatten().chain(init_values) {
                            let _ = release_word(heap, w);
                        }
                        return Err(e);
                    }
                }
            }
        }
        all_inits.push(init_values);
    }
    Ok(all_inits)
}

fn apply_tier1_osr(
    heap: &mut RtHeap,
    suffix: &mut [LiveFrame],
    targets: &[(&OsrTargetSpec, Digest, Epoch)],
    osr_init: Option<OsrInitFn<'_>>,
    report: &mut LivePatchReport,
) -> Result<(), LivePatchError> {
    let all_inits = eval_tier1_osr_inits(heap, suffix, targets, osr_init)?;
    for ((frame, &(target, next_alpha, next_epoch)), mut init_values) in
        suffix.iter_mut().zip(targets.iter()).zip(all_inits)
    {
        let mut old_locals = std::mem::take(&mut frame.live_locals);
        let mut next_locals = BTreeMap::new();
        for (name, spec) in &target.required_locals {
            match spec {
                OsrLocalSpec::Surviving { ty, slice_hash } => {
                    if let Some(existing) = old_locals.remove(name) {
                        next_locals.insert(
                            name.clone(),
                            LocalBinding {
                                ty: ty.clone(),
                                slice_hash: *slice_hash,
                                value: existing.value,
                            },
                        );
                    }
                }
                OsrLocalSpec::NewPure { ty, slice_hash, .. } => {
                    if let Some(val) = init_values.remove(name) {
                        next_locals.insert(
                            name.clone(),
                            LocalBinding {
                                ty: ty.clone(),
                                slice_hash: *slice_hash,
                                value: val,
                            },
                        );
                    }
                }
            }
        }
        frame.live_locals = next_locals;
        frame.zir_pc = target.new_pc;
        frame.fn_alpha_hash = next_alpha;
        frame.pinned_epoch = next_epoch;
        for (_, dropped) in old_locals {
            release_word(heap, dropped.value)?;
            report.values_dropped_perceus += 1;
        }
        report.osr_migrated_frames += 1;
    }
    Ok(())
}

fn apply_tier2_rewind_replay(
    heap: &mut RtHeap,
    stack: &mut LiveStackSnapshot,
    k_star: usize,
    root_target: (Digest, Epoch),
    replay_log: &[PortReplayEntry],
    wind_forward: Option<WindForwardFn<'_>>,
    report: &mut LivePatchReport,
) -> Result<(), LivePatchError> {
    let rewind_cursor = stack.frames[k_star].port_log_cursor;
    let prior_cursor = stack.port_log_cursor;
    let fn_slot = stack.frames[k_star].fn_slot;
    let served = run_wind_forward(
        fn_slot,
        rewind_cursor,
        prior_cursor,
        replay_log,
        wind_forward,
    )?;

    let tail: Vec<LiveFrame> = stack.frames.drain((k_star + 1)..).collect();
    for mut popped in tail.into_iter().rev() {
        if popped.has_uncommitted_txn {
            stack.rolled_back_txns += 1;
        }
        report.values_dropped_perceus += popped.release_all_words(heap)?;
        report.retained_handles_released += popped.must_consume_handles.len();
        report.frames_unwound += 1;
    }
    let entry_frame = &mut stack.frames[k_star];
    if entry_frame.has_uncommitted_txn {
        entry_frame.has_uncommitted_txn = false;
        stack.rolled_back_txns += 1;
    }
    report.values_dropped_perceus += entry_frame.release_locals_only(heap)?;
    report.retained_handles_released += entry_frame.must_consume_handles.len();
    entry_frame.must_consume_handles.clear();
    entry_frame.active_closures.clear();
    entry_frame.incompatible_schemas.clear();
    entry_frame.has_committed_external_write = false;
    entry_frame.committed_external_writes.clear();
    entry_frame.zir_pc = 0;
    entry_frame.fn_alpha_hash = root_target.0;
    entry_frame.pinned_epoch = root_target.1;
    stack.port_log_cursor = rewind_cursor.saturating_add(served);
    report.frames_unwound += 1;
    report.port_replays_served += served;
    Ok(())
}

fn apply_tier3_policy_a_defer(
    code: &mut LiveCodeTable,
    stack: &mut LiveStackSnapshot,
    k_star: usize,
    report: &mut LivePatchReport,
) {
    for frame in &stack.frames[k_star..] {
        code.pin_epoch(frame.pinned_epoch);
        stack
            .deferred_epochs
            .push((frame.fn_slot, frame.pinned_epoch));
    }
    report.duplicated_external_writes = count_unsandboxed_replayed_writes(&[], None);
}

fn validate_policy_b_checkpoint<'a>(
    stack: &LiveStackSnapshot,
    k_star: usize,
    ctx: &'a RecoveryContext<'_>,
) -> Result<&'a WaveCheckpoint, LivePatchError> {
    let target_wave = stack.frames[k_star].wave_epoch;
    let Some(cp) = ctx.wave_checkpoint.filter(|c| c.wave_epoch == target_wave) else {
        return Err(LivePatchError::NoWaveCheckpoint {
            wave_epoch: target_wave,
        });
    };
    if stack.port_log_cursor > ctx.replay_log.len() {
        return Err(LivePatchError::IntegrityViolation {
            reason: format!(
                "port_log_cursor {} exceeds replay_log length {}",
                stack.port_log_cursor,
                ctx.replay_log.len()
            ),
        });
    }
    if cp.port_log_cursor > stack.port_log_cursor {
        return Err(LivePatchError::IntegrityViolation {
            reason: format!(
                "checkpoint port_log_cursor {} exceeds stack cursor {}",
                cp.port_log_cursor, stack.port_log_cursor
            ),
        });
    }
    let committed = count_committed_external_writes(&stack.frames[k_star..]);
    if committed < cp.prior_committed_outputs {
        return Err(LivePatchError::IntegrityViolation {
            reason: format!(
                "committed external outputs {committed} below checkpoint prior_committed_outputs {}",
                cp.prior_committed_outputs
            ),
        });
    }
    Ok(cp)
}

fn apply_tier3_policy_b_checkpoint(
    heap: &mut RtHeap,
    code: &LiveCodeTable,
    stack: &mut LiveStackSnapshot,
    k_star: usize,
    ctx: &RecoveryContext<'_>,
    report: &mut LivePatchReport,
) -> Result<(), LivePatchError> {
    let slot_ref = code.resolve_callable(stack.frames[k_star].fn_slot)?;
    let (next_alpha, next_epoch) = (slot_ref.alpha_hash, slot_ref.epoch);
    let cp = validate_policy_b_checkpoint(stack, k_star, ctx)?;
    let duplicated =
        count_unsandboxed_replayed_writes(&stack.frames[k_star..], ctx.policy_b_sandbox);
    let fn_slot = stack.frames[k_star].fn_slot;
    let served = run_wind_forward(
        fn_slot,
        cp.port_log_cursor,
        stack.port_log_cursor,
        ctx.replay_log,
        ctx.wind_forward,
    )?;

    let tail: Vec<LiveFrame> = stack.frames.drain((k_star + 1)..).collect();
    for mut popped in tail.into_iter().rev() {
        if popped.has_uncommitted_txn {
            stack.rolled_back_txns += 1;
        }
        report.values_dropped_perceus += popped.release_all_words(heap)?;
        report.retained_handles_released += popped.must_consume_handles.len();
        report.frames_unwound += 1;
    }
    let entry_frame = &mut stack.frames[k_star];
    if entry_frame.has_uncommitted_txn {
        entry_frame.has_uncommitted_txn = false;
        stack.rolled_back_txns += 1;
    }
    report.values_dropped_perceus += entry_frame.release_locals_only(heap)?;
    report.retained_handles_released += entry_frame.must_consume_handles.len();
    entry_frame.must_consume_handles.clear();
    entry_frame.active_closures.clear();
    entry_frame.incompatible_schemas.clear();
    entry_frame.has_committed_external_write = false;
    entry_frame.committed_external_writes.clear();
    entry_frame.zir_pc = 0;
    entry_frame.port_log_cursor = cp.port_log_cursor;
    entry_frame.fn_alpha_hash = next_alpha;
    entry_frame.pinned_epoch = next_epoch;
    stack.port_log_cursor = cp.port_log_cursor.saturating_add(served);
    report.frames_unwound += 1;
    report.port_replays_served += served;
    report.duplicated_external_writes = duplicated;
    Ok(())
}

fn run_wind_forward(
    slot: FnSlotId,
    start_cursor: usize,
    end_cursor: usize,
    replay_log: &[PortReplayEntry],
    wind_forward: Option<WindForwardFn<'_>>,
) -> Result<usize, LivePatchError> {
    if end_cursor <= start_cursor {
        return Ok(0);
    }
    let Some(cb) = wind_forward else {
        return Err(LivePatchError::IntegrityViolation {
            reason: "wind_forward callback required to replay recorded port reads".to_owned(),
        });
    };
    cb(slot, &replay_log[start_cursor..end_cursor])
}

fn count_committed_external_writes(suffix: &[LiveFrame]) -> usize {
    suffix
        .iter()
        .map(|f| {
            f.committed_external_writes
                .len()
                .max(usize::from(f.has_committed_external_write))
        })
        .sum()
}

fn count_unsandboxed_replayed_writes(
    suffix: &[LiveFrame],
    sandbox: Option<&SandboxedReplayHost>,
) -> usize {
    if sandbox.is_some() {
        0
    } else {
        count_committed_external_writes(suffix)
    }
}
