//! End-to-end 4-tier cooperative safepoint source patching, real native `ReconcileState`,
//! `@cryptosafe` secret frame isolation, and live W^X native resume (`design/05-08`, `05-09`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::Digest;
use zed_kernel::Value;
use zed_rt::{CancelGroup, OwnedWord, RtContext, RtHeap};
use zed_stage::rt_compile::InputTaint;
use zed_syntax::SyntaxMode;

use crate::live_eval::{WxPageId, interpret_source};
type ResumeExecResult = (Option<Value>, Vec<(FnSlotId, WxPageId)>);
use crate::live_patch::code_table::LiveCodeTable;
use crate::live_patch::diff::ReactiveDiffPlan;
use crate::live_patch::engine::LivePatchEngine;
use crate::live_patch::live_exec::value_to_heap_word;
use crate::live_patch::migrate::{MigrateOutcome, SchemaMigratePlan};
use crate::live_patch::reconcile::release_word;
use crate::live_patch::recovery::{RecoveryContext, recover_paused_stack};
use crate::live_patch::stack_osr::{
    LiveStackSnapshot, OsrTargetSpec, PortReplayEntry, PreservedIdempotentWrites, WaveCheckpoint,
};
use crate::live_patch::txn::PatchUndo;
use crate::live_patch::types::{
    ChangeCheckpoint, FnSlotId, HandleId, IrreversibleEffectPolicy, LivePatchCap, LivePatchError,
    LivePatchReport, RecoveryTier, SandboxedReplayHost, ValId,
};
use crate::live_patch::wx_bridge::map_eval_err;
use crate::live_patch::zir_extract::ExtractedSourceModule;
use crate::value_codec::word_to_kernel;

/// Options controlling real source-to-W^X live patching, reconciliation, and 4-tier resume.
pub struct LiveSourcePatchOptions<'a> {
    /// Surface syntax mode (`SyntaxMode::Legacy` or `SyntaxMode::DotAssign`).
    pub mode: SyntaxMode,
    /// Optional function names explicitly tombstoned by this patch.
    pub removed_names: &'a [&'a str],
    /// Structural record schema migrations (`val_id -> plan`).
    pub schema_migrations: &'a [(ValId, SchemaMigratePlan)],
    /// Updated closure capture layout digests for affected slots.
    pub new_capture_layouts: &'a BTreeMap<FnSlotId, Digest>,
    /// Updated static descriptors for diffable `RetainedHandle`s.
    pub new_handle_descriptors: &'a BTreeMap<HandleId, Digest>,
    /// Static Tier-1 OSR target proofs keyed by function slot.
    pub osr_targets: &'a BTreeMap<FnSlotId, OsrTargetSpec>,
    /// Pure Zed source expressions evaluated via `interpret_source` for Tier-1 `NewPure` locals.
    pub osr_init_sources: &'a BTreeMap<(FnSlotId, String), String>,
    /// Ordered local names handed from a Tier-1 OSR frame straight into the resumed native slot.
    pub osr_resume_locals: &'a [&'a str],
    /// Preserved `(port_op, arg_digest)` `idempotentWrite` calls (`design/05-09 §4(3)`).
    pub preserved_idempotent_writes: &'a PreservedIdempotentWrites,
    /// Policy governing Tier-3 frames with committed irreversible external writes.
    pub effect_policy: IrreversibleEffectPolicy,
    /// Optional wave checkpoint for Tier-3 Policy-B sandboxed replay.
    pub wave_checkpoint: Option<&'a WaveCheckpoint>,
    /// Sandbox witness authorizing Tier-3 Policy-B replay (`None` defers fail-closed).
    pub policy_b_sandbox: Option<&'a SandboxedReplayHost>,
    /// Deterministic port replay log for Tier-2 / Policy-B wind-forward.
    pub replay_log: &'a [PortReplayEntry],
    /// Speculative `ParFork` cancellation groups cancelled during cooperative pause.
    pub speculative_groups: &'a [&'a CancelGroup],
    /// Argument tuples keyed by `args_digest` for re-evaluating dirty `MemoCell`s natively.
    pub memo_eval_args: &'a BTreeMap<Digest, Vec<Value>>,
    /// Optional target slot to resume natively after patch commit (defaults to active frame).
    pub resume_slot: Option<FnSlotId>,
    /// Optional live structural record ID packed and passed into the resumed native W^X function.
    pub resume_record_id: Option<ValId>,
    /// Optional fallback argument list when resuming a frame with empty `entry_args`.
    pub resume_args: &'a [Value],
}

/// Complete outcome of a real source-to-W^X live patch and native resume cycle.
#[derive(Debug)]
pub struct NativeResumeOutcome {
    /// Structured post-patch telemetry and conservation proof (`design/05-08 §4.4`).
    pub report: LivePatchReport,
    /// Native output returned when resuming execution in the newly published W^X code page.
    pub resumed_output: Option<Value>,
    /// Pre-patch `WxPageId`s pinned for in-flight Tier-3 Policy-A deferred frames.
    pub deferred_pinned_pages: Vec<(FnSlotId, WxPageId)>,
}

impl LivePatchEngine {
    /// End-to-end cooperative safepoint live-patch + real native W^X splice + Perceus
    /// `ReconcileState` + 4-tier recovery + native resume (`design/05-08`, `design/05-09`).
    pub fn apply_source_patch_and_resume(
        &mut self,
        rt: &mut RtContext,
        stack: &mut LiveStackSnapshot,
        cap: &LivePatchCap,
        unit_name: &str,
        new_source: &str,
        opts: &LiveSourcePatchOptions<'_>,
    ) -> Result<NativeResumeOutcome, LivePatchError> {
        let extracted =
            ExtractedSourceModule::extract_with_mode(cap, unit_name, new_source, opts.mode)?;
        let has_active_secret = check_active_secret_frames(&self.code, stack, cap)?;
        let pre_pages = snapshot_frame_wx_pages(&self.code, stack);
        self.barrier.request_patch();
        let cancelled = self
            .barrier
            .cancel_speculative_groups(opts.speculative_groups);
        let result = self.run_source_patch_inner(
            rt,
            stack,
            cap,
            &extracted,
            opts,
            has_active_secret,
            cancelled,
            &pre_pages,
        );
        self.barrier.clear_request();
        result
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "orchestrates transactional source splice, reconcile, 4-tier recovery, and native resume"
    )]
    fn run_source_patch_inner(
        &mut self,
        rt: &mut RtContext,
        stack: &mut LiveStackSnapshot,
        cap: &LivePatchCap,
        extracted: &ExtractedSourceModule,
        opts: &LiveSourcePatchOptions<'_>,
        has_active_secret: bool,
        cancelled_lanes: usize,
        pre_pages: &BTreeMap<FnSlotId, WxPageId>,
    ) -> Result<NativeResumeOutcome, LivePatchError> {
        let mut undo = PatchUndo::new(&self.code);
        let body_res = self.run_source_patch_stages(
            &mut rt.heap,
            stack,
            cap,
            extracted,
            opts,
            has_active_secret,
            cancelled_lanes,
            &mut undo,
        );
        let (mut report, present_slots) = match body_res {
            Ok(pair) => pair,
            Err(err) => {
                let _ = undo.rollback(&mut self.code, &mut self.values, &mut rt.heap);
                return Err(err);
            }
        };
        undo.commit(&mut rt.heap)?;
        self.unit_slots
            .insert(extracted.unit_name.clone(), present_slots);
        let reclaimed = self.code.drain_retired_pages();
        report.reclaimed_code_pages = reclaimed;
        report.old_versions_retained = self.code.retired_page_count();
        report.live_objects_after = rt.heap.live_objects();
        report.leaked_code_pages = if stack.deferred_epochs.is_empty() {
            report.old_versions_retained
        } else {
            0
        };
        let (resumed_output, deferred_pinned_pages) =
            self.resume_after_recovery(rt, stack, opts, report.selected_tier, pre_pages)?;
        report.live_objects_after = rt.heap.live_objects();
        Ok(NativeResumeOutcome {
            report,
            resumed_output,
            deferred_pinned_pages,
        })
    }

    fn tombstone_removed_names(
        &mut self,
        cap: &LivePatchCap,
        extracted: &ExtractedSourceModule,
        removed_names: &[&str],
        undo: &mut PatchUndo,
    ) -> Result<BTreeSet<FnSlotId>, LivePatchError> {
        let mut removed_set = BTreeSet::new();
        for &name in removed_names {
            if extracted.entries.iter().any(|e| e.spec.name == name) {
                return Err(LivePatchError::IntegrityViolation {
                    reason: format!(
                        "function `{name}` cannot appear in both removed_names and new_source"
                    ),
                });
            }
            let Some(slot) = self.code.slot_by_name(name) else {
                return Err(LivePatchError::IntegrityViolation {
                    reason: format!("cannot remove unknown function `{name}`"),
                });
            };
            self.code
                .tombstone_slot_deferred_with_undo(cap, slot, Some(undo))?;
            removed_set.insert(slot);
        }
        Ok(removed_set)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "executes splice, native reconcile, and 4-tier recovery under one PatchUndo log"
    )]
    fn run_source_patch_stages(
        &mut self,
        heap: &mut RtHeap,
        stack: &mut LiveStackSnapshot,
        cap: &LivePatchCap,
        extracted: &ExtractedSourceModule,
        opts: &LiveSourcePatchOptions<'_>,
        has_active_secret: bool,
        cancelled_lanes: usize,
        undo: &mut PatchUndo,
    ) -> Result<(LivePatchReport, BTreeSet<FnSlotId>), LivePatchError> {
        let mut removed_set =
            self.tombstone_removed_names(cap, extracted, opts.removed_names, undo)?;
        let (diff, present_slots, deleted_slots) =
            self.apply_extracted_source_inner(cap, extracted, Some(undo))?;
        removed_set.extend(deleted_slots);
        let mut report = LivePatchReport::new(diff.checkpoint, RecoveryTier::Tier0ZeroRewind);
        report.cancelled_speculative_lanes = cancelled_lanes;
        report.alpha_cutoff_count = diff.alpha_cutoff.len() + diff.downstream_alpha_cutoffs.len();
        report.sig_cutoff_count = diff.body_only_changed.len();
        report.recompiled_count = diff.changed_slots.len();
        report.invalidated_specializations = diff.invalidated_specializations.len();
        report.invalidated_retained_ports = diff.invalidated_retained_ports.len();

        let (stale_closures, incompatible_schemas) =
            self.reconcile_source_values(heap, &diff, &removed_set, opts, undo, &mut report)?;

        let mut all_affected = diff.changed_slots;
        all_affected.extend(removed_set);
        let eval_cap = cap.to_eval_patch_cap();
        let osr_cb = |slot: FnSlotId, name: &str, init_val: i64, h: &mut RtHeap| {
            if let Some(expr_src) = opts.osr_init_sources.get(&(slot, name.to_owned())) {
                let val = interpret_source(eval_cap.eval_cap(), expr_src, &[])
                    .map_err(|e| map_eval_err(name, e))?;
                return value_to_heap_word(h, &val);
            }
            Ok(OwnedWord::int(init_val))
        };
        let wf_cb = |_slot: FnSlotId, entries: &[PortReplayEntry]| Ok(entries.len());
        let rec_ctx = RecoveryContext {
            changed_slots: &all_affected,
            stale_closures: &stale_closures,
            incompatible_schemas: &incompatible_schemas,
            osr_targets: opts.osr_targets,
            preserved_idempotent_writes: opts.preserved_idempotent_writes,
            replay_log: opts.replay_log,
            policy: opts.effect_policy,
            wave_checkpoint: opts.wave_checkpoint,
            policy_b_sandbox: opts.policy_b_sandbox,
            wind_forward: Some(&wf_cb),
            osr_init: if has_active_secret {
                None
            } else {
                Some(&osr_cb)
            },
        };
        let _tier = recover_paused_stack(heap, &mut self.code, stack, &rec_ctx, &mut report)?;
        if report.recompiled_count == 0
            && report.selected_tier == RecoveryTier::Tier0ZeroRewind
            && report.checkpoint == ChangeCheckpoint::AlphaCutoff
        {
            report.values_reused_o1 = self.values.cell_count();
        }
        Ok((report, present_slots))
    }

    fn reconcile_source_values(
        &mut self,
        heap: &mut RtHeap,
        diff: &ReactiveDiffPlan,
        removed_set: &BTreeSet<FnSlotId>,
        opts: &LiveSourcePatchOptions<'_>,
        undo: &mut PatchUndo,
        report: &mut LivePatchReport,
    ) -> Result<(BTreeSet<u64>, BTreeSet<u64>), LivePatchError> {
        let Self { code, values, .. } = self;
        let code_ref: &LiveCodeTable = code;
        let eval_cell = |slot: FnSlotId, arg_digest: Digest, h: &mut RtHeap| {
            let args = opts
                .memo_eval_args
                .get(&arg_digest)
                .map_or(&[][..], Vec::as_slice);
            let val = code_ref.invoke_native_slot_ref(slot, args)?;
            value_to_heap_word(h, &val)
        };
        values.reconcile_memo_cells_with_undo(
            heap,
            code_ref,
            &diff.changed_slots,
            removed_set,
            &eval_cell,
            Some(undo),
            report,
        )?;
        let mut incompatible_schemas = BTreeSet::new();
        for (val_id, plan) in opts.schema_migrations {
            let outcome =
                values.migrate_record_with_undo(heap, *val_id, plan, Some(undo), report)?;
            if matches!(outcome, MigrateOutcome::Incompatible { .. }) {
                incompatible_schemas.insert(plan.old_schema_id);
            }
        }
        let stale_vec = values.reconcile_closures_with_undo(
            heap,
            code,
            &diff.changed_slots,
            removed_set,
            opts.new_capture_layouts,
            Some(undo),
            report,
        )?;
        values.reconcile_handles_with_undo(
            &diff.invalidated_retained_ports,
            removed_set,
            opts.new_handle_descriptors,
            Some(undo),
            report,
        );
        Ok((stale_vec.into_iter().collect(), incompatible_schemas))
    }

    fn resume_after_recovery(
        &self,
        rt: &mut RtContext,
        stack: &LiveStackSnapshot,
        opts: &LiveSourcePatchOptions<'_>,
        tier: RecoveryTier,
        pre_pages: &BTreeMap<FnSlotId, WxPageId>,
    ) -> Result<ResumeExecResult, LivePatchError> {
        match tier {
            RecoveryTier::Tier3DeferToBoundary => {
                let mut pinned = Vec::new();
                for &(slot, _) in &stack.deferred_epochs {
                    if let Some(&pid) = pre_pages.get(&slot) {
                        pinned.push((slot, pid));
                    }
                }
                Ok((None, pinned))
            }
            RecoveryTier::Tier0ZeroRewind
            | RecoveryTier::Tier1StructuralOsr
            | RecoveryTier::Tier2PureRewindReplay
            | RecoveryTier::Tier3WaveCheckpoint => {
                let target_slot = opts
                    .resume_slot
                    .or_else(|| stack.frames.last().map(|f| f.fn_slot));
                let Some(slot) = target_slot else {
                    return Ok((None, Vec::new()));
                };
                let val = self.invoke_resumed_target(rt, stack, opts, tier, slot)?;
                Ok((Some(val), Vec::new()))
            }
        }
    }

    fn invoke_resumed_target(
        &self,
        rt: &mut RtContext,
        stack: &LiveStackSnapshot,
        opts: &LiveSourcePatchOptions<'_>,
        tier: RecoveryTier,
        slot: FnSlotId,
    ) -> Result<Value, LivePatchError> {
        if let Some(rec_id) = opts.resume_record_id {
            let rec = self.values.get_record(rec_id).ok_or_else(|| {
                LivePatchError::IncompatibleMigration {
                    field: "<record>".to_owned(),
                    reason: format!("unknown resume record {rec_id:?}"),
                }
            })?;
            let packed = self
                .code
                .pack_live_record_for_slot(&mut rt.heap, slot, rec)?;
            let out_res = self.code.invoke_native_slot_owned_ref(slot, rt, &[&packed]);
            let rel_res = release_word(&mut rt.heap, packed);
            return finalize_packed_invoke(rt, out_res, rel_res);
        }
        if tier == RecoveryTier::Tier1StructuralOsr
            && !opts.osr_resume_locals.is_empty()
            && let Some(frame) = stack.frames.iter().rev().find(|f| f.fn_slot == slot)
        {
            let mut refs = Vec::with_capacity(opts.osr_resume_locals.len());
            for &lname in opts.osr_resume_locals {
                let binding = frame.live_locals.get(lname).ok_or_else(|| {
                    LivePatchError::IntegrityViolation {
                        reason: format!("missing OSR resume local `{lname}` on frame"),
                    }
                })?;
                refs.push(&binding.value);
            }
            let out_word = self.code.invoke_native_slot_owned_ref(slot, rt, &refs)?;
            return decode_and_release_word(rt, out_word);
        }
        if let Some(frame) = stack
            .frames
            .iter()
            .rev()
            .find(|f| f.fn_slot == slot && !f.entry_args.is_empty())
        {
            let refs: Vec<&OwnedWord> = frame.entry_args.iter().collect();
            let out_word = self.code.invoke_native_slot_owned_ref(slot, rt, &refs)?;
            return decode_and_release_word(rt, out_word);
        }
        self.code.invoke_native_slot_ref(slot, opts.resume_args)
    }
}

pub(super) fn finalize_packed_invoke(
    rt: &mut RtContext,
    out_res: Result<OwnedWord, LivePatchError>,
    rel_res: Result<(), LivePatchError>,
) -> Result<Value, LivePatchError> {
    let decoded = out_res.and_then(|w| decode_and_release_word(rt, w));
    rel_res.and(decoded)
}

fn check_active_secret_frames(
    code: &LiveCodeTable,
    stack: &LiveStackSnapshot,
    cap: &LivePatchCap,
) -> Result<bool, LivePatchError> {
    let mut has_secret = false;
    for frame in &stack.frames {
        if code
            .get(frame.fn_slot)
            .is_some_and(|s| s.uses_secret_or_cryptosafe)
        {
            has_secret = true;
            if cap.source_taint == InputTaint::Untrusted || !cap.allow_secret_access {
                return Err(LivePatchError::CapabilityDenied {
                    reason: format!(
                        "active #secret/@cryptosafe frame {:?} forbids untrusted or unauthorized patch",
                        frame.fn_slot
                    ),
                });
            }
        }
    }
    Ok(has_secret)
}

fn snapshot_frame_wx_pages(
    code: &LiveCodeTable,
    stack: &LiveStackSnapshot,
) -> BTreeMap<FnSlotId, WxPageId> {
    let mut map = BTreeMap::new();
    for frame in &stack.frames {
        if let Some(pid) = code.slot_wx_page_id(frame.fn_slot) {
            map.insert(frame.fn_slot, pid);
        }
    }
    map
}

pub(super) fn heap_err<E: std::fmt::Display>(err: E) -> LivePatchError {
    LivePatchError::HeapError(err.to_string())
}

pub(super) fn decode_and_release_word(
    rt: &mut RtContext,
    word: OwnedWord,
) -> Result<Value, LivePatchError> {
    let decoded = {
        let wref = word.as_ref(&rt.heap).map_err(heap_err)?;
        word_to_kernel(rt, wref).map_err(heap_err)
    };
    let rel = release_word(&mut rt.heap, word);
    decoded.and_then(|val| rel.map(|()| val))
}
