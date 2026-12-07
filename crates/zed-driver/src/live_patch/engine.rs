//! Unified [`LivePatchEngine`] orchestrating atomic reactive 3-checkpoint diffing,
//! provenance-coned Perceus RC reconciliation, cooperative safepoint pause,
//! 4-tier stack recovery, and exact zero-leak conservation auditing (`design/05-08`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::Digest;
use zed_rt::{CancelGroup, OwnedWord, RtHeap};

use crate::live_patch::code_table::{FnPatchSpec, LiveCodeTable};
use crate::live_patch::diff::{ReactiveDiffPlan, rollback_code_only};
use crate::live_patch::migrate::{MigrateOutcome, SchemaMigratePlan};
use crate::live_patch::reconcile::LiveValueStore;
use crate::live_patch::recovery::{
    OsrInitFn, RecoveryContext, WindForwardFn, recover_paused_stack,
};
use crate::live_patch::stack_osr::{
    LiveStackSnapshot, OsrTargetSpec, PortReplayEntry, PreservedIdempotentWrites, SafepointBarrier,
    WaveCheckpoint,
};
use crate::live_patch::txn::{PatchUndo, preflight, verify_patch_authority};
use crate::live_patch::types::{
    ChangeCheckpoint, FnSlotId, HandleId, IrreversibleEffectPolicy, LivePatchCap, LivePatchError,
    LivePatchReport, RecoveryTier, SandboxedReplayHost, ValId,
};
use crate::live_patch::zir_extract::extract_zed_module_fn_specs_with_callees;

/// Bundled live patch transaction request applied atomically at a clean safepoint.
pub struct PatchRequest<'a> {
    /// Capability token authorizing splice and capability containment.
    pub cap: &'a LivePatchCap,
    /// Candidate edited function specifications (`slot -> new spec`).
    pub edits: &'a [(FnSlotId, FnPatchSpec)],
    /// Function slots explicitly removed by this patch.
    pub removed_slots: &'a [FnSlotId],
    /// Optional schema migrations to apply to live structural records (`val_id -> plan`).
    pub schema_migrations: &'a [(ValId, SchemaMigratePlan)],
    /// New closure capture layouts for slots whose captures changed.
    pub new_capture_layouts: &'a BTreeMap<FnSlotId, Digest>,
    /// Updated static descriptors for diffable `RetainedHandle`s.
    pub new_handle_descriptors: &'a BTreeMap<HandleId, Digest>,
    /// Static OSR proofs for Tier-1 in-place stack migration.
    pub osr_targets: &'a BTreeMap<FnSlotId, OsrTargetSpec>,
    /// Preserved `(port_op, arg_digest)` `idempotentWrite` calls in the new version (`design/05-09 §4(3)`).
    pub preserved_idempotent_writes: &'a PreservedIdempotentWrites,
    /// Policy governing Tier-3 frames with committed irreversible external writes.
    pub effect_policy: IrreversibleEffectPolicy,
    /// Optional wave checkpoint for Tier-3 Policy B sandboxed replay.
    pub wave_checkpoint: Option<&'a WaveCheckpoint>,
    /// Recorded deterministic port stream for Tier-2 / Policy B wind-forward replay.
    pub replay_log: &'a [PortReplayEntry],
    /// Active speculative `ParFork` cancellation groups to cancel on pause.
    pub speculative_groups: &'a [&'a CancelGroup],
    /// Sandbox witness authorizing Tier-3 Policy B replay (`None` fails closed to Policy A defer).
    pub policy_b_sandbox: Option<&'a SandboxedReplayHost>,
    /// Optional callback replaying recorded port reads for Tier-2 / Policy-B wind-forward.
    pub wind_forward: Option<WindForwardFn<'a>>,
    /// Optional callback computing `OsrLocalSpec::NewPure` locals during Tier-1 OSR.
    pub osr_init: Option<OsrInitFn<'a>>,
}

/// Complete reactive live runtime evolution engine (`LivePatchEngine`).
#[derive(Debug, Default)]
pub struct LivePatchEngine {
    /// Indirect slot table, reverse call graph, and QSBR W^X code page reclamation.
    pub code: LiveCodeTable,
    /// Provenance-coned Perceus RC memo, record, closure, and retained-handle store.
    pub values: LiveValueStore,
    /// Cooperative safepoint barrier for pause & speculative lane cancellation.
    pub barrier: SafepointBarrier,
}

impl LivePatchEngine {
    /// Creates an empty [`LivePatchEngine`].
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    fn resolve_callee_slots(&self, names: &[String]) -> Vec<FnSlotId> {
        names
            .iter()
            .filter_map(|cn| self.code.slot_by_name(cn))
            .collect()
    }

    /// Registers all functions extracted from real Zed `source` into `self.code`,
    /// wiring real direct call-graph `callees`/`callers` edges.
    pub fn register_zed_source(
        &mut self,
        cap: &LivePatchCap,
        unit_name: &str,
        source: &str,
    ) -> Result<Vec<FnSlotId>, LivePatchError> {
        let pairs = extract_zed_module_fn_specs_with_callees(unit_name, source)?;
        let mut undo = PatchUndo::new(&self.code);
        let mut slots = Vec::with_capacity(pairs.len());
        let mut pending_callees = Vec::with_capacity(pairs.len());
        for (spec, cnames) in pairs {
            let name = spec.name.clone();
            match self.code.live_add_fn(cap, spec) {
                Ok(slot) => {
                    undo.record_added_slot(slot, name);
                    slots.push(slot);
                    pending_callees.push((slot, cnames));
                }
                Err(e) => {
                    rollback_code_only(&mut self.code, undo);
                    return Err(e);
                }
            }
        }
        for (slot, cnames) in pending_callees {
            let resolved = self.resolve_callee_slots(&cnames);
            self.code.set_slot_callees(slot, resolved);
        }
        Ok(slots)
    }

    /// Extracts real Zed `source` edits and applies reactive 3-checkpoint diffing
    /// atomically against already-registered functions of the same names, updating call edges.
    pub fn apply_zed_source_edit(
        &mut self,
        cap: &LivePatchCap,
        unit_name: &str,
        new_source: &str,
    ) -> Result<ReactiveDiffPlan, LivePatchError> {
        let pairs = extract_zed_module_fn_specs_with_callees(unit_name, new_source)?;
        let mut undo = PatchUndo::new(&self.code);
        let mut pending_edits = Vec::new();
        let mut new_callees = Vec::new();
        for (spec, cnames) in pairs {
            if let Some(slot) = self.code.slot_by_name(&spec.name) {
                pending_edits.push((slot, spec, cnames));
            } else {
                let name = spec.name.clone();
                match self.code.live_add_fn(cap, spec) {
                    Ok(slot) => {
                        undo.record_added_slot(slot, name);
                        new_callees.push((slot, cnames));
                    }
                    Err(e) => {
                        rollback_code_only(&mut self.code, undo);
                        return Err(e);
                    }
                }
            }
        }
        for (slot, cnames) in new_callees {
            let resolved = self.resolve_callee_slots(&cnames);
            self.code
                .set_slot_callees_with_undo(slot, resolved, Some(&mut undo));
        }
        let mut edits = Vec::with_capacity(pending_edits.len());
        for (slot, mut spec, cnames) in pending_edits {
            spec.callees = self.resolve_callee_slots(&cnames);
            edits.push((slot, spec));
        }
        match self
            .code
            .apply_reactive_specs_inner(cap, &edits, None, Some(&mut undo))
        {
            Ok(plan) => Ok(plan),
            Err(e) => {
                rollback_code_only(&mut self.code, undo);
                Err(e)
            }
        }
    }

    /// Executes a complete, atomic cooperative live patch transaction (`design/05-08 §4`).
    pub fn apply_patch_transaction(
        &mut self,
        heap: &mut RtHeap,
        stack: &mut LiveStackSnapshot,
        req: &PatchRequest<'_>,
        downstream_recheck: &dyn Fn(FnSlotId, &crate::live_patch::LiveFnSlot) -> Option<Digest>,
        eval_cell: &dyn Fn(FnSlotId, Digest, &mut RtHeap) -> Result<OwnedWord, LivePatchError>,
    ) -> Result<LivePatchReport, LivePatchError> {
        for (_, sp) in req.edits {
            verify_patch_authority(req.cap, sp)?;
        }
        if req.removed_slots.is_empty()
            && req.schema_migrations.is_empty()
            && !req.edits.is_empty()
            && req
                .edits
                .iter()
                .all(|(s, sp)| self.code.is_alpha_cutoff_o1(*s, sp.sig_hash, sp.alpha_hash))
        {
            let mut rep =
                LivePatchReport::new(ChangeCheckpoint::AlphaCutoff, RecoveryTier::Tier0ZeroRewind);
            rep.alpha_cutoff_count = req.edits.len();
            rep.values_reused_o1 = self.values.cell_count();
            rep.live_objects_after = heap.live_objects();
            return Ok(rep);
        }

        self.barrier.request_patch();
        let cancelled = self
            .barrier
            .cancel_speculative_groups(req.speculative_groups);
        let result =
            self.run_paused_patch(heap, stack, req, cancelled, downstream_recheck, eval_cell);
        self.barrier.clear_request();
        result
    }

    fn run_paused_patch(
        &mut self,
        heap: &mut RtHeap,
        stack: &mut LiveStackSnapshot,
        req: &PatchRequest<'_>,
        cancelled_lanes: usize,
        downstream_recheck: &dyn Fn(FnSlotId, &crate::live_patch::LiveFnSlot) -> Option<Digest>,
        eval_cell: &dyn Fn(FnSlotId, Digest, &mut RtHeap) -> Result<OwnedWord, LivePatchError>,
    ) -> Result<LivePatchReport, LivePatchError> {
        preflight(&self.code, &self.values, req)?;
        let mut undo = PatchUndo::new(&self.code);
        let outcome = self.run_paused_patch_body(
            heap,
            stack,
            req,
            cancelled_lanes,
            downstream_recheck,
            eval_cell,
            &mut undo,
        );
        match outcome {
            Ok(mut report) => {
                undo.commit(heap)?;
                let reclaimed = self.code.drain_retired_pages();
                report.reclaimed_code_pages = reclaimed;
                report.old_versions_retained = self.code.retired_page_count();
                report.live_objects_after = heap.live_objects();
                report.leaked_code_pages = if stack.deferred_epochs.is_empty() {
                    report.old_versions_retained
                } else {
                    0
                };
                Ok(report)
            }
            Err(err) => {
                let _ = undo.rollback(&mut self.code, &mut self.values, heap);
                Err(err)
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "runs transactional paused patch stages against a first-touch undo log"
    )]
    fn run_paused_patch_body(
        &mut self,
        heap: &mut RtHeap,
        stack: &mut LiveStackSnapshot,
        req: &PatchRequest<'_>,
        cancelled_lanes: usize,
        downstream_recheck: &dyn Fn(FnSlotId, &crate::live_patch::LiveFnSlot) -> Option<Digest>,
        eval_cell: &dyn Fn(FnSlotId, Digest, &mut RtHeap) -> Result<OwnedWord, LivePatchError>,
        undo: &mut PatchUndo,
    ) -> Result<LivePatchReport, LivePatchError> {
        let mut removed_set = BTreeSet::new();
        for &rem_slot in req.removed_slots {
            self.code
                .tombstone_slot_deferred_with_undo(req.cap, rem_slot, Some(undo))?;
            removed_set.insert(rem_slot);
        }
        let diff = self.code.apply_reactive_specs_inner(
            req.cap,
            req.edits,
            Some(downstream_recheck),
            Some(undo),
        )?;
        let mut report = LivePatchReport::new(diff.checkpoint, RecoveryTier::Tier0ZeroRewind);
        report.cancelled_speculative_lanes = cancelled_lanes;
        report.alpha_cutoff_count = diff.alpha_cutoff.len() + diff.downstream_alpha_cutoffs.len();
        report.sig_cutoff_count = diff.body_only_changed.len();
        report.recompiled_count = diff.changed_slots.len();
        report.invalidated_specializations = diff.invalidated_specializations.len();
        report.invalidated_retained_ports = diff.invalidated_retained_ports.len();

        let (stale_closures, incompatible_schemas) =
            self.reconcile_phase(heap, &diff, &removed_set, req, eval_cell, undo, &mut report)?;

        let mut all_affected = diff.changed_slots.clone();
        all_affected.extend(removed_set.iter().copied());
        let rec_ctx = RecoveryContext {
            changed_slots: &all_affected,
            stale_closures: &stale_closures,
            incompatible_schemas: &incompatible_schemas,
            osr_targets: req.osr_targets,
            preserved_idempotent_writes: req.preserved_idempotent_writes,
            replay_log: req.replay_log,
            policy: req.effect_policy,
            wave_checkpoint: req.wave_checkpoint,
            policy_b_sandbox: req.policy_b_sandbox,
            wind_forward: req.wind_forward,
            osr_init: req.osr_init,
        };
        let _tier = recover_paused_stack(heap, &mut self.code, stack, &rec_ctx, &mut report)?;
        Ok(report)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "reconciles cells, records, closures, and handles under transactional undo"
    )]
    fn reconcile_phase(
        &mut self,
        heap: &mut RtHeap,
        diff: &ReactiveDiffPlan,
        removed_set: &BTreeSet<FnSlotId>,
        req: &PatchRequest<'_>,
        eval_cell: &dyn Fn(FnSlotId, Digest, &mut RtHeap) -> Result<OwnedWord, LivePatchError>,
        undo: &mut PatchUndo,
        report: &mut LivePatchReport,
    ) -> Result<(BTreeSet<u64>, BTreeSet<u64>), LivePatchError> {
        self.values.reconcile_memo_cells_with_undo(
            heap,
            &self.code,
            &diff.changed_slots,
            removed_set,
            eval_cell,
            Some(undo),
            report,
        )?;
        let mut incompatible_schemas = BTreeSet::new();
        for (val_id, plan) in req.schema_migrations {
            let outcome =
                self.values
                    .migrate_record_with_undo(heap, *val_id, plan, Some(undo), report)?;
            if matches!(outcome, MigrateOutcome::Incompatible { .. }) {
                incompatible_schemas.insert(plan.old_schema_id);
            }
        }
        let stale_vec = self.values.reconcile_closures_with_undo(
            heap,
            &self.code,
            &diff.changed_slots,
            removed_set,
            req.new_capture_layouts,
            Some(undo),
            report,
        )?;
        self.values.reconcile_handles_with_undo(
            &diff.invalidated_retained_ports,
            removed_set,
            req.new_handle_descriptors,
            Some(undo),
            report,
        );
        Ok((stale_vec.into_iter().collect(), incompatible_schemas))
    }

    /// Completes all in-flight Tier-3 Policy-A deferred frames on return, unpinning
    /// their old epochs and reclaiming superseded `WxCodePage`s immediately (`0` retained).
    pub fn complete_deferred_frames(&mut self, stack: &mut LiveStackSnapshot) -> usize {
        let mut reclaimed = 0usize;
        for (_, ep) in stack.deferred_epochs.drain(..) {
            reclaimed += self.code.unpin_epoch(ep);
        }
        reclaimed
    }

    /// Releases every owned `RtHeap` word across values and stack, verifying `live_objects() == 0`.
    pub fn shutdown_and_verify_zero_leaks(
        &mut self,
        heap: &mut RtHeap,
        stack: &mut LiveStackSnapshot,
    ) -> Result<(), LivePatchError> {
        let _ = self.complete_deferred_frames(stack);
        stack.clear_all(heap)?;
        self.values.clear_all(heap)?;
        let _ = self.code.drain_retired_pages();
        let live = heap.live_objects();
        let leaked_pages = self.code.retired_page_count();
        let live_handles = self.values.active_handle_count();
        if live != 0 || leaked_pages != 0 || live_handles != 0 {
            return Err(LivePatchError::IntegrityViolation {
                reason: format!(
                    "teardown conservation failed: live_objects={live}, retired_pages={leaked_pages}, active_handles={live_handles}"
                ),
            });
        }
        Ok(())
    }
}
