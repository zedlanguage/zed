//! Reactive 3-checkpoint `Source -> ZIR -> Native` per-function early-cutoff
//! diff planner (`design/05-08 §2.2`).

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};

use zed_hash::Digest;
use zed_zir::FuncId;

use crate::live_eval::VerifiedZirArtifact;
use crate::live_patch::code_table::{FnPatchSpec, LiveCodeTable, LiveFnSlot};
use crate::live_patch::txn::{PatchUndo, verify_patch_authority};
use crate::live_patch::types::{
    ChangeCheckpoint, FnSlotId, HandleId, LivePatchCap, LivePatchError,
};
use crate::live_patch::wx_bridge::rollback_eval_ops;
use crate::live_patch::zir_extract::ExtractedSourceModule;

/// Output of the 3-checkpoint reactive `Source -> ZIR -> Native` diff planner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactiveDiffPlan {
    /// Highest reactive checkpoint triggered across edited functions.
    pub checkpoint: ChangeCheckpoint,
    /// Functions cut off at Checkpoint 1 (formatting/comment/alpha-rename only).
    pub alpha_cutoff: Vec<FnSlotId>,
    /// Functions whose bodies changed with identical signatures (Checkpoint 2).
    pub body_only_changed: Vec<FnSlotId>,
    /// Functions recompiled due to interface/signature propagation (Checkpoint 3).
    pub interface_dirty_cone: Vec<FnSlotId>,
    /// Downstream callers cut off because their resulting α-hash remained identical.
    pub downstream_alpha_cutoffs: Vec<FnSlotId>,
    /// Combined set of changed function slots (`Delta F`).
    pub changed_slots: BTreeSet<FnSlotId>,
    /// Dependent `PeSpecialize`/`MixResidual` IDs invalidated by `Delta F`.
    pub invalidated_specializations: BTreeSet<u64>,
    /// Dependent `RetainedPort` handles invalidated by `Delta F`.
    pub invalidated_retained_ports: BTreeSet<HandleId>,
}

type DownstreamRecheck<'a> = &'a dyn Fn(FnSlotId, &LiveFnSlot) -> Option<Digest>;

impl LiveCodeTable {
    /// Plans & applies a reactive 3-checkpoint patch over edited functions in
    /// `O(|dirty_cone|)` (strictly `O(1)` in total program size `N` for Checkpoints 1 & 2).
    pub fn apply_reactive_specs(
        &mut self,
        cap: &LivePatchCap,
        edits: &[(FnSlotId, FnPatchSpec)],
        downstream_recheck: DownstreamRecheck<'_>,
    ) -> Result<ReactiveDiffPlan, LivePatchError> {
        let mut undo = PatchUndo::new(self);
        match self.apply_reactive_specs_inner(cap, edits, Some(downstream_recheck), Some(&mut undo))
        {
            Ok(plan) => Ok(plan),
            Err(err) => {
                rollback_code_only(self, undo);
                Err(err)
            }
        }
    }

    pub(crate) fn apply_reactive_specs_inner(
        &mut self,
        cap: &LivePatchCap,
        edits: &[(FnSlotId, FnPatchSpec)],
        downstream_recheck: Option<DownstreamRecheck<'_>>,
        mut undo: Option<&mut PatchUndo>,
    ) -> Result<ReactiveDiffPlan, LivePatchError> {
        let mut validated = Vec::with_capacity(edits.len());
        for &(slot, ref spec) in edits {
            verify_patch_authority(cap, spec)?;
            let cur = self.resolve_callable(slot)?;
            validated.push((slot, cur.sig_hash, cur.alpha_hash, spec));
        }
        let mut plan = ReactiveDiffPlan {
            checkpoint: ChangeCheckpoint::AlphaCutoff,
            alpha_cutoff: Vec::new(),
            body_only_changed: Vec::new(),
            interface_dirty_cone: Vec::new(),
            downstream_alpha_cutoffs: Vec::new(),
            changed_slots: BTreeSet::new(),
            invalidated_specializations: BTreeSet::new(),
            invalidated_retained_ports: BTreeSet::new(),
        };
        let mut interface_seeds = VecDeque::new();
        for (slot, old_sig, old_alpha, spec) in validated {
            self.classify_direct_edit(
                slot,
                old_sig,
                old_alpha,
                spec,
                &mut plan,
                &mut interface_seeds,
                undo.as_deref_mut(),
            );
        }
        self.propagate_interface_cone(
            cap,
            &mut interface_seeds,
            downstream_recheck,
            &mut plan,
            undo,
        )?;
        Ok(plan)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "classifies one direct edit with optional transactional undo logging"
    )]
    fn classify_direct_edit(
        &mut self,
        slot: FnSlotId,
        old_sig: Digest,
        old_alpha: Digest,
        spec: &FnPatchSpec,
        plan: &mut ReactiveDiffPlan,
        interface_seeds: &mut VecDeque<FnSlotId>,
        undo: Option<&mut PatchUndo>,
    ) {
        if old_sig == spec.sig_hash && old_alpha == spec.alpha_hash {
            plan.alpha_cutoff.push(slot);
            return;
        }
        let sig_unchanged = old_sig == spec.sig_hash;
        let callers = self.swap_slot_code_with_undo(slot, spec, plan, undo);
        if sig_unchanged {
            if plan.checkpoint == ChangeCheckpoint::AlphaCutoff {
                plan.checkpoint = ChangeCheckpoint::BodyOnlyCutoff;
            }
            plan.body_only_changed.push(slot);
        } else {
            plan.checkpoint = ChangeCheckpoint::InterfaceDirtyCone;
            plan.interface_dirty_cone.push(slot);
            interface_seeds.extend(callers);
        }
    }

    fn propagate_interface_cone(
        &mut self,
        cap: &LivePatchCap,
        queue: &mut VecDeque<FnSlotId>,
        downstream_recheck: Option<DownstreamRecheck<'_>>,
        plan: &mut ReactiveDiffPlan,
        mut undo: Option<&mut PatchUndo>,
    ) -> Result<(), LivePatchError> {
        let mut visited = plan.changed_slots.clone();
        while let Some(caller_id) = queue.pop_front() {
            if !visited.insert(caller_id) {
                continue;
            }
            let Some(cur) = self
                .slots
                .get(&caller_id)
                .filter(|s| !s.tombstoned)
                .cloned()
            else {
                continue;
            };
            let new_alpha = downstream_recheck
                .and_then(|recheck| recheck(caller_id, &cur))
                .unwrap_or(cur.alpha_hash);
            if new_alpha == Digest::ZERO {
                return Err(LivePatchError::InvalidZir {
                    name: cur.name,
                    reason: "downstream recheck produced zero digest".to_owned(),
                });
            }
            if new_alpha == cur.alpha_hash {
                plan.downstream_alpha_cutoffs.push(caller_id);
                continue;
            }
            let recompiled = FnPatchSpec {
                name: cur.name.clone(),
                sig_hash: cur.sig_hash,
                alpha_hash: new_alpha,
                verified_zir_digest: new_alpha,
                tier: cur.tier,
                required_caps: cur.required_caps.clone(),
                reads_external: cur.reads_external,
                writes_external: cur.writes_external,
                code_bytes: cur.code_page.as_ref().map_or(64, |p| p.code_bytes),
                callees: cur.callees.clone(),
            };
            verify_patch_authority(cap, &recompiled)?;
            let next_callers =
                self.swap_slot_code_with_undo(caller_id, &recompiled, plan, undo.as_deref_mut());
            plan.interface_dirty_cone.push(caller_id);
            queue.extend(next_callers);
        }
        Ok(())
    }

    /// Applies one pre-verified [`VerifiedZirArtifact`] edit to `slot` with exact
    /// Checkpoint-1 (`AlphaCutoff`) `O(1)` zero-recompile short-circuiting and real
    /// `live_eval::LiveCodeTable` W^X splicing on change (`design/05-08 §2.2`).
    pub fn apply_verified_zir_edit(
        &mut self,
        cap: &LivePatchCap,
        slot: FnSlotId,
        spec: FnPatchSpec,
        artifact: VerifiedZirArtifact,
    ) -> Result<ReactiveDiffPlan, LivePatchError> {
        verify_patch_authority(cap, &spec)?;
        let cur = self.resolve_callable(slot)?;
        let (old_sig, old_alpha) = (cur.sig_hash, cur.alpha_hash);
        let mut plan = empty_diff_plan();
        if old_sig == spec.sig_hash && old_alpha == spec.alpha_hash {
            plan.alpha_cutoff.push(slot);
            return Ok(plan);
        }
        let mut undo = PatchUndo::new(self);
        match self.swap_slot_with_artifact(cap, slot, &spec, artifact, &mut plan, Some(&mut undo)) {
            Ok(_) => {
                if old_sig == spec.sig_hash {
                    plan.checkpoint = ChangeCheckpoint::BodyOnlyCutoff;
                    plan.body_only_changed.push(slot);
                } else {
                    plan.checkpoint = ChangeCheckpoint::InterfaceDirtyCone;
                    plan.interface_dirty_cone.push(slot);
                }
                Ok(plan)
            }
            Err(err) => {
                rollback_code_only(self, undo);
                Err(err)
            }
        }
    }

    /// Applies reactive 3-checkpoint diffing over real Zed source edits, lazily building
    /// `VerifiedZirArtifact`s and compiling W^X `JitModule`s ONLY for changed slots.
    pub(crate) fn apply_reactive_source_edits(
        &mut self,
        cap: &LivePatchCap,
        edits: &[(FnSlotId, FnPatchSpec, FuncId)],
        extracted: &ExtractedSourceModule,
        mut undo: Option<&mut PatchUndo>,
    ) -> Result<ReactiveDiffPlan, LivePatchError> {
        let mut validated = Vec::with_capacity(edits.len());
        for &(slot, ref spec, func_id) in edits {
            verify_patch_authority(cap, spec)?;
            let cur = self.resolve_callable(slot)?;
            validated.push((slot, cur.sig_hash, cur.alpha_hash, spec, func_id));
        }
        let mut plan = empty_diff_plan();
        let mut interface_seeds = VecDeque::new();
        for (slot, old_sig, old_alpha, spec, func_id) in validated {
            if old_sig == spec.sig_hash && old_alpha == spec.alpha_hash {
                plan.alpha_cutoff.push(slot);
                continue;
            }
            let artifact = extracted.build_verified_artifact(cap, func_id, &spec.name)?;
            let sig_unchanged = old_sig == spec.sig_hash;
            let callers = self.swap_slot_with_artifact(
                cap,
                slot,
                spec,
                artifact,
                &mut plan,
                undo.as_deref_mut(),
            )?;
            if sig_unchanged {
                if plan.checkpoint == ChangeCheckpoint::AlphaCutoff {
                    plan.checkpoint = ChangeCheckpoint::BodyOnlyCutoff;
                }
                plan.body_only_changed.push(slot);
            } else {
                plan.checkpoint = ChangeCheckpoint::InterfaceDirtyCone;
                plan.interface_dirty_cone.push(slot);
                interface_seeds.extend(callers);
            }
        }
        let mut visited = plan.changed_slots.clone();
        while let Some(caller_id) = interface_seeds.pop_front() {
            if !visited.insert(caller_id) {
                continue;
            }
            if let Some(cur) = self.slots.get(&caller_id).filter(|s| !s.tombstoned) {
                return Err(LivePatchError::IntegrityViolation {
                    reason: format!(
                        "signature change requires cross-unit recompilation of caller `{}` ({caller_id:?})",
                        cur.name
                    ),
                });
            }
        }
        let _ = undo;
        Ok(plan)
    }
}

fn empty_diff_plan() -> ReactiveDiffPlan {
    ReactiveDiffPlan {
        checkpoint: ChangeCheckpoint::AlphaCutoff,
        alpha_cutoff: Vec::new(),
        body_only_changed: Vec::new(),
        interface_dirty_cone: Vec::new(),
        downstream_alpha_cutoffs: Vec::new(),
        changed_slots: BTreeSet::new(),
        invalidated_specializations: BTreeSet::new(),
        invalidated_retained_ports: BTreeSet::new(),
    }
}

pub(crate) fn rollback_code_only(code: &mut LiveCodeTable, undo: PatchUndo) {
    for (slot, pre) in undo.slot_pre {
        code.slots.insert(slot, pre);
    }
    for (slot, name) in undo.added_slots {
        code.slots.remove(&slot);
        code.by_name.remove(&name);
    }
    for (name, slot) in undo.removed_names {
        code.by_name.insert(name, slot);
    }
    code.retired_pages.truncate(undo.retired_mark);
    code.current_epoch = undo.epoch_mark;
    for ep in undo.added_epoch_mappings {
        code.patch_epoch_to_eval_epoch.remove(&ep);
    }
    rollback_eval_ops(&mut code.eval_table, undo.eval_ops);
}
