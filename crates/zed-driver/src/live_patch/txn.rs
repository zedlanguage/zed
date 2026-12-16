//! Atomic preflight validation and first-touch undo log for [`super::LivePatchEngine`]
//! transactions (`design/05-08 §4`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::Digest;
use zed_rt::{OwnedWord, PortCaps, RtHeap};

use crate::live_patch::code_table::{FnPatchSpec, LiveCodeTable, LiveFnSlot};
use crate::live_patch::engine::PatchRequest;
use crate::live_patch::reconcile::{
    LiveClosure, LiveValueStore, MemoCell, ValuePartition, release_word,
};
use crate::live_patch::types::{
    Epoch, FieldTypeTag, FnSlotId, HandleId, LivePatchCap, LivePatchError, ValId,
};
use crate::live_patch::wx_bridge::{EvalUndoOp, rollback_eval_ops};

/// Saved pre-image of a migrated structural record for transactional rollback.
pub(crate) struct RecordPreImage {
    pub(crate) val_id: ValId,
    pub(crate) old_schema_id: u64,
    pub(crate) surviving_old_types: Vec<(String, FieldTypeTag)>,
    pub(crate) dropped_fields: Vec<(String, (FieldTypeTag, OwnedWord))>,
    pub(crate) added_field_names: Vec<String>,
}

/// First-touch transactional undo log capturing only mutated slots, values, records,
/// closures, and handles (`O(|dirty_cone|)` overhead — never clones untouched state).
pub(crate) struct PatchUndo {
    pub(crate) slot_pre: BTreeMap<FnSlotId, LiveFnSlot>,
    pub(crate) added_slots: Vec<(FnSlotId, String)>,
    pub(crate) removed_names: Vec<(String, FnSlotId)>,
    pub(crate) retired_mark: usize,
    pub(crate) epoch_mark: u64,
    pub(crate) eval_ops: Vec<EvalUndoOp>,
    pub(crate) added_epoch_mappings: Vec<Epoch>,
    pub(crate) updated_cells: Vec<(ValId, OwnedWord, Digest, ValuePartition, Digest)>,
    pub(crate) meta_cells: Vec<(ValId, ValuePartition, Digest)>,
    pub(crate) removed_cells: Vec<MemoCell>,
    pub(crate) removed_by_producer: Vec<(FnSlotId, Vec<ValId>)>,
    pub(crate) migrated_records: Vec<RecordPreImage>,
    pub(crate) removed_closures: Vec<LiveClosure>,
    pub(crate) handle_pre: Vec<(HandleId, bool, Digest)>,
    pub(crate) removed_handles_by_slot: Vec<(FnSlotId, Vec<HandleId>)>,
}

impl PatchUndo {
    /// Starts a new undo transaction anchored at `code`'s current epoch and retired queue mark.
    pub(crate) fn new(code: &LiveCodeTable) -> Self {
        Self {
            slot_pre: BTreeMap::new(),
            added_slots: Vec::new(),
            removed_names: Vec::new(),
            retired_mark: code.retired_pages.len(),
            epoch_mark: code.current_epoch,
            eval_ops: Vec::new(),
            added_epoch_mappings: Vec::new(),
            updated_cells: Vec::new(),
            meta_cells: Vec::new(),
            removed_cells: Vec::new(),
            removed_by_producer: Vec::new(),
            migrated_records: Vec::new(),
            removed_closures: Vec::new(),
            handle_pre: Vec::new(),
            removed_handles_by_slot: Vec::new(),
        }
    }

    /// Saves the first-touch pre-image of `slot` if not yet recorded (ignoring newly added slots).
    pub(crate) fn record_slot(&mut self, code: &LiveCodeTable, slot: FnSlotId) {
        if self.added_slots.iter().any(|(s, _)| *s == slot) {
            return;
        }
        if let std::collections::btree_map::Entry::Vacant(v) = self.slot_pre.entry(slot)
            && let Some(cur) = code.slots.get(&slot)
        {
            v.insert(cur.clone());
        }
    }

    /// Records a newly inserted slot so rollback removes it cleanly.
    pub(crate) fn record_added_slot(&mut self, slot: FnSlotId, name: String) {
        self.added_slots.push((slot, name));
    }

    /// Records a removed `by_name` binding so rollback restores it.
    pub(crate) fn record_removed_name(&mut self, name: String, slot: FnSlotId) {
        self.removed_names.push((name, slot));
    }

    /// Commits the transaction by releasing all deferred replaced/dropped Perceus RC words.
    pub(crate) fn commit(self, heap: &mut RtHeap) -> Result<(), LivePatchError> {
        let mut first_err: Option<LivePatchError> = None;
        for (_, old_word, _, _, _) in self.updated_cells {
            if let Err(e) = release_word(heap, old_word) {
                first_err.get_or_insert(e);
            }
        }
        for cell in self.removed_cells {
            if let Err(e) = release_word(heap, cell.value) {
                first_err.get_or_insert(e);
            }
        }
        for rec in self.migrated_records {
            for (_, (_, w)) in rec.dropped_fields {
                if let Err(e) = release_word(heap, w) {
                    first_err.get_or_insert(e);
                }
            }
        }
        for cl in self.removed_closures {
            for w in cl.env_words {
                if let Err(e) = release_word(heap, w) {
                    first_err.get_or_insert(e);
                }
            }
        }
        match first_err {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    /// Rolls back all recorded code-table, memo-cell, record, closure, and handle mutations,
    /// releasing every newly staged Perceus RC word so `live_objects()` returns to pre-call state.
    pub(crate) fn rollback(
        mut self,
        code: &mut LiveCodeTable,
        values: &mut LiveValueStore,
        heap: &mut RtHeap,
    ) -> Result<(), LivePatchError> {
        let mut first_err: Option<LivePatchError> = None;
        for (slot, pre) in std::mem::take(&mut self.slot_pre) {
            code.slots.insert(slot, pre);
        }
        for (slot, name) in std::mem::take(&mut self.added_slots) {
            code.slots.remove(&slot);
            code.by_name.remove(&name);
        }
        for (name, slot) in std::mem::take(&mut self.removed_names) {
            code.by_name.insert(name, slot);
        }
        code.retired_pages.truncate(self.retired_mark);
        code.current_epoch = self.epoch_mark;
        for ep in std::mem::take(&mut self.added_epoch_mappings) {
            code.patch_epoch_to_eval_epoch.remove(&ep);
        }
        rollback_eval_ops(&mut code.eval_table, std::mem::take(&mut self.eval_ops));

        for (vid, old_word, old_dig, old_part, old_alpha) in
            std::mem::take(&mut self.updated_cells).into_iter().rev()
        {
            if let Some(cell) = values.cells.get_mut(&vid) {
                let staged = std::mem::replace(&mut cell.value, old_word);
                if let Err(e) = release_word(heap, staged) {
                    first_err.get_or_insert(e);
                }
                cell.val_digest = old_dig;
                cell.partition = old_part;
                cell.producer_alpha = old_alpha;
            }
        }
        for (vid, old_part, old_alpha) in std::mem::take(&mut self.meta_cells).into_iter().rev() {
            if let Some(cell) = values.cells.get_mut(&vid) {
                cell.partition = old_part;
                cell.producer_alpha = old_alpha;
            }
        }
        for cell in std::mem::take(&mut self.removed_cells) {
            values.cells.insert(cell.val_id, cell);
        }
        for (slot, vids) in std::mem::take(&mut self.removed_by_producer) {
            values.by_producer.insert(slot, vids);
        }
        self.rollback_records_closures_handles(values, heap, &mut first_err);
        match first_err {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    fn rollback_records_closures_handles(
        &mut self,
        values: &mut LiveValueStore,
        heap: &mut RtHeap,
        first_err: &mut Option<LivePatchError>,
    ) {
        for rec_pre in std::mem::take(&mut self.migrated_records).into_iter().rev() {
            if let Some(rec) = values.records.get_mut(&rec_pre.val_id) {
                for added_name in rec_pre.added_field_names {
                    if let Some((_, w)) = rec.fields.remove(&added_name)
                        && let Err(e) = release_word(heap, w)
                    {
                        first_err.get_or_insert(e);
                    }
                }
                for (fname, old_ty) in rec_pre.surviving_old_types {
                    if let Some((ty, _)) = rec.fields.get_mut(&fname) {
                        *ty = old_ty;
                    }
                }
                for (fname, pair) in rec_pre.dropped_fields {
                    rec.fields.insert(fname, pair);
                }
                rec.schema_id = rec_pre.old_schema_id;
            }
        }
        for cl in std::mem::take(&mut self.removed_closures) {
            values
                .closures_by_slot
                .entry(cl.fn_slot)
                .or_default()
                .push(cl.id);
            values.closures.insert(cl.id, cl);
        }
        for (slot, hids) in std::mem::take(&mut self.removed_handles_by_slot) {
            values.handles_by_slot.insert(slot, hids);
        }
        for (hid, active, desc) in std::mem::take(&mut self.handle_pre).into_iter().rev() {
            if let Some(entry) = values.handles.get_mut(&hid) {
                entry.active = active;
                entry.descriptor_digest = desc;
            }
        }
    }
}

fn is_deny_all_caps(c: &PortCaps) -> bool {
    !c.stdin
        && !c.stdout
        && !c.stderr
        && !c.clock
        && !c.log
        && !c.pmu
        && c.read_paths.is_empty()
        && c.write_paths.is_empty()
        && c.net_connect.is_empty()
        && c.net_listen.is_empty()
        && c.proc_spawn.is_empty()
        && c.env_vars.is_empty()
}

/// Validates splice authority, non-empty capability declaration on effectful specs,
/// grant containment, and non-zero verified ZIR digest (`design/05-08` Rule 3.2).
pub(crate) fn verify_patch_authority(
    cap: &LivePatchCap,
    spec: &FnPatchSpec,
) -> Result<(), LivePatchError> {
    if !cap.allow_splice {
        return Err(LivePatchError::CapabilityDenied {
            reason: format!("splice authority missing for `{}`", spec.name),
        });
    }
    if (spec.reads_external || spec.writes_external) && is_deny_all_caps(&spec.required_caps) {
        return Err(LivePatchError::CapabilityDenied {
            reason: format!(
                "function `{}` declares external port effects without required_caps",
                spec.name
            ),
        });
    }
    if !cap.contains_caps(&spec.required_caps) {
        return Err(LivePatchError::CapabilityDenied {
            reason: format!(
                "function `{}` requires caps beyond capability grant",
                spec.name
            ),
        });
    }
    if spec.verified_zir_digest == Digest::ZERO {
        return Err(LivePatchError::InvalidZir {
            name: spec.name.clone(),
            reason: "unverified zero ZIR digest rejected".to_owned(),
        });
    }
    Ok(())
}

/// Validates patch preconditions fail-closed before mutating any live state.
pub(crate) fn preflight(
    code: &LiveCodeTable,
    values: &LiveValueStore,
    req: &PatchRequest<'_>,
) -> Result<(), LivePatchError> {
    if !req.removed_slots.is_empty() && !req.cap.allow_splice {
        return Err(LivePatchError::CapabilityDenied {
            reason: "splice authority required for live_remove_fn".to_owned(),
        });
    }
    let mut removed = BTreeSet::new();
    for &slot in req.removed_slots {
        let _ = code.resolve_callable(slot)?;
        removed.insert(slot);
    }
    for &(slot, ref spec) in req.edits {
        if removed.contains(&slot) {
            return Err(LivePatchError::IntegrityViolation {
                reason: format!("slot {slot:?} cannot appear in both removed_slots and edits"),
            });
        }
        verify_patch_authority(req.cap, spec)?;
        let _ = code.resolve_callable(slot)?;
    }
    for &(val_id, _) in req.schema_migrations {
        if !values.has_record(val_id) {
            return Err(LivePatchError::IncompatibleMigration {
                field: "<record>".to_owned(),
                reason: format!("unknown record {val_id:?}"),
            });
        }
    }
    Ok(())
}
