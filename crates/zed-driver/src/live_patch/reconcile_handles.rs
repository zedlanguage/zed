//! Transactional closure reclamation and external `RetainedHandle` reconciliation
//! for [`super::reconcile::LiveValueStore`] (`design/05-08 §3.2`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::Digest;
use zed_rt::RtHeap;

use crate::live_patch::code_table::LiveCodeTable;
use crate::live_patch::reconcile::{LiveClosure, LiveValueStore, release_word};
use crate::live_patch::txn::PatchUndo;
use crate::live_patch::types::{FnSlotId, HandleId, LivePatchError, LivePatchReport};

impl LiveValueStore {
    /// Reconciles live closures in `O(|dirty_cone|)` via `closures_by_slot` index:
    /// unchanged-sig/capture closures upgrade in place; changed or removed-fn closures
    /// are reclaimed from both maps and drop `env_words` via Perceus RC.
    pub fn reconcile_closures(
        &mut self,
        heap: &mut RtHeap,
        code: &LiveCodeTable,
        changed_slots: &BTreeSet<FnSlotId>,
        removed_slots: &BTreeSet<FnSlotId>,
        new_capture_layouts: &BTreeMap<FnSlotId, Digest>,
        report: &mut LivePatchReport,
    ) -> Result<Vec<u64>, LivePatchError> {
        self.reconcile_closures_with_undo(
            heap,
            code,
            changed_slots,
            removed_slots,
            new_capture_layouts,
            None,
            report,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "reconciles live closures with optional transactional undo deferral"
    )]
    pub(crate) fn reconcile_closures_with_undo(
        &mut self,
        heap: &mut RtHeap,
        code: &LiveCodeTable,
        changed_slots: &BTreeSet<FnSlotId>,
        removed_slots: &BTreeSet<FnSlotId>,
        new_capture_layouts: &BTreeMap<FnSlotId, Digest>,
        mut undo: Option<&mut PatchUndo>,
        report: &mut LivePatchReport,
    ) -> Result<Vec<u64>, LivePatchError> {
        let mut stale_ids = Vec::new();
        for &slot in removed_slots {
            if let Some(cids) = self.closures_by_slot.remove(&slot) {
                for cid in cids {
                    if let Some(cl) = self.closures.remove(&cid) {
                        retire_stale_closure(heap, cl, undo.as_deref_mut(), report)?;
                        stale_ids.push(cid);
                    }
                }
            }
        }
        for &slot in changed_slots {
            if removed_slots.contains(&slot) {
                continue;
            }
            let Some(cids) = self.closures_by_slot.remove(&slot) else {
                continue;
            };
            let resolved_sig = code.resolve_callable(slot).ok().map(|s| s.sig_hash);
            let new_cap = new_capture_layouts.get(&slot).copied();
            let mut surviving = Vec::new();
            for cid in cids {
                let keep = self.closures.get(&cid).is_some_and(|cl| {
                    cl.active
                        && resolved_sig.is_some_and(|s| s == cl.sig_hash)
                        && new_cap.is_none_or(|h| h == cl.capture_layout_hash)
                });
                if keep {
                    report.closures_upgraded_in_place += 1;
                    surviving.push(cid);
                } else if let Some(cl) = self.closures.remove(&cid) {
                    retire_stale_closure(heap, cl, undo.as_deref_mut(), report)?;
                    stale_ids.push(cid);
                }
            }
            if !surviving.is_empty() {
                self.closures_by_slot.insert(slot, surviving);
            }
        }
        Ok(stale_ids)
    }

    /// Reconciles external `RetainedHandle`s in `O(|dirty_handles|)` via `handles_by_slot`
    /// and `invalidated_handles` without scanning Clean handles.
    pub fn reconcile_handles(
        &mut self,
        invalidated_handles: &BTreeSet<HandleId>,
        removed_slots: &BTreeSet<FnSlotId>,
        new_descriptors: &BTreeMap<HandleId, Digest>,
        report: &mut LivePatchReport,
    ) {
        self.reconcile_handles_with_undo(
            invalidated_handles,
            removed_slots,
            new_descriptors,
            None,
            report,
        );
    }

    pub(crate) fn reconcile_handles_with_undo(
        &mut self,
        invalidated_handles: &BTreeSet<HandleId>,
        removed_slots: &BTreeSet<FnSlotId>,
        new_descriptors: &BTreeMap<HandleId, Digest>,
        mut undo: Option<&mut PatchUndo>,
        report: &mut LivePatchReport,
    ) {
        for &slot in removed_slots {
            if let Some(hids) = self.handles_by_slot.remove(&slot) {
                for &hid in &hids {
                    if let Some(entry) = self.handles.get_mut(&hid)
                        && entry.active
                    {
                        if let Some(u) = undo.as_deref_mut() {
                            u.handle_pre
                                .push((hid, entry.active, entry.descriptor_digest));
                        }
                        entry.active = false;
                        report.retained_handles_released += 1;
                    }
                }
                if let Some(u) = undo.as_deref_mut() {
                    u.removed_handles_by_slot.push((slot, hids));
                }
            }
        }
        for &hid in invalidated_handles {
            if let Some(entry) = self.handles.get_mut(&hid)
                && entry.active
            {
                if entry.diffable {
                    if let Some(&next_desc) = new_descriptors.get(&hid) {
                        if let Some(u) = undo.as_deref_mut() {
                            u.handle_pre
                                .push((hid, entry.active, entry.descriptor_digest));
                        }
                        entry.descriptor_digest = next_desc;
                        report.retained_handles_patched += 1;
                    }
                } else {
                    if let Some(u) = undo.as_deref_mut() {
                        u.handle_pre
                            .push((hid, entry.active, entry.descriptor_digest));
                    }
                    entry.active = false;
                    report.retained_handles_released += 1;
                }
            }
        }
    }
}

fn retire_stale_closure(
    heap: &mut RtHeap,
    mut closure: LiveClosure,
    undo: Option<&mut PatchUndo>,
    report: &mut LivePatchReport,
) -> Result<(), LivePatchError> {
    report.values_dropped_perceus += closure.env_words.len();
    report.closures_stale_dropped += 1;
    if let Some(u) = undo {
        u.removed_closures.push(closure);
        return Ok(());
    }
    closure.active = false;
    for w in closure.env_words.drain(..) {
        release_word(heap, w)?;
    }
    Ok(())
}
