//! Provenance-coned, leak-free live value, closure, and retained-handle
//! reconciliation (`ReconcileState`, `design/05-08 §3`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use zed_hash::Digest;
use zed_rt::{OwnedWord, RtHeap};

use crate::live_patch::code_table::LiveCodeTable;
use crate::live_patch::migrate::{
    LiveRecordValue, MigrateOutcome, SchemaMigratePlan, apply_record_migration,
};
use crate::live_patch::types::{
    FnSlotId, HandleId, LivePatchError, LivePatchReport, ValId, compute_word_digest,
};

/// Provenance-coned classification assigned to each live runtime value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ValuePartition {
    /// Untouched `O(1)` reuse with zero RC churn and zero recomputation.
    Clean,
    /// Producer changed; verify content digest with early cutoff.
    Verify,
    /// Schema-compatible structural record migrated via `SchemaMigratePlan`.
    Migrate,
    /// Producer removed, incompatible type, or orphaned; drop via Perceus RC.
    StaleOrphan,
}

/// Cached memo / reactive value cell backed by a real Perceus RC [`OwnedWord`].
#[derive(Debug)]
pub struct MemoCell {
    /// Unique cell identifier.
    pub val_id: ValId,
    /// Producing function slot.
    pub producer: FnSlotId,
    /// Producer α-hash that computed `value`.
    pub producer_alpha: Digest,
    /// Content digest of input arguments.
    pub args_digest: Digest,
    /// Owned Perceus RC value residing in `RtHeap`.
    pub value: OwnedWord,
    /// BLAKE3 content digest of `value` for exact early-cutoff comparison.
    pub val_digest: Digest,
    /// Direct downstream memo cells that depend on this cell.
    pub dependents: Vec<ValId>,
    /// Last assigned partition during reconciliation.
    pub partition: ValuePartition,
}

/// Live closure referencing a logical [`FnSlotId`] and owned capture words.
#[derive(Debug)]
pub struct LiveClosure {
    /// Unique closure handle identifier.
    pub id: u64,
    /// Target function slot.
    pub fn_slot: FnSlotId,
    /// Signature hash expected by this closure.
    pub sig_hash: Digest,
    /// Capture environment layout hash.
    pub capture_layout_hash: Digest,
    /// Captured `RtHeap` values owned by this closure.
    pub env_words: Vec<OwnedWord>,
    /// Current closure validity state (`false` once tombstoned/dropped).
    pub active: bool,
}

/// Tracked external linear handle (`RetainedHandle`, `design/05-08 §3.2(3)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RetainedHandleEntry {
    /// Unique external resource handle identifier.
    pub handle_id: HandleId,
    /// Function slot whose descriptor owns this handle.
    pub owner_slot: FnSlotId,
    /// Static descriptor digest of the external resource.
    pub descriptor_digest: Digest,
    /// Whether this handle supports in-place `RetainedPort::patch` diffs.
    pub diffable: bool,
    /// Whether this handle is currently live (retained and not released).
    pub active: bool,
}

/// Indexed provenance-coned value, record, closure, and handle store backed by
/// real Perceus RC [`RtHeap`] ownership.
#[derive(Debug, Default)]
pub struct LiveValueStore {
    cells: BTreeMap<ValId, MemoCell>,
    by_producer: BTreeMap<FnSlotId, Vec<ValId>>,
    records: BTreeMap<ValId, LiveRecordValue>,
    closures: BTreeMap<u64, LiveClosure>,
    closures_by_slot: BTreeMap<FnSlotId, Vec<u64>>,
    handles: BTreeMap<HandleId, RetainedHandleEntry>,
    handles_by_slot: BTreeMap<FnSlotId, Vec<HandleId>>,
    next_val_id: u64,
    next_closure_id: u64,
}

impl LiveValueStore {
    /// Creates an empty [`LiveValueStore`].
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of live cached memo cells.
    #[must_use]
    pub fn cell_count(&self) -> usize {
        self.cells.len()
    }

    /// Number of active retained handles.
    #[must_use]
    pub fn active_handle_count(&self) -> usize {
        self.handles.values().filter(|h| h.active).count()
    }

    /// Reads an immutable memo cell by ID.
    #[must_use]
    pub fn get_cell(&self, id: ValId) -> Option<&MemoCell> {
        self.cells.get(&id)
    }

    /// Reads an immutable structural record by ID.
    #[must_use]
    pub fn get_record(&self, id: ValId) -> Option<&LiveRecordValue> {
        self.records.get(&id)
    }

    /// Reads an immutable live closure by ID.
    #[must_use]
    pub fn get_closure(&self, id: u64) -> Option<&LiveClosure> {
        self.closures.get(&id)
    }

    /// Reads a retained handle entry by ID.
    #[must_use]
    pub fn get_handle(&self, id: HandleId) -> Option<&RetainedHandleEntry> {
        self.handles.get(&id)
    }

    /// Inserts a cached memo cell produced by `producer` with Perceus RC ownership.
    pub fn insert_memo_cell(
        &mut self,
        heap: &RtHeap,
        producer: FnSlotId,
        producer_alpha: Digest,
        args_digest: Digest,
        value: OwnedWord,
    ) -> Result<ValId, LivePatchError> {
        let val_digest = compute_word_digest(heap, &value)?;
        let val_id = ValId(self.next_val_id);
        self.next_val_id += 1;
        self.by_producer.entry(producer).or_default().push(val_id);
        self.cells.insert(
            val_id,
            MemoCell {
                val_id,
                producer,
                producer_alpha,
                args_digest,
                value,
                val_digest,
                dependents: Vec::new(),
                partition: ValuePartition::Clean,
            },
        );
        Ok(val_id)
    }

    /// Links `dependent` as a downstream consumer of `upstream` for dirty propagation.
    pub fn add_cell_dependency(&mut self, upstream: ValId, dependent: ValId) -> bool {
        if let Some(cell) = self.cells.get_mut(&upstream) {
            cell.dependents.push(dependent);
            return true;
        }
        false
    }

    /// Registers a live structural record value backed by `RtHeap` owned fields.
    pub fn insert_record(&mut self, record: LiveRecordValue) -> ValId {
        let id = ValId(self.next_val_id);
        self.next_val_id += 1;
        self.records.insert(id, record);
        id
    }

    /// Registers a live closure owning `env_words` on `RtHeap`.
    pub fn insert_closure(
        &mut self,
        fn_slot: FnSlotId,
        sig_hash: Digest,
        capture_layout_hash: Digest,
        env_words: Vec<OwnedWord>,
    ) -> u64 {
        let id = self.next_closure_id;
        self.next_closure_id += 1;
        self.closures_by_slot.entry(fn_slot).or_default().push(id);
        self.closures.insert(
            id,
            LiveClosure {
                id,
                fn_slot,
                sig_hash,
                capture_layout_hash,
                env_words,
                active: true,
            },
        );
        id
    }

    /// Registers an active external `RetainedHandle` bound to `owner_slot`.
    pub fn insert_handle(&mut self, entry: RetainedHandleEntry) {
        let owner = entry.owner_slot;
        let hid = entry.handle_id;
        if self.handles.insert(hid, entry).is_none() {
            self.handles_by_slot.entry(owner).or_default().push(hid);
        }
    }

    /// Reconciles cached memo cells in `O(|dirty_cone|)` without scanning `Clean` cells.
    pub fn reconcile_memo_cells(
        &mut self,
        heap: &mut RtHeap,
        code: &LiveCodeTable,
        changed_slots: &BTreeSet<FnSlotId>,
        removed_slots: &BTreeSet<FnSlotId>,
        eval_cell: &dyn Fn(FnSlotId, Digest, &mut RtHeap) -> Result<OwnedWord, LivePatchError>,
        report: &mut LivePatchReport,
    ) -> Result<(), LivePatchError> {
        let total_before = self.cells.len();
        let mut queue = VecDeque::new();
        let mut queued = BTreeSet::new();
        for &slot in changed_slots.iter().chain(removed_slots.iter()) {
            if let Some(ids) = self.by_producer.get(&slot) {
                for &vid in ids {
                    if queued.insert(vid) {
                        queue.push_back(vid);
                    }
                }
            }
        }
        let mut touched = 0usize;
        while let Some(vid) = queue.pop_front() {
            if let Some(next_deps) =
                self.reconcile_one_cell(heap, code, vid, removed_slots, eval_cell, report)?
            {
                touched += 1;
                for dep in next_deps {
                    if queued.insert(dep) {
                        queue.push_back(dep);
                    }
                }
            }
        }
        for &slot in removed_slots {
            self.by_producer.remove(&slot);
        }
        report.values_reused_o1 += total_before.saturating_sub(touched);
        Ok(())
    }

    fn reconcile_one_cell(
        &mut self,
        heap: &mut RtHeap,
        code: &LiveCodeTable,
        vid: ValId,
        removed_slots: &BTreeSet<FnSlotId>,
        eval_cell: &dyn Fn(FnSlotId, Digest, &mut RtHeap) -> Result<OwnedWord, LivePatchError>,
        report: &mut LivePatchReport,
    ) -> Result<Option<Vec<ValId>>, LivePatchError> {
        let std::collections::btree_map::Entry::Occupied(mut occ) = self.cells.entry(vid) else {
            return Ok(None);
        };
        let (producer, args_digest, old_digest, deps) = {
            let c = occ.get();
            (
                c.producer,
                c.args_digest,
                c.val_digest,
                c.dependents.clone(),
            )
        };
        let producer_alpha = match code.resolve_callable(producer) {
            Ok(slot_ref) if !removed_slots.contains(&producer) => Some(slot_ref.alpha_hash),
            _ => None,
        };
        let Some(next_alpha) = producer_alpha else {
            let removed = occ.remove();
            release_word(heap, removed.value)?;
            report.values_dropped_perceus += 1;
            return Ok(Some(deps));
        };
        let new_word = eval_cell(producer, args_digest, heap)?;
        let new_digest = compute_word_digest(heap, &new_word)?;
        let cell = occ.get_mut();
        if new_digest == old_digest {
            release_word(heap, new_word)?;
            cell.partition = ValuePartition::Clean;
            cell.producer_alpha = next_alpha;
            report.values_early_cutoff += 1;
            return Ok(Some(Vec::new()));
        }
        let old_word = std::mem::replace(&mut cell.value, new_word);
        release_word(heap, old_word)?;
        cell.val_digest = new_digest;
        cell.partition = ValuePartition::Verify;
        cell.producer_alpha = next_alpha;
        report.values_migrated += 1;
        report.values_dropped_perceus += 1;
        Ok(Some(deps))
    }

    /// Migrates structural record `val_id` via deterministic field-name [`SchemaMigratePlan`].
    pub fn migrate_record(
        &mut self,
        heap: &mut RtHeap,
        val_id: ValId,
        plan: &SchemaMigratePlan,
        report: &mut LivePatchReport,
    ) -> Result<MigrateOutcome, LivePatchError> {
        let Some(rec) = self.records.get_mut(&val_id) else {
            return Err(LivePatchError::IncompatibleMigration {
                field: "<record>".to_owned(),
                reason: format!("unknown record {val_id:?}"),
            });
        };
        apply_record_migration(heap, rec, plan, report)
    }

    /// Reconciles live closures in `O(|dirty_cone|)` via `closures_by_slot` index:
    /// unchanged-sig/capture closures upgrade in place; changed or removed-fn closures
    /// drop their `env_words` via Perceus without touching Clean closures.
    pub fn reconcile_closures(
        &mut self,
        heap: &mut RtHeap,
        code: &LiveCodeTable,
        changed_slots: &BTreeSet<FnSlotId>,
        removed_slots: &BTreeSet<FnSlotId>,
        new_capture_layouts: &BTreeMap<FnSlotId, Digest>,
        report: &mut LivePatchReport,
    ) -> Result<Vec<u64>, LivePatchError> {
        let mut stale_ids = Vec::new();
        for &slot in removed_slots {
            if let Some(cids) = self.closures_by_slot.remove(&slot) {
                for cid in cids {
                    if let Some(cl) = self.closures.get_mut(&cid)
                        && cl.active
                    {
                        drop_stale_closure(heap, cl, report)?;
                        stale_ids.push(cid);
                    }
                }
            }
        }
        for &slot in changed_slots {
            if removed_slots.contains(&slot) {
                continue;
            }
            let Some(cids) = self.closures_by_slot.get(&slot).cloned() else {
                continue;
            };
            let resolved_sig = code.resolve_callable(slot).ok().map(|s| s.sig_hash);
            let new_cap = new_capture_layouts.get(&slot).copied();
            for cid in cids {
                if let Some(cl) = self.closures.get_mut(&cid)
                    && cl.active
                {
                    let sig_ok = resolved_sig.is_some_and(|s| s == cl.sig_hash);
                    let cap_ok = new_cap.is_none_or(|h| h == cl.capture_layout_hash);
                    if sig_ok && cap_ok {
                        report.closures_upgraded_in_place += 1;
                    } else {
                        drop_stale_closure(heap, cl, report)?;
                        stale_ids.push(cid);
                    }
                }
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
        for &slot in removed_slots {
            if let Some(hids) = self.handles_by_slot.remove(&slot) {
                for hid in hids {
                    if let Some(entry) = self.handles.get_mut(&hid)
                        && entry.active
                    {
                        entry.active = false;
                        report.retained_handles_released += 1;
                    }
                }
            }
        }
        for &hid in invalidated_handles {
            if let Some(entry) = self.handles.get_mut(&hid)
                && entry.active
            {
                if entry.diffable {
                    entry.descriptor_digest = new_descriptors
                        .get(&hid)
                        .copied()
                        .unwrap_or(entry.descriptor_digest);
                    report.retained_handles_patched += 1;
                } else {
                    entry.active = false;
                    report.retained_handles_released += 1;
                }
            }
        }
    }

    /// Releases every owned [`OwnedWord`] in this store back to `heap` (for clean teardown).
    pub fn clear_all(&mut self, heap: &mut RtHeap) -> Result<(), LivePatchError> {
        for (_, cell) in std::mem::take(&mut self.cells) {
            release_word(heap, cell.value)?;
        }
        self.by_producer.clear();
        for (_, rec) in std::mem::take(&mut self.records) {
            for (_, (_, w)) in rec.fields {
                release_word(heap, w)?;
            }
        }
        for (_, cl) in std::mem::take(&mut self.closures) {
            for w in cl.env_words {
                release_word(heap, w)?;
            }
        }
        self.closures_by_slot.clear();
        for h in self.handles.values_mut() {
            h.active = false;
        }
        self.handles_by_slot.clear();
        Ok(())
    }
}

fn drop_stale_closure(
    heap: &mut RtHeap,
    closure: &mut LiveClosure,
    report: &mut LivePatchReport,
) -> Result<(), LivePatchError> {
    closure.active = false;
    for w in closure.env_words.drain(..) {
        release_word(heap, w)?;
        report.values_dropped_perceus += 1;
    }
    report.closures_stale_dropped += 1;
    Ok(())
}

pub(crate) fn release_word(heap: &mut RtHeap, word: OwnedWord) -> Result<(), LivePatchError> {
    match heap.release(word) {
        Ok(()) => Ok(()),
        Err(e) => Err(LivePatchError::HeapError(e.error.to_string())),
    }
}
