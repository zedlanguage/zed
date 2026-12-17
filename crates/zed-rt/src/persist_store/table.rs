//! Ordered MVCC table with flat-arena history chain, single-column and
//! composite unique-index enforcement, and zero-allocation history reclamation
//! (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

mod gc;

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};

use crate::store_schema::{StoreError, StoreRow, StoreValue};

use super::error::PersistError;
use super::format::WalOp;
use super::schema::{UniqueIndexDef, VersionedSchema};
use super::unique_index::{
    UniqueIndexMap, extract_index_tuple, insert_pre_tuples, insert_row_into_indexes,
    remove_row_from_indexes,
};

const NO_PREV: u32 = u32::MAX;

#[derive(Clone, Debug)]
struct RowSlot {
    current: Option<StoreRow>,
    write_gen: u64,
    prev_idx: u32,
}

#[derive(Clone, Debug)]
struct HistoryEntry {
    row: Option<StoreRow>,
    write_gen: u64,
    prev_idx: u32,
}

/// Deterministic `BTreeMap`-backed table with MVCC snapshot history and `O(1)` unique indexes.
#[derive(Clone, Debug)]
pub(crate) struct VersionedTable {
    rows: BTreeMap<String, RowSlot>,
    history: Vec<HistoryEntry>,
    history_keys: Vec<String>,
    unique_indexes: Vec<UniqueIndexMap>,
    live_row_count: usize,
    next_history_gc: usize,
    next_tombstone_gc: usize,
}

impl VersionedTable {
    pub(crate) fn new(unique_count: usize) -> Self {
        Self {
            rows: BTreeMap::new(),
            history: Vec::new(),
            history_keys: Vec::new(),
            unique_indexes: (0..unique_count).map(|_| UniqueIndexMap::new()).collect(),
            live_row_count: 0,
            next_history_gc: gc::MIN_HISTORY_GC,
            next_tombstone_gc: gc::MIN_TOMBSTONE_GC,
        }
    }

    pub(crate) const fn live_row_count(&self) -> usize {
        self.live_row_count
    }

    pub(crate) fn history_len(&self) -> usize {
        self.history.len()
    }

    pub(crate) fn tombstone_count(&self) -> usize {
        self.rows.len().saturating_sub(self.live_row_count)
    }

    /// Removes unreferenced delete tombstones once MVCC history has been reclaimed.
    pub(crate) fn compact_tombstones(&mut self) {
        self.rows
            .retain(|_, slot| slot.current.is_some() || slot.prev_idx != NO_PREV);
    }

    pub(crate) fn get_latest(&self, key: &str) -> Result<&StoreRow, PersistError> {
        self.rows
            .get(key)
            .and_then(|slot| slot.current.as_ref())
            .ok_or_else(|| {
                PersistError::Store(StoreError::NotFound {
                    key: key.to_owned(),
                })
            })
    }

    /// Reads `key` strictly as of `base_gen` in `O(log N)` time with zero heap allocation.
    pub(crate) fn get_at(&self, key: &str, base_gen: u64) -> Result<&StoreRow, PersistError> {
        let Some(slot) = self.rows.get(key) else {
            return Err(PersistError::Store(StoreError::NotFound {
                key: key.to_owned(),
            }));
        };
        if slot.write_gen <= base_gen {
            return slot.current.as_ref().ok_or_else(|| {
                PersistError::Store(StoreError::NotFound {
                    key: key.to_owned(),
                })
            });
        }
        let mut cur = slot.prev_idx;
        while cur != NO_PREV {
            let Some(entry) = self.history.get(cur as usize) else {
                break;
            };
            if entry.write_gen <= base_gen {
                return entry.row.as_ref().ok_or_else(|| {
                    PersistError::Store(StoreError::NotFound {
                        key: key.to_owned(),
                    })
                });
            }
            cur = entry.prev_idx;
        }
        Err(PersistError::Store(StoreError::NotFound {
            key: key.to_owned(),
        }))
    }

    /// Returns all currently live rows in canonical sorted key order for snapshotting/migration.
    pub(crate) fn live_rows_sorted(&self) -> Vec<(&str, u64, &StoreRow)> {
        let mut out = Vec::with_capacity(self.live_row_count);
        for (key, slot) in &self.rows {
            if let Some(row) = slot.current.as_ref() {
                out.push((key.as_str(), slot.write_gen, row));
            }
        }
        out
    }

    /// Returns all live primary keys in canonical sorted order.
    pub(crate) fn live_keys(&self) -> Vec<String> {
        let mut out = Vec::with_capacity(self.live_row_count);
        for (key, slot) in &self.rows {
            if slot.current.is_some() {
                out.push(key.clone());
            }
        }
        out
    }

    /// Validates an entire transaction batch BEFORE any WAL or state mutation.
    ///
    /// For single-write commits, returns the pre-extracted unique-index tuples so
    /// [`Self::apply_batch`] inserts them without re-extracting or re-allocating.
    pub(crate) fn validate_batch(
        &self,
        schema: &VersionedSchema,
        base_gen: u64,
        writes: &BTreeMap<String, WalOp>,
    ) -> Result<Option<Vec<Option<Vec<StoreValue>>>>, PersistError> {
        for (key, op) in writes {
            if let Some(slot) = self.rows.get(key)
                && slot.write_gen > base_gen
            {
                return Err(PersistError::Store(StoreError::Collision {
                    key: key.clone(),
                    detail: format!(
                        "optimistic write conflict: row modified at generation {} > base {base_gen}",
                        slot.write_gen
                    ),
                }));
            }
            if let WalOp::Put(row) = op {
                schema.schema().validate_row_for_write(row)?;
            }
        }
        self.validate_unique_batch(schema.all_unique_indexes(), writes)
    }

    fn validate_unique_batch(
        &self,
        indexes: &[UniqueIndexDef],
        writes: &BTreeMap<String, WalOp>,
    ) -> Result<Option<Vec<Option<Vec<StoreValue>>>>, PersistError> {
        if writes.len() == 1
            && let Some((key, WalOp::Put(row))) = writes.iter().next()
        {
            let mut extracted = Vec::with_capacity(indexes.len());
            for (idx_pos, idx_def) in indexes.iter().enumerate() {
                let tuple = extract_index_tuple(row, &idx_def.columns);
                if let Some(ref tup) = tuple
                    && let Some(owner_key) = self.unique_indexes[idx_pos].get(tup)
                    && owner_key != key.as_str()
                {
                    return Err(PersistError::UniqueCollision {
                        index_name: idx_def.name.clone(),
                        key: key.clone(),
                        detail: format!(
                            "unique index `{}` already owned by key `{owner_key}`",
                            idx_def.name
                        ),
                    });
                }
                extracted.push(tuple);
            }
            return Ok(Some(extracted));
        }

        for (idx_pos, idx_def) in indexes.iter().enumerate() {
            let existing = &self.unique_indexes[idx_pos];
            let mut batch_seen: BTreeSet<Vec<StoreValue>> = BTreeSet::new();
            for (key, op) in writes {
                let WalOp::Put(row) = op else {
                    continue;
                };
                let Some(tuple) = extract_index_tuple(row, &idx_def.columns) else {
                    continue;
                };
                if let Some(owner_key) = existing.get(&tuple)
                    && owner_key != key.as_str()
                    && !writes.contains_key(owner_key)
                {
                    return Err(PersistError::UniqueCollision {
                        index_name: idx_def.name.clone(),
                        key: key.clone(),
                        detail: format!(
                            "unique index `{}` already owned by key `{owner_key}`",
                            idx_def.name
                        ),
                    });
                }
                if !batch_seen.insert(tuple) {
                    return Err(PersistError::UniqueCollision {
                        index_name: idx_def.name.clone(),
                        key: key.clone(),
                        detail: format!(
                            "duplicate key tuple for unique index `{}` inside transaction",
                            idx_def.name
                        ),
                    });
                }
            }
        }
        Ok(None)
    }

    /// Applies an already-validated batch at `next_gen`, preserving MVCC history iff
    /// `preserve_history == true`.
    pub(crate) fn apply_batch(
        &mut self,
        indexes: &[UniqueIndexDef],
        next_gen: u64,
        mut writes: BTreeMap<String, WalOp>,
        preserve_history: bool,
        pre_tuples: Option<Vec<Option<Vec<StoreValue>>>>,
    ) {
        if writes.len() == 1
            && let Some((key, op)) = writes.pop_first()
        {
            self.apply_single_op(indexes, next_gen, key, op, preserve_history, pre_tuples);
            return;
        }
        for key in writes.keys() {
            if let Some(old_row) = self.rows.get(key).and_then(|s| s.current.as_ref()) {
                remove_row_from_indexes(indexes, &mut self.unique_indexes, old_row);
                self.live_row_count = self.live_row_count.saturating_sub(1);
            }
        }

        for (key, op) in writes {
            let new_row = match op {
                WalOp::Put(row) => {
                    insert_row_into_indexes(indexes, &mut self.unique_indexes, &key, &row);
                    self.live_row_count += 1;
                    Some(row)
                }
                WalOp::Delete => None,
            };
            self.upsert_slot(key, new_row, next_gen, preserve_history);
        }
    }

    fn apply_single_op(
        &mut self,
        indexes: &[UniqueIndexDef],
        next_gen: u64,
        key: String,
        op: WalOp,
        preserve_history: bool,
        pre_tuples: Option<Vec<Option<Vec<StoreValue>>>>,
    ) {
        let new_row = match op {
            WalOp::Put(row) => Some(row),
            WalOp::Delete => None,
        };
        match self.rows.entry(key) {
            Entry::Occupied(mut occ) => {
                if let Some(old_row) = occ.get().current.as_ref() {
                    remove_row_from_indexes(indexes, &mut self.unique_indexes, old_row);
                    self.live_row_count = self.live_row_count.saturating_sub(1);
                }
                if let Some(tuples) = pre_tuples {
                    insert_pre_tuples(&mut self.unique_indexes, occ.key(), tuples);
                    self.live_row_count += 1;
                }
                if preserve_history {
                    let key_str = occ.key().clone();
                    push_slot_history(
                        &mut self.history,
                        &mut self.history_keys,
                        occ.get_mut(),
                        key_str,
                    );
                }
                let slot = occ.get_mut();
                slot.current = new_row;
                slot.write_gen = next_gen;
            }
            Entry::Vacant(vac) => {
                let key_ref = vac.key();
                if let Some(tuples) = pre_tuples {
                    insert_pre_tuples(&mut self.unique_indexes, key_ref, tuples);
                    self.live_row_count += 1;
                }
                let prev_idx = push_vacant_history(
                    &mut self.history,
                    &mut self.history_keys,
                    key_ref,
                    preserve_history,
                );
                vac.insert(RowSlot {
                    current: new_row,
                    write_gen: next_gen,
                    prev_idx,
                });
            }
        }
    }

    /// Inserts a recovered row from snapshot or migration directly without history,
    /// rejecting duplicate primary keys and future `write_gen > snapshot_generation`.
    pub(crate) fn insert_recovered_row(
        &mut self,
        schema: &VersionedSchema,
        snapshot_generation: u64,
        key: String,
        write_gen: u64,
        row: StoreRow,
    ) -> Result<(), PersistError> {
        if write_gen > snapshot_generation {
            return Err(PersistError::CorruptHeader {
                detail: format!(
                    "snapshot row `{key}` has write_gen {write_gen} > \
                     snapshot generation {snapshot_generation}"
                ),
            });
        }
        if self.rows.contains_key(&key) {
            return Err(PersistError::CorruptHeader {
                detail: format!("duplicate primary key `{key}` in snapshot"),
            });
        }
        schema.schema().validate_row_for_write(&row)?;
        let indexes = schema.all_unique_indexes();
        for (idx_pos, idx_def) in indexes.iter().enumerate() {
            if let Some(tuple) = extract_index_tuple(&row, &idx_def.columns)
                && let Err(owner) =
                    self.unique_indexes[idx_pos].insert_if_vacant(tuple, key.clone())
            {
                remove_row_from_indexes(
                    &indexes[..idx_pos],
                    &mut self.unique_indexes[..idx_pos],
                    &row,
                );
                return Err(PersistError::UniqueCollision {
                    index_name: idx_def.name.clone(),
                    key,
                    detail: format!(
                        "unique index `{}` already owned by key `{owner}`",
                        idx_def.name
                    ),
                });
            }
        }
        self.live_row_count += 1;
        self.rows.insert(
            key,
            RowSlot {
                current: Some(row),
                write_gen,
                prev_idx: NO_PREV,
            },
        );
        Ok(())
    }

    /// Reclaims all MVCC undo-history entries with **zero heap allocation** once
    /// no concurrent transactions remain open.
    pub(crate) fn reclaim_history_zero_alloc(&mut self) {
        if self.history.is_empty() {
            return;
        }
        for key in &self.history_keys {
            if let Some(slot) = self.rows.get_mut(key) {
                slot.prev_idx = NO_PREV;
            }
        }
        self.history_keys.clear();
        self.history.clear();
    }

    fn upsert_slot(
        &mut self,
        key: String,
        new_row: Option<StoreRow>,
        next_gen: u64,
        preserve_history: bool,
    ) {
        match self.rows.entry(key) {
            Entry::Occupied(mut occ) => {
                let key_str = occ.key().clone();
                let slot = occ.get_mut();
                if preserve_history {
                    push_slot_history(&mut self.history, &mut self.history_keys, slot, key_str);
                }
                slot.current = new_row;
                slot.write_gen = next_gen;
            }
            Entry::Vacant(vac) => {
                let prev_idx = push_vacant_history(
                    &mut self.history,
                    &mut self.history_keys,
                    vac.key(),
                    preserve_history,
                );
                vac.insert(RowSlot {
                    current: new_row,
                    write_gen: next_gen,
                    prev_idx,
                });
            }
        }
    }
}

fn push_slot_history(
    history: &mut Vec<HistoryEntry>,
    history_keys: &mut Vec<String>,
    slot: &mut RowSlot,
    key: String,
) {
    let prev_row = slot.current.take();
    let prev_gen = slot.write_gen;
    let prev_link = slot.prev_idx;
    let hist_idx = history.len() as u32;
    history.push(HistoryEntry {
        row: prev_row,
        write_gen: prev_gen,
        prev_idx: prev_link,
    });
    if prev_link == NO_PREV {
        history_keys.push(key);
    }
    slot.prev_idx = hist_idx;
}

fn push_vacant_history(
    history: &mut Vec<HistoryEntry>,
    history_keys: &mut Vec<String>,
    key: &str,
    preserve_history: bool,
) -> u32 {
    if !preserve_history {
        return NO_PREV;
    }
    let hist_idx = history.len() as u32;
    history.push(HistoryEntry {
        row: None,
        write_gen: 0,
        prev_idx: NO_PREV,
    });
    history_keys.push(key.to_owned());
    hist_idx
}
