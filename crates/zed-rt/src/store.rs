//! Declarative generation-stamped transactional store (`design/03-06 §6.8`, `F-20`).
//!
//! Enforces compile-time pinned schema validation, `O(|cols|)` catalog handshakes,
//! persistent-snapshot MVCC isolation, fail-closed generation overflow checking,
//! and zero-alloc Step-2 `onAbort(rollback)` unwinding via [`crate::iter_drop::ResourceFinalizerRegistry`].

#![forbid(unsafe_code)]

mod slots;
mod snap;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::iter_drop::ResourceId;
pub use crate::store_handshake::{CatalogHandshakeReport, verify_catalog_handshake};
pub use crate::store_schema::{
    StoreAccessMode, StoreColType, StoreColumn, StoreError, StoreKind, StoreRow, StoreSchema,
    StoreValue,
};
pub use crate::store_txn::{StoreTxn, TxnLifecycleState, TxnWrite, UnconsumedTxnViolation};

use slots::TxnSlotTable;
pub(crate) use snap::SnapshotRoot;
use snap::{EMPTY_NODE, PersistentRowMap};

static NEXT_STORE_ID: AtomicU64 = AtomicU64::new(1);

/// Generation-stamped transactional store with MVCC snapshot isolation (`F-20`),
/// write-write/unique collision checks, fail-closed overflow, and zero-alloc `onAbort`.
#[derive(Clone, Debug)]
pub struct Store {
    store_id: u64,
    schema: StoreSchema,
    generation: u64,
    rows: PersistentRowMap,
    live_row_count: usize,
    unique_indexes: Vec<BTreeMap<StoreValue, String>>,
    txns: TxnSlotTable,
}

impl Store {
    /// Creates an empty transactional store governed by `schema` at generation `0`.
    #[must_use]
    pub fn new(schema: StoreSchema) -> Self {
        Self::with_initial_generation(schema, 0)
    }

    /// Creates an empty store governed by `schema` starting at persisted `generation`.
    #[must_use]
    pub fn with_initial_generation(schema: StoreSchema, generation: u64) -> Self {
        let unique_indexes = (0..schema.unique_cols().len())
            .map(|_| BTreeMap::new())
            .collect();
        Self {
            store_id: NEXT_STORE_ID.fetch_add(1, Ordering::Relaxed),
            schema,
            generation,
            rows: PersistentRowMap::new(),
            live_row_count: 0,
            unique_indexes,
            txns: TxnSlotTable::new(),
        }
    }

    /// Globally unique identifier stamped on every [`StoreTxn`] opened against this store.
    #[must_use]
    pub const fn store_id(&self) -> u64 {
        self.store_id
    }

    /// Number of allocated transaction slots (bounded by peak concurrent active transactions).
    #[must_use]
    pub const fn txn_slot_count(&self) -> usize {
        self.txns.slot_count()
    }

    /// Creates a store only after verifying the startup catalog handshake between
    /// `pinned_program` and `live_catalog` (`#contractMismatch` on drift).
    pub fn with_catalog_handshake(
        pinned_program: StoreSchema,
        live_catalog: &StoreSchema,
        mode: StoreAccessMode,
        used_columns: Option<&[&str]>,
    ) -> Result<(Self, CatalogHandshakeReport), StoreError> {
        let report = verify_catalog_handshake(&pinned_program, live_catalog, mode, used_columns)?;
        Ok((Self::new(pinned_program), report))
    }

    /// Declarative schema pinned to this store.
    #[must_use]
    pub const fn schema(&self) -> &StoreSchema {
        &self.schema
    }

    /// Current monotonically increasing commit generation (`0` initially).
    #[must_use]
    pub const fn generation(&self) -> u64 {
        self.generation
    }

    /// Number of currently live (non-deleted) rows in the store.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.live_row_count
    }

    /// Returns `true` iff the store holds zero live rows.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.live_row_count == 0
    }

    /// Looks up live row `key`, returning `StoreError::NotFound` if absent or deleted.
    pub fn get(&self, key: &str) -> Result<&StoreRow, StoreError> {
        self.get_in_snapshot(self.rows.current_root(), key)
    }

    /// Number of persistent snapshot arena nodes allocated in this store.
    #[must_use]
    pub fn snapshot_arena_nodes(&self) -> usize {
        self.rows.arena_node_count()
    }

    pub(crate) const fn current_snapshot_root(&self) -> SnapshotRoot {
        self.rows.current_root()
    }

    pub(crate) fn get_in_snapshot(
        &self,
        snapshot_root: SnapshotRoot,
        key: &str,
    ) -> Result<&StoreRow, StoreError> {
        self.rows
            .get_at(snapshot_root, key)
            .and_then(|entry| entry.row.as_ref())
            .ok_or_else(|| StoreError::NotFound {
                key: key.to_owned(),
            })
    }

    pub(crate) fn is_active_snapshot(
        &self,
        store_id: u64,
        slot_idx: usize,
        txn_id: u64,
        snapshot_root: SnapshotRoot,
    ) -> bool {
        self.store_id == store_id
            && self
                .txns
                .is_active_snapshot(slot_idx, txn_id, snapshot_root)
    }

    /// Number of currently open (unconsumed) transactions.
    #[must_use]
    pub const fn active_txn_count(&self) -> usize {
        self.txns.active_count()
    }

    /// Cumulative committed transactions.
    #[must_use]
    pub const fn committed_count(&self) -> u64 {
        self.txns.committed_count()
    }

    /// Cumulative explicitly rolled-back transactions (including failed commits).
    #[must_use]
    pub const fn rolled_back_count(&self) -> u64 {
        self.txns.rolled_back_count()
    }

    /// Cumulative transactions rolled back by Step-2 `onAbort(rollback)`.
    #[must_use]
    pub const fn aborted_count(&self) -> u64 {
        self.txns.aborted_count()
    }

    /// Returns the lifecycle state of `txn_id` if still retained in a slot, or `None`.
    #[must_use]
    pub fn txn_state(&self, txn_id: u64) -> Option<TxnLifecycleState> {
        self.txns.state_of(txn_id)
    }

    /// Audits that zero transactions remain unconsumed after a scope exits.
    pub fn audit_unconsumed_txns(&self) -> Result<(), Vec<UnconsumedTxnViolation>> {
        self.txns.audit_unconsumed()
    }

    pub(crate) fn alloc_txn_slot(&mut self, snapshot_root: SnapshotRoot) -> (usize, u64) {
        self.txns.alloc(snapshot_root)
    }

    pub(crate) fn bind_txn_resource(&mut self, slot_idx: usize, resource_id: ResourceId) {
        self.txns.bind_resource(slot_idx, resource_id);
    }

    pub(crate) fn mark_rolled_back(
        &mut self,
        slot_idx: usize,
        txn_id: u64,
    ) -> Result<(), StoreError> {
        self.txns.mark_rolled_back(slot_idx, txn_id)
    }

    /// Zero-allocation Step-2 `onAbort(rollback)` finalizer callback invoked by
    /// `ResourceFinalizerRegistry::release_all` on abnormal shutdown.
    pub(crate) fn on_abort_finalize(&mut self, store_id: u64, slot_idx: usize, txn_id: u64) {
        if self.store_id == store_id {
            self.txns.on_abort(slot_idx, txn_id);
        }
    }

    pub(crate) fn apply_commit_ops(
        &mut self,
        slot_idx: usize,
        txn_id: u64,
        base_gen: u64,
        mut writes: BTreeMap<String, TxnWrite>,
    ) -> Result<u64, StoreError> {
        self.txns.check_active(slot_idx, txn_id)?;
        let Some(next_gen) = self.generation.checked_add(1) else {
            let _ = self.txns.mark_rolled_back(slot_idx, txn_id);
            return Err(StoreError::GenerationOverflow);
        };
        if writes.len() == 1
            && let Some((key, op)) = writes.pop_first()
        {
            return self.apply_single_commit(slot_idx, txn_id, base_gen, next_gen, key, op);
        }
        if let Err(err) = self.validate_commit_batch(base_gen, &writes) {
            let _ = self.txns.mark_rolled_back(slot_idx, txn_id);
            return Err(err);
        }
        let in_place = self.txns.active_count() == 1;
        self.generation = next_gen;
        self.apply_validated_writes(next_gen, writes, in_place);
        self.txns.finish_commit(slot_idx, txn_id);
        Ok(next_gen)
    }

    fn apply_single_commit(
        &mut self,
        slot_idx: usize,
        txn_id: u64,
        base_gen: u64,
        next_gen: u64,
        key: String,
        op: TxnWrite,
    ) -> Result<u64, StoreError> {
        if let TxnWrite::Put(ref row) = op
            && let Err(err) = self
                .schema
                .validate_row_for_write(row)
                .and_then(|()| self.validate_unique_single(&key, row))
        {
            let _ = self.txns.mark_rolled_back(slot_idx, txn_id);
            return Err(err);
        }
        let path = self.rows.search_latest(&key);
        if path.found != EMPTY_NODE {
            let existing = self.rows.entry_at(path.found);
            if existing.write_gen > base_gen {
                let write_gen = existing.write_gen;
                let _ = self.txns.mark_rolled_back(slot_idx, txn_id);
                return Err(StoreError::Collision {
                    key,
                    detail: format!(
                        "optimistic write conflict: row modified at generation {write_gen} > base {base_gen}"
                    ),
                });
            }
            if let Some(old_row) = existing.row.as_ref() {
                update_unique_bindings(
                    self.schema.unique_cols(),
                    &mut self.unique_indexes,
                    None,
                    old_row,
                );
                self.live_row_count = self.live_row_count.saturating_sub(1);
            }
        }
        let in_place = self.txns.active_count() == 1;
        match op {
            TxnWrite::Put(row) => {
                update_unique_bindings(
                    self.schema.unique_cols(),
                    &mut self.unique_indexes,
                    Some(&key),
                    &row,
                );
                self.live_row_count += 1;
                self.rows
                    .apply_at_path(path, key, Some(row), next_gen, in_place);
            }
            TxnWrite::Delete => {
                self.rows.apply_at_path(path, key, None, next_gen, in_place);
            }
        }
        self.generation = next_gen;
        self.txns.finish_commit(slot_idx, txn_id);
        Ok(next_gen)
    }

    fn validate_unique_single(&self, key: &str, row: &StoreRow) -> Result<(), StoreError> {
        for (col_idx, unique_col) in self.schema.unique_cols().iter().enumerate() {
            let Some(val) = row.get(unique_col) else {
                continue;
            };
            if val.is_null() {
                continue;
            }
            if let Some(owner_key) = self.unique_indexes[col_idx].get(val)
                && owner_key != key
            {
                return Err(StoreError::Collision {
                    key: key.to_owned(),
                    detail: format!(
                        "unique column `{unique_col}` already owned by key `{owner_key}`"
                    ),
                });
            }
        }
        Ok(())
    }

    fn validate_commit_batch(
        &self,
        base_gen: u64,
        writes: &BTreeMap<String, TxnWrite>,
    ) -> Result<(), StoreError> {
        for (key, op) in writes {
            if let Some(entry) = self.rows.get_latest(key)
                && entry.write_gen > base_gen
            {
                return Err(StoreError::Collision {
                    key: key.clone(),
                    detail: format!(
                        "optimistic write conflict: row modified at generation {} > base {}",
                        entry.write_gen, base_gen
                    ),
                });
            }
            if let TxnWrite::Put(row) = op {
                self.schema.validate_row_for_write(row)?;
            }
        }
        self.validate_unique_constraints(writes)
    }

    fn validate_unique_constraints(
        &self,
        writes: &BTreeMap<String, TxnWrite>,
    ) -> Result<(), StoreError> {
        for (col_idx, unique_col) in self.schema.unique_cols().iter().enumerate() {
            let mut batch_seen: BTreeSet<&StoreValue> = BTreeSet::new();
            let existing_idx = &self.unique_indexes[col_idx];
            for (key, op) in writes {
                let TxnWrite::Put(row) = op else {
                    continue;
                };
                let Some(val) = row.get(unique_col) else {
                    continue;
                };
                if val.is_null() {
                    continue;
                }
                if !batch_seen.insert(val) {
                    return Err(StoreError::Collision {
                        key: key.clone(),
                        detail: format!(
                            "duplicate unique value in column `{unique_col}` within transaction"
                        ),
                    });
                }
                if let Some(owner_key) = existing_idx.get(val)
                    && owner_key != key
                    && !writes.contains_key(owner_key)
                {
                    return Err(StoreError::Collision {
                        key: key.clone(),
                        detail: format!(
                            "unique column `{unique_col}` already owned by key `{owner_key}`"
                        ),
                    });
                }
            }
        }
        Ok(())
    }

    fn apply_validated_writes(
        &mut self,
        next_gen: u64,
        writes: BTreeMap<String, TxnWrite>,
        in_place: bool,
    ) {
        let unique_cols = self.schema.unique_cols();
        for key in writes.keys() {
            if let Some(old_row) = self.rows.get_latest(key).and_then(|e| e.row.as_ref()) {
                update_unique_bindings(unique_cols, &mut self.unique_indexes, None, old_row);
                self.live_row_count = self.live_row_count.saturating_sub(1);
            }
        }
        for (key, op) in writes {
            match op {
                TxnWrite::Put(row) => {
                    update_unique_bindings(unique_cols, &mut self.unique_indexes, Some(&key), &row);
                    self.live_row_count += 1;
                    self.rows.upsert(key, Some(row), next_gen, in_place);
                }
                TxnWrite::Delete => {
                    self.rows.upsert(key, None, next_gen, in_place);
                }
            }
        }
    }
}

fn update_unique_bindings(
    unique_cols: &[String],
    unique_indexes: &mut [BTreeMap<StoreValue, String>],
    insert_key: Option<&str>,
    row: &StoreRow,
) {
    for (col_idx, col) in unique_cols.iter().enumerate() {
        if let Some(val) = row.get(col)
            && !val.is_null()
        {
            match insert_key {
                Some(k) => {
                    unique_indexes[col_idx].insert(val.clone(), k.to_owned());
                }
                None => {
                    unique_indexes[col_idx].remove(val);
                }
            }
        }
    }
}
