//! Declarative generation-stamped transactional store (`design/03-06 §6.8`,
//! `R5-01a/resilience`).
//!
//! Combines compile-time pinned schema validation, `O(|cols|)` bidirectional
//! startup catalog handshakes, optimistic generation-based write-write and
//! unique-column collision detection (`#collision`), and linear
//! `mustConsume(by: [commit, rollback])` [`StoreTxn`] handles backed by
//! zero-allocation Step-2 `onAbort(rollback)` finalization via
//! [`crate::iter_drop::ResourceFinalizerRegistry`].

#![forbid(unsafe_code)]

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};

use crate::iter_drop::ResourceId;
pub use crate::store_handshake::{CatalogHandshakeReport, verify_catalog_handshake};
pub use crate::store_schema::{
    StoreAccessMode, StoreColType, StoreColumn, StoreError, StoreKind, StoreRow, StoreSchema,
    StoreValue,
};
pub use crate::store_txn::{StoreTxn, TxnLifecycleState, TxnWrite, UnconsumedTxnViolation};

#[derive(Clone, Debug)]
struct RowEntry {
    row: Option<StoreRow>,
    write_gen: u64,
}

#[derive(Clone, Copy, Debug)]
struct TxnSlot {
    state: TxnLifecycleState,
    resource_id: Option<ResourceId>,
}

/// Generation-stamped transactional store implementing MVCC write-write
/// collision detection, unique-column index enforcement, and zero-alloc
/// Step-2 `onAbort` transaction unwinding.
#[derive(Clone, Debug)]
pub struct Store {
    schema: StoreSchema,
    generation: u64,
    rows: BTreeMap<String, RowEntry>,
    live_row_count: usize,
    unique_indexes: Vec<BTreeMap<StoreValue, String>>,
    txn_slots: Vec<TxnSlot>,
    active_txn_count: usize,
    committed_count: u64,
    rolled_back_count: u64,
    aborted_count: u64,
}

impl Store {
    /// Creates an empty transactional store governed by `schema`.
    #[must_use]
    pub fn new(schema: StoreSchema) -> Self {
        let unique_indexes = (0..schema.unique_cols().len())
            .map(|_| BTreeMap::new())
            .collect();
        Self {
            schema,
            generation: 0,
            rows: BTreeMap::new(),
            live_row_count: 0,
            unique_indexes,
            txn_slots: Vec::new(),
            active_txn_count: 0,
            committed_count: 0,
            rolled_back_count: 0,
            aborted_count: 0,
        }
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
        self.rows
            .get(key)
            .and_then(|entry| entry.row.as_ref())
            .ok_or_else(|| StoreError::NotFound {
                key: key.to_owned(),
            })
    }

    /// Number of currently open (unconsumed) transactions.
    #[must_use]
    pub const fn active_txn_count(&self) -> usize {
        self.active_txn_count
    }

    /// Cumulative committed transactions.
    #[must_use]
    pub const fn committed_count(&self) -> u64 {
        self.committed_count
    }

    /// Cumulative explicitly rolled-back transactions (including failed commits).
    #[must_use]
    pub const fn rolled_back_count(&self) -> u64 {
        self.rolled_back_count
    }

    /// Cumulative transactions rolled back by Step-2 `onAbort(rollback)`.
    #[must_use]
    pub const fn aborted_count(&self) -> u64 {
        self.aborted_count
    }

    /// Returns the lifecycle state of `txn_id`, or `None` if unknown.
    #[must_use]
    pub fn txn_state(&self, txn_id: u64) -> Option<TxnLifecycleState> {
        usize::try_from(txn_id)
            .ok()
            .and_then(|idx| self.txn_slots.get(idx))
            .map(|slot| slot.state)
    }

    /// Audits that zero transactions remain unconsumed after a scope exits.
    ///
    /// Returns `Err` listing every transaction dropped without calling `commit`,
    /// `rollback`, or Step-2 `onAbort` stop-release.
    pub fn audit_unconsumed_txns(&self) -> Result<(), Vec<UnconsumedTxnViolation>> {
        if self.active_txn_count == 0 {
            return Ok(());
        }
        let contract = StoreTxn::contract();
        let mut violations = Vec::with_capacity(self.active_txn_count);
        for (idx, slot) in self.txn_slots.iter().enumerate() {
            if slot.state == TxnLifecycleState::Active
                && let Some(resource_id) = slot.resource_id
            {
                violations.push(UnconsumedTxnViolation {
                    txn_id: idx as u64,
                    resource_id,
                    else_msg: contract.else_msg.clone(),
                });
            }
        }
        Err(violations)
    }

    pub(crate) fn alloc_txn_slot(&mut self) -> u64 {
        let txn_id = self.txn_slots.len() as u64;
        self.txn_slots.push(TxnSlot {
            state: TxnLifecycleState::Active,
            resource_id: None,
        });
        self.active_txn_count += 1;
        txn_id
    }

    pub(crate) fn bind_txn_resource(&mut self, txn_id: u64, resource_id: ResourceId) {
        if let Ok(idx) = usize::try_from(txn_id)
            && let Some(slot) = self.txn_slots.get_mut(idx)
        {
            slot.resource_id = Some(resource_id);
        }
    }

    pub(crate) fn mark_rolled_back(&mut self, txn_id: u64) -> Result<(), StoreError> {
        let slot = self.active_slot_mut(txn_id)?;
        slot.state = TxnLifecycleState::RolledBack;
        self.active_txn_count = self.active_txn_count.saturating_sub(1);
        self.rolled_back_count = self.rolled_back_count.saturating_add(1);
        Ok(())
    }

    /// Zero-allocation Step-2 `onAbort(rollback)` finalizer callback invoked by
    /// `ResourceFinalizerRegistry::release_all` on abnormal shutdown.
    pub(crate) fn on_abort_finalize(&mut self, txn_id: u64) {
        if let Ok(idx) = usize::try_from(txn_id)
            && let Some(slot) = self.txn_slots.get_mut(idx)
            && slot.state == TxnLifecycleState::Active
        {
            slot.state = TxnLifecycleState::Aborted;
            self.active_txn_count = self.active_txn_count.saturating_sub(1);
            self.aborted_count = self.aborted_count.saturating_add(1);
        }
    }

    pub(crate) fn apply_commit_ops(
        &mut self,
        txn_id: u64,
        base_gen: u64,
        mut writes: BTreeMap<String, TxnWrite>,
    ) -> Result<u64, StoreError> {
        let _ = self.active_slot_mut(txn_id)?;
        if writes.len() == 1
            && let Some((key, op)) = writes.pop_first()
        {
            return self.apply_single_commit(txn_id, base_gen, key, op);
        }
        if let Err(err) = self.validate_commit_batch(base_gen, &writes) {
            let _ = self.mark_rolled_back(txn_id);
            return Err(err);
        }
        let next_gen = self.generation.saturating_add(1);
        self.generation = next_gen;
        self.apply_validated_writes(next_gen, writes);
        self.finish_commit_slot(txn_id);
        Ok(next_gen)
    }

    fn apply_single_commit(
        &mut self,
        txn_id: u64,
        base_gen: u64,
        key: String,
        op: TxnWrite,
    ) -> Result<u64, StoreError> {
        if let TxnWrite::Put(ref row) = op
            && let Err(err) = self
                .schema
                .validate_row_for_write(row)
                .and_then(|()| self.validate_unique_single(&key, row))
        {
            let _ = self.mark_rolled_back(txn_id);
            return Err(err);
        }
        let unique_cols = self.schema.unique_cols();
        let next_gen = self.generation.saturating_add(1);
        match self.rows.entry(key) {
            Entry::Occupied(mut occ) => {
                if occ.get().write_gen > base_gen {
                    let conflict_key = occ.key().clone();
                    let write_gen = occ.get().write_gen;
                    let _ = self.mark_rolled_back(txn_id);
                    return Err(StoreError::Collision {
                        key: conflict_key,
                        detail: format!(
                            "optimistic write conflict: row modified at generation {write_gen} > base {base_gen}"
                        ),
                    });
                }
                if let Some(old_row) = occ.get_mut().row.take() {
                    remove_unique_bindings(unique_cols, &mut self.unique_indexes, &old_row);
                    self.live_row_count = self.live_row_count.saturating_sub(1);
                }
                if let TxnWrite::Put(row) = op {
                    insert_unique_bindings(unique_cols, &mut self.unique_indexes, occ.key(), &row);
                    self.live_row_count += 1;
                    occ.get_mut().row = Some(row);
                }
                occ.get_mut().write_gen = next_gen;
            }
            Entry::Vacant(vac) => match op {
                TxnWrite::Put(row) => {
                    insert_unique_bindings(unique_cols, &mut self.unique_indexes, vac.key(), &row);
                    self.live_row_count += 1;
                    vac.insert(RowEntry {
                        row: Some(row),
                        write_gen: next_gen,
                    });
                }
                TxnWrite::Delete => {
                    vac.insert(RowEntry {
                        row: None,
                        write_gen: next_gen,
                    });
                }
            },
        }
        self.generation = next_gen;
        self.finish_commit_slot(txn_id);
        Ok(next_gen)
    }

    fn finish_commit_slot(&mut self, txn_id: u64) {
        if let Ok(idx) = usize::try_from(txn_id)
            && let Some(slot) = self.txn_slots.get_mut(idx)
        {
            slot.state = TxnLifecycleState::Committed;
        }
        self.active_txn_count = self.active_txn_count.saturating_sub(1);
        self.committed_count = self.committed_count.saturating_add(1);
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

    fn active_slot_mut(&mut self, txn_id: u64) -> Result<&mut TxnSlot, StoreError> {
        let Some(slot) = usize::try_from(txn_id)
            .ok()
            .and_then(|idx| self.txn_slots.get_mut(idx))
        else {
            return Err(StoreError::TxnAlreadyConsumed { txn_id });
        };
        if slot.state != TxnLifecycleState::Active {
            return Err(StoreError::TxnAlreadyConsumed { txn_id });
        }
        Ok(slot)
    }

    fn validate_commit_batch(
        &self,
        base_gen: u64,
        writes: &BTreeMap<String, TxnWrite>,
    ) -> Result<(), StoreError> {
        for (key, op) in writes {
            if let Some(entry) = self.rows.get(key)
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

    fn apply_validated_writes(&mut self, next_gen: u64, writes: BTreeMap<String, TxnWrite>) {
        let unique_cols = self.schema.unique_cols();
        // Pass 1: remove all prior unique-index bindings for keys touched by this
        // transaction so atomic unique-value swaps across keys never clobber new inserts.
        for key in writes.keys() {
            let old_row = self.rows.get_mut(key).and_then(|e| e.row.take());
            if let Some(row) = old_row {
                remove_unique_bindings(unique_cols, &mut self.unique_indexes, &row);
                self.live_row_count = self.live_row_count.saturating_sub(1);
            }
        }
        // Pass 2: insert new rows/tombstones and populate fresh unique-index bindings.
        for (key, op) in writes {
            match op {
                TxnWrite::Put(row) => {
                    insert_unique_bindings(unique_cols, &mut self.unique_indexes, &key, &row);
                    self.live_row_count += 1;
                    self.rows.insert(
                        key,
                        RowEntry {
                            row: Some(row),
                            write_gen: next_gen,
                        },
                    );
                }
                TxnWrite::Delete => {
                    self.rows.insert(
                        key,
                        RowEntry {
                            row: None,
                            write_gen: next_gen,
                        },
                    );
                }
            }
        }
    }
}

fn remove_unique_bindings(
    unique_cols: &[String],
    unique_indexes: &mut [BTreeMap<StoreValue, String>],
    row: &StoreRow,
) {
    for (col_idx, col) in unique_cols.iter().enumerate() {
        if let Some(val) = row.get(col)
            && !val.is_null()
        {
            unique_indexes[col_idx].remove(val);
        }
    }
}

fn insert_unique_bindings(
    unique_cols: &[String],
    unique_indexes: &mut [BTreeMap<StoreValue, String>],
    key: &str,
    row: &StoreRow,
) {
    for (col_idx, col) in unique_cols.iter().enumerate() {
        if let Some(val) = row.get(col)
            && !val.is_null()
        {
            unique_indexes[col_idx].insert(val.clone(), key.to_owned());
        }
    }
}
