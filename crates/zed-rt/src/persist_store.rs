//! 100% `#![forbid(unsafe_code)]` persistent transactional key-value/table store
//! runtime with atomic WAL & paged BLAKE3-checksummed snapshots, single-column
//! and composite unique-constraint enforcement, deterministic in-memory test
//! double, real atomic file persistence, transactional schema migration runner,
//! and zero-leak resource cleanup (`design/03-06 §6.8`, `R7-03b/persist-store`).

#![forbid(unsafe_code)]

mod backend;
mod error;
mod format;
mod format_codec;
#[cfg(test)]
mod format_tests;
mod migrate;
mod migrate_checks;
mod recover;
mod schema;
mod table;
mod txn;
mod unique_index;

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::iter_drop::ResourceId;
use crate::store_handshake::{CatalogHandshakeReport, verify_catalog_handshake};
use crate::store_schema::{StoreAccessMode, StoreError, StoreRow, StoreSchema};
use crate::store_txn::{TxnLifecycleState, UnconsumedTxnViolation};

pub use backend::{MemoryJournal, RecoveryMode};
pub use error::PersistError;
pub use migrate::{
    RuntimeMigrationPlan, RuntimeMigrationReport, RuntimeMigrationStep, ValueTransform,
};
pub use schema::{UniqueIndexDef, VersionedSchema};
pub use txn::PersistTxn;

use backend::{FileJournal, StorageBackend};
use format::{WalOp, encode_snapshot, encode_wal_commit_frame, encode_wal_header};
use migrate::execute_migration;
use recover::recover_backend_state;
use table::VersionedTable;
use txn::PersistTxnSlots;

static NEXT_PERSIST_STORE_ID: AtomicU64 = AtomicU64::new(1);

/// Default rows packed per BLAKE3-checksummed snapshot page.
pub const DEFAULT_PAGE_MAX_ROWS: usize = 64;

/// Configuration for opening a [`PersistStore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PersistConfig {
    /// Recovery policy for truncated trailing WAL frames (`Strict` default).
    pub recovery_mode: RecoveryMode,
    /// Maximum rows encoded per BLAKE3-verified snapshot page (`>= 1`).
    pub page_max_rows: usize,
}

impl Default for PersistConfig {
    fn default() -> Self {
        Self {
            recovery_mode: RecoveryMode::Strict,
            page_max_rows: DEFAULT_PAGE_MAX_ROWS,
        }
    }
}

/// Telemetry counters observed on a [`PersistStore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PersistStoreStats {
    /// Current schema version (`>= 1`).
    pub schema_version: u64,
    /// Current commit generation (`0` initially).
    pub generation: u64,
    /// Number of currently live rows.
    pub live_rows: usize,
    /// Number of currently open transactions.
    pub active_txns: usize,
    /// Cumulative committed transactions.
    pub committed_txns: u64,
    /// Cumulative explicitly rolled-back or failed transactions.
    pub rolled_back_txns: u64,
    /// Cumulative transactions aborted via Step-2 `onAbort(rollback)`.
    pub aborted_txns: u64,
    /// Cumulative atomic snapshot checkpoints written.
    pub checkpoints: u64,
    /// Number of WAL commit frames replayed during open/recovery.
    pub wal_frames_replayed: u64,
    /// Cumulative transactional schema migrations applied.
    pub migrations_applied: u64,
    /// Number of durable sync barriers performed by the backend.
    pub backend_syncs: u64,
    /// Current MVCC history arena entries retained (`0` when no active transactions).
    pub retained_mvcc_history: usize,
}

/// Persistent transactional key-value/table store supporting both a
/// deterministic in-memory test double and real atomic file persistence.
#[derive(Debug)]
pub struct PersistStore {
    store_id: u64,
    schema: VersionedSchema,
    config: PersistConfig,
    backend: StorageBackend,
    generation: u64,
    wal_tail_hash: [u8; 32],
    table: VersionedTable,
    txns: PersistTxnSlots,
    checkpoints: u64,
    wal_frames_replayed: u64,
    migrations_applied: u64,
}

impl PersistStore {
    /// Opens a fresh empty persistent store backed by a deterministic [`MemoryJournal`].
    pub fn open_memory(
        schema: VersionedSchema,
        config: PersistConfig,
    ) -> Result<Self, PersistError> {
        Self::reopen_memory(MemoryJournal::new(), schema, config)
    }

    /// Reopens a persistent store from an existing deterministic [`MemoryJournal`],
    /// verifying snapshot page BLAKE3 checksums and replaying hash-chained WAL frames.
    pub fn reopen_memory(
        journal: MemoryJournal,
        schema: VersionedSchema,
        config: PersistConfig,
    ) -> Result<Self, PersistError> {
        Self::open_with_backend(StorageBackend::Memory(journal), schema, config)
    }

    /// Opens or recovers a persistent store backed by atomic files (`snapshot.zdb` + `wal.zdb`)
    /// inside directory `dir`.
    pub fn open_file(
        dir: &Path,
        schema: VersionedSchema,
        config: PersistConfig,
    ) -> Result<Self, PersistError> {
        let journal = FileJournal::open_dir(dir)?;
        Self::open_with_backend(StorageBackend::File(journal), schema, config)
    }

    /// Opens a persistent store only after passing the startup bidirectional
    /// catalog handshake (`verify_catalog_handshake`) against `live_catalog`.
    pub fn open_memory_with_handshake(
        journal: MemoryJournal,
        pinned_schema: VersionedSchema,
        live_catalog: &StoreSchema,
        mode: StoreAccessMode,
        used_columns: Option<&[&str]>,
        config: PersistConfig,
    ) -> Result<(Self, CatalogHandshakeReport), PersistError> {
        let report =
            verify_catalog_handshake(pinned_schema.schema(), live_catalog, mode, used_columns)?;
        let store = Self::reopen_memory(journal, pinned_schema, config)?;
        Ok((store, report))
    }

    fn open_with_backend(
        mut backend: StorageBackend,
        schema: VersionedSchema,
        config: PersistConfig,
    ) -> Result<Self, PersistError> {
        let effective_cfg = PersistConfig {
            recovery_mode: config.recovery_mode,
            page_max_rows: config.page_max_rows.max(1),
        };
        let state = recover_backend_state(&mut backend, schema, effective_cfg.recovery_mode)?;
        Ok(Self {
            store_id: NEXT_PERSIST_STORE_ID.fetch_add(1, Ordering::Relaxed),
            schema: state.schema,
            config: effective_cfg,
            backend,
            generation: state.generation,
            wal_tail_hash: state.wal_tail_hash,
            table: state.table,
            txns: PersistTxnSlots::new(),
            checkpoints: 0,
            wal_frames_replayed: state.wal_frames_replayed,
            migrations_applied: 0,
        })
    }

    /// Globally unique identifier stamped on every [`PersistTxn`] from this store.
    #[must_use]
    pub const fn store_id(&self) -> u64 {
        self.store_id
    }

    /// Active versioned schema governing this store.
    #[must_use]
    pub const fn schema(&self) -> &VersionedSchema {
        &self.schema
    }

    /// Current monotonically increasing commit generation.
    #[must_use]
    pub const fn generation(&self) -> u64 {
        self.generation
    }

    /// Number of live (non-deleted) rows.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.table.live_row_count()
    }

    /// Returns `true` iff the store holds zero live rows.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.table.live_row_count() == 0
    }

    /// Looks up live row `key` in `O(log N)` time with zero allocation on hit.
    pub fn get(&self, key: &str) -> Result<&StoreRow, PersistError> {
        self.table.get_latest(key)
    }

    /// Returns all live primary keys in canonical sorted order.
    #[must_use]
    pub fn live_keys(&self) -> Vec<String> {
        self.table.live_keys()
    }

    /// Returns the number of retained delete tombstones awaiting checkpoint compaction.
    #[must_use]
    pub fn retained_tombstones(&self) -> usize {
        self.table.tombstone_count()
    }

    /// Number of currently open transactions.
    #[must_use]
    pub const fn active_txn_count(&self) -> usize {
        self.txns.active_count()
    }

    /// Number of allocated transaction slots (bounded by peak concurrency).
    #[must_use]
    pub const fn txn_slot_count(&self) -> usize {
        self.txns.slot_count()
    }

    /// Lifecycle state of `txn_id`, if retained in a slot.
    #[must_use]
    pub fn txn_state(&self, txn_id: u64) -> Option<TxnLifecycleState> {
        self.txns.state_of(txn_id)
    }

    /// Audits that zero unconsumed transactions remain open.
    pub fn audit_unconsumed_txns(&self) -> Result<(), Vec<UnconsumedTxnViolation>> {
        self.txns.audit_unconsumed()
    }

    /// Returns a snapshot of store telemetry counters.
    #[must_use]
    pub fn stats(&self) -> PersistStoreStats {
        PersistStoreStats {
            schema_version: self.schema.version(),
            generation: self.generation,
            live_rows: self.table.live_row_count(),
            active_txns: self.txns.active_count(),
            committed_txns: self.txns.committed_count(),
            rolled_back_txns: self.txns.rolled_back_count(),
            aborted_txns: self.txns.aborted_count(),
            checkpoints: self.checkpoints,
            wal_frames_replayed: self.wal_frames_replayed,
            migrations_applied: self.migrations_applied,
            backend_syncs: self.backend.sync_count(),
            retained_mvcc_history: self.table.history_len(),
        }
    }

    /// Borrows the underlying [`MemoryJournal`] when backed by the deterministic test double.
    #[must_use]
    pub const fn memory_journal(&self) -> Option<&MemoryJournal> {
        match &self.backend {
            StorageBackend::Memory(j) => Some(j),
            StorageBackend::File(_) => None,
        }
    }

    /// Mutably borrows the underlying [`MemoryJournal`] (e.g. for fault injection in tests).
    #[must_use]
    pub fn memory_journal_mut(&mut self) -> Option<&mut MemoryJournal> {
        match &mut self.backend {
            StorageBackend::Memory(j) => Some(j),
            StorageBackend::File(_) => None,
        }
    }

    /// Consumes this store and returns its [`MemoryJournal`] after verifying zero open txns.
    pub fn into_memory_journal(self) -> Result<MemoryJournal, PersistError> {
        if self.txns.active_count() != 0 {
            return Err(PersistError::ActiveTransactionsPresent {
                active_count: self.txns.active_count(),
            });
        }
        match self.backend {
            StorageBackend::Memory(j) => Ok(j),
            StorageBackend::File(_) => Err(PersistError::Store(StoreError::ContractMismatch {
                detail: "cannot extract MemoryJournal from a file-backed PersistStore".to_owned(),
            })),
        }
    }

    /// Atomically compacts all live rows into a fresh BLAKE3-paged snapshot and
    /// resets the WAL cleanly to `self.generation`.
    pub fn checkpoint(&mut self) -> Result<u32, PersistError> {
        if self.txns.active_count() != 0 {
            return Err(PersistError::ActiveTransactionsPresent {
                active_count: self.txns.active_count(),
            });
        }
        self.table.reclaim_history_zero_alloc();
        self.table.compact_tombstones();
        let rows = self.table.live_rows_sorted();
        let (snap_bytes, pages) = encode_snapshot(
            &self.schema,
            self.generation,
            &rows,
            self.config.page_max_rows,
        );
        let (wal_hdr, wal_hash) = encode_wal_header(
            self.schema.version(),
            self.generation,
            self.schema.schema_hash(),
        );
        self.backend
            .write_snapshot_and_reset_wal(snap_bytes, wal_hdr)?;
        self.wal_tail_hash = wal_hash;
        self.checkpoints = self.checkpoints.saturating_add(1);
        Ok(pages)
    }

    /// Transactionally migrates all live rows from the active schema to `target_schema`
    /// under `plan`, writing a new atomic BLAKE3-verified snapshot before updating live state.
    pub fn apply_migration(
        &mut self,
        target_schema: VersionedSchema,
        plan: &RuntimeMigrationPlan,
    ) -> Result<RuntimeMigrationReport, PersistError> {
        if self.txns.active_count() != 0 {
            return Err(PersistError::ActiveTransactionsPresent {
                active_count: self.txns.active_count(),
            });
        }
        let Some(next_gen) = self.generation.checked_add(1) else {
            return Err(PersistError::Store(StoreError::GenerationOverflow));
        };
        let (new_table, migrated_rows) =
            execute_migration(&self.schema, &target_schema, &self.table, plan, next_gen)?;
        let rows = new_table.live_rows_sorted();
        let (snap_bytes, pages) =
            encode_snapshot(&target_schema, next_gen, &rows, self.config.page_max_rows);
        let (wal_hdr, wal_hash) = encode_wal_header(
            target_schema.version(),
            next_gen,
            target_schema.schema_hash(),
        );
        self.backend
            .write_snapshot_and_reset_wal(snap_bytes, wal_hdr)?;

        let from_version = self.schema.version();
        let to_version = target_schema.version();
        self.schema = target_schema;
        self.table = new_table;
        self.generation = next_gen;
        self.wal_tail_hash = wal_hash;
        self.migrations_applied = self.migrations_applied.saturating_add(1);
        self.checkpoints = self.checkpoints.saturating_add(1);

        Ok(RuntimeMigrationReport {
            from_version,
            to_version,
            new_generation: next_gen,
            migrated_rows,
            snapshot_pages: pages,
        })
    }

    /// Cleanly closes the store after verifying zero open transactions and
    /// releasing any retained MVCC history or stale temp artifacts.
    pub fn close(mut self) -> Result<PersistStoreStats, PersistError> {
        if self.txns.active_count() != 0 {
            return Err(PersistError::ActiveTransactionsPresent {
                active_count: self.txns.active_count(),
            });
        }
        self.table.reclaim_history_zero_alloc();
        self.table.compact_tombstones();
        self.backend.cleanup_stale_temps()?;
        Ok(self.stats())
    }

    pub(crate) fn alloc_txn_slot(&mut self, base_gen: u64) -> (usize, u64) {
        self.txns.alloc(base_gen)
    }

    pub(crate) fn bind_txn_resource(&mut self, slot_idx: usize, resource_id: ResourceId) {
        self.txns.bind_resource(slot_idx, resource_id);
    }

    pub(crate) fn is_active_txn(
        &self,
        store_id: u64,
        slot_idx: usize,
        txn_id: u64,
        base_gen: u64,
    ) -> bool {
        self.store_id == store_id && self.txns.is_active(slot_idx, txn_id, base_gen)
    }

    pub(crate) fn get_at_generation(
        &self,
        key: &str,
        base_gen: u64,
    ) -> Result<&StoreRow, PersistError> {
        self.table.get_at(key, base_gen)
    }

    pub(crate) fn mark_rolled_back(
        &mut self,
        slot_idx: usize,
        txn_id: u64,
    ) -> Result<(), PersistError> {
        self.txns.mark_rolled_back(slot_idx, txn_id)?;
        if self.txns.active_count() == 0 {
            self.table.reclaim_history_zero_alloc();
        }
        Ok(())
    }

    pub(crate) fn on_abort_finalize(&mut self, store_id: u64, slot_idx: usize, txn_id: u64) {
        if self.store_id == store_id {
            self.txns.on_abort(slot_idx, txn_id);
            if self.txns.active_count() == 0 {
                self.table.reclaim_history_zero_alloc();
            }
        }
    }

    pub(crate) fn commit_txn_batch(
        &mut self,
        slot_idx: usize,
        txn_id: u64,
        base_gen: u64,
        writes: BTreeMap<String, WalOp>,
    ) -> Result<u64, PersistError> {
        self.txns.check_active(slot_idx, txn_id)?;
        let Some(next_gen) = self.generation.checked_add(1) else {
            let _ = self.mark_rolled_back(slot_idx, txn_id);
            return Err(PersistError::Store(StoreError::GenerationOverflow));
        };
        let pre_tuples = match self.table.validate_batch(&self.schema, base_gen, &writes) {
            Ok(tuples) => tuples,
            Err(err) => {
                let _ = self.mark_rolled_back(slot_idx, txn_id);
                return Err(err);
            }
        };
        let (frame_bytes, frame_hash) =
            encode_wal_commit_frame(next_gen, self.schema.version(), self.wal_tail_hash, &writes);
        if let Err(err) = self.backend.append_wal_frame(&frame_bytes) {
            let _ = self.mark_rolled_back(slot_idx, txn_id);
            return Err(err);
        }
        let preserve_history = self.txns.active_count() > 1;
        self.table.apply_batch(
            self.schema.all_unique_indexes(),
            next_gen,
            writes,
            preserve_history,
            pre_tuples,
        );
        self.generation = next_gen;
        self.wal_tail_hash = frame_hash;
        self.txns.finish_commit(slot_idx, txn_id);
        if self.txns.active_count() == 0 {
            self.table.reclaim_history_zero_alloc();
        }
        Ok(next_gen)
    }
}
