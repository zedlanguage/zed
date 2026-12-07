//! Telemetry snapshot and [`MemoryJournal`] accessor methods for
//! [`super::PersistStore`] (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

use crate::store_schema::StoreError;

use super::backend::{MemoryJournal, StorageBackend};
use super::error::PersistError;
use super::{PersistStore, PersistStoreStats};

impl PersistStore {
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
}
