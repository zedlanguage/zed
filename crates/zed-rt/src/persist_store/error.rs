//! Typed error taxonomy for [`crate::persist_store::PersistStore`] with
//! canonical Zed runtime failure-atom mapping (`design/03-06 §6.8`, `R7-03b/persist-store`).

#![forbid(unsafe_code)]

use thiserror::Error;

use crate::iter_drop::ResourceError;
use crate::store_schema::StoreError;
use crate::word::{Word, builtin_atom};

/// Typed errors raised by persistent transactional store operations, BLAKE3
/// page/WAL integrity checks, unique constraints, and schema migrations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PersistError {
    /// Underlying declarative store schema, handshake, or transaction error.
    #[error("store error: {0}")]
    Store(#[from] StoreError),
    /// Invalid versioned schema or composite unique index declaration.
    #[error("invalid versioned store schema: {detail}")]
    InvalidSchema {
        /// Validation failure description.
        detail: String,
    },
    /// Snapshot or WAL file header failed magic, version, or BLAKE3 integrity check.
    #[error("corrupt store header: {detail}")]
    CorruptHeader {
        /// Header corruption description.
        detail: String,
    },
    /// Snapshot page failed its domain-separated BLAKE3-256 checksum verification.
    #[error("corrupt snapshot page {page_index}: checksum mismatch")]
    CorruptPage {
        /// Zero-based snapshot page index that failed verification.
        page_index: u32,
        /// Stored 32-byte BLAKE3 digest.
        expected: [u8; 32],
        /// Recomputed 32-byte BLAKE3 digest.
        actual: [u8; 32],
    },
    /// WAL frame failed magic, hash-chain, generation-sequence, or BLAKE3 verification.
    #[error("corrupt WAL frame {frame_index}: {detail}")]
    CorruptWalFrame {
        /// Zero-based frame index inside the WAL.
        frame_index: usize,
        /// Integrity error detail.
        detail: String,
    },
    /// Trailing WAL frame was truncated before completion (torn append).
    #[error("truncated WAL frame {frame_index} at byte offset {offset}")]
    TruncatedWalFrame {
        /// Zero-based frame index where truncation occurred.
        frame_index: usize,
        /// Byte offset in the WAL where the incomplete frame started.
        offset: usize,
    },
    /// Persisted schema version or fingerprint disagrees with the requested schema.
    #[error(
        "persisted schema mismatch (expected v{expected_version}, found v{found_version}): {detail}"
    )]
    SchemaMismatch {
        /// Schema version supplied by caller.
        expected_version: u64,
        /// Schema version recorded on disk / in journal.
        found_version: u64,
        /// Detailed mismatch reason.
        detail: String,
    },
    /// Single-column or composite unique index constraint violated (`#collision`).
    #[error("unique index `{index_name}` collision on key `{key}`: {detail}")]
    UniqueCollision {
        /// Violated unique index or column name.
        index_name: String,
        /// Primary key of the offending row.
        key: String,
        /// Human-readable collision description.
        detail: String,
    },
    /// Schema migration was rejected before mutating live data.
    #[error("schema migration rejected: {detail}")]
    MigrationRejected {
        /// Reason the migration could not be applied safely.
        detail: String,
    },
    /// Operation (checkpoint, migration, or close) refused while transactions remain open.
    #[error("operation refused while {active_count} transaction(s) remain active")]
    ActiveTransactionsPresent {
        /// Count of unconsumed open transactions.
        active_count: usize,
    },
    /// Underlying filesystem or journal I/O error (`#ioError`).
    #[error("persistent store I/O error during `{op}` on `{path}`: {detail}")]
    Io {
        /// Failed I/O operation name.
        op: String,
        /// Path or virtual journal name.
        path: String,
        /// OS or mock fault error text.
        detail: String,
    },
    /// Store entered a fail-closed poisoned state after a durable write failure; reopen required.
    #[error("store poisoned after durable-write failure in `{op}`; reopen required: {detail}")]
    Poisoned {
        /// Durable write operation that failed and poisoned the store.
        op: String,
        /// Underlying failure detail recorded when the store was poisoned.
        detail: String,
    },
    /// Resource finalizer registry error during transaction lifecycle management.
    #[error("resource finalizer error: {0}")]
    ResourceRegistry(#[from] ResourceError),
}

impl PersistError {
    /// Maps this error to its canonical Zed built-in failure atom [`Word`].
    #[must_use]
    pub const fn to_atom_word(&self) -> Word {
        match self {
            Self::Store(err) => err.to_atom_word(),
            Self::UniqueCollision { .. } => Word::atom(builtin_atom::COLLISION),
            Self::CorruptHeader { .. }
            | Self::CorruptPage { .. }
            | Self::CorruptWalFrame { .. }
            | Self::TruncatedWalFrame { .. } => Word::atom(builtin_atom::IO_DEVICE_ERROR),
            Self::Io { .. } | Self::Poisoned { .. } => Word::atom(builtin_atom::IO_ERROR),
            Self::InvalidSchema { .. }
            | Self::SchemaMismatch { .. }
            | Self::MigrationRejected { .. }
            | Self::ActiveTransactionsPresent { .. }
            | Self::ResourceRegistry(_) => Word::atom(builtin_atom::CONTRACT_MISMATCH),
        }
    }
}
