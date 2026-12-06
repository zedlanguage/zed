//! Snapshot verification and hash-chained WAL replay recovery for
//! [`super::PersistStore`] (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use super::backend::{RecoveryMode, StorageBackend};
use super::error::PersistError;
use super::format::{WalOp, decode_snapshot, decode_wal, encode_wal_header};
use super::schema::VersionedSchema;
use super::table::VersionedTable;

pub(crate) struct RecoveredState {
    pub(crate) schema: VersionedSchema,
    pub(crate) generation: u64,
    pub(crate) wal_tail_hash: [u8; 32],
    pub(crate) table: VersionedTable,
    pub(crate) wal_frames_replayed: u64,
}

pub(crate) fn recover_backend_state(
    backend: &mut StorageBackend,
    expected_schema: VersionedSchema,
    recovery_mode: RecoveryMode,
) -> Result<RecoveredState, PersistError> {
    let mut table = VersionedTable::new(expected_schema.all_unique_indexes().len());
    let mut generation = 0u64;
    let mut active_schema = expected_schema;
    let mut has_snapshot = false;

    if let Some(snap_bytes) = backend.read_snapshot()? {
        let decoded = decode_snapshot(&snap_bytes)?;
        check_schema_matches(&active_schema, &decoded.schema)?;
        generation = decoded.generation;
        for (key, write_gen, row) in decoded.rows {
            table.insert_recovered_row(&active_schema, generation, key, write_gen, row)?;
        }
        active_schema = decoded.schema;
        has_snapshot = true;
    }

    let (wal_tail_hash, wal_frames_replayed) = replay_or_init_wal(
        backend,
        &active_schema,
        &mut table,
        &mut generation,
        has_snapshot,
        recovery_mode,
    )?;

    backend.cleanup_stale_temps()?;
    Ok(RecoveredState {
        schema: active_schema,
        generation,
        wal_tail_hash,
        table,
        wal_frames_replayed,
    })
}

fn reset_wal_to_snapshot(
    backend: &mut StorageBackend,
    active_schema: &VersionedSchema,
    generation: u64,
) -> Result<([u8; 32], u64), PersistError> {
    let (hdr_bytes, hdr_hash) = encode_wal_header(
        active_schema.version(),
        generation,
        active_schema.schema_hash(),
    );
    backend.write_wal_header(hdr_bytes)?;
    Ok((hdr_hash, 0))
}

fn replay_or_init_wal(
    backend: &mut StorageBackend,
    active_schema: &VersionedSchema,
    table: &mut VersionedTable,
    generation: &mut u64,
    has_snapshot: bool,
    recovery_mode: RecoveryMode,
) -> Result<([u8; 32], u64), PersistError> {
    let Some(wal_bytes) = backend.read_wal()? else {
        return reset_wal_to_snapshot(backend, active_schema, *generation);
    };

    let truncate = matches!(recovery_mode, RecoveryMode::TruncateTornTail);
    let decoded = decode_wal(&wal_bytes, truncate)?;
    let same_schema = decoded.header.schema_version == active_schema.version()
        && decoded.header.schema_hash == active_schema.schema_hash();
    let all_frames_covered = decoded.frames.iter().all(|f| f.generation <= *generation);

    if !same_schema {
        if has_snapshot
            && decoded.header.schema_version < active_schema.version()
            && decoded.header.base_generation < *generation
            && all_frames_covered
        {
            return reset_wal_to_snapshot(backend, active_schema, *generation);
        }
        return Err(PersistError::SchemaMismatch {
            expected_version: active_schema.version(),
            found_version: decoded.header.schema_version,
            detail: "WAL header schema version/hash does not match active schema".to_owned(),
        });
    }
    if decoded.header.base_generation != *generation {
        if has_snapshot && decoded.header.base_generation < *generation && all_frames_covered {
            return reset_wal_to_snapshot(backend, active_schema, *generation);
        }
        return Err(PersistError::CorruptHeader {
            detail: format!(
                "WAL base_generation {} disagrees with snapshot generation {}",
                decoded.header.base_generation, *generation
            ),
        });
    }

    let mut tail_hash = decoded.header.header_hash;
    let mut replayed = 0u64;
    for frame in decoded.frames {
        if frame.schema_version != active_schema.version() {
            return Err(PersistError::SchemaMismatch {
                expected_version: active_schema.version(),
                found_version: frame.schema_version,
                detail: "WAL frame schema version mismatch during replay".to_owned(),
            });
        }
        let writes: BTreeMap<String, WalOp> = frame.ops.into_iter().collect();
        let pre_tuples = table.validate_batch(active_schema, *generation, &writes)?;
        table.apply_batch(
            active_schema.all_unique_indexes(),
            frame.generation,
            writes,
            false,
            pre_tuples,
        );
        *generation = frame.generation;
        tail_hash = frame.frame_hash;
        replayed += 1;
    }

    if decoded.truncated_tail {
        backend.truncate_wal_to(decoded.valid_byte_len)?;
    }
    Ok((tail_hash, replayed))
}

fn check_schema_matches(
    expected: &VersionedSchema,
    persisted: &VersionedSchema,
) -> Result<(), PersistError> {
    if expected.version() != persisted.version()
        || expected.schema_hash() != persisted.schema_hash()
    {
        return Err(PersistError::SchemaMismatch {
            expected_version: expected.version(),
            found_version: persisted.version(),
            detail: format!(
                "expected schema `{}` v{}, found `{}` v{}",
                expected.schema().name(),
                expected.version(),
                persisted.schema().name(),
                persisted.version()
            ),
        });
    }
    Ok(())
}
