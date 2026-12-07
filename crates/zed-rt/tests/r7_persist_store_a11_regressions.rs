//! Targeted regressions for `PersistStore`: fail-closed poisoning on
//! durable-write faults, WAL frame header checksum pre-validation, zero-filled
//! torn tail recovery, bounded MVCC history & tombstone GC under overlapping
//! transactions, and absent defaulted columns during migration.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::persist_store::{
    PersistConfig, PersistError, PersistStore, PersistTxn, RecoveryMode, RuntimeMigrationPlan,
    VersionedSchema,
};
use zed_rt::{
    CommitStrength, ResourceFinalizerRegistry, StoreColType, StoreColumn, StoreKind, StoreRow,
    StoreSchema, StoreValue,
};

type TestRes = Result<(), Box<dyn Error>>;

fn v1_schema() -> Result<VersionedSchema, PersistError> {
    let base = StoreSchema::new(
        "users_a11",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("name", StoreColType::Utf8String { max_len: Some(32) }),
        ],
    )?;
    VersionedSchema::new(1, base, vec![])
}

fn v2_with_default_score() -> Result<VersionedSchema, PersistError> {
    let base = StoreSchema::new(
        "users_a11",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("name", StoreColType::Utf8String { max_len: Some(32) }),
            StoreColumn::new("score", StoreColType::Int).with_default(),
        ],
    )?;
    VersionedSchema::new(2, base, vec![])
}

fn row(id: i64, name: &str) -> StoreRow {
    StoreRow::new()
        .with_col("id", StoreValue::Int(id))
        .with_col("name", StoreValue::Utf8(name.to_owned()))
}

fn commit_one(
    store: &mut PersistStore,
    reg: &mut ResourceFinalizerRegistry<PersistStore>,
    key: &str,
    r: StoreRow,
) -> Result<u64, PersistError> {
    let mut tx = PersistTxn::begin(store, reg)?;
    tx.put(key, r);
    tx.commit(store, reg)
}

#[test]
fn checkpoint_wal_reset_fault_poisons_store() -> TestRes {
    let v1 = v1_schema()?;
    let mut store = PersistStore::open_memory(v1.clone(), PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();
    assert_eq!(commit_one(&mut store, &mut reg, "u1", row(1, "a"))?, 1);

    if let Some(j) = store.memory_journal_mut() {
        j.inject_wal_reset_failure_after_snapshot();
    }
    assert!(matches!(
        store.checkpoint(),
        Err(PersistError::Io { ref op, .. }) if op == "write_wal_reset"
    ));
    assert!(store.is_poisoned());
    assert!(matches!(
        commit_one(&mut store, &mut reg, "u2", row(2, "b")),
        Err(PersistError::Poisoned { .. })
    ));
    assert!(matches!(
        store.checkpoint(),
        Err(PersistError::Poisoned { .. })
    ));

    let journal = store.into_memory_journal()?;
    let reopened = PersistStore::reopen_memory(journal, v1, PersistConfig::default())?;
    assert!(!reopened.is_poisoned());
    assert_eq!(reopened.live_keys(), vec!["u1".to_owned()]);
    assert_eq!(reopened.generation(), 1);
    let _ = reopened.close()?;
    Ok(())
}

#[test]
fn migration_wal_reset_fault_poisons_store() -> TestRes {
    let v1 = v1_schema()?;
    let v2 = v2_with_default_score()?;
    let mut store = PersistStore::open_memory(v1, PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();
    assert_eq!(commit_one(&mut store, &mut reg, "u1", row(1, "a"))?, 1);

    if let Some(j) = store.memory_journal_mut() {
        j.inject_wal_reset_failure_after_snapshot();
    }
    assert!(matches!(
        store.apply_migration(v2.clone(), &RuntimeMigrationPlan::empty()),
        Err(PersistError::Io { ref op, .. }) if op == "write_wal_reset"
    ));
    assert!(store.is_poisoned());
    assert!(matches!(
        commit_one(&mut store, &mut reg, "u2", row(2, "b")),
        Err(PersistError::Poisoned { .. })
    ));
    assert!(matches!(
        store.apply_migration(v2.clone(), &RuntimeMigrationPlan::empty()),
        Err(PersistError::Poisoned { .. })
    ));

    let journal = store.into_memory_journal()?;
    let reopened = PersistStore::reopen_memory(journal, v2, PersistConfig::default())?;
    assert_eq!(reopened.schema().version(), 2);
    assert_eq!(reopened.generation(), 2);
    assert_eq!(reopened.live_keys(), vec!["u1".to_owned()]);
    let _ = reopened.close()?;
    Ok(())
}

#[test]
fn append_failure_poisons_store_and_allows_close() -> TestRes {
    let v1 = v1_schema()?;
    let mut store = PersistStore::open_memory(v1, PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();
    if let Some(j) = store.memory_journal_mut() {
        j.inject_next_write_failure();
    }
    assert!(matches!(
        commit_one(&mut store, &mut reg, "u1", row(1, "a")),
        Err(PersistError::Io { .. })
    ));
    assert!(store.is_poisoned());
    assert!(matches!(
        commit_one(&mut store, &mut reg, "u2", row(2, "b")),
        Err(PersistError::Poisoned { .. })
    ));
    // Closing a poisoned store remains allowed once active txns are zero.
    let _ = store.close()?;
    Ok(())
}

#[test]
fn mid_wal_length_corruption_is_not_torn_tail() -> TestRes {
    let v1 = v1_schema()?;
    let mut store = PersistStore::open_memory(v1.clone(), PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();
    for i in 1..=3i64 {
        let _ = commit_one(&mut store, &mut reg, &format!("u{i}"), row(i, "x"))?;
    }
    let mut journal = store.into_memory_journal()?;
    // Byte 88 + 56 is the MSB of frame 0's `payload_len`.
    assert!(journal.corrupt_wal_byte(88 + 56));
    let cfg = PersistConfig {
        recovery_mode: RecoveryMode::TruncateTornTail,
        ..PersistConfig::default()
    };
    assert!(matches!(
        PersistStore::reopen_memory(journal, v1, cfg),
        Err(PersistError::CorruptWalFrame { frame_index: 0, .. })
    ));
    Ok(())
}

#[test]
fn zero_filled_tail_is_torn() -> TestRes {
    let v1 = v1_schema()?;
    let mut store = PersistStore::open_memory(v1.clone(), PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();
    for i in 1..=3i64 {
        let _ = commit_one(&mut store, &mut reg, &format!("u{i}"), row(i, "x"))?;
    }
    let mut journal = store.into_memory_journal()?;
    let clean_len = journal.wal_len();
    journal.append_raw_wal_bytes(&[0u8; 128]);
    assert_eq!(journal.wal_len(), clean_len + 128);

    // Strict mode fails closed with TruncatedWalFrame at frame_index 3.
    assert!(matches!(
        PersistStore::reopen_memory(journal.clone(), v1.clone(), PersistConfig::default()),
        Err(PersistError::TruncatedWalFrame { frame_index: 3, .. })
    ));

    // TruncateTornTail recovers all 3 committed frames and shrinks WAL back by 128 bytes.
    let rec = PersistStore::reopen_memory(
        journal,
        v1,
        PersistConfig {
            recovery_mode: RecoveryMode::TruncateTornTail,
            ..PersistConfig::default()
        },
    )?;
    assert_eq!(rec.live_keys(), vec!["u1", "u2", "u3"]);
    assert_eq!(
        rec.memory_journal()
            .map(zed_rt::persist_store::MemoryJournal::wal_len),
        Some(clean_len)
    );
    let _ = rec.close()?;
    Ok(())
}

#[test]
fn overlapping_txns_bound_history_and_tombstones() -> TestRes {
    let v1 = v1_schema()?;
    let mut store = PersistStore::open_memory(v1.clone(), PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();

    // Depth-2 overlapping pipeline: next txn begins before current commits (active >= 1 always!).
    let mut cur_tx = PersistTxn::begin(&mut store, &mut reg)?;
    for i in 0..1_000i64 {
        cur_tx.put(format!("k{i}"), row(i + 1, "live"));
        if i >= 2 {
            cur_tx.delete(format!("k{}", i - 2));
        }
        let next_tx = PersistTxn::begin(&mut store, &mut reg)?;
        let _ = cur_tx.commit(&mut store, &mut reg)?;
        cur_tx = next_tx;
    }
    assert!(
        store.stats().retained_mvcc_history <= 8,
        "retained_mvcc_history={}",
        store.stats().retained_mvcc_history
    );
    assert!(
        store.retained_tombstones() <= 128,
        "retained_tombstones={}",
        store.retained_tombstones()
    );
    cur_tx.rollback(&mut store, &mut reg)?;

    // Idle compaction also clears accumulated tombstones cleanly once > 64 deleted.
    for i in 0..80i64 {
        let mut tx = PersistTxn::begin(&mut store, &mut reg)?;
        tx.put(format!("idle_{i}"), row(10_000 + i, "v"));
        let _ = tx.commit(&mut store, &mut reg)?;
    }
    for i in 0..80i64 {
        let mut tx = PersistTxn::begin(&mut store, &mut reg)?;
        tx.delete(format!("idle_{i}"));
        let _ = tx.commit(&mut store, &mut reg)?;
    }
    assert!(store.retained_tombstones() <= 128);
    let _ = store.close()?;
    Ok(())
}

#[test]
fn migration_leaves_defaulted_column_absent() -> TestRes {
    let v1 = v1_schema()?;
    let v2 = v2_with_default_score()?;
    let mut store = PersistStore::open_memory(v1, PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();
    let _ = commit_one(&mut store, &mut reg, "u1", row(1, "alice"))?;

    let rep = store.apply_migration(v2.clone(), &RuntimeMigrationPlan::empty())?;
    assert_eq!(rep.migrated_rows, 1);
    assert_eq!(store.get("u1")?.get("score"), None);

    let journal = store.into_memory_journal()?;
    let reopened = PersistStore::reopen_memory(journal, v2, PersistConfig::default())?;
    assert_eq!(reopened.get("u1")?.get("score"), None);
    let _ = reopened.close()?;
    Ok(())
}

#[test]
fn prune_history_preserves_multi_version_chain_for_active_snapshot() -> TestRes {
    let v1 = v1_schema()?;
    let mut store = PersistStore::open_memory(v1, PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();
    let _ = commit_one(&mut store, &mut reg, "hot", row(1, "v1"))?;
    let snap_v1 = PersistTxn::begin(&mut store, &mut reg)?;
    let _ = commit_one(&mut store, &mut reg, "hot", row(1, "v2"))?;
    let snap_v2 = PersistTxn::begin(&mut store, &mut reg)?;
    for i in 3..=10i64 {
        let _ = commit_one(&mut store, &mut reg, "hot", row(1, &format!("v{i}")))?;
    }
    assert_eq!(
        snap_v1.get(&store, "hot")?.get("name"),
        Some(&StoreValue::Utf8("v1".into()))
    );
    assert_eq!(
        snap_v2.get(&store, "hot")?.get("name"),
        Some(&StoreValue::Utf8("v2".into()))
    );
    snap_v1.rollback(&mut store, &mut reg)?;
    // Trigger prune with oldest_base == snap_v2.base_gen (2), walking multi-entry chain on "hot".
    for i in 11..=16i64 {
        let _ = commit_one(&mut store, &mut reg, "hot", row(1, &format!("v{i}")))?;
    }
    assert_eq!(
        snap_v2.get(&store, "hot")?.get("name"),
        Some(&StoreValue::Utf8("v2".into()))
    );
    snap_v2.rollback(&mut store, &mut reg)?;
    assert_eq!(store.stats().retained_mvcc_history, 0);
    let _ = store.close()?;
    Ok(())
}
