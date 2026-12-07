//! Comprehensive unit and integration tests for `crates/zed-rt/src/persist_store`
//! (`design/03-06 §6.8`, `R7-03b/persist-store`).
//!
//! Covers:
//! - Deterministic in-memory test double + real atomic file persistence parity,
//!   reopen recovery, WAL replay, checkpoint compaction, and zero stale `.tmp` files.
//! - BLAKE3 page checksums, snapshot header checksums, WAL header/frame checksums,
//!   hash-chain tampering, and torn-tail WAL recovery (`Strict` vs `TruncateTornTail`).
//! - Single-column and composite multi-column unique constraints (collisions, NULL
//!   distinctness, atomic swaps, delete-and-reclaim).
//! - MVCC snapshot isolation (zero read-skew, read-your-own-writes, optimistic
//!   write-write conflicts, zero-leak MVCC history reclamation).
//! - Transactional all-or-nothing schema migration runner covering all `ValueTransform`
//!   variants, unique index validation on live rows, and rejection of unsafe changes.
//! - Zero-leak resource cleanup (`PersistTxn`, `ResourceFinalizerRegistry`, Step-2
//!   `onAbort(rollback)`, `audit_unconsumed_txns`, `close`, and `to_atom_word`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::persist_store::{
    MemoryJournal, PersistConfig, PersistError, PersistStore, PersistTxn, RecoveryMode,
    RuntimeMigrationPlan, RuntimeMigrationStep, UniqueIndexDef, ValueTransform, VersionedSchema,
};
use zed_rt::{
    CommitStrength, ResourceFinalizerRegistry, StoreAccessMode, StoreColType, StoreColumn,
    StoreError, StoreKind, StoreRow, StoreSchema, StoreValue, TxnLifecycleState, Word,
    builtin_atom,
};

type TestRes = Result<(), Box<dyn Error>>;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(1);

struct TempStoreDir(PathBuf);

impl TempStoreDir {
    fn create(label: &str) -> Result<Self, Box<dyn Error>> {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("zed_persist_store_{label}_{pid}_{id}"));
        if dir.exists() {
            fs::remove_dir_all(&dir)?;
        }
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempStoreDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn users_v1(kind: StoreKind) -> Result<VersionedSchema, PersistError> {
    let base = StoreSchema::new(
        "users",
        kind,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int32).primary_key(),
            StoreColumn::new("email", StoreColType::Utf8String { max_len: Some(64) }).unique(),
            StoreColumn::new("tenant", StoreColType::Int32),
            StoreColumn::new("handle", StoreColType::Utf8String { max_len: Some(32) }).nullable(),
            StoreColumn::new("active", StoreColType::Bool),
            StoreColumn::new("score", StoreColType::F64),
            StoreColumn::new("raw", StoreColType::Bytes { max_len: Some(32) }).nullable(),
            StoreColumn::new("created_at", StoreColType::Timestamp),
        ],
    )?;
    VersionedSchema::new(
        1,
        base,
        vec![UniqueIndexDef::new(
            "uniq_tenant_handle",
            vec!["tenant".to_owned(), "handle".to_owned()],
        )],
    )
}

fn user_row(id: i64, email: &str, tenant: i64, handle: Option<&str>, active: bool) -> StoreRow {
    StoreRow::new()
        .with_col("id", StoreValue::Int(id))
        .with_col("email", StoreValue::Utf8(email.to_owned()))
        .with_col("tenant", StoreValue::Int(tenant))
        .with_col(
            "handle",
            handle.map_or(StoreValue::Null, |h| StoreValue::Utf8(h.to_owned())),
        )
        .with_col("active", StoreValue::Bool(active))
        .with_col("score", StoreValue::f64(f64::NAN))
        .with_col("raw", StoreValue::Bytes(vec![1, 2, 3]))
        .with_col("created_at", StoreValue::Timestamp(1_700_000_000))
}

fn commit_put(
    store: &mut PersistStore,
    reg: &mut ResourceFinalizerRegistry<PersistStore>,
    key: &str,
    row: StoreRow,
) -> Result<u64, PersistError> {
    let mut tx = PersistTxn::begin(store, reg)?;
    tx.put(key, row);
    tx.commit(store, reg)
}

#[test]
fn versioned_schema_validation_rejects_bad_defs() -> TestRes {
    let valid_base = StoreSchema::new(
        "t",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("x", StoreColType::F64),
        ],
    )?;
    for (ver, idxs) in [
        (0, vec![]),
        (1, vec![UniqueIndexDef::new("", vec!["id".into()])]),
        (
            1,
            vec![
                UniqueIndexDef::new("u1", vec!["id".into()]),
                UniqueIndexDef::new("u1", vec!["id".into()]),
            ],
        ),
        (1, vec![UniqueIndexDef::new("u1", vec![])]),
        (
            1,
            vec![UniqueIndexDef::new("u1", vec!["id".into(), "id".into()])],
        ),
        (1, vec![UniqueIndexDef::new("u1", vec!["ghost".into()])]),
        (1, vec![UniqueIndexDef::new("u1", vec!["x".into()])]),
    ] {
        assert!(matches!(
            VersionedSchema::new(ver, valid_base.clone(), idxs),
            Err(PersistError::InvalidSchema { .. })
        ));
    }

    let f64_pk = StoreSchema::new(
        "f64pk",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![StoreColumn::new("k", StoreColType::F64).primary_key()],
    )?;
    assert!(matches!(
        VersionedSchema::new(1, f64_pk, vec![]),
        Err(PersistError::InvalidSchema { .. })
    ));

    let zero_len = StoreSchema::new(
        "zlen",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("s", StoreColType::Utf8String { max_len: Some(0) }),
        ],
    )?;
    assert!(matches!(
        VersionedSchema::new(1, zero_len, vec![]),
        Err(PersistError::InvalidSchema { .. })
    ));
    Ok(())
}

#[test]
fn memory_and_atomic_file_persistence_parity_checkpoint_and_reopen() -> TestRes {
    let schema_mem = users_v1(StoreKind::File)?;
    let schema_fs = users_v1(StoreKind::File)?;
    let cfg = PersistConfig {
        recovery_mode: RecoveryMode::Strict,
        page_max_rows: 2,
    };

    // 1. Run identical workload against deterministic memory double and real atomic file store.
    let tmp = TempStoreDir::create("parity")?;
    let mut mem = PersistStore::open_memory(schema_mem.clone(), cfg)?;
    let mut fs_store = PersistStore::open_file(&tmp.0, schema_fs.clone(), cfg)?;
    assert!(fs_store.memory_journal().is_none());
    assert!(fs_store.memory_journal_mut().is_none());

    let mut reg_mem = ResourceFinalizerRegistry::new();
    let mut reg_fs = ResourceFinalizerRegistry::new();

    for i in 1..=5i64 {
        let k = format!("u{i}");
        let r = user_row(
            i,
            &format!("u{i}@zed.dev"),
            10,
            Some(&format!("h{i}")),
            i % 2 == 0,
        );
        assert_eq!(commit_put(&mut mem, &mut reg_mem, &k, r.clone())?, i as u64);
        assert_eq!(commit_put(&mut fs_store, &mut reg_fs, &k, r)?, i as u64);
    }

    // Checkpoint into 3 BLAKE3-checksummed pages (5 rows, 2 rows/page => 3 pages).
    assert_eq!(mem.checkpoint()?, 3);
    assert_eq!(fs_store.checkpoint()?, 3);

    // Append post-checkpoint WAL mutations (put + delete).
    let mut tx_m = PersistTxn::begin(&mut mem, &mut reg_mem)?;
    tx_m.put("u6", user_row(6, "u6@zed.dev", 20, None, true));
    tx_m.delete("u2");
    assert_eq!(tx_m.pending_write_count(), 2);
    assert_eq!(tx_m.commit(&mut mem, &mut reg_mem)?, 6);

    let mut tx_f = PersistTxn::begin(&mut fs_store, &mut reg_fs)?;
    tx_f.put("u6", user_row(6, "u6@zed.dev", 20, None, true));
    tx_f.delete("u2");
    assert_eq!(tx_f.commit(&mut fs_store, &mut reg_fs)?, 6);

    // Close both cleanly and reopen to verify full snapshot + WAL replay parity.
    let journal = mem.into_memory_journal()?;
    let fs_stats = fs_store.close()?;
    assert_eq!(fs_stats.live_rows, 5);
    assert_eq!(fs_stats.generation, 6);
    assert!(!tmp.0.join("snapshot.zdb.tmp").exists());
    assert!(!tmp.0.join("wal.zdb.tmp").exists());

    // Leave a simulated stale .tmp file in dir and confirm reopen cleans it up.
    fs::write(tmp.0.join("snapshot.zdb.tmp"), b"stale-temp")?;

    let reopened_mem = PersistStore::reopen_memory(journal, schema_mem, cfg)?;
    let reopened_fs = PersistStore::open_file(&tmp.0, schema_fs, cfg)?;
    assert!(!tmp.0.join("snapshot.zdb.tmp").exists());

    assert_eq!(reopened_mem.generation(), 6);
    assert_eq!(reopened_fs.generation(), 6);
    assert_eq!(reopened_mem.len(), 5);
    assert_eq!(reopened_fs.len(), 5);
    assert_eq!(reopened_mem.live_keys(), reopened_fs.live_keys());
    assert_eq!(reopened_mem.stats().wal_frames_replayed, 1);
    assert_eq!(reopened_fs.stats().wal_frames_replayed, 1);
    for key in reopened_mem.live_keys() {
        assert_eq!(reopened_mem.get(&key)?, reopened_fs.get(&key)?);
    }
    assert!(matches!(
        reopened_fs.get("u2"),
        Err(PersistError::Store(StoreError::NotFound { .. }))
    ));

    let _ = reopened_mem.close()?;
    let _ = reopened_fs.close()?;
    Ok(())
}

#[test]
fn blake3_corruption_detection_and_torn_wal_recovery() -> TestRes {
    let schema = users_v1(StoreKind::Kv)?;
    let cfg = PersistConfig {
        recovery_mode: RecoveryMode::Strict,
        page_max_rows: 2,
    };
    let mut store = PersistStore::open_memory(schema.clone(), cfg)?;
    let mut reg = ResourceFinalizerRegistry::new();

    commit_put(
        &mut store,
        &mut reg,
        "u1",
        user_row(1, "a@z", 1, Some("a"), true),
    )?;
    commit_put(
        &mut store,
        &mut reg,
        "u2",
        user_row(2, "b@z", 1, Some("b"), false),
    )?;
    commit_put(
        &mut store,
        &mut reg,
        "u3",
        user_row(3, "c@z", 1, Some("c"), true),
    )?;
    assert_eq!(store.checkpoint()?, 2);

    commit_put(
        &mut store,
        &mut reg,
        "u4",
        user_row(4, "d@z", 2, Some("d"), true),
    )?;
    commit_put(
        &mut store,
        &mut reg,
        "u5",
        user_row(5, "e@z", 2, Some("e"), false),
    )?;
    let base_journal = store.into_memory_journal()?;
    assert!(base_journal.sync_count() >= 5);
    assert!(base_journal.snapshot_len() > 0);
    assert!(base_journal.wal_len() > 0);

    // 1. Corrupt snapshot header byte -> CorruptHeader.
    let mut bad_snap_hdr = base_journal.clone();
    assert!(bad_snap_hdr.corrupt_snapshot_byte(10));
    let err = PersistStore::reopen_memory(bad_snap_hdr, schema.clone(), cfg)
        .err()
        .ok_or("expected corrupt header")?;
    assert!(matches!(err, PersistError::CorruptHeader { .. }));
    assert_eq!(
        err.to_atom_word(),
        Word::atom(builtin_atom::IO_DEVICE_ERROR)
    );

    // 2. Corrupt snapshot page byte near the end -> CorruptPage.
    let mut bad_snap_page = base_journal.clone();
    let page_off = bad_snap_page.snapshot_len() - 5;
    assert!(bad_snap_page.corrupt_snapshot_byte(page_off));
    let err_page = PersistStore::reopen_memory(bad_snap_page, schema.clone(), cfg)
        .err()
        .ok_or("expected corrupt page")?;
    assert!(matches!(
        err_page,
        PersistError::CorruptPage { page_index: 1, .. }
    ));

    // 3. Corrupt WAL header byte -> CorruptHeader.
    let mut bad_wal_hdr = base_journal.clone();
    assert!(bad_wal_hdr.corrupt_wal_byte(12));
    assert!(matches!(
        PersistStore::reopen_memory(bad_wal_hdr, schema.clone(), cfg),
        Err(PersistError::CorruptHeader { .. })
    ));

    // 4. Corrupt WAL frame body -> CorruptWalFrame (even under TruncateTornTail!).
    let mut bad_wal_frame = base_journal.clone();
    let wal_off = bad_wal_frame.wal_len() - 10;
    assert!(bad_wal_frame.corrupt_wal_byte(wal_off));
    let torn_cfg = PersistConfig {
        recovery_mode: RecoveryMode::TruncateTornTail,
        page_max_rows: 2,
    };
    assert!(matches!(
        PersistStore::reopen_memory(bad_wal_frame, schema.clone(), torn_cfg),
        Err(PersistError::CorruptWalFrame { .. })
    ));

    // 5. Truncated trailing WAL frame: Strict fails closed; TruncateTornTail recovers cleanly to gen=4.
    let mut torn = base_journal.clone();
    let new_len = torn.wal_len() - 12;
    torn.truncate_wal(new_len);
    assert!(matches!(
        PersistStore::reopen_memory(torn.clone(), schema.clone(), cfg),
        Err(PersistError::TruncatedWalFrame { frame_index: 1, .. })
    ));

    let recovered = PersistStore::reopen_memory(torn, schema.clone(), torn_cfg)?;
    assert_eq!(recovered.generation(), 4);
    assert_eq!(recovered.len(), 4);
    assert!(recovered.get("u4").is_ok());
    assert!(matches!(
        recovered.get("u5"),
        Err(PersistError::Store(StoreError::NotFound { .. }))
    ));

    // 6. Short trailing garbage bytes (< header len) under TruncateTornTail also truncated cleanly.
    let mut short_tail = recovered.into_memory_journal()?;
    short_tail.append_raw_wal_bytes(&[0x5A, 0x46, 0x52]);
    let rec2 = PersistStore::reopen_memory(short_tail, schema.clone(), torn_cfg)?;
    assert_eq!(rec2.generation(), 4);

    // 7. Reopening with mismatched schema version fails closed with SchemaMismatch.
    let wrong_schema = VersionedSchema::new(
        2,
        schema.schema().clone(),
        schema.composite_unique_indexes().to_vec(),
    )?;
    let j2 = rec2.into_memory_journal()?;
    let err_sm = PersistStore::reopen_memory(j2, wrong_schema, cfg)
        .err()
        .ok_or("expected schema mismatch")?;
    assert!(matches!(
        err_sm,
        PersistError::SchemaMismatch {
            expected_version: 2,
            found_version: 1,
            ..
        }
    ));
    assert_eq!(
        err_sm.to_atom_word(),
        Word::atom(builtin_atom::CONTRACT_MISMATCH)
    );
    Ok(())
}

#[test]
fn unique_constraints_mvcc_isolation_fault_injection_and_on_abort() -> TestRes {
    let schema = users_v1(StoreKind::Postgres)?;
    let mut store = PersistStore::open_memory(schema.clone(), PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();

    // Insert u1 and u2; multiple NULL handles never collide on composite unique index!
    commit_put(
        &mut store,
        &mut reg,
        "u1",
        user_row(1, "a@z", 1, None, true),
    )?;
    commit_put(
        &mut store,
        &mut reg,
        "u2",
        user_row(2, "b@z", 1, None, true),
    )?;
    commit_put(
        &mut store,
        &mut reg,
        "u3",
        user_row(3, "c@z", 1, Some("root"), true),
    )?;

    // Single-column unique collision rejected atomically.
    let err_u = commit_put(
        &mut store,
        &mut reg,
        "u4",
        user_row(4, "a@z", 1, Some("other"), true),
    )
    .err()
    .ok_or("expected email collision")?;
    assert!(matches!(err_u, PersistError::UniqueCollision { .. }));
    assert_eq!(err_u.to_atom_word(), Word::atom(builtin_atom::COLLISION));

    // Composite unique index `(tenant, handle)` collision rejected atomically.
    let err_comp = commit_put(
        &mut store,
        &mut reg,
        "u4",
        user_row(4, "d@z", 1, Some("root"), true),
    )
    .err()
    .ok_or("expected composite unique collision")?;
    assert!(
        matches!(err_comp, PersistError::UniqueCollision { ref index_name, .. } if index_name == "uniq_tenant_handle")
    );

    // Intra-batch unique duplicate rejected atomically.
    let mut tx_dup = PersistTxn::begin(&mut store, &mut reg)?;
    tx_dup.put("u4", user_row(4, "dup@z", 2, Some("x"), true));
    tx_dup.put("u5", user_row(5, "dup@z", 2, Some("y"), true));
    assert!(matches!(
        tx_dup.commit(&mut store, &mut reg),
        Err(PersistError::UniqueCollision { .. })
    ));

    // Atomic swap of unique emails in a single transaction succeeds!
    let mut tx_swap = PersistTxn::begin(&mut store, &mut reg)?;
    tx_swap.put("u1", user_row(1, "b@z", 1, Some("h1"), true));
    tx_swap.put("u2", user_row(2, "a@z", 1, Some("h2"), true));
    assert_eq!(tx_swap.commit(&mut store, &mut reg)?, 4);
    assert_eq!(
        store.get("u1")?.get("email"),
        Some(&StoreValue::Utf8("b@z".to_owned()))
    );
    assert_eq!(
        store.get("u2")?.get("email"),
        Some(&StoreValue::Utf8("a@z".to_owned()))
    );

    // MVCC snapshot isolation: tx1 sees gen=4 while tx2 commits gen=5; history reclaims to 0 once closed.
    let mut tx1 = PersistTxn::begin(&mut store, &mut reg)?;
    let mut tx2 = PersistTxn::begin(&mut store, &mut reg)?;
    tx2.put("u1", user_row(1, "b2@z", 1, Some("h1"), false));
    tx2.put("u9", user_row(9, "u9@z", 9, Some("n9"), true));
    assert_eq!(tx2.commit(&mut store, &mut reg)?, 5);
    assert!(store.stats().retained_mvcc_history >= 2);

    // tx1 still sees old u1 and does not see u9!
    assert_eq!(
        tx1.get(&store, "u1")?.get("email"),
        Some(&StoreValue::Utf8("b@z".to_owned()))
    );
    assert!(matches!(
        tx1.get(&store, "u9"),
        Err(PersistError::Store(StoreError::NotFound { .. }))
    ));

    // Read-your-own-writes overlay + optimistic write-write collision on u1!
    tx1.delete("u2");
    assert!(matches!(
        tx1.get(&store, "u2"),
        Err(PersistError::Store(StoreError::NotFound { .. }))
    ));
    tx1.put("u1", user_row(1, "conflict@z", 1, Some("h1"), true));
    let err_ww = tx1
        .commit(&mut store, &mut reg)
        .err()
        .ok_or("expected ww collision")?;
    assert!(matches!(
        err_ww,
        PersistError::Store(StoreError::Collision { .. })
    ));
    assert_eq!(store.active_txn_count(), 0);
    assert_eq!(store.stats().retained_mvcc_history, 0);

    // Deterministic WAL write fault injection leaves store untouched and rolls back txn cleanly.
    if let Some(j) = store.memory_journal_mut() {
        j.inject_next_write_failure();
    }
    let mut tx_io = PersistTxn::begin(&mut store, &mut reg)?;
    tx_io.put("u10", user_row(10, "io@z", 1, Some("io"), true));
    let err_io = tx_io
        .commit(&mut store, &mut reg)
        .err()
        .ok_or("expected io error")?;
    assert!(matches!(err_io, PersistError::Io { .. }));
    assert_eq!(err_io.to_atom_word(), Word::atom(builtin_atom::IO_ERROR));
    assert!(store.is_poisoned());
    assert!(store.get("u10").is_err());
    let recovered_journal = store.into_memory_journal()?;
    let mut store =
        PersistStore::reopen_memory(recovered_journal, schema.clone(), PersistConfig::default())?;
    assert!(!store.is_poisoned());

    // Step-2 onAbort(rollback), audit_unconsumed_txns, active-txn guard, and wrong-store check.
    let tx_leak = PersistTxn::begin(&mut store, &mut reg)?;
    let leak_id = tx_leak.txn_id();
    assert_eq!(store.txn_state(leak_id), Some(TxnLifecycleState::Active));
    assert!(store.audit_unconsumed_txns().is_err());
    assert!(matches!(
        store.checkpoint(),
        Err(PersistError::ActiveTransactionsPresent { active_count: 1 })
    ));

    let other_store = PersistStore::open_memory(schema.clone(), PersistConfig::default())?;
    assert!(matches!(
        tx_leak.get(&other_store, "u1"),
        Err(PersistError::Store(StoreError::TxnAlreadyConsumed { .. }))
    ));
    let released = reg.release_all(&mut store);
    assert_eq!(released, 1);
    assert_eq!(store.txn_state(leak_id), Some(TxnLifecycleState::Aborted));
    assert!(store.audit_unconsumed_txns().is_ok());

    // Explicit rollback & handshake open.
    let tx_rb = PersistTxn::begin(&mut store, &mut reg)?;
    tx_rb.rollback(&mut store, &mut reg)?;
    let journal = store.into_memory_journal()?;
    let (hs_store, hs_rep) = PersistStore::open_memory_with_handshake(
        journal,
        schema.clone(),
        schema.schema(),
        StoreAccessMode::ReadWrite,
        None,
        PersistConfig::default(),
    )?;
    assert_eq!(hs_rep.checked_read_columns, 8);
    let _ = hs_store.close()?;
    let _ = other_store.close()?;
    Ok(())
}

#[test]
fn transactional_schema_migration_runner_all_transforms_and_rollback() -> TestRes {
    let v1 = users_v1(StoreKind::Postgres)?;
    let mut store = PersistStore::open_memory(v1.clone(), PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();

    commit_put(
        &mut store,
        &mut reg,
        "u1",
        user_row(1, "a@z", 10, None, true),
    )?;
    commit_put(
        &mut store,
        &mut reg,
        "u2",
        user_row(2, "b@z", 10, Some("long_handle_name"), false),
    )?;

    // Build v2 exercising:
    // - widen id Int32 -> Int64 (Identity)
    // - rename email -> contact_email
    // - convert tenant Int32 -> tenant_str Utf8 (IntToUtf8)
    // - convert handle nullable -> NOT NULL varchar(4) (CoalesceNull on u1, TruncateUtf8 on separate col)
    // - convert active Bool -> active_flag Int32 (BoolToInt)
    // - clamp score? Keep score, archive `raw` into `archived_raw` via DropColumn
    // - backfill required `tier` column
    // - add defaulted `extra` column
    let v2_base = StoreSchema::new(
        "users",
        StoreKind::Postgres,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new(
                "contact_email",
                StoreColType::Utf8String { max_len: Some(64) },
            )
            .unique(),
            StoreColumn::new("tenant_str", StoreColType::Utf8String { max_len: Some(16) }),
            StoreColumn::new("handle", StoreColType::Utf8String { max_len: Some(32) }),
            StoreColumn::new("active_flag", StoreColType::Int32),
            StoreColumn::new("score", StoreColType::F64),
            StoreColumn::new("archived_raw", StoreColType::Bytes { max_len: Some(32) }).nullable(),
            StoreColumn::new("created_at", StoreColType::Timestamp),
            StoreColumn::new("tier", StoreColType::Utf8String { max_len: Some(16) }),
            StoreColumn::new("extra", StoreColType::Int32).with_default(),
        ],
    )?;
    let v2 = VersionedSchema::new(2, v2_base, vec![])?;

    // Missing explicit plan MUST be rejected without mutating live store!
    let err_empty = store
        .apply_migration(v2.clone(), &RuntimeMigrationPlan::empty())
        .err()
        .ok_or("expected rejected migration")?;
    assert!(matches!(err_empty, PersistError::MigrationRejected { .. }));
    assert_eq!(store.schema().version(), 1);
    assert_eq!(store.generation(), 2);

    // Supply complete migration plan.
    let plan12 = RuntimeMigrationPlan::empty()
        .with_step(RuntimeMigrationStep::RenameColumn {
            from: "email".to_owned(),
            to: "contact_email".to_owned(),
        })
        .with_step(RuntimeMigrationStep::ConvertColumn {
            from: "tenant".to_owned(),
            to: "tenant_str".to_owned(),
            transform: ValueTransform::IntToUtf8,
        })
        .with_step(RuntimeMigrationStep::ConvertColumn {
            from: "handle".to_owned(),
            to: "handle".to_owned(),
            transform: ValueTransform::CoalesceNull {
                fallback: StoreValue::Utf8("anon".to_owned()),
            },
        })
        .with_step(RuntimeMigrationStep::ConvertColumn {
            from: "active".to_owned(),
            to: "active_flag".to_owned(),
            transform: ValueTransform::BoolToInt,
        })
        .with_step(RuntimeMigrationStep::DropColumn {
            column: "raw".to_owned(),
            archive_into: Some("archived_raw".to_owned()),
        })
        .with_step(RuntimeMigrationStep::BackfillColumn {
            to: "tier".to_owned(),
            default_value: StoreValue::Utf8("free".to_owned()),
        });

    let rep12 = store.apply_migration(v2.clone(), &plan12)?;
    assert_eq!(rep12.from_version, 1);
    assert_eq!(rep12.to_version, 2);
    assert_eq!(rep12.migrated_rows, 2);
    assert_eq!(store.schema().version(), 2);

    let r1 = store.get("u1")?;
    assert_eq!(
        r1.get("contact_email"),
        Some(&StoreValue::Utf8("a@z".to_owned()))
    );
    assert_eq!(
        r1.get("tenant_str"),
        Some(&StoreValue::Utf8("10".to_owned()))
    );
    assert_eq!(r1.get("handle"), Some(&StoreValue::Utf8("anon".to_owned())));
    assert_eq!(r1.get("active_flag"), Some(&StoreValue::Int(1)));
    assert_eq!(
        r1.get("archived_raw"),
        Some(&StoreValue::Bytes(vec![1, 2, 3]))
    );
    assert_eq!(r1.get("tier"), Some(&StoreValue::Utf8("free".to_owned())));
    assert_eq!(r1.get("extra"), None);

    // v2 -> v3: adding a UNIQUE constraint on `tier` (both rows have "free") fails atomically
    // with `UniqueCollision` leaving v2 intact!
    let mut v3_cols: Vec<StoreColumn> = v2.schema().columns().values().cloned().collect();
    for col in &mut v3_cols {
        if col.name == "tier" {
            col.unique = true;
        }
    }
    let v3_collide = VersionedSchema::new(
        3,
        StoreSchema::new(
            "users",
            StoreKind::Postgres,
            CommitStrength::Transactional,
            v3_cols,
        )?,
        vec![],
    )?;
    let err_coll = store
        .apply_migration(
            v3_collide,
            &RuntimeMigrationPlan::empty().with_step(RuntimeMigrationStep::AuthorizeUniqueIndex {
                name: "tier".to_owned(),
            }),
        )
        .err()
        .ok_or("expected unique collision during migration")?;
    assert!(matches!(err_coll, PersistError::UniqueCollision { .. }));
    assert_eq!(store.schema().version(), 2);

    // v2 -> v3 valid: TruncateUtf8 on `handle` -> varchar(4) + ClampInt32 on `id` + Identity.
    let v3_base = StoreSchema::new(
        "users",
        StoreKind::Postgres,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int32).primary_key(),
            StoreColumn::new(
                "contact_email",
                StoreColType::Utf8String { max_len: Some(64) },
            )
            .unique(),
            StoreColumn::new("tenant_str", StoreColType::Utf8String { max_len: Some(16) }),
            StoreColumn::new("handle", StoreColType::Utf8String { max_len: Some(4) }),
            StoreColumn::new("active_flag", StoreColType::Int32),
            StoreColumn::new("score", StoreColType::F64),
            StoreColumn::new("archived_raw", StoreColType::Bytes { max_len: Some(32) }).nullable(),
            StoreColumn::new("created_at", StoreColType::Timestamp),
            StoreColumn::new("tier", StoreColType::Utf8String { max_len: Some(16) }),
            StoreColumn::new("extra", StoreColType::Int32).with_default(),
        ],
    )?;
    let v3 = VersionedSchema::new(3, v3_base, vec![])?;
    let plan23 = RuntimeMigrationPlan::empty()
        .with_step(RuntimeMigrationStep::ConvertColumn {
            from: "id".to_owned(),
            to: "id".to_owned(),
            transform: ValueTransform::ClampInt32,
        })
        .with_step(RuntimeMigrationStep::ConvertColumn {
            from: "handle".to_owned(),
            to: "handle".to_owned(),
            transform: ValueTransform::TruncateUtf8 { max_chars: 4 },
        })
        .with_step(RuntimeMigrationStep::ConvertColumn {
            from: "extra".to_owned(),
            to: "extra".to_owned(),
            transform: ValueTransform::Identity,
        });
    let rep23 = store.apply_migration(v3.clone(), &plan23)?;
    assert_eq!(rep23.to_version, 3);
    assert_eq!(
        store.get("u2")?.get("handle"),
        Some(&StoreValue::Utf8("long".to_owned()))
    );

    // Reopen persisted journal at v3 and verify migrated snapshot survives restart!
    let j3 = store.into_memory_journal()?;
    let reopened = PersistStore::reopen_memory(j3, v3, PersistConfig::default())?;
    assert_eq!(reopened.schema().version(), 3);
    assert_eq!(
        reopened.get("u2")?.get("handle"),
        Some(&StoreValue::Utf8("long".to_owned()))
    );
    let _ = reopened.close()?;
    Ok(())
}

#[test]
fn backend_io_faults_migration_step_validation_and_error_atoms() -> TestRes {
    // 1. Complete PersistError::to_atom_word coverage including Store(_) arm.
    assert_eq!(
        PersistError::Store(StoreError::NotFound { key: "k".into() }).to_atom_word(),
        Word::atom(builtin_atom::NOT_FOUND)
    );

    let v1 = users_v1(StoreKind::File)?;
    // 2. MemoryJournal injected faults on WAL header init & snapshot checkpoint write.
    let mut fault_hdr = MemoryJournal::new();
    fault_hdr.inject_next_write_failure();
    assert!(matches!(
        PersistStore::reopen_memory(fault_hdr, v1.clone(), PersistConfig::default()),
        Err(PersistError::Io { .. })
    ));

    let mut mem = PersistStore::open_memory(v1.clone(), PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();
    commit_put(
        &mut mem,
        &mut reg,
        "u1",
        user_row(1, "a@z", 1, Some("h"), true),
    )?;
    if let Some(j) = mem.memory_journal_mut() {
        j.inject_next_write_failure();
    }
    assert!(matches!(mem.checkpoint(), Err(PersistError::Io { .. })));
    assert!(mem.is_poisoned());
    let mem_j = mem.into_memory_journal()?;
    let mut mem = PersistStore::reopen_memory(mem_j, v1.clone(), PersistConfig::default())?;
    assert!(!mem.is_poisoned());

    // 3. Deterministic EISDIR FileJournal error paths (read_snapshot, read_wal, cleanup_stale_temps, write_atomic).
    let cfg = PersistConfig::default();
    for (tag, bad_dir) in [
        ("eisdir_snap", "snapshot.zdb"),
        ("eisdir_wal", "wal.zdb"),
        ("eisdir_tmp", "snapshot.zdb.tmp"),
    ] {
        let d = TempStoreDir::create(tag)?;
        fs::create_dir(d.0.join(bad_dir))?;
        assert!(matches!(
            PersistStore::open_file(&d.0, v1.clone(), cfg),
            Err(PersistError::Io { .. })
        ));
    }
    let d_cp = TempStoreDir::create("eisdir_cp")?;
    let mut fs_cp = PersistStore::open_file(&d_cp.0, v1.clone(), cfg)?;
    fs::create_dir(d_cp.0.join("snapshot.zdb"))?;
    assert!(matches!(fs_cp.checkpoint(), Err(PersistError::Io { .. })));
    assert!(!d_cp.0.join("snapshot.zdb.tmp").exists());
    let _ = fs_cp.close()?;

    // 4. Migration step column validation + runtime transform failure inside apply_migration.
    let v2 = VersionedSchema::new(
        2,
        v1.schema().clone(),
        v1.composite_unique_indexes().to_vec(),
    )?;
    for bad_step in [
        RuntimeMigrationStep::RenameColumn {
            from: "missing_src".into(),
            to: "email".into(),
        },
        RuntimeMigrationStep::RenameColumn {
            from: "email".into(),
            to: "missing_dst".into(),
        },
        RuntimeMigrationStep::BackfillColumn {
            to: "missing_bf".into(),
            default_value: StoreValue::Int(0),
        },
        RuntimeMigrationStep::ConvertColumn {
            from: "missing_c".into(),
            to: "email".into(),
            transform: ValueTransform::Identity,
        },
        RuntimeMigrationStep::ConvertColumn {
            from: "email".into(),
            to: "missing_c".into(),
            transform: ValueTransform::Identity,
        },
        RuntimeMigrationStep::DropColumn {
            column: "raw".into(),
            archive_into: Some("missing_arch".into()),
        },
        RuntimeMigrationStep::ConvertColumn {
            from: "active".into(),
            to: "email".into(),
            transform: ValueTransform::IntToUtf8,
        },
    ] {
        let plan = RuntimeMigrationPlan::empty().with_step(bad_step);
        assert!(matches!(
            mem.apply_migration(v2.clone(), &plan),
            Err(PersistError::MigrationRejected { .. })
        ));
    }
    assert_eq!(
        mem.apply_migration(v2, &RuntimeMigrationPlan::empty())?
            .to_version,
        2
    );

    // 5. Additional backend.rs bounds & file-WAL error/truncation paths.
    assert!(!MemoryJournal::new().corrupt_snapshot_byte(999_999));
    assert!(!MemoryJournal::new().corrupt_wal_byte(999_999));
    let file_blocker = d_cp.0.join("not_a_dir");
    fs::write(&file_blocker, b"x")?;
    assert!(matches!(
        PersistStore::open_file(&file_blocker.join("child"), v1.clone(), cfg),
        Err(PersistError::Io { .. })
    ));
    let d_wal_gone = TempStoreDir::create("wal_gone")?;
    let mut s_gone = PersistStore::open_file(&d_wal_gone.0, v1.clone(), cfg)?;
    fs::remove_file(d_wal_gone.0.join("wal.zdb"))?;
    let mut tx_gone = PersistTxn::begin(&mut s_gone, &mut reg)?;
    tx_gone.put("u1", user_row(1, "gone@z", 1, None, true));
    assert!(matches!(
        tx_gone.commit(&mut s_gone, &mut reg),
        Err(PersistError::Io { .. })
    ));
    let _ = s_gone.close()?;
    let d_torn = TempStoreDir::create("file_torn_int")?;
    let mut s_torn = PersistStore::open_file(&d_torn.0, v1.clone(), cfg)?;
    commit_put(
        &mut s_torn,
        &mut reg,
        "u1",
        user_row(1, "t@z", 1, None, true),
    )?;
    let _ = s_torn.close()?;
    let mut wb = fs::read(d_torn.0.join("wal.zdb"))?;
    wb.extend_from_slice(&[0x55; 9]);
    fs::write(d_torn.0.join("wal.zdb"), &wb)?;
    let s_rec = PersistStore::open_file(
        &d_torn.0,
        v1.clone(),
        PersistConfig {
            recovery_mode: RecoveryMode::TruncateTornTail,
            ..cfg
        },
    )?;
    assert_eq!(s_rec.live_keys().len(), 1);
    let _ = s_rec.close()?;

    // 6. Complete ValueTransform::apply, check_evolution_safety & default_sentinel_for paths.
    for (tr, bad_v) in [
        (ValueTransform::IntToUtf8, StoreValue::Bool(true)),
        (ValueTransform::BoolToInt, StoreValue::Int(1)),
        (
            ValueTransform::TruncateUtf8 { max_chars: 2 },
            StoreValue::Int(1),
        ),
        (ValueTransform::ClampInt32, StoreValue::Bool(false)),
    ] {
        assert_eq!(tr.apply(Some(&StoreValue::Null))?, StoreValue::Null);
        assert_eq!(tr.apply(None)?, StoreValue::Null);
        assert!(tr.apply(Some(&bad_v)).is_err());
    }
    let base_cols = |n_ty, opt_null, tag_uniq| {
        let mut opt = StoreColumn::new("opt", StoreColType::Int32);
        if opt_null {
            opt = opt.nullable();
        }
        let mut tag = StoreColumn::new("tag", StoreColType::Int32);
        if tag_uniq {
            tag = tag.unique();
        }
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("n", n_ty),
            opt,
            tag,
        ]
    };
    let mk_evo = |ver, cols: Vec<StoreColumn>| -> Result<VersionedSchema, PersistError> {
        let s = StoreSchema::new(
            "evo_cov",
            StoreKind::File,
            CommitStrength::Transactional,
            cols,
        )?;
        VersionedSchema::new(ver, s, vec![])
    };
    let mut sm = PersistStore::open_memory(
        mk_evo(1, base_cols(StoreColType::Int64, true, false))?,
        PersistConfig::default(),
    )?;
    let r_seed = StoreRow::new()
        .with_col("id", StoreValue::Int(1))
        .with_col("n", StoreValue::Int(2))
        .with_col("tag", StoreValue::Int(3));
    commit_put(&mut sm, &mut reg, "k1", r_seed)?;
    let mut extra_req = base_cols(StoreColType::Int64, true, false);
    extra_req.push(StoreColumn::new("req", StoreColType::Bool));
    for bad_cols in [
        base_cols(StoreColType::Int32, true, false),
        base_cols(StoreColType::Int64, false, false),
        base_cols(StoreColType::Int64, true, true),
        extra_req,
    ] {
        let tgt = mk_evo(2, bad_cols)?;
        assert!(
            sm.apply_migration(tgt, &RuntimeMigrationPlan::empty())
                .is_err()
        );
    }
    let mut def_cols = base_cols(StoreColType::Int64, true, false);
    for (n, ty) in [
        ("d_bool", StoreColType::Bool),
        ("d_int", StoreColType::Int),
        ("d_f64", StoreColType::F64),
        ("d_str", StoreColType::Utf8String { max_len: None }),
        ("d_bytes", StoreColType::Bytes { max_len: None }),
        ("d_ts", StoreColType::Timestamp),
    ] {
        def_cols.push(StoreColumn::new(n, ty).with_default());
    }
    let rep_def = sm.apply_migration(mk_evo(2, def_cols)?, &RuntimeMigrationPlan::empty())?;
    assert_eq!(rep_def.migrated_rows, 1);
    let _ = sm.close()?;
    let _ = mem.close()?;
    Ok(())
}
