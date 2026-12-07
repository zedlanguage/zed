//! Targeted regression tests covering crash recovery between snapshot & WAL
//! rename (`P0-1`) and runtime schema migration overwrite, unique-index, and
//! static `ValueTransform` safety guards (`P0-2`) (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::persist_store::{
    PersistConfig, PersistError, PersistStore, PersistTxn, RuntimeMigrationPlan,
    RuntimeMigrationStep, ValueTransform, VersionedSchema,
};
use zed_rt::{
    CommitStrength, ResourceFinalizerRegistry, StoreColType, StoreColumn, StoreKind, StoreRow,
    StoreSchema, StoreValue,
};

type TestRes = Result<(), Box<dyn Error>>;

static EDGE_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct EdgeTmpDir(PathBuf);

impl EdgeTmpDir {
    fn create(label: &str) -> Result<Self, Box<dyn Error>> {
        let id = EDGE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_persist_edges_{label}_{}_{id}",
            std::process::id()
        ));
        if dir.exists() {
            fs::remove_dir_all(&dir)?;
        }
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for EdgeTmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn mk_schema(version: u64, cols: Vec<StoreColumn>) -> Result<VersionedSchema, PersistError> {
    let base = StoreSchema::new(
        "edges",
        StoreKind::File,
        CommitStrength::Transactional,
        cols,
    )?;
    VersionedSchema::new(version, base, vec![])
}

fn commit_row(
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
fn crash_between_snapshot_and_wal_rename_recovers_safely_and_rejects_future_wal() -> TestRes {
    let v1 = mk_schema(
        1,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("val", StoreColType::Int32),
        ],
    )?;
    let v2 = mk_schema(
        2,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("val", StoreColType::Int64),
        ],
    )?;
    let mut reg = ResourceFinalizerRegistry::new();

    // 1. Crash between snapshot.zdb rename and wal.zdb rename during checkpoint():
    //    capture the pre-checkpoint WAL, run checkpoint, then restore stale WAL!
    let d_cp = EdgeTmpDir::create("crash_checkpoint")?;
    let mut s = PersistStore::open_file(&d_cp.0, v1.clone(), PersistConfig::default())?;
    commit_row(
        &mut s,
        &mut reg,
        "k1",
        StoreRow::new()
            .with_col("id", StoreValue::Int(1))
            .with_col("val", StoreValue::Int(10)),
    )?;
    commit_row(
        &mut s,
        &mut reg,
        "k2",
        StoreRow::new()
            .with_col("id", StoreValue::Int(2))
            .with_col("val", StoreValue::Int(20)),
    )?;
    let stale_pre_cp_wal = fs::read(d_cp.0.join("wal.zdb"))?;
    let _ = s.checkpoint()?;
    let _ = s.close()?;
    // Simulate crash right after snapshot.zdb rename (gen=2) before wal.zdb rename (base=0, frames 1..=2).
    fs::write(d_cp.0.join("wal.zdb"), &stale_pre_cp_wal)?;

    let mut reopened = PersistStore::open_file(&d_cp.0, v1.clone(), PersistConfig::default())?;
    assert_eq!(reopened.generation(), 2);
    assert_eq!(reopened.get("k1")?.get("val"), Some(&StoreValue::Int(10)));
    assert_eq!(reopened.get("k2")?.get("val"), Some(&StoreValue::Int(20)));
    // Subsequent commits continue cleanly on the reset WAL!
    commit_row(
        &mut reopened,
        &mut reg,
        "k3",
        StoreRow::new()
            .with_col("id", StoreValue::Int(3))
            .with_col("val", StoreValue::Int(30)),
    )?;
    let _ = reopened.close()?;

    // 2. Crash between snapshot.zdb rename and wal.zdb rename during apply_migration() (v1 -> v2):
    let d_mig = EdgeTmpDir::create("crash_migration")?;
    let mut sm = PersistStore::open_file(&d_mig.0, v1.clone(), PersistConfig::default())?;
    commit_row(
        &mut sm,
        &mut reg,
        "m1",
        StoreRow::new()
            .with_col("id", StoreValue::Int(7))
            .with_col("val", StoreValue::Int(77)),
    )?;
    let stale_v1_wal = fs::read(d_mig.0.join("wal.zdb"))?;
    let _ = sm.apply_migration(v2.clone(), &RuntimeMigrationPlan::empty())?;
    let _ = sm.close()?;
    // Restore stale v1 WAL while v2 snapshot (gen=2) is already on disk!
    fs::write(d_mig.0.join("wal.zdb"), &stale_v1_wal)?;

    let reopened_v2 = PersistStore::open_file(&d_mig.0, v2.clone(), PersistConfig::default())?;
    assert_eq!(reopened_v2.schema().version(), 2);
    assert_eq!(reopened_v2.generation(), 2);
    assert_eq!(
        reopened_v2.get("m1")?.get("val"),
        Some(&StoreValue::Int(77))
    );
    let _ = reopened_v2.close()?;

    // 3. Fail-closed negative controls:
    //    (a) Stale snapshot (gen=1) paired with newer WAL (base_gen=2 > snap.gen=1) MUST fail!
    let d_newer_wal = EdgeTmpDir::create("stale_snap_newer_wal")?;
    let mut sn = PersistStore::open_file(&d_newer_wal.0, v1.clone(), PersistConfig::default())?;
    commit_row(
        &mut sn,
        &mut reg,
        "k1",
        StoreRow::new()
            .with_col("id", StoreValue::Int(1))
            .with_col("val", StoreValue::Int(1)),
    )?;
    let _ = sn.checkpoint()?;
    let snap_gen1 = fs::read(d_newer_wal.0.join("snapshot.zdb"))?;
    commit_row(
        &mut sn,
        &mut reg,
        "k2",
        StoreRow::new()
            .with_col("id", StoreValue::Int(2))
            .with_col("val", StoreValue::Int(2)),
    )?;
    let _ = sn.checkpoint()?;
    let _ = sn.close()?;
    // Put gen=1 snapshot next to gen=2 WAL -> MUST fail closed!
    fs::write(d_newer_wal.0.join("snapshot.zdb"), &snap_gen1)?;
    assert!(matches!(
        PersistStore::open_file(&d_newer_wal.0, v1.clone(), PersistConfig::default()),
        Err(PersistError::CorruptHeader { .. })
    ));

    //    (b) Same-schema WAL carrying unapplied frames (gen=3 > snap.gen=2) with mismatched base=0 MUST fail!
    let d_unapplied = EdgeTmpDir::create("unapplied_wal_frames")?;
    let mut su = PersistStore::open_file(&d_unapplied.0, v1.clone(), PersistConfig::default())?;
    for i in 1..=3i64 {
        commit_row(
            &mut su,
            &mut reg,
            &format!("k{i}"),
            StoreRow::new()
                .with_col("id", StoreValue::Int(i))
                .with_col("val", StoreValue::Int(i)),
        )?;
    }
    let wal_with_gen3 = fs::read(d_unapplied.0.join("wal.zdb"))?;
    let _ = su.close()?;
    // Copy gen=2 snapshot from d_cp alongside WAL (base=0, frames 1..=3) -> MUST fail closed!
    fs::copy(
        d_cp.0.join("snapshot.zdb"),
        d_unapplied.0.join("snapshot.zdb"),
    )?;
    fs::write(d_unapplied.0.join("wal.zdb"), &wal_with_gen3)?;
    assert!(matches!(
        PersistStore::open_file(&d_unapplied.0, v1.clone(), PersistConfig::default()),
        Err(PersistError::CorruptHeader { .. })
    ));

    //    (c) Opening a v2 WAL under v1 schema (wal.schema_version > active) MUST fail with SchemaMismatch!
    let d_v2_wal = EdgeTmpDir::create("v2_wal_under_v1")?;
    let mut sv2 = PersistStore::open_file(&d_v2_wal.0, v2, PersistConfig::default())?;
    commit_row(
        &mut sv2,
        &mut reg,
        "z1",
        StoreRow::new()
            .with_col("id", StoreValue::Int(1))
            .with_col("val", StoreValue::Int(1)),
    )?;
    let _ = sv2.close()?;
    assert!(matches!(
        PersistStore::open_file(&d_v2_wal.0, v1, PersistConfig::default()),
        Err(PersistError::SchemaMismatch { .. })
    ));

    //    (d) Multi-write unique collision against external key & single-write Occupied update/delete with MVCC history.
    let uniq_s = mk_schema(
        1,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("code", StoreColType::Int64).unique(),
        ],
    )?;
    let mut su2 = PersistStore::open_memory(uniq_s, PersistConfig::default())?;
    commit_row(
        &mut su2,
        &mut reg,
        "k0",
        StoreRow::new()
            .with_col("id", StoreValue::Int(0))
            .with_col("code", StoreValue::Int(100)),
    )?;
    let mut tx_multi = PersistTxn::begin(&mut su2, &mut reg)?;
    tx_multi.put(
        "k1",
        StoreRow::new()
            .with_col("id", StoreValue::Int(1))
            .with_col("code", StoreValue::Int(200)),
    );
    tx_multi.put(
        "k2",
        StoreRow::new()
            .with_col("id", StoreValue::Int(2))
            .with_col("code", StoreValue::Int(100)),
    );
    assert!(matches!(
        tx_multi.commit(&mut su2, &mut reg),
        Err(PersistError::UniqueCollision { .. })
    ));
    let reader = PersistTxn::begin(&mut su2, &mut reg)?;
    commit_row(
        &mut su2,
        &mut reg,
        "k0",
        StoreRow::new()
            .with_col("id", StoreValue::Int(0))
            .with_col("code", StoreValue::Int(101)),
    )?;
    let mut tx_del = PersistTxn::begin(&mut su2, &mut reg)?;
    tx_del.delete("k0");
    let _ = tx_del.commit(&mut su2, &mut reg)?;
    assert_eq!(
        reader.get(&su2, "k0")?.get("code"),
        Some(&StoreValue::Int(100))
    );
    reader.rollback(&mut su2, &mut reg)?;
    let _ = su2.close()?;
    Ok(())
}

#[test]
fn runtime_migration_blocks_overwrites_unique_bypasses_and_invalid_transforms_even_when_empty()
-> TestRes {
    let base_v1 = mk_schema(
        1,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("a", StoreColType::Int64),
            StoreColumn::new("b", StoreColType::Int64),
            StoreColumn::new("opt", StoreColType::Int64).nullable(),
            StoreColumn::new("txt", StoreColType::Utf8String { max_len: Some(32) }),
            StoreColumn::new("flag", StoreColType::Bool),
        ],
    )?;

    // 1. Silent overwrite of existing column `b` rejected for Rename, Convert, Drop(archive), Backfill!
    let v2_drop_a = mk_schema(
        2,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("b", StoreColType::Int64),
            StoreColumn::new("opt", StoreColType::Int64).nullable(),
            StoreColumn::new("txt", StoreColType::Utf8String { max_len: Some(32) }),
            StoreColumn::new("flag", StoreColType::Bool),
        ],
    )?;
    let mut store = PersistStore::open_memory(base_v1.clone(), PersistConfig::default())?;
    for bad_plan in [
        RuntimeMigrationPlan::empty().with_step(RuntimeMigrationStep::RenameColumn {
            from: "a".into(),
            to: "b".into(),
        }),
        RuntimeMigrationPlan::empty().with_step(RuntimeMigrationStep::ConvertColumn {
            from: "a".into(),
            to: "b".into(),
            transform: ValueTransform::Identity,
        }),
        RuntimeMigrationPlan::empty().with_step(RuntimeMigrationStep::DropColumn {
            column: "a".into(),
            archive_into: Some("b".into()),
        }),
        RuntimeMigrationPlan::empty()
            .with_step(RuntimeMigrationStep::DropColumn {
                column: "a".into(),
                archive_into: None,
            })
            .with_step(RuntimeMigrationStep::BackfillColumn {
                to: "b".into(),
                default_value: StoreValue::Int(99),
            }),
        // Duplicate source consumer on `a`
        RuntimeMigrationPlan::empty()
            .with_step(RuntimeMigrationStep::RenameColumn {
                from: "a".into(),
                to: "b".into(),
            })
            .with_step(RuntimeMigrationStep::DropColumn {
                column: "a".into(),
                archive_into: None,
            }),
        // Duplicate target writer on `b`
        RuntimeMigrationPlan::empty()
            .with_step(RuntimeMigrationStep::RenameColumn {
                from: "a".into(),
                to: "b".into(),
            })
            .with_step(RuntimeMigrationStep::ConvertColumn {
                from: "b".into(),
                to: "b".into(),
                transform: ValueTransform::Identity,
            }),
    ] {
        assert!(matches!(
            store.apply_migration(v2_drop_a.clone(), &bad_plan),
            Err(PersistError::MigrationRejected { .. })
        ));
    }

    // 2. UNIQUE bypasses rejected across ConvertColumn(Identity), DropColumn(archive_into), and new column!
    let v2_uniq_convert = mk_schema(
        2,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("a", StoreColType::Int64).unique(),
            StoreColumn::new("b", StoreColType::Int64),
            StoreColumn::new("opt", StoreColType::Int64).nullable(),
            StoreColumn::new("txt", StoreColType::Utf8String { max_len: Some(32) }),
            StoreColumn::new("flag", StoreColType::Bool),
        ],
    )?;
    assert!(matches!(
        store.apply_migration(
            v2_uniq_convert,
            &RuntimeMigrationPlan::empty().with_step(RuntimeMigrationStep::ConvertColumn {
                from: "a".into(),
                to: "a".into(),
                transform: ValueTransform::Identity,
            }),
        ),
        Err(PersistError::MigrationRejected { .. })
    ));

    let v2_uniq_archive = mk_schema(
        2,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("arch_a", StoreColType::Int64).unique(),
            StoreColumn::new("b", StoreColType::Int64),
            StoreColumn::new("opt", StoreColType::Int64).nullable(),
            StoreColumn::new("txt", StoreColType::Utf8String { max_len: Some(32) }),
            StoreColumn::new("flag", StoreColType::Bool),
        ],
    )?;
    assert!(matches!(
        store.apply_migration(
            v2_uniq_archive,
            &RuntimeMigrationPlan::empty().with_step(RuntimeMigrationStep::DropColumn {
                column: "a".into(),
                archive_into: Some("arch_a".into()),
            }),
        ),
        Err(PersistError::MigrationRejected { .. })
    ));

    let v2_uniq_new = mk_schema(
        2,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("a", StoreColType::Int64),
            StoreColumn::new("b", StoreColType::Int64),
            StoreColumn::new("opt", StoreColType::Int64).nullable(),
            StoreColumn::new("txt", StoreColType::Utf8String { max_len: Some(32) }),
            StoreColumn::new("flag", StoreColType::Bool),
            StoreColumn::new("sku", StoreColType::Int64)
                .nullable()
                .unique(),
        ],
    )?;
    assert!(matches!(
        store.apply_migration(v2_uniq_new, &RuntimeMigrationPlan::empty()),
        Err(PersistError::MigrationRejected { .. })
    ));

    // 3. Static ValueTransform & BackfillColumn checks reject bad transforms even on an EMPTY table!
    let v2_narrow = mk_schema(
        2,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("a", StoreColType::Int32),
            StoreColumn::new("b", StoreColType::Int64),
            StoreColumn::new("opt", StoreColType::Int64),
            StoreColumn::new("txt", StoreColType::Utf8String { max_len: Some(4) }),
            StoreColumn::new("flag", StoreColType::Bool),
            StoreColumn::new("new_req", StoreColType::Int32),
        ],
    )?;
    let cases = [
        // Identity narrowing a: Int64 -> Int32
        RuntimeMigrationStep::ConvertColumn {
            from: "a".into(),
            to: "a".into(),
            transform: ValueTransform::Identity,
        },
        // Identity NULL -> NOT NULL on opt
        RuntimeMigrationStep::ConvertColumn {
            from: "opt".into(),
            to: "opt".into(),
            transform: ValueTransform::Identity,
        },
        // CoalesceNull with Null fallback on NOT NULL opt
        RuntimeMigrationStep::ConvertColumn {
            from: "opt".into(),
            to: "opt".into(),
            transform: ValueTransform::CoalesceNull {
                fallback: StoreValue::Null,
            },
        },
        // CoalesceNull with type-mismatched fallback
        RuntimeMigrationStep::ConvertColumn {
            from: "opt".into(),
            to: "opt".into(),
            transform: ValueTransform::CoalesceNull {
                fallback: StoreValue::Bool(true),
            },
        },
        // CoalesceNull narrowing Int64 -> Int32
        RuntimeMigrationStep::ConvertColumn {
            from: "a".into(),
            to: "a".into(),
            transform: ValueTransform::CoalesceNull {
                fallback: StoreValue::Int(0),
            },
        },
        // IntToUtf8 with non-Utf8 target or nullable->not-null
        RuntimeMigrationStep::ConvertColumn {
            from: "a".into(),
            to: "a".into(),
            transform: ValueTransform::IntToUtf8,
        },
        // BoolToInt with non-Bool source
        RuntimeMigrationStep::ConvertColumn {
            from: "a".into(),
            to: "a".into(),
            transform: ValueTransform::BoolToInt,
        },
        // TruncateUtf8 with max_chars > target max_len (8 > 4)
        RuntimeMigrationStep::ConvertColumn {
            from: "txt".into(),
            to: "txt".into(),
            transform: ValueTransform::TruncateUtf8 { max_chars: 8 },
        },
        // ClampInt32 on non-Int column
        RuntimeMigrationStep::ConvertColumn {
            from: "txt".into(),
            to: "txt".into(),
            transform: ValueTransform::ClampInt32,
        },
        // ClampInt32 tightening NULL -> NOT NULL
        RuntimeMigrationStep::ConvertColumn {
            from: "opt".into(),
            to: "opt".into(),
            transform: ValueTransform::ClampInt32,
        },
        // BackfillColumn with Null on NOT NULL
        RuntimeMigrationStep::BackfillColumn {
            to: "new_req".into(),
            default_value: StoreValue::Null,
        },
        // BackfillColumn with wrong value type on empty table
        RuntimeMigrationStep::BackfillColumn {
            to: "new_req".into(),
            default_value: StoreValue::Utf8("bad".into()),
        },
    ];
    for bad_step in cases {
        let plan = RuntimeMigrationPlan::empty().with_step(bad_step);
        assert!(matches!(
            store.apply_migration(v2_narrow.clone(), &plan),
            Err(PersistError::MigrationRejected { .. })
        ));
    }

    // 4. Positive chained overwrite where `b` IS explicitly dropped away succeeds cleanly!
    let mut store_chain = PersistStore::open_memory(base_v1, PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();
    commit_row(
        &mut store_chain,
        &mut reg,
        "k1",
        StoreRow::new()
            .with_col("id", StoreValue::Int(1))
            .with_col("a", StoreValue::Int(111))
            .with_col("b", StoreValue::Int(222))
            .with_col("txt", StoreValue::Utf8("ok".into()))
            .with_col("flag", StoreValue::Bool(true)),
    )?;
    let chain_plan = RuntimeMigrationPlan::empty()
        .with_step(RuntimeMigrationStep::DropColumn {
            column: "b".into(),
            archive_into: None,
        })
        .with_step(RuntimeMigrationStep::RenameColumn {
            from: "a".into(),
            to: "b".into(),
        });
    let rep = store_chain.apply_migration(v2_drop_a, &chain_plan)?;
    assert_eq!(rep.migrated_rows, 1);
    assert_eq!(store_chain.get("k1")?.get("b"), Some(&StoreValue::Int(111)));
    let _ = store_chain.close()?;
    let _ = store.close()?;
    Ok(())
}

#[test]
fn primary_key_uniqueness_drop_column_and_tombstone_compaction_regressions() -> TestRes {
    // 1. Primary-key uniqueness enforced automatically even without `.unique()`.
    let pk_schema = mk_schema(
        1,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("secret", StoreColType::Utf8String { max_len: Some(64) }),
        ],
    )?;
    let mut store = PersistStore::open_memory(pk_schema.clone(), PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();
    commit_row(
        &mut store,
        &mut reg,
        "k1",
        StoreRow::new()
            .with_col("id", StoreValue::Int(42))
            .with_col("secret", StoreValue::Utf8("top_secret".into())),
    )?;
    // Committing a distinct key with duplicate PK `id = 42` MUST fail with UniqueCollision!
    let mut dup_tx = PersistTxn::begin(&mut store, &mut reg)?;
    dup_tx.put(
        "k2",
        StoreRow::new()
            .with_col("id", StoreValue::Int(42))
            .with_col("secret", StoreValue::Utf8("other".into())),
    );
    assert!(matches!(
        dup_tx.commit(&mut store, &mut reg),
        Err(PersistError::UniqueCollision { .. })
    ));
    assert_eq!(store.len(), 1);

    // Composite primary key enforces tuple uniqueness while allowing shared prefix columns.
    let comp_pk = mk_schema(
        1,
        vec![
            StoreColumn::new("tenant", StoreColType::Int64).primary_key(),
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
        ],
    )?;
    let mut cstore = PersistStore::open_memory(comp_pk, PersistConfig::default())?;
    let mut creg = ResourceFinalizerRegistry::new();
    commit_row(
        &mut cstore,
        &mut creg,
        "a",
        StoreRow::new()
            .with_col("tenant", StoreValue::Int(1))
            .with_col("id", StoreValue::Int(7)),
    )?;
    commit_row(
        &mut cstore,
        &mut creg,
        "b",
        StoreRow::new()
            .with_col("tenant", StoreValue::Int(2))
            .with_col("id", StoreValue::Int(7)),
    )?;
    let mut cdup = PersistTxn::begin(&mut cstore, &mut creg)?;
    cdup.put(
        "c",
        StoreRow::new()
            .with_col("tenant", StoreValue::Int(1))
            .with_col("id", StoreValue::Int(7)),
    );
    assert!(matches!(
        cdup.commit(&mut cstore, &mut creg),
        Err(PersistError::UniqueCollision { .. })
    ));
    let _ = cstore.close()?;

    // 2. DropColumn("secret") MUST reject leaving `"secret"` in target schema without replacement,
    //    reject dropping a primary key column, and cleanly strip `"secret"` when omitted from v2.
    let v2_keep_secret = mk_schema(
        2,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("secret", StoreColType::Utf8String { max_len: Some(64) }),
        ],
    )?;
    let drop_secret = RuntimeMigrationPlan::empty().with_step(RuntimeMigrationStep::DropColumn {
        column: "secret".into(),
        archive_into: None,
    });
    assert!(matches!(
        store.apply_migration(v2_keep_secret, &drop_secret),
        Err(PersistError::MigrationRejected { .. })
    ));
    let v2_omit_secret = mk_schema(
        2,
        vec![StoreColumn::new("id", StoreColType::Int64).primary_key()],
    )?;
    let drop_pk = RuntimeMigrationPlan::empty().with_step(RuntimeMigrationStep::DropColumn {
        column: "id".into(),
        archive_into: None,
    });
    assert!(matches!(
        store.apply_migration(v2_omit_secret.clone(), &drop_pk),
        Err(PersistError::MigrationRejected { .. })
    ));
    let rep = store.apply_migration(v2_omit_secret.clone(), &drop_secret)?;
    assert_eq!(rep.migrated_rows, 1);
    assert_eq!(store.get("k1")?.get("secret"), None);
    let journal = store.into_memory_journal()?;
    let mut reopened =
        PersistStore::reopen_memory(journal, v2_omit_secret, PersistConfig::default())?;
    assert_eq!(reopened.get("k1")?.get("secret"), None);

    // 3. Delete tombstones are compacted cleanly on checkpoint().
    for i in 100..164i64 {
        commit_row(
            &mut reopened,
            &mut reg,
            &format!("del_{i}"),
            StoreRow::new().with_col("id", StoreValue::Int(i)),
        )?;
    }
    let mut del_tx = PersistTxn::begin(&mut reopened, &mut reg)?;
    for i in 100..164i64 {
        del_tx.delete(format!("del_{i}"));
    }
    let _ = del_tx.commit(&mut reopened, &mut reg)?;
    assert_eq!(reopened.len(), 1);
    assert_eq!(reopened.retained_tombstones(), 64);
    let _ = reopened.checkpoint()?;
    assert_eq!(reopened.len(), 1);
    assert_eq!(reopened.retained_tombstones(), 0);
    let _ = reopened.close()?;
    Ok(())
}
