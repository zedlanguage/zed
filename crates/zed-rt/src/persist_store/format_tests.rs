//! Internal unit tests exercising binary snapshot/WAL framing, corruption
//! error paths, torn-tail truncation, recovery validation, and migration edge
//! cases in `crates/zed-rt/src/persist_store` (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::iter_drop::{ResourceFinalizerRegistry, ResourceId};
use crate::port_types::CommitStrength;
use crate::store_schema::{
    StoreColType, StoreColumn, StoreKind, StoreRow, StoreSchema, StoreValue,
};

use super::backend::{MemoryJournal, RecoveryMode};
use super::error::PersistError;
use super::format::{
    FRAME_MAGIC, SNAPSHOT_MAGIC, WAL_MAGIC, decode_snapshot, decode_wal, encode_snapshot,
    encode_wal_commit_frame, encode_wal_header,
};
use super::format_codec::{Cursor, decode_row, decode_versioned_schema, encode_versioned_schema};
use super::migrate::{RuntimeMigrationPlan, RuntimeMigrationStep, ValueTransform};
use super::schema::{UniqueIndexDef, VersionedSchema};
use super::txn::PersistTxn;
use super::{PersistConfig, PersistStore};

type TestRes = Result<(), Box<dyn Error>>;

static UNIT_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct UnitTmpDir(PathBuf);

impl UnitTmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = UNIT_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_ps_unit_{tag}_{}_{id}", std::process::id()));
        if dir.exists() {
            fs::remove_dir_all(&dir)?;
        }
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for UnitTmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn all_types_schema(
    kind: StoreKind,
    commit: CommitStrength,
) -> Result<VersionedSchema, PersistError> {
    let base = StoreSchema::new(
        "all_types",
        kind,
        commit,
        vec![
            StoreColumn::new("id", StoreColType::Int).primary_key(),
            StoreColumn::new("i32", StoreColType::Int32),
            StoreColumn::new("i64", StoreColType::Int64),
            StoreColumn::new("b", StoreColType::Bool),
            StoreColumn::new("f", StoreColType::F64),
            StoreColumn::new("s_unb", StoreColType::Utf8String { max_len: None }),
            StoreColumn::new("s_lim", StoreColType::Utf8String { max_len: Some(16) }),
            StoreColumn::new("by_unb", StoreColType::Bytes { max_len: None }),
            StoreColumn::new("by_lim", StoreColType::Bytes { max_len: Some(8) }),
            StoreColumn::new("ts", StoreColType::Timestamp),
        ],
    )?;
    VersionedSchema::new(1, base, vec![])
}

#[test]
fn format_codec_all_types_and_corruption_paths() -> TestRes {
    for (kind, commit) in [
        (StoreKind::Postgres, CommitStrength::Raw),
        (StoreKind::File, CommitStrength::Idempotent),
        (StoreKind::Kv, CommitStrength::Transactional),
    ] {
        let schema = all_types_schema(kind, commit)?;
        let mut blob = Vec::new();
        encode_versioned_schema(&schema, &mut blob);
        let decoded = decode_versioned_schema(&blob)?;
        assert_eq!(decoded, schema);

        // Trailing bytes rejected.
        let mut extra = blob.clone();
        extra.push(0xAA);
        assert!(matches!(
            decode_versioned_schema(&extra),
            Err(PersistError::CorruptHeader { .. })
        ));
    }

    // Exercise unknown kind, commit, col_type, value, impossible counts, invalid UTF-8, overflow.
    assert!(decode_versioned_schema(&[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, b'a', 99]).is_err());
    assert!(decode_versioned_schema(&[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, b'a', 1, 99]).is_err());
    assert!(
        decode_versioned_schema(&[
            1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, b'a', 1, 2, 0xFF, 0, 0, 0
        ])
        .is_err()
    );
    // Unknown col_type tag 99.
    assert!(
        decode_versioned_schema(&[
            1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, b'a', 1, 2, 1, 0, 0, 0, 1, 0, 0, 0, b'c', 99, 0
        ])
        .is_err()
    );
    // Unknown value tag & impossible row col count.
    let mut bad_rc = Cursor::new(&[0xFF, 0xFF, 0, 0]);
    assert!(decode_row(&mut bad_rc).is_err());
    let mut bad_vtag = Cursor::new(&[1, 0, 0, 0, 1, 0, 0, 0, b'c', 99]);
    assert!(decode_row(&mut bad_vtag).is_err());
    // Invalid UTF-8 string.
    let mut bad_utf8 = Cursor::new(&[2, 0, 0, 0, 0xFF, 0xFE]);
    assert!(bad_utf8.read_string("bad").is_err());
    // Length overflow on Cursor::take_slice.
    let mut cur_ov = Cursor::new(&[1, 2, 3]);
    let _ = cur_ov.read_u8("a")?;
    assert!(cur_ov.take_slice(usize::MAX, "ov").is_err());
    // NaN canonicalization on decode_value.
    let mut nan_row_bytes = Vec::new();
    nan_row_bytes.extend_from_slice(&1u32.to_le_bytes());
    nan_row_bytes.extend_from_slice(&1u32.to_le_bytes());
    nan_row_bytes.push(b'f');
    nan_row_bytes.push(3); // F64 tag
    nan_row_bytes.extend_from_slice(&0x7fff_0000_0000_0001u64.to_le_bytes());
    let mut nan_cur = Cursor::new(&nan_row_bytes);
    let nan_row = decode_row(&mut nan_cur)?;
    assert_eq!(nan_row.get("f"), Some(&StoreValue::f64(f64::NAN)));
    Ok(())
}

#[test]
fn snapshot_and_wal_signed_tamper_branches_covered() -> TestRes {
    let schema = all_types_schema(StoreKind::Kv, CommitStrength::Transactional)?;
    // Bad snapshot magic & trailing bytes after snapshot.
    assert!(decode_snapshot(b"BADMAGIC").is_err());
    let (mut snap, pages) = encode_snapshot(&schema, 0, &[], 4);
    assert_eq!(pages, 0);
    snap.push(0);
    assert!(decode_snapshot(&snap).is_err());

    // WAL header truncated, bad magic, bad frame magic, bad frame kind, non-contiguous gen, broken hash chain, bad op tag.
    assert!(decode_wal(&[0u8; 10], false).is_err());
    let mut bad_wal_magic = vec![0u8; 88];
    bad_wal_magic[..8].copy_from_slice(b"BADWAL00");
    assert!(decode_wal(&bad_wal_magic, false).is_err());

    let (hdr, hdr_hash) = encode_wal_header(1, 0, schema.schema_hash());
    // Bad frame magic with full frame length (non-zero so it is not treated as an all-zero torn tail).
    let mut wal_bad_fmagic = hdr.clone();
    wal_bad_fmagic.extend_from_slice(&[0xBBu8; 100]);
    assert!(matches!(
        decode_wal(&wal_bad_fmagic, false),
        Err(PersistError::CorruptWalFrame { .. })
    ));

    // Re-signed forged WAL frames for bad kind, bad gen, broken prev_hash, bad op tag, trailing op bytes.
    let forge = |kind: u8, gen_v: u64, prev: [u8; 32], payload: &[u8]| -> Vec<u8> {
        let mut f = Vec::new();
        f.extend_from_slice(FRAME_MAGIC);
        f.push(kind);
        f.extend_from_slice(&gen_v.to_le_bytes());
        f.extend_from_slice(&1u64.to_le_bytes());
        f.extend_from_slice(&prev);
        f.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        let hdr_check = super::format::compute_frame_hdr_check(&f[0..57]);
        f.extend_from_slice(&hdr_check);
        f.extend_from_slice(payload);
        let h = *blake3::hash(&f).as_bytes();
        f.extend_from_slice(&h);
        let mut full = hdr.clone();
        full.extend_from_slice(&f);
        full
    };
    assert!(matches!(
        decode_wal(&forge(9, 1, hdr_hash, &[0, 0, 0, 0]), false),
        Err(PersistError::CorruptWalFrame { .. })
    ));
    assert!(matches!(
        decode_wal(&forge(1, 5, hdr_hash, &[0, 0, 0, 0]), false),
        Err(PersistError::CorruptWalFrame { .. })
    ));
    assert!(matches!(
        decode_wal(&forge(1, 1, [0xAA; 32], &[0, 0, 0, 0]), false),
        Err(PersistError::CorruptWalFrame { .. })
    ));
    assert!(matches!(
        decode_wal(&forge(1, 1, hdr_hash, &[0xFF, 0, 0, 0]), false),
        Err(PersistError::CorruptWalFrame { .. })
    ));
    assert!(matches!(
        decode_wal(
            &forge(1, 1, hdr_hash, &[1, 0, 0, 0, 99, 1, 0, 0, 0, b'k']),
            false
        ),
        Err(PersistError::CorruptWalFrame { .. })
    ));
    assert!(matches!(
        decode_wal(&forge(1, 1, hdr_hash, &[0, 0, 0, 0, 0xEE]), false),
        Err(PersistError::CorruptWalFrame { .. })
    ));

    // WAL base_generation mismatch and WAL frame schema_version mismatch on reopen.
    let (bad_base_hdr, _) = encode_wal_header(1, 9, schema.schema_hash());
    let mut j_base = MemoryJournal::new();
    j_base.append_raw_wal_bytes(&bad_base_hdr);
    assert!(matches!(
        PersistStore::reopen_memory(j_base, schema.clone(), PersistConfig::default()),
        Err(PersistError::CorruptHeader { .. })
    ));

    // WAL frame with mismatched schema_version (signed frame v2 inside v1 WAL).
    let (bad_fv_frame, _) = encode_wal_commit_frame(1, 2, hdr_hash, &BTreeMap::new());
    let mut j_fv = MemoryJournal::new();
    j_fv.append_raw_wal_bytes(&hdr);
    j_fv.append_raw_wal_bytes(&bad_fv_frame);
    assert!(matches!(
        PersistStore::reopen_memory(j_fv, schema, PersistConfig::default()),
        Err(PersistError::SchemaMismatch { .. })
    ));

    assert_eq!(SNAPSHOT_MAGIC.len(), 8);
    assert_eq!(WAL_MAGIC.len(), 8);
    Ok(())
}

#[test]
fn file_torn_tail_mvcc_chain_txn_guards_and_migration_errors() -> TestRes {
    // 1. MemoryJournal out-of-bounds corrupt helpers return false.
    let mut empty_j = MemoryJournal::new();
    assert!(!empty_j.corrupt_snapshot_byte(0));
    assert!(!empty_j.corrupt_wal_byte(0));

    // 2. Real FileJournal torn-tail truncation + io_err when path is a regular file.
    let tmp = UnitTmpDir::new("torn_fs")?;
    let regular_file = tmp.0.join("not_a_dir");
    fs::write(&regular_file, b"x")?;
    let base_s = StoreSchema::new(
        "kv",
        StoreKind::File,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("v", StoreColType::Int64).nullable(),
        ],
    )?;
    let vs = VersionedSchema::new(1, base_s.clone(), vec![])?;
    assert!(matches!(
        PersistStore::open_file(&regular_file, vs.clone(), PersistConfig::default()),
        Err(PersistError::Io { .. })
    ));

    let store_dir = tmp.0.join("db");
    let mut fs_store = PersistStore::open_file(&store_dir, vs.clone(), PersistConfig::default())?;
    assert!(fs_store.is_empty());
    let mut reg = ResourceFinalizerRegistry::new();
    let mut tx = PersistTxn::begin(&mut fs_store, &mut reg)?;
    tx.put(
        "k1",
        StoreRow::new()
            .with_col("id", StoreValue::Int(1))
            .with_col("v", StoreValue::Int(10)),
    );
    assert_eq!(
        tx.get(&fs_store, "k1")?.get("v"),
        Some(&StoreValue::Int(10))
    );
    assert_eq!(tx.store_id(), fs_store.store_id());
    assert_eq!(tx.base_gen(), 0);
    let _ = tx.resource_id();
    let _ = tx.commit(&mut fs_store, &mut reg)?;
    assert_eq!(fs_store.txn_slot_count(), 1);
    assert!(fs_store.into_memory_journal().is_err());

    // Append torn bytes to real wal.zdb and recover under TruncateTornTail.
    let wal_path = store_dir.join("wal.zdb");
    let mut wal_raw = fs::read(&wal_path)?;
    wal_raw.extend_from_slice(&[0x5A, 0x46, 0x52, 0x4D, 0x01]);
    fs::write(&wal_path, &wal_raw)?;
    let rec_fs = PersistStore::open_file(
        &store_dir,
        vs.clone(),
        PersistConfig {
            recovery_mode: RecoveryMode::TruncateTornTail,
            page_max_rows: 8,
        },
    )?;
    assert_eq!(rec_fs.len(), 1);
    assert_eq!(rec_fs.generation(), 1);
    let _ = rec_fs.close()?;

    // 3. Multi-version MVCC history chain + tombstone read + wrong-store commit/rollback + invalid dep + Drop unconsumed.
    let mut s1 = PersistStore::open_memory(vs.clone(), PersistConfig::default())?;
    let mut s2 = PersistStore::open_memory(vs.clone(), PersistConfig::default())?;
    assert!(s1.memory_journal().is_some());
    let mut r1 = ResourceFinalizerRegistry::new();
    let mut r2 = ResourceFinalizerRegistry::new();

    // Commit k1=1, then open tx_snap at gen=1, then commit k1=2 and k1=3 while tx_snap stays open!
    let mut t0 = PersistTxn::begin(&mut s1, &mut r1)?;
    t0.put(
        "k1",
        StoreRow::new()
            .with_col("id", StoreValue::Int(1))
            .with_col("v", StoreValue::Int(1)),
    );
    let _ = t0.commit(&mut s1, &mut r1)?;

    let tx_snap = PersistTxn::begin(&mut s1, &mut r1)?;
    let mut t2 = PersistTxn::begin(&mut s1, &mut r1)?;
    t2.put(
        "k1",
        StoreRow::new()
            .with_col("id", StoreValue::Int(1))
            .with_col("v", StoreValue::Int(2)),
    );
    let _ = t2.commit(&mut s1, &mut r1)?;
    let mut t3 = PersistTxn::begin(&mut s1, &mut r1)?;
    t3.delete("k1");
    let _ = t3.commit(&mut s1, &mut r1)?;
    assert_eq!(tx_snap.get(&s1, "k1")?.get("v"), Some(&StoreValue::Int(1)));
    let tx_after_del = PersistTxn::begin(&mut s1, &mut r1)?;
    assert!(tx_after_del.get(&s1, "k1").is_err());
    tx_after_del.rollback(&mut s1, &mut r1)?;
    tx_snap.rollback(&mut s1, &mut r1)?;

    // Invalid dependency in begin_with_deps fails cleanly.
    assert!(matches!(
        PersistTxn::begin_with_deps(&mut s1, &mut r1, &[ResourceId(999)]),
        Err(PersistError::ResourceRegistry(_))
    ));
    // Wrong-store commit and rollback rejected, and unconsumed Drop clears staged writes.
    let mut tx_w1 = PersistTxn::begin(&mut s1, &mut r1)?;
    tx_w1.put("x", StoreRow::new().with_col("id", StoreValue::Int(2)));
    assert!(tx_w1.commit(&mut s2, &mut r2).is_err());
    let tx_w2 = PersistTxn::begin(&mut s1, &mut r1)?;
    assert!(tx_w2.rollback(&mut s2, &mut r2).is_err());
    let mut s_close = PersistStore::open_memory(vs.clone(), PersistConfig::default())?;
    let mut r_close = ResourceFinalizerRegistry::new();
    let _tx_open = PersistTxn::begin(&mut s_close, &mut r_close)?;
    assert!(s_close.close().is_err());
    assert_eq!(r1.release_all(&mut s1), 2);

    // 4. ValueTransform type mismatch errors + migration header/safety errors + defaulted sentinels.
    assert!(ValueTransform::Identity.apply(None)?.is_null());
    assert!(
        ValueTransform::IntToUtf8
            .apply(Some(&StoreValue::Null))?
            .is_null()
    );
    assert!(
        ValueTransform::IntToUtf8
            .apply(Some(&StoreValue::Bool(true)))
            .is_err()
    );
    assert!(
        ValueTransform::BoolToInt
            .apply(Some(&StoreValue::Null))?
            .is_null()
    );
    assert!(
        ValueTransform::BoolToInt
            .apply(Some(&StoreValue::Int(1)))
            .is_err()
    );
    assert!(
        ValueTransform::TruncateUtf8 { max_chars: 2 }
            .apply(Some(&StoreValue::Null))?
            .is_null()
    );
    assert!(
        ValueTransform::TruncateUtf8 { max_chars: 2 }
            .apply(Some(&StoreValue::Int(1)))
            .is_err()
    );
    assert!(
        ValueTransform::ClampInt32
            .apply(Some(&StoreValue::Null))?
            .is_null()
    );
    assert!(
        ValueTransform::ClampInt32
            .apply(Some(&StoreValue::Bool(false)))
            .is_err()
    );

    // Header rejections: version rollback, kind change, commit downgrade, PK change, unknown col, silent unique/comp unique/narrowing/null tightening.
    assert!(
        s1.apply_migration(vs.clone(), &RuntimeMigrationPlan::empty())
            .is_err()
    );
    let v2_kv = VersionedSchema::new(
        2,
        StoreSchema::new(
            "kv",
            StoreKind::Kv,
            CommitStrength::Transactional,
            base_s.columns().values().cloned().collect(),
        )?,
        vec![],
    )?;
    assert!(
        s1.apply_migration(v2_kv, &RuntimeMigrationPlan::empty())
            .is_err()
    );
    let v2_raw = VersionedSchema::new(
        2,
        StoreSchema::new(
            "kv",
            StoreKind::File,
            CommitStrength::Raw,
            base_s.columns().values().cloned().collect(),
        )?,
        vec![],
    )?;
    assert!(
        s1.apply_migration(v2_raw, &RuntimeMigrationPlan::empty())
            .is_err()
    );
    let v2_pk = VersionedSchema::new(
        2,
        StoreSchema::new(
            "kv",
            StoreKind::File,
            CommitStrength::Transactional,
            vec![StoreColumn::new("v", StoreColType::Int64).primary_key()],
        )?,
        vec![],
    )?;
    assert!(
        s1.apply_migration(v2_pk, &RuntimeMigrationPlan::empty())
            .is_err()
    );

    // Migration adding defaulted columns of every StoreColType exercises all default_sentinel_for arms!
    let mut tx_seed = PersistTxn::begin(&mut s2, &mut r2)?;
    tx_seed.put(
        "r1",
        StoreRow::new()
            .with_col("id", StoreValue::Int(1))
            .with_col("v", StoreValue::Null),
    );
    let _ = tx_seed.commit(&mut s2, &mut r2)?;
    let v2_defs = VersionedSchema::new(
        2,
        StoreSchema::new(
            "kv",
            StoreKind::File,
            CommitStrength::Transactional,
            vec![
                StoreColumn::new("id", StoreColType::Int64).primary_key(),
                StoreColumn::new("v", StoreColType::Int64).nullable(),
                StoreColumn::new("d_bool", StoreColType::Bool).with_default(),
                StoreColumn::new("d_f64", StoreColType::F64).with_default(),
                StoreColumn::new("d_str", StoreColType::Utf8String { max_len: None })
                    .with_default(),
                StoreColumn::new("d_bytes", StoreColType::Bytes { max_len: None }).with_default(),
                StoreColumn::new("d_ts", StoreColType::Timestamp).with_default(),
                StoreColumn::new("opt", StoreColType::Int32).nullable(),
            ],
        )?,
        vec![UniqueIndexDef::new("u_id_v", vec!["id".into(), "v".into()])],
    )?;
    // Un-authorized composite unique rejected first.
    assert!(
        s2.apply_migration(v2_defs.clone(), &RuntimeMigrationPlan::empty())
            .is_err()
    );
    // Unknown step column rejected.
    assert!(
        s2.apply_migration(
            v2_defs.clone(),
            &RuntimeMigrationPlan::empty().with_step(RuntimeMigrationStep::DropColumn {
                column: "ghost".to_owned(),
                archive_into: None,
            })
        )
        .is_err()
    );
    let rep = s2.apply_migration(
        v2_defs,
        &RuntimeMigrationPlan::empty().with_step(RuntimeMigrationStep::AuthorizeUniqueIndex {
            name: "u_id_v".to_owned(),
        }),
    )?;
    assert_eq!(rep.migrated_rows, 1);
    assert_eq!(s2.get("r1")?.get("d_bool"), None);
    assert_eq!(s2.get("r1")?.get("d_ts"), None);
    assert_eq!(s2.get("r1")?.get("opt"), Some(&StoreValue::Null));

    // Active txn refuses apply_migration and into_memory_journal.
    let tx_blk = PersistTxn::begin(&mut s2, &mut r2)?;
    assert!(matches!(
        s2.apply_migration(vs, &RuntimeMigrationPlan::empty()),
        Err(PersistError::ActiveTransactionsPresent { active_count: 1 })
    ));
    tx_blk.rollback(&mut s2, &mut r2)?;
    let _ = s1.close()?;
    let _ = s2.close()?;
    Ok(())
}

#[test]
fn remaining_edge_branches_for_error_format_backend_migrate_and_recover() -> TestRes {
    use crate::store_schema::StoreError;
    use crate::word::{Word, builtin_atom};

    // 1. error.rs: PersistError::Store(_), Poisoned & backend::rollback_append_op
    assert_eq!(
        PersistError::Store(StoreError::NotFound { key: "k".into() }).to_atom_word(),
        Word::atom(builtin_atom::NOT_FOUND)
    );
    assert_eq!(
        PersistError::Poisoned {
            op: "checkpoint".into(),
            detail: "disk full".into(),
        }
        .to_atom_word(),
        Word::atom(builtin_atom::IO_ERROR)
    );
    assert_eq!(super::backend::rollback_append_op(true), "append_wal");
    assert_eq!(
        super::backend::rollback_append_op(false),
        "append_wal_rollback_failed"
    );

    let schema = all_types_schema(StoreKind::Kv, CommitStrength::Transactional)?;
    let mut schema_blob = Vec::new();
    encode_versioned_schema(&schema, &mut schema_blob);

    // Helper to build signed snapshot with arbitrary header fields and raw page bytes.
    let make_snap = |ver: u64, gen_v: u64, shash: [u8; 32], pcnt: u32, rcnt: u64, pages: &[u8]| {
        let mut out = Vec::new();
        out.extend_from_slice(SNAPSHOT_MAGIC);
        out.extend_from_slice(&ver.to_le_bytes());
        out.extend_from_slice(&gen_v.to_le_bytes());
        out.extend_from_slice(&shash);
        out.extend_from_slice(&pcnt.to_le_bytes());
        out.extend_from_slice(&rcnt.to_le_bytes());
        out.extend_from_slice(&(schema_blob.len() as u32).to_le_bytes());
        out.extend_from_slice(&schema_blob);
        let hh = *blake3::hash(&out).as_bytes();
        out.extend_from_slice(&hh);
        out.extend_from_slice(pages);
        out
    };
    let sign_page = |ver: u64, gen_v: u64, pid: u32, payload: &[u8]| {
        let mut h = blake3::Hasher::new();
        h.update(b"ZEDPAGE1");
        h.update(&ver.to_le_bytes());
        h.update(&gen_v.to_le_bytes());
        h.update(&pid.to_le_bytes());
        h.update(&(payload.len() as u32).to_le_bytes());
        h.update(payload);
        let mut out = Vec::new();
        out.extend_from_slice(&pid.to_le_bytes());
        out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        out.extend_from_slice(payload);
        out.extend_from_slice(h.finalize().as_bytes());
        out
    };

    // 2. format.rs forged snapshot error branches:
    // header schema_hash mismatch, bad page_index, row_count mismatch, impossible page row count, trailing page bytes.
    assert!(decode_snapshot(&make_snap(1, 0, [0x99; 32], 0, 0, &[])).is_err());
    assert!(
        decode_snapshot(&make_snap(
            1,
            0,
            schema.schema_hash(),
            1,
            0,
            &sign_page(1, 0, 9, &[0, 0, 0, 0])
        ))
        .is_err()
    );
    assert!(decode_snapshot(&make_snap(1, 0, schema.schema_hash(), 0, 5, &[])).is_err());
    assert!(
        decode_snapshot(&make_snap(
            1,
            0,
            schema.schema_hash(),
            1,
            0,
            &sign_page(1, 0, 0, &[0xFF, 0xFF, 0, 0])
        ))
        .is_err()
    );
    assert!(
        decode_snapshot(&make_snap(
            1,
            0,
            schema.schema_hash(),
            1,
            0,
            &sign_page(1, 0, 0, &[0, 0, 0, 0, 0xAA])
        ))
        .is_err()
    );

    // 3. format.rs strict short WAL frame & WAL prev_gen u64::MAX overflow.
    let (hdr_max, hdr_max_h) = encode_wal_header(1, u64::MAX, schema.schema_hash());
    let mut short_wal = hdr_max.clone();
    short_wal.extend_from_slice(&[1, 2, 3]);
    assert!(matches!(
        decode_wal(&short_wal, false),
        Err(PersistError::TruncatedWalFrame { frame_index: 0, .. })
    ));
    let (ov_frame, _) = encode_wal_commit_frame(u64::MAX, 1, hdr_max_h, &BTreeMap::new());
    let mut ov_wal = hdr_max.clone();
    ov_wal.extend_from_slice(&ov_frame);
    assert!(matches!(
        decode_wal(&ov_wal, false),
        Err(PersistError::CorruptWalFrame { .. })
    ));

    // 4. format_codec.rs: impossible unique index count, impossible index col count, finite f64, Cursor EOF.
    let bad_idx_cnt: Vec<u8> = [
        1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, b'a', 1, 2, 0, 0, 0, 0, 0xFF, 0, 0, 0,
    ]
    .to_vec();
    assert!(decode_versioned_schema(&bad_idx_cnt).is_err());
    let bad_icol_cnt: Vec<u8> = [
        1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, b'a', 1, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, b'u',
        0xFF, 0, 0, 0,
    ]
    .to_vec();
    assert!(decode_versioned_schema(&bad_icol_cnt).is_err());
    let mut fin_f64 = Vec::new();
    fin_f64.extend_from_slice(&1u32.to_le_bytes());
    fin_f64.extend_from_slice(&1u32.to_le_bytes());
    fin_f64.push(b'f');
    fin_f64.push(3);
    fin_f64.extend_from_slice(&1.5f64.to_bits().to_le_bytes());
    let mut fin_cur = Cursor::new(&fin_f64);
    let fin_row = decode_row(&mut fin_cur)?;
    assert_eq!(fin_row.get("f"), Some(&StoreValue::f64(1.5)));
    let mut eof_cur = Cursor::new(&[1u8]);
    assert!(eof_cur.read_u32("eof").is_err());

    // 5. recover.rs: WAL header schema version mismatch with no snapshot.
    let (v9_wal_hdr, _) = encode_wal_header(9, 0, schema.schema_hash());
    let mut j_bad_wh = MemoryJournal::new();
    j_bad_wh.append_raw_wal_bytes(&v9_wal_hdr);
    assert!(matches!(
        PersistStore::reopen_memory(j_bad_wh, schema.clone(), PersistConfig::default()),
        Err(PersistError::SchemaMismatch { .. })
    ));

    // 6. persist_store.rs: generation == u64::MAX overflow on commit & apply_migration, active into_memory_journal, wrong-store on_abort.
    let max_snap = make_snap(1, u64::MAX, schema.schema_hash(), 0, 0, &[]);
    let tmp_max = UnitTmpDir::new("gen_max")?;
    fs::write(tmp_max.0.join("snapshot.zdb"), &max_snap)?;
    fs::write(tmp_max.0.join("wal.zdb"), &hdr_max)?;
    let mut s_max = PersistStore::open_file(&tmp_max.0, schema.clone(), PersistConfig::default())?;
    let mut r_max = ResourceFinalizerRegistry::new();
    let tx_ov = PersistTxn::begin(&mut s_max, &mut r_max)?;
    assert!(matches!(
        tx_ov.commit(&mut s_max, &mut r_max),
        Err(PersistError::Store(StoreError::GenerationOverflow))
    ));
    let v2_same = VersionedSchema::new(2, schema.schema().clone(), vec![])?;
    assert!(matches!(
        s_max.apply_migration(v2_same, &RuntimeMigrationPlan::empty()),
        Err(PersistError::Store(StoreError::GenerationOverflow))
    ));
    let _ = s_max.close()?;

    // backend.rs: missing wal.zdb on commit hits real FileJournal::append_wal I/O error path.
    let tmp_io = UnitTmpDir::new("wal_io_err")?;
    let mut s_io = PersistStore::open_file(&tmp_io.0, schema.clone(), PersistConfig::default())?;
    let mut r_io = ResourceFinalizerRegistry::new();
    fs::remove_file(tmp_io.0.join("wal.zdb"))?;
    let tx_io_fail = PersistTxn::begin(&mut s_io, &mut r_io)?;
    assert!(matches!(
        tx_io_fail.commit(&mut s_io, &mut r_io),
        Err(PersistError::Io { .. })
    ));
    let _ = s_io.close()?;

    let mut s_act = PersistStore::open_memory(schema.clone(), PersistConfig::default())?;
    let mut s_other = PersistStore::open_memory(schema, PersistConfig::default())?;
    let mut r_act = ResourceFinalizerRegistry::new();
    let _t_act = PersistTxn::begin(&mut s_act, &mut r_act)?;
    // Releasing s_act's registry against s_other hits store_id != self.store_id branch.
    let _ = r_act.release_all(&mut s_other);
    assert!(matches!(
        s_act.into_memory_journal(),
        Err(PersistError::ActiveTransactionsPresent { active_count: 1 })
    ));
    let _ = s_other.close()?;

    // 7. migrate.rs: Idempotent -> Raw downgrade, silent narrowing, silent NULL->NOT NULL, silent unique add, silent required add.
    let s_idem_v1 = VersionedSchema::new(
        1,
        StoreSchema::new(
            "m",
            StoreKind::Kv,
            CommitStrength::Idempotent,
            vec![
                StoreColumn::new("id", StoreColType::Int64).primary_key(),
                StoreColumn::new("n", StoreColType::Int64),
                StoreColumn::new("opt", StoreColType::Int32).nullable(),
                StoreColumn::new("tag", StoreColType::Int32),
            ],
        )?,
        vec![],
    )?;
    let mut sm = PersistStore::open_memory(s_idem_v1.clone(), PersistConfig::default())?;
    let mk_v2 =
        |c: CommitStrength, cols: Vec<StoreColumn>| -> Result<VersionedSchema, PersistError> {
            VersionedSchema::new(2, StoreSchema::new("m", StoreKind::Kv, c, cols)?, vec![])
        };
    let base_cols: Vec<StoreColumn> = s_idem_v1.schema().columns().values().cloned().collect();
    assert!(
        sm.apply_migration(
            mk_v2(CommitStrength::Raw, base_cols)?,
            &RuntimeMigrationPlan::empty()
        )
        .is_err()
    );
    // Silent narrowing, NULL -> NOT NULL, unique add, and required NOT NULL add.
    let mk_cols = |n_ty, opt_null, tag_uniq, extra_req| {
        let mut opt = StoreColumn::new("opt", StoreColType::Int32);
        if opt_null {
            opt = opt.nullable();
        }
        let mut tag = StoreColumn::new("tag", StoreColType::Int32);
        if tag_uniq {
            tag = tag.unique();
        }
        let mut cols = vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("n", n_ty),
            opt,
            tag,
        ];
        if extra_req {
            cols.push(StoreColumn::new("req", StoreColType::Bool));
        }
        cols
    };
    for bad_cols in [
        mk_cols(StoreColType::Int32, true, false, false),
        mk_cols(StoreColType::Int64, false, false, false),
        mk_cols(StoreColType::Int64, true, true, false),
        mk_cols(StoreColType::Int64, true, false, true),
    ] {
        let tgt = mk_v2(CommitStrength::Idempotent, bad_cols)?;
        assert!(
            sm.apply_migration(tgt, &RuntimeMigrationPlan::empty())
                .is_err()
        );
    }
    let _ = sm.close()?;

    // 8. Exhaustive byte-by-byte prefix truncation property tests over snapshot, schema, row, and WAL!
    let rich_schema = all_types_schema(StoreKind::Postgres, CommitStrength::Transactional)?;
    let rich_schema = VersionedSchema::new(
        1,
        rich_schema.schema().clone(),
        vec![UniqueIndexDef::new(
            "u_id_i32",
            vec!["id".into(), "i32".into()],
        )],
    )?;
    let rich_row = StoreRow::new()
        .with_col("id", StoreValue::Int(1))
        .with_col("i32", StoreValue::Int(2))
        .with_col("i64", StoreValue::Int(3))
        .with_col("b", StoreValue::Bool(true))
        .with_col("f", StoreValue::f64(2.5))
        .with_col("s_unb", StoreValue::Utf8("hi".into()))
        .with_col("s_lim", StoreValue::Utf8("ok".into()))
        .with_col("by_unb", StoreValue::Bytes(vec![9, 8]))
        .with_col("by_lim", StoreValue::Bytes(vec![7]))
        .with_col("ts", StoreValue::Timestamp(42));
    let mut rich_schema_blob = Vec::new();
    encode_versioned_schema(&rich_schema, &mut rich_schema_blob);
    for cut in 0..rich_schema_blob.len() {
        assert!(decode_versioned_schema(&rich_schema_blob[..cut]).is_err());
    }
    let mut rich_row_blob = Vec::new();
    super::format_codec::encode_row(&rich_row, &mut rich_row_blob);
    for cut in 0..rich_row_blob.len() {
        assert!(decode_row(&mut Cursor::new(&rich_row_blob[..cut])).is_err());
    }
    let (rich_snap, snap_pages) = encode_snapshot(&rich_schema, 1, &[("k1", 1, &rich_row)], 1);
    assert_eq!(snap_pages, 1);
    for cut in 0..rich_snap.len() {
        assert!(decode_snapshot(&rich_snap[..cut]).is_err());
    }
    let (r_wh, r_wh_hash) = encode_wal_header(1, 1, rich_schema.schema_hash());
    let mut w_ops = BTreeMap::new();
    w_ops.insert("k1".to_owned(), super::format::WalOp::Put(rich_row.clone()));
    w_ops.insert("k2".to_owned(), super::format::WalOp::Delete);
    let (r_wf, _) = encode_wal_commit_frame(2, 1, r_wh_hash, &w_ops);
    let mut rich_wal = r_wh.clone();
    rich_wal.extend_from_slice(&r_wf);
    for cut in 0..rich_wal.len() {
        if cut == r_wh.len() {
            assert!(decode_wal(&rich_wal[..cut], false).is_ok());
        } else {
            assert!(decode_wal(&rich_wal[..cut], false).is_err());
        }
    }

    // 9. recover.rs: invalid row in signed snapshot (`insert_recovered_row` Err) and in signed WAL (`validate_batch` Err).
    let bad_row = StoreRow::new().with_col("unknown_col", StoreValue::Int(1));
    let (bad_snap_bytes, _) = encode_snapshot(&rich_schema, 1, &[("k1", 1, &bad_row)], 1);
    let tmp_bad_rec = UnitTmpDir::new("bad_rec")?;
    fs::write(tmp_bad_rec.0.join("snapshot.zdb"), &bad_snap_bytes)?;
    assert!(
        PersistStore::open_file(
            &tmp_bad_rec.0,
            rich_schema.clone(),
            PersistConfig::default()
        )
        .is_err()
    );

    let mut bad_wal_ops = BTreeMap::new();
    bad_wal_ops.insert("k1".to_owned(), super::format::WalOp::Put(bad_row));
    let (bad_wh, bad_wh_h) = encode_wal_header(1, 0, rich_schema.schema_hash());
    let (bad_wf, _) = encode_wal_commit_frame(1, 1, bad_wh_h, &bad_wal_ops);
    let mut j_bad_row_wal = MemoryJournal::new();
    j_bad_row_wal.append_raw_wal_bytes(&bad_wh);
    j_bad_row_wal.append_raw_wal_bytes(&bad_wf);
    assert!(
        PersistStore::reopen_memory(j_bad_row_wal, rich_schema.clone(), PersistConfig::default())
            .is_err()
    );

    // 10. Valid-checksum snapshot with corrupt schema blob + truncated inner page/WAL payloads.
    let mut bad_schema_snap = Vec::new();
    bad_schema_snap.extend_from_slice(SNAPSHOT_MAGIC);
    bad_schema_snap.extend_from_slice(&1u64.to_le_bytes());
    bad_schema_snap.extend_from_slice(&0u64.to_le_bytes());
    bad_schema_snap.extend_from_slice(&rich_schema.schema_hash());
    bad_schema_snap.extend_from_slice(&0u32.to_le_bytes());
    bad_schema_snap.extend_from_slice(&0u64.to_le_bytes());
    bad_schema_snap.extend_from_slice(&2u32.to_le_bytes());
    bad_schema_snap.extend_from_slice(&[0xFF, 0xFF]);
    let bh = *blake3::hash(&bad_schema_snap).as_bytes();
    bad_schema_snap.extend_from_slice(&bh);
    assert!(decode_snapshot(&bad_schema_snap).is_err());

    // Re-sign snapshot pages over every truncated prefix of a real page payload (hits decode_page_rows `?`).
    let page_hdr_end = 8 + 8 + 8 + 32 + 4 + 8 + 4 + rich_schema_blob.len() + 32;
    let orig_page_payload_len = u32::from_le_bytes([
        rich_snap[page_hdr_end + 4],
        rich_snap[page_hdr_end + 5],
        rich_snap[page_hdr_end + 6],
        rich_snap[page_hdr_end + 7],
    ]) as usize;
    let orig_page_payload = &rich_snap[page_hdr_end + 8..page_hdr_end + 8 + orig_page_payload_len];
    for cut in 0..orig_page_payload.len() {
        let sub = &orig_page_payload[..cut];
        let mut s = rich_snap[..page_hdr_end].to_vec();
        s.extend_from_slice(&0u32.to_le_bytes());
        s.extend_from_slice(&(sub.len() as u32).to_le_bytes());
        s.extend_from_slice(sub);
        let mut h = blake3::Hasher::new();
        h.update(b"ZEDPAGE1");
        h.update(&1u64.to_le_bytes());
        h.update(&1u64.to_le_bytes());
        h.update(&0u32.to_le_bytes());
        h.update(&(sub.len() as u32).to_le_bytes());
        h.update(sub);
        s.extend_from_slice(h.finalize().as_bytes());
        assert!(decode_snapshot(&s).is_err());
    }

    // Re-sign WAL frame over every truncated prefix of a real WAL op payload (hits decode_wal_ops `?`).
    let wf_payload = &r_wf[61..r_wf.len() - 32];
    for cut in 0..wf_payload.len() {
        let sub = &wf_payload[..cut];
        let mut frame = Vec::new();
        frame.extend_from_slice(FRAME_MAGIC);
        frame.push(1);
        frame.extend_from_slice(&2u64.to_le_bytes());
        frame.extend_from_slice(&1u64.to_le_bytes());
        frame.extend_from_slice(&r_wh_hash);
        frame.extend_from_slice(&(sub.len() as u32).to_le_bytes());
        let hc = super::format::compute_frame_hdr_check(&frame[0..57]);
        frame.extend_from_slice(&hc);
        frame.extend_from_slice(sub);
        let fh = *blake3::hash(&frame).as_bytes();
        frame.extend_from_slice(&fh);
        let mut w = r_wh.clone();
        w.extend_from_slice(&frame);
        assert!(decode_wal(&w, false).is_err());
    }

    // 11. recover.rs unit paths: read_wal EISDIR, write_wal_header fault, corrupt WAL decode_wal Err.
    let mut j_fault = MemoryJournal::new();
    j_fault.inject_next_write_failure();
    assert!(
        PersistStore::reopen_memory(j_fault, rich_schema.clone(), PersistConfig::default())
            .is_err()
    );
    let mut j_bad_wal = MemoryJournal::new();
    j_bad_wal.append_raw_wal_bytes(&[0u8; 8]);
    assert!(
        PersistStore::reopen_memory(j_bad_wal, rich_schema.clone(), PersistConfig::default())
            .is_err()
    );
    let d_wal_err = UnitTmpDir::new("wal_eisdir")?;
    fs::create_dir(d_wal_err.0.join("wal.zdb"))?;
    assert!(
        PersistStore::open_file(&d_wal_err.0, rich_schema.clone(), PersistConfig::default())
            .is_err()
    );

    // 12. table.rs insert_recovered_row composite-index collision, duplicate PK, future write_gen & UniqueIndexMap.
    let mut row_a = rich_row.clone();
    row_a.set("id", StoreValue::Int(10));
    let (dup_comp_snap, _) =
        encode_snapshot(&rich_schema, 2, &[("k1", 1, &row_a), ("k2", 2, &row_a)], 8);
    let d_dup = UnitTmpDir::new("dup_comp")?;
    fs::write(d_dup.0.join("snapshot.zdb"), &dup_comp_snap)?;
    assert!(matches!(
        PersistStore::open_file(&d_dup.0, rich_schema.clone(), PersistConfig::default()),
        Err(PersistError::UniqueCollision { .. })
    ));

    // P0-1: duplicate PK & future write_gen > snapshot_generation rejected with CorruptHeader!
    let (dup_pk_snap, _) = encode_snapshot(
        &rich_schema,
        2,
        &[("k1", 1, &rich_row), ("k1", 2, &row_a)],
        8,
    );
    let d_dup_pk = UnitTmpDir::new("dup_pk")?;
    fs::write(d_dup_pk.0.join("snapshot.zdb"), &dup_pk_snap)?;
    assert!(matches!(
        PersistStore::open_file(&d_dup_pk.0, rich_schema.clone(), PersistConfig::default()),
        Err(PersistError::CorruptHeader { .. })
    ));

    let (future_gen_snap, _) = encode_snapshot(&rich_schema, 2, &[("k1", 5, &rich_row)], 8);
    let d_fut = UnitTmpDir::new("future_gen")?;
    fs::write(d_fut.0.join("snapshot.zdb"), &future_gen_snap)?;
    assert!(matches!(
        PersistStore::open_file(&d_fut.0, rich_schema, PersistConfig::default()),
        Err(PersistError::CorruptHeader { .. })
    ));

    // UniqueIndexMap direct coverage over all StoreValue variants, updates, misses, grow & backward-shift delete.
    let mut um = super::unique_index::UniqueIndexMap::new();
    um.remove(&[StoreValue::Null]);
    assert!(um.get(&[StoreValue::Null]).is_none());
    let sample_keys = [
        vec![StoreValue::Null],
        vec![StoreValue::Bool(true)],
        vec![StoreValue::Int(42)],
        vec![StoreValue::f64(1.5)],
        vec![StoreValue::Utf8("abc".into())],
        vec![StoreValue::Bytes(vec![1, 2])],
        vec![StoreValue::Timestamp(99)],
    ];
    for (i, k) in sample_keys.iter().enumerate() {
        assert!(um.insert_if_vacant(k.clone(), format!("o{i}")).is_ok());
        assert_eq!(um.get(k), Some(format!("o{i}").as_str()));
    }
    assert!(
        um.insert_if_vacant(sample_keys[0].clone(), "dup".into())
            .is_err()
    );
    um.insert(sample_keys[0].clone(), "updated".into());
    assert_eq!(um.get(&sample_keys[0]), Some("updated"));
    for i in 0..48i64 {
        um.insert(vec![StoreValue::Int(1000 + i)], format!("k{i}"));
    }
    um.remove(&[StoreValue::Int(999_999)]);
    for i in (0..48i64).step_by(2) {
        um.remove(&[StoreValue::Int(1000 + i)]);
        assert!(um.get(&[StoreValue::Int(1000 + i)]).is_none());
    }
    for i in (1..48i64).step_by(2) {
        assert_eq!(
            um.get(&[StoreValue::Int(1000 + i)]),
            Some(format!("k{i}").as_str())
        );
    }
    Ok(())
}
