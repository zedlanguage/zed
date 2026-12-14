//! Security negative-control and branch-coverage suite for capability-confined
//! persistent WAL/snapshot stores (`PortCaps` + `SandboxedFs` `openat`/`O_NOFOLLOW`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::persist_store::{PersistConfig, PersistStore, StoreOpenCapError};
use zed_rt::{
    PersistOpCode, PersistStoreRegistry, PortCaps, RtStoreVal, StoreAtomKind, StoreSymTable,
    ZST1_MAGIC, builtin_atom, parse_versioned_schema_spec,
};

type TestRes = Result<(), Box<dyn Error>>;

static CAP_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempSandbox {
    root: PathBuf,
}

impl TempSandbox {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = CAP_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_ps_caps_{tag}_{}_{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self {
            root: fs::canonicalize(&dir)?,
        })
    }

    fn path(&self) -> &Path {
        &self.root
    }
}

impl Drop for TempSandbox {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn make_syms() -> Result<StoreSymTable, Box<dyn Error>> {
    let mut blob = Vec::new();
    blob.extend_from_slice(ZST1_MAGIC);
    blob.extend_from_slice(&builtin_atom::OK.to_le_bytes());
    blob.extend_from_slice(&builtin_atom::CONTRACT_MISMATCH.to_le_bytes());
    blob.extend_from_slice(&2u32.to_le_bytes());
    for (id, name) in [(1u32, "id"), (2u32, "val")] {
        blob.extend_from_slice(&id.to_le_bytes());
        blob.extend_from_slice(&(name.len() as u16).to_le_bytes());
        blob.extend_from_slice(name.as_bytes());
    }
    Ok(StoreSymTable::decode(&blob).ok_or("decode syms")?)
}

#[test]
fn persist_store_rejects_missing_grants_traversals_and_symlinks() -> TestRes {
    let sb = TempSandbox::new("security_neg")?;
    let granted = sb.path().join("granted");
    let outside = sb.path().join("outside");
    fs::create_dir_all(&granted)?;
    fs::create_dir_all(&outside)?;
    let granted_s = granted.to_string_lossy().into_owned();
    let outside_s = outside.to_string_lossy().into_owned();

    let syms = make_syms()?;
    let schema_s = "v1:sec:file:transactional:id=i64!pk,val=i64";
    let mut reg = PersistStoreRegistry::new();

    // 1. In-memory stores remain permitted under `None` or `PortCaps::deny_all()`.
    let mem_id = reg.execute_with_caps(
        PersistOpCode::Open,
        &syms,
        &[
            RtStoreVal::Str(schema_s.into()),
            RtStoreVal::Str(":memory:".into()),
        ],
        None,
    );
    assert_eq!(mem_id, RtStoreVal::Int(0));
    assert_eq!(
        reg.execute_with_caps(PersistOpCode::Close, &syms, &[RtStoreVal::Int(0)], None),
        RtStoreVal::Int(0)
    );

    // 2. Missing caps (`None`), `deny_all`, and read-only caps all reject file-backed open & recover.
    let ro_caps = PortCaps::deny_all().allow_read(&granted_s)?;
    for caps in [None, Some(&PortCaps::deny_all()), Some(&ro_caps)] {
        for p in [granted_s.clone(), format!("recover:{granted_s}")] {
            assert_eq!(
                reg.execute_with_caps(
                    PersistOpCode::Open,
                    &syms,
                    &[RtStoreVal::Str(schema_s.into()), RtStoreVal::Str(p)],
                    caps,
                ),
                RtStoreVal::Atom(StoreAtomKind::PermissionDenied)
            );
        }
    }
    assert!(!granted.join("wal.zdb").exists());

    // 3. Ungranted sibling directory, `..` traversal, NUL, backslash, and symlink escapes fail closed.
    let rw_caps = PortCaps::deny_all().allow_write(&granted_s)?;
    let sym_dir = granted.join("escape_dir");
    #[cfg(unix)]
    std::os::unix::fs::symlink(&outside, &sym_dir)?;
    for bad_target in [
        outside_s.clone(),
        format!("{granted_s}/../outside"),
        format!("{granted_s}/bad\0name"),
        format!("{granted_s}\\escape"),
        sym_dir.to_string_lossy().into_owned(),
        sym_dir.join("nested").to_string_lossy().into_owned(),
    ] {
        assert_eq!(
            reg.execute_with_caps(
                PersistOpCode::Open,
                &syms,
                &[
                    RtStoreVal::Str(schema_s.into()),
                    RtStoreVal::Str(bad_target),
                ],
                Some(&rw_caps),
            ),
            RtStoreVal::Atom(StoreAtomKind::PermissionDenied)
        );
    }
    assert!(!outside.join("wal.zdb").exists());

    // 4. Grant root that is itself a symlink is rejected fail-closed.
    #[cfg(unix)]
    {
        let root_link = sb.path().join("root_symlink");
        std::os::unix::fs::symlink(&outside, &root_link)?;
        let link_s = root_link.to_string_lossy().into_owned();
        let link_caps = PortCaps::deny_all().allow_write(&link_s)?;
        assert_eq!(
            reg.execute_with_caps(
                PersistOpCode::Open,
                &syms,
                &[RtStoreVal::Str(schema_s.into()), RtStoreVal::Str(link_s)],
                Some(&link_caps),
            ),
            RtStoreVal::Atom(StoreAtomKind::PermissionDenied)
        );
    }

    // 5. Symlinked artifact (`wal.zdb`) planted inside a granted directory is rejected on open.
    #[cfg(unix)]
    {
        let planted = granted.join("planted_store");
        fs::create_dir_all(&planted)?;
        let victim_file = outside.join("victim.txt");
        fs::write(&victim_file, b"keep_intact")?;
        std::os::unix::fs::symlink(&victim_file, planted.join("wal.zdb"))?;
        let planted_s = planted.to_string_lossy().into_owned();
        assert_eq!(
            reg.execute_with_caps(
                PersistOpCode::Open,
                &syms,
                &[RtStoreVal::Str(schema_s.into()), RtStoreVal::Str(planted_s)],
                Some(&rw_caps),
            ),
            RtStoreVal::Atom(StoreAtomKind::PermissionDenied)
        );
        assert_eq!(fs::read(&victim_file)?, b"keep_intact");
    }

    Ok(())
}

#[test]
fn persist_store_sandboxed_lifecycle_new_grant_root_and_io_edges() -> TestRes {
    let sb = TempSandbox::new("sandbox_lifecycle")?;
    let syms = make_syms()?;
    let schema_s = "v1:acct:file:transactional:id=i64!pk,val=i64";
    let parsed_schema = parse_versioned_schema_spec(schema_s)?;

    // 1. Pre-granted non-existent root directory is safely created for full WAL/checkpoint/recover.
    let fresh_root = sb.path().join("fresh_granted_store");
    let fresh_s = fresh_root.to_string_lossy().into_owned();
    let fresh_caps = PortCaps::deny_all().allow_write(&fresh_s)?;
    let mut reg = PersistStoreRegistry::new();

    let RtStoreVal::Int(sid) = reg.execute_with_caps(
        PersistOpCode::Open,
        &syms,
        &[
            RtStoreVal::Str(schema_s.into()),
            RtStoreVal::Str(fresh_s.clone()),
        ],
        Some(&fresh_caps),
    ) else {
        return Err("expected sandboxed store id".into());
    };
    let RtStoreVal::Int(tx0) =
        reg.execute_with_caps(PersistOpCode::Begin, &syms, &[RtStoreVal::Int(sid)], None)
    else {
        return Err("expected txn".into());
    };
    let row = RtStoreVal::Record(vec![(1, RtStoreVal::Int(1)), (2, RtStoreVal::Int(77))]);
    assert_eq!(
        reg.execute_with_caps(
            PersistOpCode::Put,
            &syms,
            &[RtStoreVal::Int(tx0), RtStoreVal::Str("k1".into()), row],
            None,
        ),
        RtStoreVal::Int(tx0)
    );
    assert!(matches!(
        reg.execute_with_caps(PersistOpCode::Commit, &syms, &[RtStoreVal::Int(tx0)], None),
        RtStoreVal::Int(_)
    ));
    assert!(matches!(
        reg.execute_with_caps(
            PersistOpCode::Checkpoint,
            &syms,
            &[RtStoreVal::Int(sid)],
            None
        ),
        RtStoreVal::Int(_)
    ));
    let RtStoreVal::Int(tx1) =
        reg.execute_with_caps(PersistOpCode::Begin, &syms, &[RtStoreVal::Int(sid)], None)
    else {
        return Err("expected txn 2".into());
    };
    let row2 = RtStoreVal::Record(vec![(1, RtStoreVal::Int(2)), (2, RtStoreVal::Int(23))]);
    let _ = reg.execute_with_caps(
        PersistOpCode::Put,
        &syms,
        &[RtStoreVal::Int(tx1), RtStoreVal::Str("k2".into()), row2],
        None,
    );
    let _ = reg.execute_with_caps(PersistOpCode::Commit, &syms, &[RtStoreVal::Int(tx1)], None);
    // Stale `.tmp` file cleaned up on close via SandboxedFs::delete_file.
    fs::write(fresh_root.join("wal.zdb.tmp"), b"stale")?;
    assert_eq!(
        reg.execute_with_caps(PersistOpCode::Close, &syms, &[RtStoreVal::Int(sid)], None),
        RtStoreVal::Int(2)
    );
    assert!(!fresh_root.join("wal.zdb.tmp").exists());

    // Torn WAL tail recovery through `recover:<dir>` under `PortCaps`.
    {
        let mut wf = OpenOptions::new()
            .append(true)
            .open(fresh_root.join("wal.zdb"))?;
        wf.write_all(&[0xAA, 0xBB, 0xCC])?;
        wf.sync_all()?;
    }
    let RtStoreVal::Int(rsid) = reg.execute_with_caps(
        PersistOpCode::Open,
        &syms,
        &[
            RtStoreVal::Str(schema_s.into()),
            RtStoreVal::Str(format!("recover:{fresh_s}")),
        ],
        Some(&fresh_caps),
    ) else {
        return Err("expected recovered store id".into());
    };
    assert!(matches!(
        reg.execute_with_caps(
            PersistOpCode::Get,
            &syms,
            &[RtStoreVal::Int(rsid), RtStoreVal::Str("k2".into())],
            None,
        ),
        RtStoreVal::Record(_)
    ));
    let _ = reg.execute_with_caps(PersistOpCode::Close, &syms, &[RtStoreVal::Int(rsid)], None);

    // 2. Direct `PersistStore::open_file_sandboxed` edge cases: empty pinned slice, regular-file grant,
    //    and mid-session planted symlink detection on checkpoint.
    let reg_file = sb.path().join("not_a_dir");
    fs::write(&reg_file, b"file")?;
    let reg_file_s = reg_file.to_string_lossy().into_owned();
    let file_caps = PortCaps::deny_all().allow_write(&reg_file_s)?;
    assert!(matches!(
        PersistStore::open_file_sandboxed(
            &reg_file_s,
            &file_caps,
            &[],
            parsed_schema.clone(),
            PersistConfig::default(),
        ),
        Err(StoreOpenCapError::Persist(_))
    ));
    let bad_parent_s = format!("{reg_file_s}/child");
    let bad_parent_caps = PortCaps::deny_all().allow_write(&bad_parent_s)?;
    assert!(matches!(
        PersistStore::open_file_sandboxed(
            &bad_parent_s,
            &bad_parent_caps,
            &[],
            parsed_schema.clone(),
            PersistConfig::default(),
        ),
        Err(StoreOpenCapError::Persist(_))
    ));

    #[cfg(unix)]
    {
        let sub_parent = sb.path().join("sub_parent");
        fs::create_dir_all(&sub_parent)?;
        let sub_parent_s = sub_parent.to_string_lossy().into_owned();
        let sub_caps = PortCaps::deny_all().allow_write(&sub_parent_s)?;
        let sub_store_s = format!("{sub_parent_s}/nested/db");
        let mut s = PersistStore::open_file_sandboxed(
            &sub_store_s,
            &sub_caps,
            &[],
            parsed_schema,
            PersistConfig::default(),
        )
        .map_err(|e| format!("{e:?}"))?;
        let outside_victim = sb.path().join("outside_cp.txt");
        fs::write(&outside_victim, b"safe")?;
        let db_dir = sub_parent.join("nested").join("db");
        let _ = fs::remove_file(db_dir.join("wal.zdb"));
        std::os::unix::fs::symlink(&outside_victim, db_dir.join("wal.zdb"))?;
        assert!(s.checkpoint().is_err());
        assert_eq!(fs::read(&outside_victim)?, b"safe");
    }

    Ok(())
}

#[test]
fn persist_store_sandboxed_pinned_roots_artifacts_and_runtime_io_edges() -> TestRes {
    let sb = TempSandbox::new("pinned_io_edges")?;
    let syms = make_syms()?;
    let schema_s = "v1:edge:file:transactional:id=i64!pk,val=i64";
    let schema = parse_versioned_schema_spec(schema_s)?;

    let grant_a = sb.path().join("grant_a");
    let grant_a_sub = grant_a.join("sub");
    let grant_a_sib = sb.path().join("grant_a_sib");
    let grant_b = sb.path().join("grant_b");
    fs::create_dir_all(&grant_a_sub)?;
    fs::create_dir_all(&grant_a_sib)?;
    fs::create_dir_all(&grant_b)?;

    let ga_s = grant_a.to_string_lossy().into_owned();
    let ga_sub_s = grant_a_sub.to_string_lossy().into_owned();
    let ga_sib_s = grant_a_sib.to_string_lossy().into_owned();
    let caps_a = PortCaps::deny_all()
        .allow_write(&ga_s)?
        .allow_write(&ga_sub_s)?;

    let cfg = PersistConfig::default();
    let pin_a = std::slice::from_ref(&grant_a);
    let pin_b = std::slice::from_ref(&grant_b);

    // Overlapping grants + sibling prefix non-match + pinned roots mismatch.
    let s_ok = PersistStore::open_file_sandboxed(&ga_sub_s, &caps_a, pin_a, schema.clone(), cfg)
        .map_err(|e| format!("{e:?}"))?;
    let _ = s_ok.close()?;

    for (dir, caps, pin) in [(&ga_sib_s, &caps_a, pin_a), (&ga_s, &caps_a, pin_b)] {
        assert!(matches!(
            PersistStore::open_file_sandboxed(dir, caps, pin, schema.clone(), cfg),
            Err(StoreOpenCapError::PermissionDenied)
        ));
    }

    // Unpinned missing grant and 2-level missing grant both fail closed as `PermissionDenied`.
    let unpinned_new = format!("{}/unpinned_new", sb.path().display());
    let unpinned_caps = PortCaps::deny_all().allow_write(&unpinned_new)?;
    assert!(matches!(
        PersistStore::open_file_sandboxed(
            &unpinned_new,
            &unpinned_caps,
            pin_b,
            schema.clone(),
            cfg
        ),
        Err(StoreOpenCapError::PermissionDenied)
    ));
    let deep_new = format!("{}/missing_l1/missing_l2", grant_b.display());
    let deep_caps = PortCaps::deny_all().allow_write(&deep_new)?;
    assert!(matches!(
        PersistStore::open_file_sandboxed(&deep_new, &deep_caps, pin_b, schema.clone(), cfg),
        Err(StoreOpenCapError::PermissionDenied)
    ));

    // Mid-session WAL commit symlink detection, `write_tmp` & `atomic_rename` dir failures,
    // and `close()` stale-temp directory failure.
    let db_dir = grant_a.join("live_db");
    let db_s = db_dir.to_string_lossy().into_owned();
    let mut reg = PersistStoreRegistry::new();
    let RtStoreVal::Int(sid) = reg.execute_with_caps(
        PersistOpCode::Open,
        &syms,
        &[RtStoreVal::Str(schema_s.into()), RtStoreVal::Str(db_s)],
        Some(&caps_a),
    ) else {
        return Err("expected open store".into());
    };
    fs::create_dir(db_dir.join("snapshot.zdb.tmp"))?;
    assert_eq!(
        reg.execute_with_caps(
            PersistOpCode::Checkpoint,
            &syms,
            &[RtStoreVal::Int(sid)],
            None
        ),
        RtStoreVal::Atom(StoreAtomKind::IoError)
    );
    fs::remove_dir(db_dir.join("snapshot.zdb.tmp"))?;
    assert_eq!(
        reg.execute_with_caps(PersistOpCode::Close, &syms, &[RtStoreVal::Int(sid)], None),
        RtStoreVal::Int(0)
    );

    let rename_dir = grant_a.join("rename_fail_db");
    let mut s_ren = PersistStore::open_file_sandboxed(
        &rename_dir.to_string_lossy(),
        &caps_a,
        &[],
        schema.clone(),
        PersistConfig::default(),
    )
    .map_err(|e| format!("{e:?}"))?;
    fs::create_dir_all(rename_dir.join("snapshot.zdb/sub"))?;
    assert!(s_ren.checkpoint().is_err());
    fs::remove_dir_all(rename_dir.join("snapshot.zdb"))?;
    fs::create_dir(rename_dir.join("wal.zdb.tmp"))?;
    assert!(s_ren.close().is_err());
    fs::remove_dir(rename_dir.join("wal.zdb.tmp"))?;

    #[cfg(unix)]
    {
        let victim = sb.path().join("victim2.bin");
        fs::write(&victim, b"ok")?;
        for art in ["snapshot.zdb", "snapshot.zdb.tmp", "wal.zdb.tmp"] {
            let d = grant_a.join(format!("art_{art}"));
            fs::create_dir_all(&d)?;
            std::os::unix::fs::symlink(&victim, d.join(art))?;
            assert!(matches!(
                PersistStore::open_file_sandboxed(
                    &d.to_string_lossy(),
                    &caps_a,
                    &[],
                    schema.clone(),
                    PersistConfig::default(),
                ),
                Err(StoreOpenCapError::PermissionDenied)
            ));
        }
        let mut s_rm = PersistStore::open_file_sandboxed(
            &grant_a.join("removed_db").to_string_lossy(),
            &caps_a,
            &[],
            schema,
            PersistConfig::default(),
        )
        .map_err(|e| format!("{e:?}"))?;
        fs::remove_dir_all(grant_a.join("removed_db"))?;
        assert!(s_rm.checkpoint().is_err());
    }
    Ok(())
}
