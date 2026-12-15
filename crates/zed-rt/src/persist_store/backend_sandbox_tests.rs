//! Unit tests for [`super::backend`] and [`super::backend_sandbox`]:
//! - `O_NOFOLLOW` regular-file helpers (`no_follow_open_read`, `no_follow_cleanup_tmp`,
//!   `no_follow_create_tmp`, `no_follow_open_wal`) covering symlinks, directories,
//!   device nodes (`/dev/null`), missing parents, and `ENOTDIR` stat failures,
//! - `SandboxedStoreDir` capability prefix matching, overlapping grants, startup-pinned
//!   root mismatches, two-level missing grant creation failures, all 4 symlinked
//!   artifact names (`snapshot.zdb[.tmp]`, `wal.zdb[.tmp]`), removed-dir `verify_dir`,
//!   and `cleanup_tmp`/`read_file`/`write_atomic` directory/rename errors,
//! - `FileJournal` and `StorageBackend` sandboxed/unsandboxed WAL target verification,
//!   truncation, stale-temp cleanup, and second-phase atomic rename rollback.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::port_cap::{PortCaps, pre_canonicalize_grants};

use super::backend::{FileJournal, MemoryJournal, StorageBackend};
use super::backend_sandbox::{
    SandboxedStoreDir, StoreOpenCapError, no_follow_cleanup_tmp, no_follow_create_tmp,
    no_follow_open_read, no_follow_open_wal,
};

type TestRes = Result<(), Box<dyn Error>>;

static SB_UNIT_SEQ: AtomicU64 = AtomicU64::new(1);

struct SbTmpDir(PathBuf);

impl SbTmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = SB_UNIT_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_ps_sbunit_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for SbTmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn no_follow_file_helpers_reject_symlinks_dirs_devices_and_bad_parents() -> TestRes {
    let tmp = SbTmpDir::new("nofollow")?;
    let reg = tmp.path().join("reg.bin");
    fs::write(&reg, b"abc")?;
    let sub_dir = tmp.path().join("dir_entry");
    fs::create_dir(&sub_dir)?;

    // `no_follow_open_read`: missing -> `Ok(None)`, regular -> `Ok(Some)`, dir -> `!is_file()` `Err`.
    assert_eq!(no_follow_open_read(&tmp.path().join("missing.bin"))?, None);
    assert_eq!(no_follow_open_read(&reg)?, Some(b"abc".to_vec()));
    assert!(no_follow_open_read(&sub_dir).is_err());

    // `no_follow_cleanup_tmp`: missing -> `Ok`, regular -> removes & `Ok`,
    // directory -> `remove_stale_tmp` `Err`, `reg/child` -> `stat_stale_tmp` `ENOTDIR` `Err`.
    assert!(no_follow_cleanup_tmp(&tmp.path().join("absent.tmp")).is_ok());
    let stale = tmp.path().join("stale.tmp");
    fs::write(&stale, b"x")?;
    no_follow_cleanup_tmp(&stale)?;
    assert!(!stale.exists());
    assert!(no_follow_cleanup_tmp(&sub_dir).is_err());
    assert!(no_follow_cleanup_tmp(&reg.join("not_a_dir_child")).is_err());

    // `no_follow_create_tmp`: fresh & overwrite-stale -> `Ok`, dir -> `Err`, missing parent -> `Err`.
    let created = tmp.path().join("created.tmp");
    drop(no_follow_create_tmp(&created)?);
    drop(no_follow_create_tmp(&created)?);
    assert!(no_follow_create_tmp(&sub_dir).is_err());
    assert!(no_follow_create_tmp(&tmp.path().join("no_parent/created.tmp")).is_err());

    // `no_follow_open_wal`: append & write modes on regular file -> `Ok`, missing -> `Err`.
    let (_, len_app) = no_follow_open_wal(&reg, true)?;
    let (_, len_wr) = no_follow_open_wal(&reg, false)?;
    assert_eq!((len_app, len_wr), (3, 3));
    assert!(no_follow_open_wal(&tmp.path().join("missing_wal.zdb"), true).is_err());

    #[cfg(unix)]
    {
        // Symlink rejected by `O_NOFOLLOW` on both `no_follow_open_read` and `no_follow_open_wal`.
        let link = tmp.path().join("sym.bin");
        std::os::unix::fs::symlink(&reg, &link)?;
        assert!(no_follow_open_read(&link).is_err());
        assert!(no_follow_open_wal(&link, true).is_err());

        // Character device `/dev/null` opens cleanly but fails `require_regular_file` (`!is_file()`).
        let dev_null = Path::new("/dev/null");
        if dev_null.exists() {
            assert!(no_follow_open_read(dev_null).is_err());
            assert!(no_follow_open_wal(dev_null, false).is_err());
        }
    }
    Ok(())
}

#[test]
fn sandboxed_store_dir_prefix_grants_pinned_roots_and_artifact_guards() -> TestRes {
    let tmp = SbTmpDir::new("sbdir")?;
    let grant_a = tmp.path().join("grant_a");
    let grant_a_sub = grant_a.join("sub");
    let grant_a_sib = tmp.path().join("grant_a_sibling");
    let grant_b = tmp.path().join("grant_b");
    fs::create_dir_all(&grant_a_sub)?;
    fs::create_dir_all(&grant_a_sib)?;
    fs::create_dir_all(&grant_b)?;

    let ga_s = grant_a.to_string_lossy().into_owned();
    let ga_sub_s = grant_a_sub.to_string_lossy().into_owned();
    let ga_sib_s = grant_a_sib.to_string_lossy().into_owned();

    // Overlapping grants (`grant_a` + `grant_a/sub`) select longest matching grant;
    // sibling prefix (`grant_a_sibling`) does not match `grant_a`.
    let overlap_caps = PortCaps::deny_all()
        .allow_write(&ga_s)?
        .allow_write(&ga_sub_s)?;
    let pinned_a = pre_canonicalize_grants(&overlap_caps.write_paths);
    let sb_sub = SandboxedStoreDir::open(&ga_sub_s, &overlap_caps, &pinned_a)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(sb_sub.canon_dir(), grant_a_sub.as_path());
    assert!(matches!(
        SandboxedStoreDir::open(&ga_sib_s, &overlap_caps, &pinned_a),
        Err(StoreOpenCapError::PermissionDenied)
    ));

    // Startup-pinned roots mismatch (`caps` allows `grant_a`, but `pinned_write_roots` pins `grant_b`).
    let pinned_b = vec![grant_b.clone()];
    assert!(matches!(
        SandboxedStoreDir::open(&ga_s, &overlap_caps, &pinned_b),
        Err(StoreOpenCapError::PermissionDenied)
    ));

    // Non-existent grant root:
    // (a) unpinned parent -> `resolve_write_target` fails -> `PermissionDenied`
    // (b) 2-level missing path under pinned root -> parent cannot be canonicalized -> `PermissionDenied`
    let missing_one = tmp.path().join("fresh_one");
    let m1_s = missing_one.to_string_lossy().into_owned();
    let m1_caps = PortCaps::deny_all().allow_write(&m1_s)?;
    assert!(matches!(
        SandboxedStoreDir::open(&m1_s, &m1_caps, &pinned_b),
        Err(StoreOpenCapError::PermissionDenied)
    ));

    let deep_missing = grant_b.join("lvl1_missing").join("lvl2_missing");
    let dm_s = deep_missing.to_string_lossy().into_owned();
    let dm_caps = PortCaps::deny_all().allow_write(&dm_s)?;
    assert!(matches!(
        SandboxedStoreDir::open(&dm_s, &dm_caps, &pinned_b),
        Err(StoreOpenCapError::PermissionDenied)
    ));

    // Regular file blocking child creation inside granted directory -> `map_fs_open_err` `Persist`.
    let blocker = grant_a.join("blocker_reg");
    fs::write(&blocker, b"file")?;
    let blocked_child = blocker.join("child_db").to_string_lossy().into_owned();
    assert!(matches!(
        SandboxedStoreDir::open(&blocked_child, &overlap_caps, &pinned_a),
        Err(StoreOpenCapError::Persist(_))
    ));

    #[cfg(unix)]
    {
        // Every symlinked store artifact name is rejected, whereas an unrelated symlink is ignored.
        let outside_f = tmp.path().join("outside_target.bin");
        fs::write(&outside_f, b"data")?;
        for artifact in ["snapshot.zdb", "snapshot.zdb.tmp", "wal.zdb", "wal.zdb.tmp"] {
            let d = grant_a.join(format!("art_{artifact}"));
            fs::create_dir_all(&d)?;
            std::os::unix::fs::symlink(&outside_f, d.join(artifact))?;
            let ds = d.to_string_lossy().into_owned();
            assert!(matches!(
                SandboxedStoreDir::open(&ds, &overlap_caps, &pinned_a),
                Err(StoreOpenCapError::PermissionDenied)
            ));
        }
        let benign_dir = grant_a.join("benign_link_dir");
        fs::create_dir_all(&benign_dir)?;
        std::os::unix::fs::symlink(&outside_f, benign_dir.join("notes.link"))?;
        let bds = benign_dir.to_string_lossy().into_owned();
        assert!(SandboxedStoreDir::open(&bds, &overlap_caps, &pinned_a).is_ok());
    }
    Ok(())
}

#[test]
fn sandboxed_io_operations_and_file_journal_error_edges() -> TestRes {
    let tmp = SbTmpDir::new("io_edges")?;
    let root = tmp.path().join("root");
    fs::create_dir_all(&root)?;
    let root_s = root.to_string_lossy().into_owned();
    let caps = PortCaps::deny_all().allow_write(&root_s)?;

    // 1. Direct `SandboxedStoreDir` methods (`cleanup_tmp`, `read_file`, `write_atomic`, `verify_dir`).
    let store_a = root.join("store_a");
    let store_a_s = store_a.to_string_lossy().into_owned();
    let sb = SandboxedStoreDir::open(&store_a_s, &caps, &[]).map_err(|e| format!("{e:?}"))?;

    assert_eq!(sb.read_file("wal.zdb")?, None);
    sb.cleanup_tmp("wal.zdb.tmp")?;
    sb.write_atomic("wal.zdb.tmp", "wal.zdb", b"frame0")?;
    assert_eq!(sb.read_file("wal.zdb")?, Some(b"frame0".to_vec()));

    // `cleanup_tmp` and `read_file` error when target is a directory.
    fs::create_dir(store_a.join("dir_tmp"))?;
    assert!(sb.cleanup_tmp("dir_tmp").is_err());
    assert!(sb.read_file("dir_tmp").is_err());
    fs::remove_dir(store_a.join("dir_tmp"))?;

    // `write_atomic` errors when `tmp_name` is a directory (`write_tmp`) and when
    // `dst_name` is a non-empty directory (`atomic_rename`).
    fs::create_dir(store_a.join("bad.tmp"))?;
    assert!(sb.write_atomic("bad.tmp", "out.zdb", b"x").is_err());
    fs::remove_dir(store_a.join("bad.tmp"))?;

    fs::create_dir_all(store_a.join("nonempty_dst/inner"))?;
    assert!(
        sb.write_atomic("good.tmp", "nonempty_dst", b"payload")
            .is_err()
    );
    assert!(!store_a.join("good.tmp").exists());
    fs::remove_dir_all(store_a.join("nonempty_dst"))?;

    // `StorageBackend::File` with sandbox: `cleanup_stale_temps` error, `append_wal_frame`
    // and `truncate_wal_to` `verify_dir` failure, plus `sync_count`.
    let mut sb_backend = StorageBackend::File(Box::new(FileJournal::from_sandbox(sb.clone())));
    assert_eq!(sb_backend.sync_count(), 0);
    sb_backend.write_wal_header(b"hdr".to_vec())?;
    sb_backend.append_wal_frame(b"frm")?;
    sb_backend.truncate_wal_to(3)?;
    assert_eq!(sb_backend.sync_count(), 3);

    fs::create_dir(store_a.join("wal.zdb.tmp"))?;
    assert!(sb_backend.cleanup_stale_temps().is_err());
    fs::remove_dir(store_a.join("wal.zdb.tmp"))?;

    #[cfg(unix)]
    {
        let outside_f = tmp.path().join("outside_wal.bin");
        fs::write(&outside_f, b"safe")?;
        std::os::unix::fs::symlink(&outside_f, store_a.join("wal.zdb.tmp"))?;
        assert!(sb_backend.append_wal_frame(b"blocked").is_err());
        assert!(sb_backend.truncate_wal_to(0).is_err());
        fs::remove_file(store_a.join("wal.zdb.tmp"))?;
    }

    // Removing `store_a` causes `sb.verify_dir()` `list_dir` to return `Err`.
    fs::remove_dir_all(&store_a)?;
    assert!(sb.verify_dir().is_err());

    // 2. Unsandboxed `FileJournal`: second-phase `write_snapshot_and_reset_wal` failure
    //    when `wal.zdb` is a non-empty directory + `truncate_wal_to` failure on missing WAL.
    let plain_dir = tmp.path().join("plain_journal");
    let mut plain_be = StorageBackend::File(Box::new(FileJournal::open_dir(&plain_dir)?));
    assert!(plain_be.truncate_wal_to(0).is_err());
    fs::create_dir_all(plain_dir.join("wal.zdb/sub"))?;
    assert!(
        plain_be
            .write_snapshot_and_reset_wal(b"snap".to_vec(), b"walhdr".to_vec())
            .is_err()
    );
    assert!(!plain_dir.join("wal.zdb.tmp").exists());

    let mem_be = StorageBackend::Memory(MemoryJournal::new());
    assert_eq!(mem_be.sync_count(), 0);
    Ok(())
}

#[test]
fn sandbox_grant_root_edges_and_debug_formats() -> TestRes {
    let tmp = SbTmpDir::new("grant_edges")?;
    let parent = tmp.path().join("parent");
    fs::create_dir_all(&parent)?;
    let pinned = vec![parent.clone()];

    // 1. Auto-creating a missing grant root directly inside a pinned parent succeeds.
    let fresh_grant = parent.join("auto_created");
    let fg_s = fresh_grant.to_string_lossy().into_owned();
    let fg_caps = PortCaps::deny_all().allow_write(&fg_s)?;
    let sb = SandboxedStoreDir::open(&fg_s, &fg_caps, &pinned).map_err(|e| format!("{e:?}"))?;
    assert!(format!("{sb:?}").contains("SandboxedStoreDir"));

    // 2. Grant root that is a regular file returns `Persist`, and `file/sub` hits `ENOTDIR`.
    let reg_grant = parent.join("reg_grant");
    fs::write(&reg_grant, b"not-a-dir")?;
    let rg_s = reg_grant.to_string_lossy().into_owned();
    let rg_caps = PortCaps::deny_all().allow_write(&rg_s)?;
    let err_reg = SandboxedStoreDir::open(&rg_s, &rg_caps, &pinned).unwrap_err();
    assert!(matches!(err_reg, StoreOpenCapError::Persist(_)));
    assert!(format!("{err_reg:?}").contains("Persist"));

    let enotdir_s = reg_grant.join("child").to_string_lossy().into_owned();
    let enotdir_caps = PortCaps::deny_all().allow_write(&enotdir_s)?;
    let err_enotdir = SandboxedStoreDir::open(&enotdir_s, &enotdir_caps, &pinned).unwrap_err();
    assert!(matches!(err_enotdir, StoreOpenCapError::Persist(_)));

    // 2b. Overlong component hits `stat_grant_root` error; `/proc/...` hits `create_grant_root` error even as root.
    let too_long = parent.join("x".repeat(300)).to_string_lossy().into_owned();
    let tl_caps = PortCaps::deny_all().allow_write(&too_long)?;
    let err_tl = SandboxedStoreDir::open(&too_long, &tl_caps, &pinned).unwrap_err();
    assert!(matches!(err_tl, StoreOpenCapError::Persist(_)));
    if Path::new("/proc").is_dir() {
        let proc_child = "/proc/zed_cannot_create_grant_root";
        let pc_caps = PortCaps::deny_all().allow_write(proc_child)?;
        let err_pc =
            SandboxedStoreDir::open(proc_child, &pc_caps, &[PathBuf::from("/proc")]).unwrap_err();
        assert!(matches!(err_pc, StoreOpenCapError::Persist(_)));
    }

    // 3. Grant root that is itself a symlink is denied (`PermissionDenied`), and `Debug` works.
    #[cfg(unix)]
    {
        let target_dir = parent.join("real_target");
        fs::create_dir_all(&target_dir)?;
        let sym_grant = parent.join("sym_grant");
        std::os::unix::fs::symlink(&target_dir, &sym_grant)?;
        let sg_s = sym_grant.to_string_lossy().into_owned();
        let sg_caps = PortCaps::deny_all().allow_write(&sg_s)?;
        let err_sym = SandboxedStoreDir::open(&sg_s, &sg_caps, &pinned).unwrap_err();
        assert!(matches!(err_sym, StoreOpenCapError::PermissionDenied));
        assert!(format!("{err_sym:?}").contains("PermissionDenied"));
    }
    Ok(())
}
