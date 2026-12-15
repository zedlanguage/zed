//! Anti-TOCTOU [`PortCaps`] + [`SandboxedFs`] capability confinement and
//! `O_NOFOLLOW` regular-file enforcement for [`super::backend::FileJournal`].

#![forbid(unsafe_code)]

use std::fs::{self, File, OpenOptions};
use std::io::{self, Read};
#[cfg(any(target_os = "linux", target_os = "macos"))]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};

use crate::port_cap::{
    PortCaps, grants_contain_canonical, pre_canonicalize_grants, resolve_write_target,
};
use crate::port_fs::{DirEdit, FileKind, FsError, SandboxedFs};

use super::backend::{io_err, map_io};
use super::error::PersistError;

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const O_NOFOLLOW_FLAG: i32 = 0x8000;
#[cfg(all(target_os = "linux", not(target_arch = "aarch64")))]
const O_NOFOLLOW_FLAG: i32 = 0x2_0000;
#[cfg(target_os = "macos")]
const O_NOFOLLOW_FLAG: i32 = 0x0100;

fn apply_no_follow(opts: &mut OpenOptions) -> &mut OpenOptions {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        opts.custom_flags(O_NOFOLLOW_FLAG);
    }
    opts
}

fn require_regular_file(file: &File, op: &str, path: &Path) -> Result<u64, PersistError> {
    let meta = map_io(file.metadata(), op, path)?;
    if !meta.is_file() {
        return Err(PersistError::Io {
            op: op.to_owned(),
            path: path.display().to_string(),
            detail: "target is not a regular file".to_owned(),
        });
    }
    Ok(meta.len())
}

pub(super) fn no_follow_open_read(path: &Path) -> Result<Option<Vec<u8>>, PersistError> {
    let mut opts = OpenOptions::new();
    apply_no_follow(opts.read(true));
    let mut file = match opts.open(path) {
        Ok(f) => f,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(io_err("open_read", path, &e)),
    };
    let _ = require_regular_file(&file, "stat_read", path)?;
    let mut buf = Vec::new();
    map_io(file.read_to_end(&mut buf), "read_file", path)?;
    Ok(Some(buf))
}

pub(super) fn no_follow_cleanup_tmp(tmp: &Path) -> Result<(), PersistError> {
    match fs::symlink_metadata(tmp) {
        Ok(_) => map_io(fs::remove_file(tmp), "remove_stale_tmp", tmp),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(io_err("stat_stale_tmp", tmp, &e)),
    }
}

pub(super) fn no_follow_create_tmp(tmp: &Path) -> Result<File, PersistError> {
    no_follow_cleanup_tmp(tmp)?;
    let mut opts = OpenOptions::new();
    apply_no_follow(opts.write(true).create_new(true));
    map_io(opts.open(tmp), "create_tmp", tmp)
}

pub(super) fn no_follow_open_wal(path: &Path, append: bool) -> Result<(File, u64), PersistError> {
    let mut opts = OpenOptions::new();
    if append {
        opts.append(true);
    } else {
        opts.write(true);
    }
    apply_no_follow(&mut opts);
    let file = map_io(opts.open(path), "open_wal", path)?;
    let len = require_regular_file(&file, "stat_wal", path)?;
    Ok((file, len))
}

/// Failure classification when opening a capability-confined file-backed store.
#[derive(Debug)]
pub enum StoreOpenCapError {
    /// Target path lacked a write grant, had invalid traversal, or crossed a symlink.
    PermissionDenied,
    /// Capability validation succeeded, but underlying store I/O or recovery failed.
    Persist(PersistError),
}

/// Startup-pinned [`SandboxedFs`] handle confining a persistent store directory.
#[derive(Clone, Debug)]
pub(crate) struct SandboxedStoreDir {
    sfs: SandboxedFs,
    norm_dir: String,
    canon_dir: PathBuf,
}

impl SandboxedStoreDir {
    pub(crate) fn open(
        raw_dir: &str,
        caps: &PortCaps,
        pinned_write_roots: &[PathBuf],
    ) -> Result<Self, StoreOpenCapError> {
        let norm = caps
            .check_write_path(raw_dir)
            .map_err(|_| StoreOpenCapError::PermissionDenied)?;
        let grant = caps
            .write_paths
            .iter()
            .filter(|g| matches_grant_prefix(&norm, g))
            .max_by_key(|g| g.len())
            .ok_or(StoreOpenCapError::PermissionDenied)?;
        let effective_roots = if pinned_write_roots.is_empty() {
            pre_canonicalize_grants(&caps.write_paths)
        } else {
            pinned_write_roots.to_vec()
        };
        ensure_grant_root_dir(grant, &effective_roots)?;
        let mut sfs_caps = PortCaps::deny_all();
        sfs_caps.read_paths.insert(grant.clone());
        sfs_caps.write_paths.insert(grant.clone());
        let sfs = SandboxedFs::new(sfs_caps);
        if norm != *grant {
            sfs.apply_dir_edit(&norm, DirEdit::CreateParents)
                .map_err(map_fs_open_err)?;
        }
        let entries = sfs.list_dir(&norm).map_err(map_fs_open_err)?;
        if has_symlinked_store_artifact(&entries) {
            return Err(StoreOpenCapError::PermissionDenied);
        }
        let canon_dir = match fs::canonicalize(&norm) {
            Ok(p) => p,
            Err(e) => {
                return Err(StoreOpenCapError::Persist(io_err(
                    "canonicalize_store_dir",
                    Path::new(&norm),
                    &e,
                )));
            }
        };
        if !grants_contain_canonical(&effective_roots, &canon_dir) {
            return Err(StoreOpenCapError::PermissionDenied);
        }
        Ok(Self {
            sfs,
            norm_dir: norm,
            canon_dir,
        })
    }

    pub(super) fn canon_dir(&self) -> &Path {
        &self.canon_dir
    }

    fn child_norm(&self, name: &str) -> String {
        format!("{}/{name}", self.norm_dir.trim_end_matches('/'))
    }

    pub(super) fn verify_dir(&self) -> Result<(), PersistError> {
        let entries = self
            .sfs
            .list_dir(&self.norm_dir)
            .map_err(|e| map_fs_persist_err("verify_store_dir", &self.norm_dir, &e))?;
        if has_symlinked_store_artifact(&entries) {
            return Err(PersistError::Io {
                op: "verify_store_dir".to_owned(),
                path: self.norm_dir.clone(),
                detail: "refusing symlinked persistent store artifact".to_owned(),
            });
        }
        Ok(())
    }

    pub(super) fn cleanup_tmp(&self, name: &str) -> Result<(), PersistError> {
        let target = self.child_norm(name);
        match self.sfs.delete_file(&target) {
            Ok(()) => Ok(()),
            Err(e) if e.is_not_found() => Ok(()),
            Err(e) => Err(map_fs_persist_err("remove_stale_tmp", &target, &e)),
        }
    }

    pub(super) fn read_file(&self, name: &str) -> Result<Option<Vec<u8>>, PersistError> {
        let target = self.child_norm(name);
        match self.sfs.read_file_bounded(&target, None) {
            Ok(bytes) => Ok(Some(bytes)),
            Err(e) if e.is_not_found() => Ok(None),
            Err(e) => Err(map_fs_persist_err("read_store_file", &target, &e)),
        }
    }

    pub(super) fn write_atomic(
        &self,
        tmp_name: &str,
        dst_name: &str,
        data: &[u8],
    ) -> Result<(), PersistError> {
        self.verify_dir()?;
        let tmp_norm = self.child_norm(tmp_name);
        self.sfs
            .write_file_durable(&tmp_norm, data, false)
            .map_err(|e| map_fs_persist_err("write_tmp", &tmp_norm, &e))?;
        if let Err(err) = self.verify_dir() {
            let _ = self.sfs.delete_file(&tmp_norm);
            return Err(err);
        }
        let tmp_path = self.canon_dir.join(tmp_name);
        let dst_path = self.canon_dir.join(dst_name);
        if let Err(e) = fs::rename(&tmp_path, &dst_path) {
            let _ = self.sfs.delete_file(&tmp_norm);
            return Err(io_err("atomic_rename", &dst_path, &e));
        }
        if let Ok(dir_file) = File::open(&self.canon_dir) {
            let _ = dir_file.sync_all();
        }
        Ok(())
    }
}

fn matches_grant_prefix(norm: &str, grant: &str) -> bool {
    norm == grant
        || grant == "/"
        || (grant == "." && !norm.starts_with('/'))
        || norm
            .strip_prefix(grant)
            .and_then(|r| r.strip_prefix('/'))
            .is_some()
}

fn has_symlinked_store_artifact(entries: &[crate::port_fs::DirEntry]) -> bool {
    entries.iter().any(|e| {
        e.kind == FileKind::Link
            && matches!(
                e.name.as_str(),
                "snapshot.zdb" | "snapshot.zdb.tmp" | "wal.zdb" | "wal.zdb.tmp"
            )
    })
}

fn ensure_grant_root_dir(
    grant: &str,
    pinned_write_roots: &[PathBuf],
) -> Result<(), StoreOpenCapError> {
    match fs::symlink_metadata(grant) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(StoreOpenCapError::PermissionDenied);
            }
            if !meta.is_dir() {
                return Err(StoreOpenCapError::Persist(PersistError::Io {
                    op: "open_grant_root".to_owned(),
                    path: grant.to_owned(),
                    detail: "granted store root is not a directory".to_owned(),
                }));
            }
            Ok(())
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            let target = resolve_write_target(grant, pinned_write_roots)
                .map_err(|_| StoreOpenCapError::PermissionDenied)?;
            match fs::create_dir(&target) {
                Ok(()) => Ok(()),
                Err(err) => Err(StoreOpenCapError::Persist(io_err(
                    "create_grant_root",
                    &target,
                    &err,
                ))),
            }
        }
        Err(e) => Err(StoreOpenCapError::Persist(io_err(
            "stat_grant_root",
            Path::new(grant),
            &e,
        ))),
    }
}

fn map_fs_open_err(err: FsError) -> StoreOpenCapError {
    match err {
        FsError::PermissionDenied { .. } => StoreOpenCapError::PermissionDenied,
        other => StoreOpenCapError::Persist(map_fs_persist_err("open_store_dir", "", &other)),
    }
}

fn map_fs_persist_err(op: &str, path: &str, err: &FsError) -> PersistError {
    PersistError::Io {
        op: op.to_owned(),
        path: path.to_owned(),
        detail: err.to_string(),
    }
}
