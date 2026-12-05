//! Anti-TOCTOU sandboxed filesystem host (`fs::dir`, `DirEdit`, `#delete`,
//! bounded reads, and close-failure-checked durable writes) (`R5-01a/net-proc`).
//!
//! Aligns with `design/03-06 §§6.2–6.3`. Every traversal is pinned to startup
//! canonical grant roots (`port_cap::grants_contain_canonical`) and walks via
//! descriptor-relative `openat(..., O_NOFOLLOW | O_DIRECTORY)` so symlink-swap
//! escapes fail closed with [`FsError::PermissionDenied`].

mod types;
#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
mod unix_at;
#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
mod unix_dir;

use std::ffi::{CStr, CString};
use std::os::fd::{AsRawFd, OwnedFd};
use std::path::{Path, PathBuf};

use crate::port_cap::{
    PortCaps, grants_contain_canonical, normalize_port_path, pre_canonicalize_grants,
};
use crate::port_types::IoReason;

pub use types::{
    DirEdit, DirEntry, DurableCloseWrite, FileKind, FsError, validate_entry_name,
    write_and_close_durable,
};

#[derive(Clone, Debug)]
struct PinnedGrant {
    lexical: String,
    canonical: PathBuf,
}

/// Startup-pinned, anti-TOCTOU sandboxed filesystem host enforcing [`PortCaps`].
#[derive(Clone, Debug)]
pub struct SandboxedFs {
    caps: PortCaps,
    read_grants: Vec<PinnedGrant>,
    write_grants: Vec<PinnedGrant>,
    canon_read: Vec<PathBuf>,
    canon_write: Vec<PathBuf>,
}

impl SandboxedFs {
    /// Creates a sandboxed filesystem host pinning canonical grant roots at startup.
    #[must_use]
    pub fn new(caps: PortCaps) -> Self {
        let canon_read = pre_canonicalize_grants(&caps.read_paths);
        let canon_write = pre_canonicalize_grants(&caps.write_paths);
        let read_grants = build_pinned_grants(&caps.read_paths);
        let write_grants = build_pinned_grants(&caps.write_paths);
        Self {
            caps,
            read_grants,
            write_grants,
            canon_read,
            canon_write,
        }
    }

    /// Returns the active capability descriptor.
    #[must_use]
    pub const fn caps(&self) -> &PortCaps {
        &self.caps
    }

    /// Lists directory entries at `path` sorted in deterministic UTF-8 byte order,
    /// excluding `.` and `..` and never following symlinks (`fs::dir`, `design/03-06 §6.3`).
    pub fn list_dir(&self, path: &str) -> Result<Vec<DirEntry>, FsError> {
        self.list_dir_bounded(path, None)
    }

    /// Lists directory entries at `path` while enforcing an optional `max_entries` cap.
    pub fn list_dir_bounded(
        &self,
        path: &str,
        max_entries: Option<usize>,
    ) -> Result<Vec<DirEntry>, FsError> {
        let (norm, root, rel) = self.resolve_grant(path, false, "fs.dir")?;
        let dir_fd = walk_dirs(&root, &rel, &self.canon_read, "fs.dir", &norm)?;
        unix_dir::list_dir_fd(dir_fd, &norm, max_entries)
    }

    /// Applies a [`DirEdit`] (`#create`, `#createParents`, `#remove`, `#removeTree`)
    /// using anti-TOCTOU descriptor-relative operations (`design/03-06 §6.3`).
    pub fn apply_dir_edit(&self, path: &str, edit: DirEdit) -> Result<(), FsError> {
        let op = match edit {
            DirEdit::Create => "fs.dir.create",
            DirEdit::CreateParents => "fs.dir.createParents",
            DirEdit::Remove => "fs.dir.remove",
            DirEdit::RemoveTree => "fs.dir.removeTree",
        };
        let (norm, root, rel) = self.resolve_grant(path, true, op)?;
        let (leaf, parents) = split_leaf(&rel, op, &norm)?;
        match edit {
            DirEdit::CreateParents => {
                let mut cur_fd = open_verified_root(&root, &self.canon_write, op, &norm)?;
                for comp in &rel {
                    match unix_at::open_dir_at_cstr(cur_fd.as_raw_fd(), comp, op, &norm) {
                        Ok(next) => cur_fd = next,
                        Err(err) if err.is_not_found() => {
                            unix_at::mkdir_at_cstr(cur_fd.as_raw_fd(), comp, op, &norm)?;
                            cur_fd =
                                unix_at::open_dir_at_cstr(cur_fd.as_raw_fd(), comp, op, &norm)?;
                        }
                        Err(err) => return Err(err),
                    }
                }
                Ok(())
            }
            DirEdit::Create => {
                let parent_fd = walk_dirs(&root, parents, &self.canon_write, op, &norm)?;
                unix_at::mkdir_at_cstr(parent_fd.as_raw_fd(), leaf, op, &norm)
            }
            DirEdit::Remove => {
                let parent_fd = walk_dirs(&root, parents, &self.canon_write, op, &norm)?;
                remove_empty_dir_at(parent_fd.as_raw_fd(), leaf, op, &norm)
            }
            DirEdit::RemoveTree => {
                let parent_fd = walk_dirs(&root, parents, &self.canon_write, op, &norm)?;
                unix_dir::remove_tree_at_cstr(parent_fd.as_raw_fd(), leaf, &norm)
            }
        }
    }

    /// Reads file bytes strictly inside pinned read grants without following symlinks,
    /// rejecting files exceeding `max_bytes` before allocation.
    pub fn read_file_bounded(
        &self,
        path: &str,
        max_bytes: Option<usize>,
    ) -> Result<Vec<u8>, FsError> {
        let (norm, root, rel) = self.resolve_grant(path, false, "fs.read")?;
        let (leaf, parents) = split_leaf(&rel, "fs.read", &norm)?;
        let dir_fd = walk_dirs(&root, parents, &self.canon_read, "fs.read", &norm)?;
        let file_fd =
            unix_at::open_file_at_cstr(dir_fd.as_raw_fd(), leaf, false, "fs.read", &norm)?;
        unix_at::read_bounded_fd(file_fd, max_bytes, &norm)
    }

    /// Writes `bytes` durably without following symlinks (`openat(O_NOFOLLOW)` + `flush`
    /// + `fsync` + checked `close(2)`, plus optional parent-directory `fsync`).
    pub fn write_file_durable(
        &self,
        path: &str,
        bytes: &[u8],
        sync_parent: bool,
    ) -> Result<(), FsError> {
        let (norm, root, rel) = self.resolve_grant(path, true, "fs.write")?;
        let (leaf, parents) = split_leaf(&rel, "fs.write", &norm)?;
        let dir_fd = walk_dirs(&root, parents, &self.canon_write, "fs.write", &norm)?;
        let file_fd =
            unix_at::open_file_at_cstr(dir_fd.as_raw_fd(), leaf, true, "fs.write", &norm)?;
        unix_at::write_sync_close_fd(file_fd, bytes, &norm)?;
        if sync_parent {
            unix_at::fsync_checked(dir_fd.as_raw_fd(), "fs.write.syncParent", &norm)?;
        }
        Ok(())
    }

    /// Removes a regular file or symlink (`fs[path] <- #delete`) without following its target,
    /// returning `#notFound` if missing and `#notAFile` on a directory (`design/03-06 §6.3`).
    pub fn delete_file(&self, path: &str) -> Result<(), FsError> {
        let (norm, root, rel) = self.resolve_grant(path, true, "fs.delete")?;
        let (leaf, parents) = split_leaf(&rel, "fs.delete", &norm)?;
        let dir_fd = walk_dirs(&root, parents, &self.canon_write, "fs.delete", &norm)?;
        let st = unix_at::stat_no_follow_cstr(dir_fd.as_raw_fd(), leaf, "fs.delete", &norm)?;
        if st.kind == FileKind::Dir {
            return Err(FsError::Io {
                op: "fs.delete",
                path: norm,
                reason: IoReason::NotAFile,
                text: "cannot delete directory with file #delete".to_owned(),
            });
        }
        unix_at::unlink_at_cstr(dir_fd.as_raw_fd(), leaf, false, "fs.delete", &norm)
    }

    fn resolve_grant(
        &self,
        raw: &str,
        write: bool,
        op: &'static str,
    ) -> Result<(String, PathBuf, Vec<CString>), FsError> {
        if raw.is_empty() || raw.contains('\0') || raw.contains('\\') {
            return Err(FsError::bad_name(
                op,
                raw,
                "path must be non-empty and exclude NUL and backslash",
            ));
        }
        let norm = normalize_port_path(raw).map_err(|_| FsError::PermissionDenied {
            capability: op,
            target: raw.to_owned(),
        })?;
        let cap_ok = if write {
            self.caps.check_write_path(&norm).is_ok()
        } else {
            self.caps.check_read_path(&norm).is_ok()
        };
        let grants = if write {
            &self.write_grants
        } else {
            &self.read_grants
        };
        let matched = if cap_ok {
            match_pinned_grant(grants, &norm)
        } else {
            None
        };
        let Some((root, rel)) = matched else {
            return Err(FsError::PermissionDenied {
                capability: op,
                target: norm,
            });
        };
        let mut c_rel = Vec::with_capacity(rel.len());
        for comp in &rel {
            validate_entry_name(comp)?;
            if let Ok(cstr) = CString::new(comp.as_str()) {
                c_rel.push(cstr);
            }
        }
        Ok((norm, root, c_rel))
    }
}

fn remove_empty_dir_at(
    parent_fd: std::os::fd::RawFd,
    leaf: &CStr,
    op: &'static str,
    norm: &str,
) -> Result<(), FsError> {
    let st = unix_at::stat_no_follow_cstr(parent_fd, leaf, op, norm)?;
    if st.kind == FileKind::Link {
        return Err(FsError::PermissionDenied {
            capability: op,
            target: norm.to_owned(),
        });
    }
    if st.kind != FileKind::Dir {
        return Err(FsError::Io {
            op,
            path: norm.to_owned(),
            reason: IoReason::NotADirectory,
            text: "target is not a directory".to_owned(),
        });
    }
    unix_at::unlink_at_cstr(parent_fd, leaf, true, op, norm)
}

fn split_leaf<'a>(
    rel: &'a [CString],
    op: &'static str,
    norm: &str,
) -> Result<(&'a CStr, &'a [CString]), FsError> {
    let Some((leaf, parents)) = rel.split_last() else {
        return Err(FsError::PermissionDenied {
            capability: op,
            target: norm.to_owned(),
        });
    };
    Ok((leaf.as_c_str(), parents))
}

fn build_pinned_grants(raw_grants: &std::collections::BTreeSet<String>) -> Vec<PinnedGrant> {
    let mut out = Vec::new();
    for g in raw_grants {
        if let Ok(canon) = std::fs::canonicalize(g) {
            out.push(PinnedGrant {
                lexical: g.clone(),
                canonical: canon,
            });
        }
    }
    out.sort_by_key(|a| std::cmp::Reverse(a.lexical.len()));
    out
}

fn match_pinned_grant(grants: &[PinnedGrant], norm: &str) -> Option<(PathBuf, Vec<String>)> {
    for pg in grants {
        if let Some(rel) = strip_grant_prefix(norm, &pg.lexical) {
            return Some((pg.canonical.clone(), rel));
        }
    }
    None
}

fn strip_grant_prefix(norm: &str, grant: &str) -> Option<Vec<String>> {
    if norm == grant {
        return Some(Vec::new());
    }
    let rest = if grant == "/" {
        norm.strip_prefix('/')?
    } else if grant == "." {
        if norm.starts_with('/') {
            return None;
        }
        norm
    } else {
        norm.strip_prefix(grant)?.strip_prefix('/')?
    };
    let parts = rest
        .split('/')
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect();
    Some(parts)
}

fn open_verified_root(
    root: &Path,
    all_canons: &[PathBuf],
    op: &'static str,
    display: &str,
) -> Result<OwnedFd, FsError> {
    let fd = unix_at::open_dir_root(root, op, display)?;
    let proc_fd = format!("/proc/self/fd/{}", fd.as_raw_fd());
    let live_path = unix_at::map_fs_res(std::fs::read_link(&proc_fd), op, display)?;
    if !grants_contain_canonical(all_canons, &live_path) {
        return Err(FsError::PermissionDenied {
            capability: op,
            target: display.to_owned(),
        });
    }
    Ok(fd)
}

fn walk_dirs(
    root: &Path,
    comps: &[CString],
    all_canons: &[PathBuf],
    op: &'static str,
    display: &str,
) -> Result<OwnedFd, FsError> {
    let mut dir_fd = open_verified_root(root, all_canons, op, display)?;
    for comp in comps {
        dir_fd = unix_at::open_dir_at_cstr(dir_fd.as_raw_fd(), comp, op, display)?;
    }
    Ok(dir_fd)
}
