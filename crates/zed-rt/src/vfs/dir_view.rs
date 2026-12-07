//! Host directory VFS container view (`DirView`) with strictly iterative traversal,
//! symlink-escape confinement, and Perceus-RC [`TrackedFd`] file opens.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use super::container::{VfsMountContext, VfsMountedContainer};
use super::error::{AccessHint, CompressionCodec, VfsEntryKind, VfsEntryMeta, VfsError};
use super::fd_pool::TrackedFd;
use super::path::{normalize_entry_path, resolve_host_path_confined};
use super::slice::VfsSlice;

/// Read-only mounted view of a host OS directory tree.
#[derive(Debug)]
pub struct DirView {
    root_canon: PathBuf,
    entries: Vec<VfsEntryMeta>,
    by_path: BTreeMap<String, usize>,
}

impl DirView {
    /// Mounts an existing host directory, indexing all entries iteratively in
    /// sorted canonical order while rejecting symlink escapes outside `root`.
    pub fn open(root: &Path, max_entries: usize) -> Result<Self, VfsError> {
        let root_canon = fs::canonicalize(root).map_err(VfsError::from_io)?;
        if !root_canon.is_dir() {
            return Err(VfsError::NotAContainer {
                detail: format!("`{}` is not a directory", root.display()),
            });
        }
        let mut entries = Vec::new();
        let mut visited_dirs: BTreeSet<PathBuf> = BTreeSet::new();
        visited_dirs.insert(root_canon.clone());
        let mut stack: Vec<(PathBuf, String)> = vec![(root_canon.clone(), String::new())];
        while let Some((dir_path, rel_prefix)) = stack.pop() {
            let mut children: Vec<String> = Vec::new();
            let rd = fs::read_dir(&dir_path).map_err(VfsError::from_io)?;
            for item in rd {
                let dirent = item.map_err(VfsError::from_io)?;
                children.push(dirent.file_name().to_string_lossy().into_owned());
            }
            children.sort();

            for name in children {
                let rel = if rel_prefix.is_empty() {
                    name
                } else {
                    format!("{rel_prefix}/{name}")
                };
                let canon = resolve_host_path_confined(&root_canon, &rel)?;
                let meta = fs::metadata(&canon).map_err(VfsError::from_io)?;
                if entries.len() >= max_entries {
                    return Err(VfsError::BudgetExceeded {
                        kind: "max_entries_per_container",
                        limit: max_entries as u64,
                        attempted: (entries.len() + 1) as u64,
                    });
                }
                if meta.is_dir() {
                    if !visited_dirs.insert(canon.clone()) {
                        return Err(VfsError::UnsafePath {
                            path: rel,
                            reason: "directory symlink cycle detected inside mounted root"
                                .to_owned(),
                        });
                    }
                    entries.push(VfsEntryMeta {
                        path: rel.clone(),
                        kind: VfsEntryKind::Directory,
                        uncompressed_size: 0,
                        compressed_size: 0,
                        compression: CompressionCodec::Stored,
                        crc32: None,
                        is_zero_copy_eligible: false,
                    });
                    stack.push((canon, rel));
                } else if meta.is_file() {
                    let size = meta.len();
                    entries.push(VfsEntryMeta {
                        path: rel,
                        kind: VfsEntryKind::File,
                        uncompressed_size: size,
                        compressed_size: size,
                        compression: CompressionCodec::Stored,
                        crc32: None,
                        is_zero_copy_eligible: true,
                    });
                }
            }
        }
        entries.sort_by(|a, b| a.path.cmp(&b.path));
        let mut by_path = BTreeMap::new();
        for (idx, e) in entries.iter().enumerate() {
            by_path.insert(e.path.clone(), idx);
        }
        Ok(Self {
            root_canon,
            entries,
            by_path,
        })
    }
}

impl VfsMountedContainer for DirView {
    fn format_name(&self) -> &'static str {
        "dir"
    }

    fn list_entries(&self) -> &[VfsEntryMeta] {
        &self.entries
    }

    fn open_entry(
        &self,
        path: &str,
        _hint: AccessHint,
        ctx: &VfsMountContext,
    ) -> Result<VfsSlice, VfsError> {
        let norm = normalize_entry_path(path)?;
        let Some(&idx) = self.by_path.get(&norm) else {
            // Re-run confined path validation so symlink escapes / traversal surface UnsafePath cleanly.
            let _ = resolve_host_path_confined(&self.root_canon, path)?;
            return Err(VfsError::EntryNotFound { path: norm });
        };
        if self.entries[idx].kind != VfsEntryKind::File {
            return Err(VfsError::NotAFile { path: norm });
        }
        let canon = resolve_host_path_confined(&self.root_canon, &norm)?;
        let fd = TrackedFd::open(&canon, &ctx.tracker, ctx.allowance.config().max_open_fds)?;
        ctx.tracker.record_zero_copy_slice();
        Ok(VfsSlice::from_file(fd))
    }
}
