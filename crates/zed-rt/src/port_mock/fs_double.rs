//! Deterministic in-memory virtual filesystem test double (`R5-01a/test-doubles`,
//! `design/03-06 §§6.2–6.3`).
//!
//! Enforces [`PortCaps`] read/write prefix grants, sorted UTF-8 directory listings
//! excluding `.` and `..` without following symlinks, `#delete` rejecting directories
//! with `#notAFile` while unlinking symlinks without touching targets, and `#badName`
//! validation.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::port_cap::{PortCaps, PortError, normalize_port_path};
use crate::port_fs::{DirEdit, DirEntry, FileKind, FsError, validate_entry_name};
use crate::port_types::IoReason;

const MAX_SYMLINK_HOPS: usize = 8;

/// Virtual filesystem tree node stored inside [`MockFs`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MockFsNode {
    /// Regular file holding raw bytes.
    File(Vec<u8>),
    /// Directory node.
    Dir,
    /// Symbolic link targeting a normalized or relative path string.
    Symlink(String),
    /// Non-regular node (FIFO/socket/device stub classified as `#other`).
    Other,
}

impl MockFsNode {
    const fn file_kind(&self) -> FileKind {
        match self {
            Self::File(_) => FileKind::File,
            Self::Dir => FileKind::Dir,
            Self::Symlink(_) => FileKind::Link,
            Self::Other => FileKind::Other,
        }
    }
}

/// Deterministic in-memory virtual filesystem supporting files, directories, and symlinks.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MockFs {
    nodes: BTreeMap<String, MockFsNode>,
}

fn parent_path(norm: &str) -> Option<&str> {
    if norm == "/" || norm == "." {
        return None;
    }
    match norm.rfind('/') {
        Some(0) => Some("/"),
        Some(idx) => Some(&norm[..idx]),
        None => Some("."),
    }
}

fn leaf_name(norm: &str) -> &str {
    match norm.rfind('/') {
        Some(idx) => &norm[idx + 1..],
        None => norm,
    }
}

fn immediate_child_name<'a>(dir: &str, candidate: &'a str) -> Option<&'a str> {
    if candidate == dir {
        return None;
    }
    let rest = if dir == "/" {
        candidate.strip_prefix('/')?
    } else if dir == "." {
        if candidate.starts_with('/') {
            return None;
        }
        candidate
    } else {
        candidate.strip_prefix(dir)?.strip_prefix('/')?
    };
    if rest.is_empty() || rest.contains('/') {
        return None;
    }
    Some(rest)
}

fn is_descendant(dir: &str, candidate: &str) -> bool {
    candidate == dir
        || candidate
            .strip_prefix(dir)
            .is_some_and(|rest| rest.starts_with('/'))
}

fn map_path_err(op: &'static str, err: PortError) -> FsError {
    match err {
        PortError::PermissionDenied { capability, target } => {
            FsError::PermissionDenied { capability, target }
        }
        PortError::InvalidPath { path } => {
            FsError::bad_name(op, &path, "invalid normalized filesystem path")
        }
        other => FsError::bad_name(op, "", &other.to_string()),
    }
}

fn check_fs_path(
    caps: &PortCaps,
    path: &str,
    write: bool,
    op: &'static str,
) -> Result<String, FsError> {
    let res = if write {
        caps.check_write_path(path)
    } else {
        caps.check_read_path(path)
    };
    res.map_err(|err| map_path_err(op, err))
}

fn normalize_seed_path(path: &str) -> Result<String, FsError> {
    normalize_port_path(path).map_err(|err| map_path_err("fs.seed", err))
}

impl MockFs {
    /// Creates a virtual filesystem containing root directories `.` and `/`.
    #[must_use]
    pub fn new() -> Self {
        let mut nodes = BTreeMap::new();
        nodes.insert(".".to_owned(), MockFsNode::Dir);
        nodes.insert("/".to_owned(), MockFsNode::Dir);
        Self { nodes }
    }

    fn ensure_parents(&mut self, norm: &str, op: &'static str) -> Result<(), FsError> {
        let mut ancestors = Vec::new();
        let mut cur = parent_path(norm);
        while let Some(p) = cur {
            ancestors.push(p.to_owned());
            cur = parent_path(p);
        }
        ancestors.reverse();
        for anc in &ancestors {
            if let Some(node) = self.nodes.get(anc)
                && !matches!(node, MockFsNode::Dir)
            {
                return Err(FsError::Io {
                    op,
                    path: anc.clone(),
                    reason: IoReason::NotADirectory,
                    text: "ancestor component is not a directory".to_owned(),
                });
            }
        }
        for anc in ancestors {
            self.nodes.entry(anc).or_insert(MockFsNode::Dir);
        }
        Ok(())
    }

    /// Seeds a regular file at `path`, automatically creating missing parent directories.
    pub fn seed_file(&mut self, path: &str, bytes: &[u8]) -> Result<(), FsError> {
        let norm = normalize_seed_path(path)?;
        self.ensure_parents(&norm, "fs.seed")?;
        self.nodes.insert(norm, MockFsNode::File(bytes.to_vec()));
        Ok(())
    }

    /// Seeds a directory at `path`, creating missing parent directories as needed.
    pub fn seed_dir(&mut self, path: &str) -> Result<(), FsError> {
        let norm = normalize_seed_path(path)?;
        self.ensure_parents(&norm, "fs.seed")?;
        self.nodes.insert(norm, MockFsNode::Dir);
        Ok(())
    }

    /// Seeds a symbolic link at `path` pointing to `target` without validating target existence.
    pub fn seed_symlink(&mut self, path: &str, target: &str) -> Result<(), FsError> {
        let norm = normalize_seed_path(path)?;
        self.ensure_parents(&norm, "fs.seed")?;
        self.nodes
            .insert(norm, MockFsNode::Symlink(target.to_owned()));
        Ok(())
    }

    /// Seeds a non-regular entry (`#other`) at `path`.
    pub fn seed_other(&mut self, path: &str) -> Result<(), FsError> {
        let norm = normalize_seed_path(path)?;
        self.ensure_parents(&norm, "fs.seed")?;
        self.nodes.insert(norm, MockFsNode::Other);
        Ok(())
    }

    /// Returns stored bytes of regular file `path`, if present.
    #[must_use]
    pub fn file_bytes(&self, path: &str) -> Option<&[u8]> {
        let norm = normalize_port_path(path).ok()?;
        match self.nodes.get(&norm) {
            Some(MockFsNode::File(bytes)) => Some(bytes.as_slice()),
            _ => None,
        }
    }

    /// Returns `true` iff any node (file, dir, symlink, or other) exists at `path`.
    #[must_use]
    pub fn contains(&self, path: &str) -> bool {
        normalize_port_path(path)
            .ok()
            .is_some_and(|norm| self.nodes.contains_key(&norm))
    }

    fn resolve_read_target(&self, caps: &PortCaps, start: &str) -> Result<String, PortError> {
        let mut current = start.to_owned();
        for _ in 0..MAX_SYMLINK_HOPS {
            match self.nodes.get(&current) {
                Some(MockFsNode::Symlink(target)) => {
                    let resolved = if target.starts_with('/') {
                        target.clone()
                    } else {
                        match parent_path(&current) {
                            Some(".") | None => target.clone(),
                            Some("/") => format!("/{target}"),
                            Some(parent) => format!("{parent}/{target}"),
                        }
                    };
                    current = caps.check_read_path(&resolved)?;
                }
                _ => return Ok(current),
            }
        }
        Err(PortError::PermissionDenied {
            capability: "fs.read",
            target: start.to_owned(),
        })
    }

    /// Reads a regular file enforcing `caps.read_paths` and `max_bytes` before cloning.
    pub fn read_file(
        &self,
        caps: &PortCaps,
        path: &str,
        max_bytes: Option<usize>,
    ) -> Result<Vec<u8>, PortError> {
        let norm = caps.check_read_path(path)?;
        let resolved = self.resolve_read_target(caps, &norm)?;
        match self.nodes.get(&resolved) {
            Some(MockFsNode::File(bytes)) => {
                if let Some(limit) = max_bytes
                    && bytes.len() > limit
                {
                    return Err(PortError::BudgetExceeded {
                        bytes: bytes.len(),
                        limit,
                    });
                }
                Ok(bytes.clone())
            }
            Some(MockFsNode::Dir) => Err(PortError::Io {
                op: "fs.read",
                detail: format!("#notAFile: `{resolved}` is a directory"),
            }),
            Some(MockFsNode::Other | MockFsNode::Symlink(_)) => Err(PortError::Io {
                op: "fs.read",
                detail: format!("#unsupported: `{resolved}` is not a regular file"),
            }),
            None => Err(PortError::NotFound { path: resolved }),
        }
    }

    /// Writes a regular file enforcing `caps.write_paths` (never overwriting a directory).
    pub fn write_file(
        &mut self,
        caps: &PortCaps,
        path: &str,
        bytes: &[u8],
    ) -> Result<(), PortError> {
        let norm = caps.check_write_path(path)?;
        match self.nodes.get(&norm) {
            Some(MockFsNode::Dir) => {
                return Err(PortError::Io {
                    op: "fs.write",
                    detail: format!("#notAFile: `{norm}` is a directory"),
                });
            }
            Some(MockFsNode::Symlink(_)) => {
                return Err(PortError::PermissionDenied {
                    capability: "fs.write",
                    target: norm,
                });
            }
            Some(MockFsNode::Other) => {
                return Err(PortError::Io {
                    op: "fs.write",
                    detail: format!("#notAFile: `{norm}` is not a regular file"),
                });
            }
            _ => {}
        }
        self.ensure_parents(&norm, "fs.write")
            .map_err(|err| PortError::Io {
                op: "fs.write",
                detail: err.to_string(),
            })?;
        self.nodes.insert(norm, MockFsNode::File(bytes.to_vec()));
        Ok(())
    }

    /// Lists immediate directory entries in canonical sorted UTF-8 order, excluding `.`
    /// and `..` and never following symbolic links (`design/03-06 §6.3`).
    pub fn list_dir(&self, caps: &PortCaps, path: &str) -> Result<Vec<DirEntry>, FsError> {
        let norm = check_fs_path(caps, path, false, "fs.list_dir")?;
        match self.nodes.get(&norm) {
            Some(MockFsNode::Dir) => {}
            Some(_) => {
                return Err(FsError::Io {
                    op: "fs.list_dir",
                    path: norm,
                    reason: IoReason::NotADirectory,
                    text: "target is not a directory (symlinks are not followed)".to_owned(),
                });
            }
            None => {
                return Err(FsError::Io {
                    op: "fs.list_dir",
                    path: norm,
                    reason: IoReason::NotFound,
                    text: "directory not found".to_owned(),
                });
            }
        }
        let mut entries = Vec::new();
        for (candidate, node) in &self.nodes {
            if let Some(name) = immediate_child_name(&norm, candidate) {
                validate_entry_name(name)?;
                entries.push(DirEntry {
                    name: name.to_owned(),
                    kind: node.file_kind(),
                });
            }
        }
        entries.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(entries)
    }

    /// Applies a [`DirEdit`] (`#create`, `#createParents`, `#remove`, `#removeTree`)
    /// enforcing `caps.write_paths` without following symlinks.
    pub fn edit_dir(&mut self, caps: &PortCaps, path: &str, edit: DirEdit) -> Result<(), FsError> {
        let norm = check_fs_path(caps, path, true, "fs.dir_edit")?;
        validate_entry_name(leaf_name(&norm))?;
        match edit {
            DirEdit::Create => self.create_single_dir(&norm),
            DirEdit::CreateParents => self.create_dir_parents(&norm),
            DirEdit::Remove => self.remove_empty_dir(&norm),
            DirEdit::RemoveTree => self.remove_dir_tree(&norm),
        }
    }

    fn create_single_dir(&mut self, norm: &str) -> Result<(), FsError> {
        if self.nodes.contains_key(norm) {
            return Err(FsError::Io {
                op: "fs.create_dir",
                path: norm.to_owned(),
                reason: IoReason::Exists,
                text: "path already exists".to_owned(),
            });
        }
        if let Some(parent) = parent_path(norm) {
            match self.nodes.get(parent) {
                Some(MockFsNode::Dir) => {}
                Some(_) => {
                    return Err(FsError::Io {
                        op: "fs.create_dir",
                        path: parent.to_owned(),
                        reason: IoReason::NotADirectory,
                        text: "parent path is not a directory".to_owned(),
                    });
                }
                None => {
                    return Err(FsError::Io {
                        op: "fs.create_dir",
                        path: parent.to_owned(),
                        reason: IoReason::NotFound,
                        text: "parent directory does not exist".to_owned(),
                    });
                }
            }
        }
        self.nodes.insert(norm.to_owned(), MockFsNode::Dir);
        Ok(())
    }

    fn create_dir_parents(&mut self, norm: &str) -> Result<(), FsError> {
        if let Some(node) = self.nodes.get(norm) {
            return if matches!(node, MockFsNode::Dir) {
                Ok(())
            } else {
                Err(FsError::Io {
                    op: "fs.create_dir_all",
                    path: norm.to_owned(),
                    reason: IoReason::NotADirectory,
                    text: "existing entry is not a directory".to_owned(),
                })
            };
        }
        self.ensure_parents(norm, "fs.create_dir_all")?;
        self.nodes.insert(norm.to_owned(), MockFsNode::Dir);
        Ok(())
    }

    fn remove_empty_dir(&mut self, norm: &str) -> Result<(), FsError> {
        match self.nodes.get(norm) {
            Some(MockFsNode::Dir) => {}
            Some(_) => {
                return Err(FsError::Io {
                    op: "fs.remove_dir",
                    path: norm.to_owned(),
                    reason: IoReason::NotADirectory,
                    text: "target is not a directory".to_owned(),
                });
            }
            None => {
                return Err(FsError::Io {
                    op: "fs.remove_dir",
                    path: norm.to_owned(),
                    reason: IoReason::NotFound,
                    text: "directory does not exist".to_owned(),
                });
            }
        }
        let has_children = self
            .nodes
            .keys()
            .any(|k| immediate_child_name(norm, k).is_some());
        if has_children {
            return Err(FsError::Io {
                op: "fs.remove_dir",
                path: norm.to_owned(),
                reason: IoReason::Exists,
                text: "directory is not empty".to_owned(),
            });
        }
        self.nodes.remove(norm);
        Ok(())
    }

    fn remove_dir_tree(&mut self, norm: &str) -> Result<(), FsError> {
        match self.nodes.get(norm) {
            Some(MockFsNode::Dir) => {}
            Some(_) => {
                return Err(FsError::Io {
                    op: "fs.remove_tree",
                    path: norm.to_owned(),
                    reason: IoReason::NotADirectory,
                    text: "target is not a directory".to_owned(),
                });
            }
            None => {
                return Err(FsError::Io {
                    op: "fs.remove_tree",
                    path: norm.to_owned(),
                    reason: IoReason::NotFound,
                    text: "directory does not exist".to_owned(),
                });
            }
        }
        self.nodes.retain(|k, _| !is_descendant(norm, k));
        Ok(())
    }

    /// Deletes a regular file or unlinks a symlink without touching its target.
    /// Rejects directories with [`IoReason::NotAFile`] (`#notAFile`).
    pub fn delete_file(&mut self, caps: &PortCaps, path: &str) -> Result<(), FsError> {
        let norm = check_fs_path(caps, path, true, "fs.delete")?;
        match self.nodes.get(&norm) {
            Some(MockFsNode::Dir) => Err(FsError::Io {
                op: "fs.delete",
                path: norm,
                reason: IoReason::NotAFile,
                text: "cannot delete directory via file #delete".to_owned(),
            }),
            Some(_) => {
                self.nodes.remove(&norm);
                Ok(())
            }
            None => Err(FsError::Io {
                op: "fs.delete",
                path: norm,
                reason: IoReason::NotFound,
                text: "file does not exist".to_owned(),
            }),
        }
    }
}
