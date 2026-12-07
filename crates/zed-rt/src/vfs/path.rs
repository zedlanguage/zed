//! Fail-closed VFS path normalization, nested chain splitting (`!/`), and
//! confined host-directory canonicalization rejecting path traversal & symlink escapes.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};

use super::error::VfsError;

/// Normalizes a relative VFS path into canonical `/`-separated form.
///
/// Rejects NUL bytes, leading `/` or `\`, Windows drive prefixes (`C:`), and
/// any `..` traversal component. Empty or `.`-only paths normalize to `""`.
pub fn normalize_vfs_path(raw: &str) -> Result<String, VfsError> {
    if raw.as_bytes().contains(&0) {
        return Err(VfsError::UnsafePath {
            path: raw.to_owned(),
            reason: "path contains NUL byte".to_owned(),
        });
    }
    if raw.starts_with('/') || raw.starts_with('\\') {
        return Err(VfsError::UnsafePath {
            path: raw.to_owned(),
            reason: "absolute path is forbidden inside VFS container".to_owned(),
        });
    }
    let mut parts: Vec<&str> = Vec::new();
    for seg in raw.split(['/', '\\']) {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            return Err(VfsError::UnsafePath {
                path: raw.to_owned(),
                reason: "parent directory traversal `..` is forbidden".to_owned(),
            });
        }
        if parts.is_empty() && has_drive_prefix(seg) {
            return Err(VfsError::UnsafePath {
                path: raw.to_owned(),
                reason: "drive-prefixed path is forbidden".to_owned(),
            });
        }
        parts.push(seg);
    }
    Ok(parts.join("/"))
}

/// Normalizes a non-empty entry path inside a VFS container.
pub fn normalize_entry_path(raw: &str) -> Result<String, VfsError> {
    let norm = normalize_vfs_path(raw)?;
    if norm.is_empty() {
        return Err(VfsError::UnsafePath {
            path: raw.to_owned(),
            reason: "entry path cannot be empty".to_owned(),
        });
    }
    Ok(norm)
}

/// Splits a nested VFS path chain (`outer.zip!/inner.zip!/nested.tar!/data.txt`)
/// on `"!/"`, rejecting empty segments and NUL bytes.
pub fn split_vfs_chain(spec: &str) -> Result<Vec<&str>, VfsError> {
    if spec.is_empty() || spec.as_bytes().contains(&0) {
        return Err(VfsError::UnsafePath {
            path: spec.to_owned(),
            reason: "nested VFS path chain is empty or contains NUL".to_owned(),
        });
    }
    let segments: Vec<&str> = spec.split("!/").collect();
    for seg in &segments {
        if seg.is_empty() {
            return Err(VfsError::UnsafePath {
                path: spec.to_owned(),
                reason: "empty segment in `!/` VFS chain".to_owned(),
            });
        }
    }
    Ok(segments)
}

/// Resolves a normalized relative entry path strictly inside `root_canon`,
/// failing closed on any symlink escape outside `root_canon`.
pub fn resolve_host_path_confined(root_canon: &Path, rel: &str) -> Result<PathBuf, VfsError> {
    let norm = normalize_entry_path(rel)?;
    let candidate = root_canon.join(&norm);
    let canon = std::fs::canonicalize(&candidate).map_err(|err| {
        if err.kind() == std::io::ErrorKind::NotFound {
            VfsError::EntryNotFound { path: norm.clone() }
        } else {
            VfsError::from_io(err)
        }
    })?;
    if !canon.starts_with(root_canon) {
        return Err(VfsError::UnsafePath {
            path: rel.to_owned(),
            reason: "canonical path escapes mounted host directory root".to_owned(),
        });
    }
    Ok(canon)
}

fn has_drive_prefix(seg: &str) -> bool {
    let bs = seg.as_bytes();
    bs.len() >= 2 && bs[0].is_ascii_alphabetic() && bs[1] == b':'
}
