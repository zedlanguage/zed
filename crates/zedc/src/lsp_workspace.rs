//! Workspace root discovery and bounded sibling `.zed` file loading for `zedc lsp`.

#![forbid(unsafe_code)]

use std::collections::VecDeque;
use std::fs;
use std::path::{Path, PathBuf};

use zed_driver::LspWorkspaceSession;
use zed_hash::{FastHashMap, FastHashSet};

use crate::lsp_json::JsonVal;

/// Maximum directory nesting depth when scanning a workspace root for `.zed` files.
pub(crate) const WORKSPACE_MAX_DEPTH: usize = 4;

/// Maximum number of `.zed` files auto-loaded per workspace root scan.
pub(crate) const WORKSPACE_MAX_FILES: usize = 128;

/// Maximum individual `.zed` file size auto-loaded during workspace discovery (256 KiB).
pub(crate) const WORKSPACE_MAX_FILE_BYTES: u64 = 256 * 1024;

const MAX_MANIFEST_ASCENT: usize = 8;

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn percent_decode(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let (Some(hi), Some(lo)) = (hex_val(bytes[i + 1]), hex_val(bytes[i + 2]))
        {
            out.push((hi << 4) | lo);
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// Converts a `file://` URI into a local filesystem [`PathBuf`].
#[must_use]
pub(crate) fn file_uri_to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let raw = rest.strip_prefix("localhost").unwrap_or(rest);
    if raw.is_empty() {
        return None;
    }
    let decoded = percent_decode(raw);
    Some(PathBuf::from(decoded))
}

/// Converts a local filesystem [`Path`] into a canonical `file://` URI string.
#[must_use]
pub(crate) fn path_to_file_uri(path: &Path) -> String {
    let s = path.to_string_lossy();
    let mut out = String::with_capacity(s.len() + 8);
    out.push_str("file://");
    for ch in s.chars() {
        if ch == ' ' {
            out.push_str("%20");
        } else {
            out.push(ch);
        }
    }
    out
}

/// Extracts deduplicated workspace root directories from LSP `initialize` `params`
/// (`rootUri` and `workspaceFolders[].uri`).
#[must_use]
pub(crate) fn extract_workspace_roots(params: Option<&JsonVal>) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    let Some(p) = params else {
        return roots;
    };
    if let Some(uri) = p.get("rootUri").and_then(JsonVal::as_str)
        && let Some(path) = file_uri_to_path(uri)
    {
        roots.push(path);
    }
    if let Some(folders) = p.get("workspaceFolders").and_then(JsonVal::as_arr) {
        for folder in folders {
            if let Some(uri) = folder.get("uri").and_then(JsonVal::as_str)
                && let Some(path) = file_uri_to_path(uri)
                && !roots.contains(&path)
            {
                roots.push(path);
            }
        }
    }
    roots
}

/// Walks up at most 8 ancestors from `start_dir` to locate the nearest `zed.manifest`.
#[must_use]
pub(crate) fn find_manifest_root(start_dir: &Path) -> Option<PathBuf> {
    let mut cur = start_dir;
    for _ in 0..=MAX_MANIFEST_ASCENT {
        if cur.join("zed.manifest").is_file() {
            return Some(cur.to_path_buf());
        }
        cur = cur.parent()?;
    }
    None
}

/// Derives sibling scan roots (parent directory and nearest `zed.manifest` ancestor)
/// for an opened `file://` document URI.
#[must_use]
pub(crate) fn discover_roots_for_doc_uri(uri: &str) -> Vec<PathBuf> {
    let Some(path) = file_uri_to_path(uri) else {
        return Vec::new();
    };
    let Some(parent) = path.parent() else {
        return Vec::new();
    };
    if parent.parent().is_none() || !parent.is_dir() {
        return Vec::new();
    }
    let mut roots = vec![parent.to_path_buf()];
    if let Some(mroot) = find_manifest_root(parent)
        && !roots.contains(&mroot)
    {
        roots.push(mroot);
    }
    roots
}

fn should_skip_dir(name: &str) -> bool {
    name.starts_with('.') || matches!(name, "target" | "build" | "node_modules")
}

/// Deterministically collects `.zed` files under `root` within `(max_depth, max_files)` caps.
#[must_use]
pub(crate) fn collect_workspace_zed_files(
    root: &Path,
    max_depth: usize,
    max_files: usize,
) -> Vec<PathBuf> {
    let mut files = Vec::new();
    if !root.is_dir() || root.parent().is_none() || max_files == 0 {
        return files;
    }
    let mut queue = VecDeque::new();
    queue.push_back((root.to_path_buf(), 0usize));
    while let Some((dir, depth)) = queue.pop_front() {
        if files.len() >= max_files {
            break;
        }
        let Ok(rd) = fs::read_dir(&dir) else {
            continue;
        };
        let mut entries: Vec<PathBuf> = rd.filter_map(Result::ok).map(|e| e.path()).collect();
        entries.sort();
        for p in entries {
            if files.len() >= max_files {
                break;
            }
            if p.is_dir() {
                let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
                if depth < max_depth && !should_skip_dir(name) {
                    queue.push_back((p, depth + 1));
                }
            } else if p.extension().is_some_and(|e| e == "zed")
                && fs::metadata(&p).is_ok_and(|m| m.len() <= WORKSPACE_MAX_FILE_BYTES)
            {
                files.push(p);
            }
        }
    }
    files
}

/// Auto-loads `.zed` workspace files under each unseen root directory into `docs` and `session`
/// without overwriting already-open editor buffers.
pub(crate) fn load_workspace_roots(
    roots: &[PathBuf],
    scanned: &mut FastHashSet<PathBuf>,
    docs: &mut FastHashMap<String, String>,
    session: &mut LspWorkspaceSession,
) {
    for root in roots {
        if !root.is_dir() || !scanned.insert(root.clone()) {
            continue;
        }
        let files = collect_workspace_zed_files(root, WORKSPACE_MAX_DEPTH, WORKSPACE_MAX_FILES);
        for file_path in files {
            let uri = path_to_file_uri(&file_path);
            if docs.contains_key(&uri) {
                continue;
            }
            if let Ok(text) = fs::read_to_string(&file_path) {
                let _ = session.open_unit(&uri, &text, &[]);
                docs.insert(uri, text);
            }
        }
    }
}
