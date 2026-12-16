//! Scoped workspace root discovery, symlink-safe path containment, and on-demand
//! transitive import resolution for `zedc lsp`.

#![forbid(unsafe_code)]

use std::collections::VecDeque;
use std::fs;
use std::path::{Component, Path, PathBuf};

use zed_hash::{FastHashMap, FastHashSet};
use zed_syntax::reflow_comment_at_cursor;

use crate::lsp_json::{
    JsonVal, line_span_at, lsp_pos_to_byte_offset, scalar_col_to_utf16_col, utf16_col_to_scalar_col,
};

/// Maximum number of transitive imported `.zed` files resolved per opened document.
pub(crate) const WORKSPACE_MAX_FILES: usize = 128;

/// Maximum individual `.zed` file size auto-loaded during import resolution (256 KiB).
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

pub(crate) use crate::lsp_framing::{read_bounded_line, read_bounded_utf8_file, read_lsp_frame};

/// Converts a local `file://` URI into a filesystem [`PathBuf`], rejecting remote
/// host authorities and NUL bytes.
#[must_use]
pub(crate) fn file_uri_to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let raw = rest.strip_prefix("localhost").unwrap_or(rest);
    if !raw.starts_with('/') {
        return None;
    }
    let decoded = percent_decode(raw);
    if decoded.contains('\0') {
        return None;
    }
    Some(PathBuf::from(decoded))
}

/// Converts a local filesystem [`Path`] into a canonical `file://` URI string.
#[must_use]
pub(crate) fn path_to_file_uri(path: &Path) -> String {
    let s = path.to_string_lossy();
    let mut out = String::with_capacity(s.len() + 8);
    out.push_str("file://");
    for ch in s.chars() {
        match ch {
            ' ' => out.push_str("%20"),
            '#' => out.push_str("%23"),
            '%' => out.push_str("%25"),
            c => out.push(c),
        }
    }
    out
}

/// Extracts deduplicated workspace root directories from LSP `initialize` `params`
/// (`rootUri` and `workspaceFolders[].uri`).
#[must_use]
pub(crate) fn extract_workspace_roots(params: Option<&JsonVal>) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    let mut seen = FastHashSet::default();
    let Some(p) = params else {
        return roots;
    };
    if let Some(uri) = p.get("rootUri").and_then(JsonVal::as_str)
        && let Some(path) = file_uri_to_path(uri)
        && seen.insert(path.clone())
    {
        roots.push(path);
    }
    if let Some(folders) = p.get("workspaceFolders").and_then(JsonVal::as_arr) {
        for folder in folders {
            if let Some(uri) = folder.get("uri").and_then(JsonVal::as_str)
                && let Some(path) = file_uri_to_path(uri)
                && seen.insert(path.clone())
            {
                roots.push(path);
            }
        }
    }
    roots
}

/// Walks up at most 8 ancestors from `start_dir` (stopping before filesystem root)
/// to locate the nearest enclosing `zed.manifest` directory.
#[must_use]
pub(crate) fn find_manifest_root(start_dir: &Path) -> Option<PathBuf> {
    let mut cur = start_dir;
    for _ in 0..=MAX_MANIFEST_ASCENT {
        cur.parent()?;
        if cur.join("zed.manifest").is_file() {
            return Some(cur.to_path_buf());
        }
        cur = cur.parent()?;
    }
    None
}

/// Returns the single nearest enclosing `zed.manifest` root for `doc_path`, or its
/// immediate parent directory if no manifest is found (never returning filesystem root `/`).
#[must_use]
pub(crate) fn discover_scope_root_for_path(doc_path: &Path) -> Option<PathBuf> {
    let parent = doc_path.parent()?;
    if parent.parent().is_none() || !parent.is_dir() {
        return None;
    }
    Some(find_manifest_root(parent).unwrap_or_else(|| parent.to_path_buf()))
}

/// Returns `true` when directory `name` must never be traversed during cold-open discovery.
#[must_use]
pub(crate) fn should_skip_dir(name: &str) -> bool {
    name.starts_with('.')
        || matches!(
            name,
            "target" | "build" | "node_modules" | "tests" | "corpus"
        )
}

fn has_skipped_relative_dir(rel: &Path) -> bool {
    let Some(parent) = rel.parent() else {
        return false;
    };
    for comp in parent.components() {
        if let Component::Normal(os) = comp
            && os.to_str().is_some_and(should_skip_dir)
        {
            return true;
        }
    }
    false
}

/// Canonicalizes `candidate` and verifies it is a regular file contained within at least
/// one canonicalized directory in `allowed_roots` without traversing skipped directories.
/// Rejects symlinks or `..` paths escaping outside `allowed_roots`.
#[must_use]
pub(crate) fn is_path_within_allowed_roots(
    candidate: &Path,
    allowed_roots: &[PathBuf],
) -> Option<PathBuf> {
    let canon = fs::canonicalize(candidate).ok()?;
    if !canon.is_file() {
        return None;
    }
    for root in allowed_roots {
        if let Ok(rel) = canon.strip_prefix(root)
            && !has_skipped_relative_dir(rel)
        {
            return Some(canon);
        }
    }
    None
}

fn is_mod_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Extracts deduplicated slash-joined relative module paths (e.g. `"sub/ops"`) from
/// top-level `import` declarations in `source` in `O(source.len())` time.
#[must_use]
pub(crate) fn extract_import_module_paths(source: &str) -> Vec<String> {
    let (mut out, mut seen) = (Vec::new(), FastHashSet::default());
    for raw_line in source.lines() {
        let Some(rest) = raw_line.trim_start().strip_prefix("import ") else {
            continue;
        };
        let rest = rest.trim_start();
        let bytes = rest.as_bytes();
        let mut end = 0usize;
        while end < bytes.len() && (is_mod_ident_byte(bytes[end]) || bytes[end] == b'.') {
            end += 1;
        }
        let raw_mod = rest[..end].trim_end_matches('.');
        if raw_mod.is_empty() || raw_mod.contains("..") {
            continue;
        }
        let rel = raw_mod.replace('.', "/");
        if seen.insert(rel.clone()) {
            out.push(rel);
        }
    }
    out
}

fn build_allowed_roots(scope_root: &Path, workspace_roots: &[PathBuf]) -> Vec<PathBuf> {
    let mut allowed = Vec::new();
    let canon_scope = fs::canonicalize(scope_root).unwrap_or_else(|_| scope_root.to_path_buf());
    allowed.push(canon_scope.clone());
    let mut canon_ws = Vec::new();
    for wr in workspace_roots {
        if wr.is_dir()
            && wr.parent().is_some()
            && let Ok(c) = fs::canonicalize(wr)
        {
            if !allowed.contains(&c) {
                allowed.push(c.clone());
            }
            canon_ws.push(c);
        }
    }
    if let Some(parent) = canon_scope.parent()
        && parent.parent().is_some()
        && canon_ws.iter().any(|w| parent.starts_with(w))
    {
        let p = parent.to_path_buf();
        if !allowed.contains(&p) {
            allowed.push(p);
        }
    }
    allowed
}

fn resolve_import_candidate(
    mod_rel: &str,
    cur_dir: &Path,
    scope_root: &Path,
    allowed_roots: &[PathBuf],
) -> Option<PathBuf> {
    let file_rel = format!("{mod_rel}.zed");
    let mut search_dirs = vec![cur_dir.to_path_buf()];
    if scope_root != cur_dir {
        search_dirs.push(scope_root.to_path_buf());
    }
    for root in allowed_roots {
        if !search_dirs.contains(root) {
            search_dirs.push(root.clone());
        }
    }
    for dir in search_dirs {
        let cand = dir.join(&file_rel);
        if let Some(canon) = is_path_within_allowed_roots(&cand, allowed_roots)
            && fs::metadata(&canon).is_ok_and(|m| m.len() <= WORKSPACE_MAX_FILE_BYTES)
        {
            return Some(canon);
        }
    }
    None
}

/// Resolves the transitive `import` closure of `uri` scoped to its nearest enclosing
/// `zed.manifest` (or parent directory), populating `docs` without overwriting open
/// editor buffers and returning discovered dependency `file://` URIs.
pub(crate) fn load_scoped_imports_for_doc(
    uri: &str,
    source: &str,
    workspace_roots: &[PathBuf],
    docs: &mut FastHashMap<String, String>,
) -> Vec<String> {
    let Some(doc_path) = file_uri_to_path(uri) else {
        return Vec::new();
    };
    let Some(scope_root) = discover_scope_root_for_path(&doc_path) else {
        return Vec::new();
    };
    let allowed_roots = build_allowed_roots(&scope_root, workspace_roots);
    let canon_doc = fs::canonicalize(&doc_path).unwrap_or(doc_path);
    let mut visited = FastHashSet::default();
    visited.insert(canon_doc.clone());
    let mut dep_uris = Vec::new();
    let mut queue = VecDeque::new();
    queue.push_back((canon_doc, source.to_owned()));

    while let Some((cur_path, cur_src)) = queue.pop_front() {
        if dep_uris.len() >= WORKSPACE_MAX_FILES {
            break;
        }
        let Some(cur_dir) = cur_path.parent() else {
            continue;
        };
        for mod_rel in extract_import_module_paths(&cur_src) {
            if dep_uris.len() >= WORKSPACE_MAX_FILES {
                break;
            }
            let Some(canon) =
                resolve_import_candidate(&mod_rel, cur_dir, &scope_root, &allowed_roots)
            else {
                continue;
            };
            if !visited.insert(canon.clone()) {
                continue;
            }
            let dep_uri = path_to_file_uri(&canon);
            let dep_src = if let Some(existing) = docs.get(&dep_uri) {
                existing.clone()
            } else if let Ok(text) = read_bounded_utf8_file(&canon, WORKSPACE_MAX_FILE_BYTES) {
                docs.insert(dep_uri.clone(), text.clone());
                text
            } else {
                continue;
            };
            dep_uris.push(dep_uri);
            queue.push_back((canon, dep_src));
        }
    }
    dep_uris
}

/// Lazily loads an unopened `file://` document inside `workspace_roots` (plus its scoped
/// transitive imports) when a semantic request arrives before `textDocument/didOpen`.
pub(crate) fn load_doc_on_demand(
    uri: &str,
    workspace_roots: &[PathBuf],
    docs: &mut FastHashMap<String, String>,
) -> Option<Vec<String>> {
    if docs.contains_key(uri) {
        return None;
    }
    let path = file_uri_to_path(uri)?;
    let allowed: Vec<PathBuf> = workspace_roots
        .iter()
        .filter(|r| r.is_dir() && r.parent().is_some())
        .filter_map(|r| fs::canonicalize(r).ok())
        .collect();
    let canon = is_path_within_allowed_roots(&path, &allowed)?;
    let text = read_bounded_utf8_file(&canon, WORKSPACE_MAX_FILE_BYTES).ok()?;
    docs.insert(uri.to_owned(), text.clone());
    Some(load_scoped_imports_for_doc(
        uri,
        &text,
        workspace_roots,
        docs,
    ))
}

/// Computed LSP `TextEdit` and post-reflow UTF-16 cursor position.
pub(crate) struct LspReflowResult {
    pub(crate) start_line: usize,
    pub(crate) end_line: usize,
    pub(crate) end_utf16_char: usize,
    pub(crate) new_text: String,
    pub(crate) cursor_line: usize,
    pub(crate) cursor_utf16_char: usize,
}

/// Extracts the identifier token at an LSP UTF-16 position.
pub(crate) fn ident_at_lsp_pos(src: &str, line: usize, utf16_ch: usize) -> Option<&str> {
    let bytes = src.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let mut pos = lsp_pos_to_byte_offset(src, line, utf16_ch).min(bytes.len());
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    if pos == bytes.len() || !is_id(bytes[pos]) {
        if pos > 0 && is_id(bytes[pos - 1]) {
            pos -= 1;
        } else {
            return None;
        }
    }
    let mut start = pos;
    while start > 0 && is_id(bytes[start - 1]) {
        start -= 1;
    }
    let mut end = pos + 1;
    while end < bytes.len() && is_id(bytes[end]) {
        end += 1;
    }
    src.get(start..end)
}

/// Computes an LSP UTF-16 `TextEdit` and cursor position for a live comment
/// reflow in `O(bytes up to paragraph end)` time (zero allocation on non-comments).
#[must_use]
pub(crate) fn reflow_comment_for_lsp(
    source: &str,
    cursor_line: usize,
    cursor_utf16_char: usize,
    max_width: usize,
) -> Option<LspReflowResult> {
    let cur_span = line_span_at(source, cursor_line)?;
    let scalar_col = utf16_col_to_scalar_col(cur_span.text, cursor_utf16_char);
    let edit = reflow_comment_at_cursor(source, cursor_line, scalar_col, max_width)?;
    let last_line_idx = edit.end_line_exclusive.saturating_sub(1);
    let last_span = line_span_at(source, last_line_idx)?;
    let is_crlf = last_span.is_crlf
        || cur_span.is_crlf
        || (edit.start_line < last_line_idx
            && line_span_at(source, edit.start_line).is_some_and(|s| s.is_crlf));
    let eol = if is_crlf { "\r\n" } else { "\n" };

    // Preserve a trailing space when the user just pressed Spacebar at paragraph end.
    let trimmed_cur_scalars = cur_span.text.trim_end_matches([' ', '\t']).chars().count();
    let emitted_lines = edit.replacement.bytes().filter(|&b| b == b'\n').count() + 1;
    let last_emitted_line = edit.start_line + emitted_lines - 1;
    let last_emitted_cols = edit
        .replacement
        .rsplit('\n')
        .next()
        .map_or(0, |l| l.chars().count());
    let mut replacement = edit.replacement;
    let mut new_cursor_col = edit.new_cursor_col;
    if cursor_line == last_line_idx
        && scalar_col > trimmed_cur_scalars
        && edit.new_cursor_line == last_emitted_line
        && new_cursor_col == last_emitted_cols
    {
        replacement.push(' ');
        new_cursor_col += 1;
    }

    let mut new_text = if is_crlf {
        replacement.replace('\n', "\r\n")
    } else {
        replacement
    };
    let (end_line, end_utf16_char) = if last_span.has_newline {
        new_text.push_str(eol);
        (edit.end_line_exclusive, 0)
    } else {
        (last_line_idx, last_span.text.encode_utf16().count())
    };
    let orig_start = lsp_pos_to_byte_offset(source, edit.start_line, 0);
    let orig_end = lsp_pos_to_byte_offset(source, end_line, end_utf16_char);
    if source.get(orig_start..orig_end) == Some(new_text.as_str()) {
        return None;
    }

    let rel_cursor_line = edit.new_cursor_line.saturating_sub(edit.start_line);
    let cursor_line_str = line_span_at(&new_text, rel_cursor_line).map_or("", |s| s.text);
    let cursor_utf16_char = scalar_col_to_utf16_col(cursor_line_str, new_cursor_col);

    Some(LspReflowResult {
        start_line: edit.start_line,
        end_line,
        end_utf16_char,
        new_text,
        cursor_line: edit.new_cursor_line,
        cursor_utf16_char,
    })
}

/// Flushes edited dirty document buffers into `session`, refreshes newly added `import`
/// closures, and rebuilds `req_uri`'s cross-file overlay if any sibling buffer changed.
pub(crate) fn flush_dirty_docs_into_session(
    req_uri: Option<&str>,
    dirty_uris: &mut FastHashSet<String>,
    workspace_roots: &[PathBuf],
    docs: &mut FastHashMap<String, String>,
    doc_imports: &mut FastHashMap<String, Vec<String>>,
    session: &mut zed_driver::LspWorkspaceSession,
) {
    if dirty_uris.is_empty() {
        return;
    }
    let dirty: Vec<String> = dirty_uris.drain().collect();
    let mut sibling_changed = false;
    for d_uri in dirty {
        if let Some(d_src) = docs.get(&d_uri).cloned() {
            if d_src.contains("import ") {
                let deps = load_scoped_imports_for_doc(&d_uri, &d_src, workspace_roots, docs);
                doc_imports.insert(d_uri.clone(), deps);
            }
            let _ = session.apply_unit_edit(&d_uri, &d_src);
            if req_uri.is_some_and(|r| r != d_uri) {
                sibling_changed = true;
            }
        }
    }
    if sibling_changed && let Some(r_uri) = req_uri {
        let _ = session.refresh_unit_overlay(r_uri);
    }
}
