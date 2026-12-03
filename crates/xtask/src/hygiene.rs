//! Source-level interior-mutability and `Rc`/`Arc` guard for `xtask check-dag` (`RUST_STANDARDS.md §3`).
//!
//! Scans production `src/` files of non-runtime workspace crates in a single iterative
//! lexical pass (skipping comments, string/raw/byte/C/char literals, individual
//! `#[cfg(test)]`-annotated items, and test-only `*_tests.rs` / `tests.rs` modules)
//! and rejects forbidden hidden-state and ref-counted primitives (`thread_local!`,
//! `RefCell`, `Cell`, `UnsafeCell`, `OnceCell`, `LazyCell`, `LazyLock`, `Mutex`,
//! `RwLock`, `OnceLock`, `static mut`, `Rc<`, `Rc::`, `Arc<`, `Arc::`, `rc::Rc`, `sync::Arc`).

use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};

const RUNTIME_EXEMPT_CRATES: &[&str] = &["zed-rt", "zed-benchkit"];

/// Scans every non-exempt workspace member's `src/` tree and returns an error on the
/// first forbidden interior-mutability or thread-local construct in production code.
pub(crate) fn check_interior_mutability(members: &[(String, PathBuf)]) -> Result<()> {
    for (pkg, crate_dir) in members {
        if RUNTIME_EXEMPT_CRATES.contains(&pkg.as_str()) {
            continue;
        }
        let src_dir = crate_dir.join("src");
        if !src_dir.is_dir() {
            continue;
        }
        for path in collect_prod_rs_files(&src_dir)? {
            let text = std::fs::read_to_string(&path)
                .with_context(|| format!("failed to read {}", path.display()))?;
            if let Some((line, token)) = find_forbidden_interior_mutability(&text) {
                bail!(
                    "forbidden interior mutability or ref-counted pointer `{token}` in production crate `{pkg}` at {}:{}",
                    path.display(),
                    line
                );
            }
        }
    }
    Ok(())
}

fn collect_prod_rs_files(src_dir: &Path) -> Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    let mut stack = vec![src_dir.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let rd = std::fs::read_dir(&dir)
            .with_context(|| format!("failed to read directory {}", dir.display()))?;
        let mut entries: Vec<PathBuf> = rd
            .filter_map(|e| e.ok().map(|entry| entry.path()))
            .collect();
        entries.sort();
        for path in entries {
            if path.is_dir() {
                stack.push(path);
            } else if is_prod_rs_file(&path) {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

fn is_prod_rs_file(path: &Path) -> bool {
    if path.extension().and_then(|e| e.to_str()) != Some("rs") {
        return false;
    }
    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
    !(name == "tests.rs" || name.ends_with("_tests.rs"))
}

/// Scans Rust production source text (skipping only `#[cfg(test)]`-annotated items,
/// comments, and string/char literals) and returns `Some((1_based_line, token))` on
/// the first forbidden interior-mutability token.
pub(crate) fn find_forbidden_interior_mutability(src: &str) -> Option<(usize, &'static str)> {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = 1usize;

    while let Some(ch) = src[i..].chars().next() {
        if let Some((next, added)) = skip_non_code(src, i) {
            i = next;
            line += added;
            continue;
        }
        if bytes[i] == b'#' {
            if let Some((after_attr, attr_lines)) = match_cfg_test_attr(src, i) {
                let (next, item_lines) = skip_annotated_item(src, after_attr);
                i = next;
                line += attr_lines + item_lines;
            } else {
                i += 1;
            }
            continue;
        }
        if is_ident_start(ch) {
            let end = scan_ident_end(src, i + ch.len_utf8());
            if let Some(hit) = check_forbidden_ident(src, &src[i..end], end) {
                return Some((line, hit));
            }
            i = end;
        } else {
            i += ch.len_utf8();
        }
    }
    None
}

const FORBIDDEN_TYPES: &[&str] = &[
    "RefCell",
    "Cell",
    "UnsafeCell",
    "OnceCell",
    "LazyCell",
    "LazyLock",
    "Mutex",
    "RwLock",
    "OnceLock",
];

fn check_forbidden_ident(src: &str, ident: &str, after_ident: usize) -> Option<&'static str> {
    let bytes = src.as_bytes();
    let (look, _) = skip_ws_and_comments(bytes, after_ident);
    match ident {
        "thread_local" if bytes.get(look) == Some(&b'!') => Some("thread_local!"),
        "static" if consume_word(src, look, "mut").is_some() => Some("static mut"),
        "Rc" if is_rc_or_arc_use(bytes, look) => Some("Rc"),
        "Arc" if is_rc_or_arc_use(bytes, look) => Some("Arc"),
        "rc" if path_imports_ident(src, look, "Rc") => Some("std::rc::Rc"),
        "sync" if path_imports_ident(src, look, "Arc") => Some("std::sync::Arc"),
        _ => FORBIDDEN_TYPES.iter().copied().find(|&tok| tok == ident),
    }
}

fn is_rc_or_arc_use(bytes: &[u8], look: usize) -> bool {
    bytes.get(look) == Some(&b'<') || bytes.get(look..look + 2) == Some(b"::")
}

fn path_imports_ident(src: &str, look: usize, target: &str) -> bool {
    let bytes = src.as_bytes();
    if bytes.get(look..look + 2) != Some(b"::") {
        return false;
    }
    let (mut i, _) = skip_ws_and_comments(bytes, look + 2);
    if consume_word(src, i, target).is_some() {
        return true;
    }
    if bytes.get(i) != Some(&b'{') {
        return false;
    }
    i += 1;
    let mut depth = 1usize;
    while depth > 0 {
        let Some(ch) = src[i..].chars().next() else {
            break;
        };
        if let Some((next, _)) = skip_non_code(src, i) {
            i = next;
            continue;
        }
        if is_ident_start(ch) {
            let end = scan_ident_end(src, i + ch.len_utf8());
            if depth == 1 && &src[i..end] == target {
                return true;
            }
            i = end;
        } else {
            depth = match ch {
                '{' => depth + 1,
                '}' => depth - 1,
                _ => depth,
            };
            i += ch.len_utf8();
        }
    }
    false
}

fn skip_non_code(src: &str, i: usize) -> Option<(usize, usize)> {
    let bytes = src.as_bytes();
    match bytes[i] {
        b'\n' => Some((i + 1, 1)),
        b'/' if bytes.get(i + 1) == Some(&b'/') => Some((skip_line_comment(bytes, i + 2), 0)),
        b'/' if bytes.get(i + 1) == Some(&b'*') => Some(skip_block_comment(bytes, i + 2)),
        b'"' => Some(skip_quoted_string(bytes, i + 1)),
        b'r' if starts_raw_string(bytes, i) => Some(skip_raw_string(bytes, i)),
        b'b' | b'c' if bytes.get(i + 1) == Some(&b'r') && starts_raw_string(bytes, i + 1) => {
            Some(skip_raw_string(bytes, i + 1))
        }
        b'\'' => Some((skip_char_or_lifetime(src, i), 0)),
        _ => None,
    }
}

fn match_cfg_test_attr(src: &str, start: usize) -> Option<(usize, usize)> {
    let bytes = src.as_bytes();
    let mut lines = 0usize;
    let i = skip_ws_byte(bytes, start + 1, b'[', &mut lines)?;
    let i = skip_ws_word(src, i, "cfg", &mut lines)?;
    let i = skip_ws_byte(bytes, i, b'(', &mut lines)?;
    let i = skip_ws_word(src, i, "test", &mut lines)?;
    let i = skip_ws_byte(bytes, i, b')', &mut lines)?;
    let i = skip_ws_byte(bytes, i, b']', &mut lines)?;
    Some((i, lines))
}

fn skip_ws_byte(bytes: &[u8], i: usize, expected: u8, lines: &mut usize) -> Option<usize> {
    let (next, l) = skip_ws(bytes, i);
    *lines += l;
    (bytes.get(next) == Some(&expected)).then_some(next + 1)
}

fn skip_ws_word(src: &str, i: usize, word: &str, lines: &mut usize) -> Option<usize> {
    let (next, l) = skip_ws(src.as_bytes(), i);
    *lines += l;
    consume_word(src, next, word)
}

fn skip_annotated_item(src: &str, mut i: usize) -> (usize, usize) {
    let bytes = src.as_bytes();
    let mut lines = 0usize;
    loop {
        let (ws_end, l) = skip_ws_and_comments(bytes, i);
        i = ws_end;
        lines += l;
        if i >= bytes.len() {
            return (i, lines);
        }
        if bytes[i] == b'#' {
            let (after_hash, l) = skip_ws(bytes, i + 1);
            if bytes.get(after_hash) == Some(&b'[') {
                lines += l;
                let (next, added) = skip_bracket_group(src, after_hash);
                i = next;
                lines += added;
                continue;
            }
        }
        break;
    }
    let semi_only = starts_semi_terminated_item(src, i);
    let mut brace_depth = 0usize;
    let mut nest_depth = 0usize;
    while i < bytes.len() {
        if let Some((next, added)) = skip_non_code(src, i) {
            i = next;
            lines += added;
            continue;
        }
        match bytes[i] {
            b'(' | b'[' => nest_depth += 1,
            b')' | b']' => nest_depth = nest_depth.saturating_sub(1),
            b'{' => brace_depth += 1,
            b'}' if brace_depth > 0 => {
                brace_depth -= 1;
                if !semi_only && brace_depth == 0 && nest_depth == 0 {
                    return (i + 1, lines);
                }
            }
            b';' if brace_depth == 0 && nest_depth == 0 => return (i + 1, lines),
            _ => {}
        }
        i += 1;
    }
    (i, lines)
}

fn skip_bracket_group(src: &str, start: usize) -> (usize, usize) {
    let bytes = src.as_bytes();
    let mut i = start + 1;
    let mut depth = 1usize;
    let mut lines = 0usize;
    while i < bytes.len() && depth > 0 {
        if let Some((next, added)) = skip_non_code(src, i) {
            i = next;
            lines += added;
            continue;
        }
        match bytes[i] {
            b'[' => depth += 1,
            b']' => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    (i, lines)
}

fn starts_semi_terminated_item(src: &str, mut i: usize) -> bool {
    let bytes = src.as_bytes();
    if let Some(after_pub) = consume_word(src, i, "pub") {
        let (ws_end, _) = skip_ws(bytes, after_pub);
        i = if bytes.get(ws_end) == Some(&b'(') {
            let mut j = ws_end + 1;
            let mut d = 1usize;
            while j < bytes.len() && d > 0 {
                match bytes[j] {
                    b'(' => d += 1,
                    b')' => d -= 1,
                    _ => {}
                }
                j += 1;
            }
            skip_ws(bytes, j).0
        } else {
            ws_end
        };
    }
    if consume_word(src, i, "use").is_some()
        || consume_word(src, i, "static").is_some()
        || consume_word(src, i, "type").is_some()
    {
        return true;
    }
    if let Some(after_const) = consume_word(src, i, "const") {
        let (ws_end, _) = skip_ws(bytes, after_const);
        return consume_word(src, ws_end, "fn").is_none();
    }
    false
}

fn skip_ws(bytes: &[u8], mut i: usize) -> (usize, usize) {
    let mut lines = 0usize;
    while i < bytes.len() && matches!(bytes[i], b' ' | b'\t' | b'\r' | b'\n') {
        if bytes[i] == b'\n' {
            lines += 1;
        }
        i += 1;
    }
    (i, lines)
}

fn skip_ws_and_comments(bytes: &[u8], mut i: usize) -> (usize, usize) {
    let mut lines = 0usize;
    loop {
        let (ws_end, l) = skip_ws(bytes, i);
        i = ws_end;
        lines += l;
        if i < bytes.len() && bytes[i] == b'/' {
            if bytes.get(i + 1) == Some(&b'/') {
                i = skip_line_comment(bytes, i + 2);
                continue;
            }
            if bytes.get(i + 1) == Some(&b'*') {
                let (end, bl) = skip_block_comment(bytes, i + 2);
                i = end;
                lines += bl;
                continue;
            }
        }
        return (i, lines);
    }
}

fn consume_word(src: &str, i: usize, word: &str) -> Option<usize> {
    let end = i + word.len();
    if src.as_bytes().get(i..end) != Some(word.as_bytes()) {
        return None;
    }
    if src[end..].chars().next().is_some_and(is_ident_continue) {
        return None;
    }
    Some(end)
}

fn skip_line_comment(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && bytes[i] != b'\n' {
        i += 1;
    }
    i
}

fn skip_block_comment(bytes: &[u8], mut i: usize) -> (usize, usize) {
    let mut depth = 1usize;
    let mut lines = 0usize;
    while i < bytes.len() && depth > 0 {
        if bytes[i] == b'\n' {
            lines += 1;
            i += 1;
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            depth += 1;
            i += 2;
        } else if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    (i, lines)
}

fn skip_quoted_string(bytes: &[u8], mut i: usize) -> (usize, usize) {
    let mut lines = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => {
                if bytes.get(i + 1) == Some(&b'\n') {
                    lines += 1;
                }
                i = (i + 2).min(bytes.len());
            }
            b'"' => return (i + 1, lines),
            b'\n' => {
                lines += 1;
                i += 1;
            }
            _ => i += 1,
        }
    }
    (i, lines)
}

fn starts_raw_string(bytes: &[u8], i: usize) -> bool {
    let mut j = i + 1;
    while j < bytes.len() && bytes[j] == b'#' {
        j += 1;
    }
    bytes.get(j) == Some(&b'"')
}

fn skip_raw_string(bytes: &[u8], i: usize) -> (usize, usize) {
    let mut hashes = 0usize;
    let mut j = i + 1;
    while j < bytes.len() && bytes[j] == b'#' {
        hashes += 1;
        j += 1;
    }
    j += 1; // opening `"`
    let mut lines = 0usize;
    while j < bytes.len() {
        if bytes[j] == b'\n' {
            lines += 1;
            j += 1;
        } else if bytes[j] == b'"' {
            let mut k = j + 1;
            let mut matched = 0usize;
            while matched < hashes && k < bytes.len() && bytes[k] == b'#' {
                matched += 1;
                k += 1;
            }
            if matched == hashes {
                return (k, lines);
            }
            j += 1;
        } else {
            j += 1;
        }
    }
    (j, lines)
}

fn skip_char_or_lifetime(src: &str, i: usize) -> usize {
    let bytes = src.as_bytes();
    if bytes.get(i + 1) == Some(&b'\\') {
        let mut j = i + 3;
        while j < bytes.len() && bytes[j] != b'\'' && bytes[j] != b'\n' {
            j += 1;
        }
        return (j + 1).min(bytes.len());
    }
    if let Some(ch) = src[i + 1..].chars().next() {
        let after_ch = i + 1 + ch.len_utf8();
        if ch != '\'' && ch != '\n' && bytes.get(after_ch) == Some(&b'\'') {
            return after_ch + 1;
        }
        if is_ident_start(ch) {
            return scan_ident_end(src, after_ch);
        }
    }
    i + 1
}

fn scan_ident_end(src: &str, mut i: usize) -> usize {
    while let Some(c) = src[i..].chars().next() {
        if is_ident_continue(c) {
            i += c.len_utf8();
        } else {
            break;
        }
    }
    i
}

fn is_ident_start(ch: char) -> bool {
    ch.is_alphabetic() || ch == '_'
}

fn is_ident_continue(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_'
}
