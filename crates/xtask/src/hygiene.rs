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
    let (mut out, mut stack) = (Vec::new(), vec![src_dir.to_path_buf()]);
    while let Some(dir) = stack.pop() {
        let rd = std::fs::read_dir(&dir).context("failed to read source directory")?;
        let mut entries = Vec::new();
        for entry in rd {
            let entry = entry.context("failed to read directory entry")?;
            let ft = entry
                .file_type()
                .context("failed to stat directory entry")?;
            entries.push((entry.path(), ft.is_dir(), ft.is_file()));
        }
        entries.sort();
        for (path, is_dir, is_file) in entries {
            if is_dir {
                stack.push(path);
            } else if is_file && is_prod_rs_file(&path) {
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
    let (bytes, mut i, mut line) = (src.as_bytes(), 0usize, 1usize);
    while let Some(ch) = src[i..].chars().next() {
        if let Some((next, added)) = skip_non_code(src, i) {
            (i, line) = (next, line + added);
        } else if bytes[i] == b'#' {
            if let Some((after_attr, attr_lines)) = match_cfg_test_attr(src, i) {
                let (next, item_lines) = skip_annotated_item(src, after_attr);
                (i, line) = (next, line + attr_lines + item_lines);
            } else {
                i += 1;
            }
        } else if is_ident_start(ch) {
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
    let (look, _) = skip_ws_and_comments(src, after_ident);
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

fn strip_raw_ident_prefix(src: &str, i: usize) -> usize {
    if src.as_bytes().get(i..i + 2) == Some(b"r#")
        && src[i + 2..].chars().next().is_some_and(is_ident_start)
    {
        i + 2
    } else {
        i
    }
}

fn path_imports_ident(src: &str, look: usize, target: &str) -> bool {
    let bytes = src.as_bytes();
    if bytes.get(look..look + 2) != Some(b"::") {
        return false;
    }
    let (mut i, _) = skip_ws_and_comments(src, look + 2);
    if consume_word(src, strip_raw_ident_prefix(src, i), target).is_some() {
        return true;
    }
    if bytes.get(i) != Some(&b'{') {
        return false;
    }
    i += 1;
    let mut depth = 1usize;
    while depth > 0
        && let Some(ch) = src[i..].chars().next()
    {
        if let Some((next, _)) = skip_non_code(src, i) {
            i = next;
        } else if is_ident_start(ch) {
            let start = strip_raw_ident_prefix(src, i);
            let end = scan_ident_end(src, start);
            if depth == 1 && &src[start..end] == target {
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
    let mut lines = 0usize;
    let i = skip_ws_byte(src, start + 1, b'[', &mut lines)?;
    let i = skip_ws_word(src, i, "cfg", &mut lines)?;
    let i = skip_ws_byte(src, i, b'(', &mut lines)?;
    let i = skip_ws_word(src, i, "test", &mut lines)?;
    let i = skip_ws_byte(src, i, b')', &mut lines)?;
    let i = skip_ws_byte(src, i, b']', &mut lines)?;
    Some((i, lines))
}

fn skip_ws_byte(src: &str, i: usize, expected: u8, lines: &mut usize) -> Option<usize> {
    let (next, l) = skip_ws(src, i);
    *lines += l;
    (src.as_bytes().get(next) == Some(&expected)).then_some(next + 1)
}

fn skip_ws_word(src: &str, i: usize, word: &str, lines: &mut usize) -> Option<usize> {
    let (next, l) = skip_ws(src, i);
    *lines += l;
    consume_word(src, next, word)
}

fn skip_annotated_item(src: &str, mut i: usize) -> (usize, usize) {
    let (bytes, mut lines) = (src.as_bytes(), 0usize);
    loop {
        let (ws_end, l) = skip_ws_and_comments(src, i);
        (i, lines) = (ws_end, lines + l);
        if i >= bytes.len() {
            return (i, lines);
        }
        if bytes[i] == b'#' {
            let (after_hash, l) = skip_ws(src, i + 1);
            if bytes.get(after_hash) == Some(&b'[') {
                let (next, added) = skip_bracket_group(src, after_hash);
                (i, lines) = (next, lines + l + added);
                continue;
            }
        }
        break;
    }
    let (semi_only, mut brace_depth, mut nest_depth) =
        (starts_semi_terminated_item(src, i), 0usize, 0usize);
    while i < bytes.len() {
        if let Some((next, added)) = skip_non_code(src, i) {
            (i, lines) = (next, lines + added);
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
    let (bytes, mut i, mut depth, mut lines) = (src.as_bytes(), start + 1, 1usize, 0usize);
    while i < bytes.len() && depth > 0 {
        if let Some((next, added)) = skip_non_code(src, i) {
            (i, lines) = (next, lines + added);
            continue;
        }
        depth = match bytes[i] {
            b'[' => depth + 1,
            b']' => depth - 1,
            _ => depth,
        };
        i += 1;
    }
    (i, lines)
}

fn starts_semi_terminated_item(src: &str, mut i: usize) -> bool {
    let bytes = src.as_bytes();
    if let Some(after_pub) = consume_word(src, i, "pub") {
        let (ws_end, _) = skip_ws(src, after_pub);
        if bytes.get(ws_end) == Some(&b'(') {
            let (mut j, mut d) = (ws_end + 1, 1usize);
            while j < bytes.len() && d > 0 {
                d = match bytes[j] {
                    b'(' => d + 1,
                    b')' => d - 1,
                    _ => d,
                };
                j += 1;
            }
            i = skip_ws(src, j).0;
        } else {
            i = ws_end;
        }
    }
    ["use", "static", "type"]
        .iter()
        .any(|w| consume_word(src, i, w).is_some())
        || consume_word(src, i, "const")
            .is_some_and(|after| consume_word(src, skip_ws(src, after).0, "fn").is_none())
}

/// Rust lexical `Pattern_White_Space` (Reference §3.1).
const PATTERN_WS: &[char] = &[
    '\u{0009}', '\u{000A}', '\u{000B}', '\u{000C}', '\u{000D}', '\u{0020}', '\u{0085}', '\u{200E}',
    '\u{200F}', '\u{2028}', '\u{2029}',
];

fn skip_ws(src: &str, mut i: usize) -> (usize, usize) {
    let mut lines = 0usize;
    while let Some(ch) = src[i..].chars().next() {
        if !PATTERN_WS.contains(&ch) {
            break;
        }
        lines += usize::from(ch == '\n');
        i += ch.len_utf8();
    }
    (i, lines)
}

fn skip_ws_and_comments(src: &str, mut i: usize) -> (usize, usize) {
    let (bytes, mut lines) = (src.as_bytes(), 0usize);
    loop {
        let (ws_end, l) = skip_ws(src, i);
        (i, lines) = (ws_end, lines + l);
        if bytes.get(i..i + 2) == Some(b"//") {
            i = skip_line_comment(bytes, i + 2);
        } else if bytes.get(i..i + 2) == Some(b"/*") {
            let (end, bl) = skip_block_comment(bytes, i + 2);
            (i, lines) = (end, lines + bl);
        } else {
            return (i, lines);
        }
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
    let (mut depth, mut lines) = (1usize, 0usize);
    while i < bytes.len() && depth > 0 {
        if bytes.get(i..i + 2) == Some(b"/*") {
            (depth, i) = (depth + 1, i + 2);
        } else if bytes.get(i..i + 2) == Some(b"*/") {
            (depth, i) = (depth - 1, i + 2);
        } else {
            lines += usize::from(bytes[i] == b'\n');
            i += 1;
        }
    }
    (i, lines)
}

fn skip_quoted_string(bytes: &[u8], mut i: usize) -> (usize, usize) {
    let mut lines = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            lines += usize::from(bytes.get(i + 1) == Some(&b'\n'));
            i = (i + 2).min(bytes.len());
        } else if bytes[i] == b'"' {
            return (i + 1, lines);
        } else {
            lines += usize::from(bytes[i] == b'\n');
            i += 1;
        }
    }
    (i, lines)
}

fn starts_raw_string(bytes: &[u8], i: usize) -> bool {
    let mut j = i + 1;
    while bytes.get(j) == Some(&b'#') {
        j += 1;
    }
    bytes.get(j) == Some(&b'"')
}

fn skip_raw_string(bytes: &[u8], i: usize) -> (usize, usize) {
    let mut j = i + 1;
    while bytes.get(j) == Some(&b'#') {
        j += 1;
    }
    let (hashes, mut lines) = (j - (i + 1), 0usize);
    j += 1;
    while j < bytes.len() {
        if bytes[j] == b'"'
            && bytes
                .get(j + 1..j + 1 + hashes)
                .is_some_and(|s| s.iter().all(|&b| b == b'#'))
        {
            return (j + 1 + hashes, lines);
        }
        lines += usize::from(bytes[j] == b'\n');
        j += 1;
    }
    (j, lines)
}

pub(crate) fn skip_char_or_lifetime(src: &str, i: usize) -> usize {
    let bytes = src.as_bytes();
    if bytes.get(i + 1) == Some(&b'\\') {
        let mut j = (i + 3).min(bytes.len());
        while j < bytes.len() && bytes[j] != b'\'' && bytes[j] != b'\n' {
            j += 1;
        }
        return if bytes.get(j) == Some(&b'\'') {
            j + 1
        } else {
            j
        };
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
    while let Some(c) = src[i..].chars().next().filter(|&c| is_ident_continue(c)) {
        i += c.len_utf8();
    }
    i
}

fn is_ident_start(ch: char) -> bool {
    ch == '_' || unicode_ident::is_xid_start(ch)
}

fn is_ident_continue(ch: char) -> bool {
    unicode_ident::is_xid_continue(ch)
}
