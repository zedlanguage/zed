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
        let rd = std::fs::read_dir(&dir)
            .with_context(|| format!("failed to read directory {}", dir.display()))?;
        let mut entries: Vec<_> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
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

fn path_imports_ident(src: &str, look: usize, target: &str) -> bool {
    let bytes = src.as_bytes();
    if bytes.get(look..look + 2) != Some(b"::") {
        return false;
    }
    let (mut i, _) = skip_ws_and_comments(src, look + 2);
    if consume_word(src, i, target).is_some() {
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
    while let Some(c) = src[i..].chars().next().filter(|&c| is_ident_continue(c)) {
        i += c.len_utf8();
    }
    i
}

fn is_ident_start(ch: char) -> bool {
    ch.is_alphabetic()
        || ch == '_'
        || matches!(ch, '\u{1885}' | '\u{1886}' | '\u{2118}' | '\u{212E}')
}

/// Complete Unicode `Mn`/`Mc`/`Pc`/`Other_ID_Continue`/`Other_ID_Start`
/// ranges outside `char::is_alphanumeric()`, packed as `(lo << 8) | (hi - lo)`.
const XID_EXTRA: &[u32] = &[
    0xB700, 0x3006F, 0x38700, 0x48304, 0x5912C, 0x5BF00, 0x5C101, 0x5C401, 0x5C700, 0x6100A,
    0x64B14, 0x67000, 0x6D606, 0x6DF05, 0x6E701, 0x6EA03, 0x71100, 0x7301A, 0x7A60A, 0x7EB08,
    0x7FD00, 0x81603, 0x81B08, 0x82502, 0x82904, 0x85902, 0x89708, 0x8CA17, 0x8E320, 0x93A02,
    0x93E11, 0x95106, 0x96201, 0x98102, 0x9BC00, 0x9BE06, 0x9C701, 0x9CB02, 0x9D700, 0x9E201,
    0x9FE00, 0xA0102, 0xA3C00, 0xA3E04, 0xA4701, 0xA4B02, 0xA5100, 0xA7001, 0xA7500, 0xA8102,
    0xABC00, 0xABE07, 0xAC702, 0xACB02, 0xAE201, 0xAFA05, 0xB0102, 0xB3C00, 0xB3E06, 0xB4701,
    0xB4B02, 0xB5502, 0xB6201, 0xB8200, 0xBBE04, 0xBC602, 0xBCA03, 0xBD700, 0xC0004, 0xC3C00,
    0xC3E06, 0xC4602, 0xC4A03, 0xC5501, 0xC6201, 0xC8102, 0xCBC00, 0xCBE06, 0xCC602, 0xCCA03,
    0xCD501, 0xCE201, 0xCF300, 0xD0003, 0xD3B01, 0xD3E06, 0xD4602, 0xD4A03, 0xD5700, 0xD6201,
    0xD8102, 0xDCA00, 0xDCF05, 0xDD600, 0xDD807, 0xDF201, 0xE3100, 0xE3406, 0xE4707, 0xEB100,
    0xEB408, 0xEC806, 0xF1801, 0xF3500, 0xF3700, 0xF3900, 0xF3E01, 0xF7113, 0xF8601, 0xF8D0A,
    0xF9923, 0xFC600, 0x102B13, 0x105603, 0x105E02, 0x106202, 0x106706, 0x107103, 0x10820B,
    0x108F00, 0x109A03, 0x135D02, 0x171203, 0x173202, 0x175201, 0x177201, 0x17B41F, 0x17DD00,
    0x180B02, 0x180F00, 0x188501, 0x18A900, 0x19200B, 0x19300B, 0x1A1704, 0x1A5509, 0x1A601C,
    0x1A7F00, 0x1AB00D, 0x1ABF1E, 0x1AE00B, 0x1B0004, 0x1B3410, 0x1B6B08, 0x1B8002, 0x1BA10C,
    0x1BE60D, 0x1C2413, 0x1CD002, 0x1CD414, 0x1CED00, 0x1CF400, 0x1CF702, 0x1DC03F, 0x203F01,
    0x205400, 0x20D00C, 0x20E100, 0x20E50B, 0x211800, 0x212E00, 0x2CEF02, 0x2D7F00, 0x2DE01F,
    0x302A05, 0x309901, 0xA66F00, 0xA67409, 0xA69E01, 0xA6F001, 0xA80200, 0xA80600, 0xA80B00,
    0xA82304, 0xA82C00, 0xA88001, 0xA8B411, 0xA8E011, 0xA8FF00, 0xA92607, 0xA9470C, 0xA98003,
    0xA9B30D, 0xA9E500, 0xAA290D, 0xAA4300, 0xAA4C01, 0xAA7B02, 0xAAB000, 0xAAB202, 0xAAB701,
    0xAABE01, 0xAAC100, 0xAAEB04, 0xAAF501, 0xABE307, 0xABEC01, 0xFB1E00, 0xFE000F, 0xFE200F,
    0xFE3301, 0xFE4D02, 0xFF3F00, 0x101FD00, 0x102E000, 0x1037604, 0x10A0102, 0x10A0501, 0x10A0C03,
    0x10A3802, 0x10A3F00, 0x10AE501, 0x10D2403, 0x10D6904, 0x10EAB01, 0x10EFA05, 0x10F460A,
    0x10F8203, 0x1100002, 0x110380E, 0x1107000, 0x1107301, 0x1107F03, 0x110B00A, 0x110C200,
    0x1110002, 0x111270D, 0x1114501, 0x1117300, 0x1118002, 0x111B30D, 0x111C903, 0x111CE01,
    0x1122C0B, 0x1123E00, 0x1124100, 0x112DF0B, 0x1130003, 0x1133B01, 0x1133E06, 0x1134701,
    0x1134B02, 0x1135700, 0x1136201, 0x1136606, 0x1137004, 0x113B808, 0x113C200, 0x113C500,
    0x113C703, 0x113CC04, 0x113D200, 0x113E101, 0x1143511, 0x1145E00, 0x114B013, 0x115AF06,
    0x115B808, 0x115DC01, 0x1163010, 0x116AB0C, 0x1171D0E, 0x1182C0E, 0x1193005, 0x1193701,
    0x1193B03, 0x1194000, 0x1194201, 0x119D106, 0x119DA06, 0x119E400, 0x11A0109, 0x11A3306,
    0x11A3B03, 0x11A4700, 0x11A510A, 0x11A8A0F, 0x11B6007, 0x11C2F07, 0x11C3807, 0x11C9215,
    0x11CA90D, 0x11D3105, 0x11D3A00, 0x11D3C01, 0x11D3F06, 0x11D4700, 0x11D8A04, 0x11D9001,
    0x11D9304, 0x11EF303, 0x11F0001, 0x11F0300, 0x11F3406, 0x11F3E04, 0x11F5A00, 0x1344000,
    0x134470E, 0x1611E11, 0x16AF004, 0x16B3006, 0x16F4F00, 0x16F5136, 0x16F8F03, 0x16FE400,
    0x16FF001, 0x1BC9D01, 0x1CF002D, 0x1CF3016, 0x1D16504, 0x1D16D05, 0x1D17B07, 0x1D18506,
    0x1D1AA03, 0x1D24202, 0x1DA0036, 0x1DA3B31, 0x1DA7500, 0x1DA8400, 0x1DA9B04, 0x1DAA10E,
    0x1E00006, 0x1E00810, 0x1E01B06, 0x1E02301, 0x1E02604, 0x1E08F00, 0x1E13006, 0x1E2AE00,
    0x1E2EC03, 0x1E4EC03, 0x1E5EE01, 0x1E6E300, 0x1E6E600, 0x1E6EE01, 0x1E6F500, 0x1E8D006,
    0x1E94406, 0xE0100EF,
];

fn is_ident_continue(ch: char) -> bool {
    if ch.is_alphanumeric() || ch == '_' {
        return true;
    }
    if ch.is_ascii() {
        return false;
    }
    let cp = ch as u32;
    let idx = XID_EXTRA.partition_point(|&r| (r >> 8) <= cp);
    idx > 0 && {
        let r = XID_EXTRA[idx - 1];
        cp <= (r >> 8) + (r & 0xFF)
    }
}
