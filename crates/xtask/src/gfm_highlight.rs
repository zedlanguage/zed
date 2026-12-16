//! GFM-safe Zed syntax highlighter (`xtask highlight-gfm`).
//!
//! Renders fenced ```` ```zed ```` Markdown blocks into GitHub-Flavored Markdown
//! `<pre><code>...</code></pre>` HTML fragments using only GFM-permitted `<b>` and `<i>`
//! emphasis tags (since GitHub's HTML sanitizer strips `style`, `class`, and `<font>`):
//! - **Bold (`<b>`)**: keywords, built-in/primitive types, and `#atoms`.
//! - **Bold italic (`<b><i>`)**: `@annotations` and `//>` watch probes.
//! - **Italic (`<i>`)**: line comments (`//`, `///`, `//!`) and nested block comments (`/* ... */`).
//! - **Plain escaped text**: strings (`"..."`, `"""..."""`), numbers, identifiers, and operators.
//!
//! Lexical categories are kept synced with `editors/textmate/zed.tmLanguage.json` and
//! `docs/site/highlight.js`.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use crate::gfm_width::validate_markdown_zed_line_widths;
use crate::mathjax_gfm::fence_marker;

const ZED_KEYWORDS: &[&str] = &[
    "as",
    "assert",
    "assume",
    "assumedUnits",
    "break",
    "codec",
    "div",
    "else",
    "exists",
    "expect",
    "false",
    "for",
    "forall",
    "grammar",
    "guarantee",
    "if",
    "import",
    "in",
    "initial",
    "into",
    "is",
    "local",
    "loop",
    "match",
    "mod",
    "port",
    "pub",
    "return",
    "struct",
    "taint",
    "test",
    "then",
    "true",
    "type",
    "units",
    "until",
    "where",
    "while",
    "with",
    "without",
];

const ZED_TYPES: &[&str] = &[
    "Bytes",
    "Facet",
    "IntervalSet",
    "MainArgs",
    "Map",
    "Range",
    "Set",
    "TargetSpec",
    "Utf8String",
    "Vec",
    "any",
    "bf16",
    "bf8",
    "bool",
    "char32",
    "e8m0",
    "f128",
    "f16",
    "f32",
    "f4e2m1",
    "f64",
    "f6e2m3",
    "f6e3m2",
    "f8e4m3",
    "f8e4m3fn",
    "f8e4m3fnuz",
    "f8e5m2",
    "f8e5m2fnuz",
    "i1",
    "i12",
    "i128",
    "i16",
    "i32",
    "i4",
    "i64",
    "i7",
    "i8",
    "int",
    "never",
    "rat",
    "t1_58",
    "tf32",
    "u1",
    "u12",
    "u128",
    "u16",
    "u24",
    "u32",
    "u4",
    "u64",
    "u7",
    "u8",
    "unit",
];

/// Summary of a `highlight-gfm` directory or file pass.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct GfmHighlightSummary {
    pub(crate) files_scanned: usize,
    pub(crate) files_changed: usize,
    pub(crate) blocks_converted: usize,
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn push_escaped(out: &mut String, s: &str) {
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            _ => out.push(ch),
        }
    }
}

fn push_wrapped(out: &mut String, open: &str, text: &str, close: &str) {
    out.push_str(open);
    push_escaped(out, text);
    out.push_str(close);
}

fn scan_line_end(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && bytes[i] != b'\n' {
        i += 1;
    }
    i
}

fn scan_block_comment(bytes: &[u8], start: usize) -> usize {
    let (mut i, mut depth) = (start + 2, 1usize);
    while i + 1 < bytes.len() && depth > 0 {
        if bytes[i] == b'/' && bytes[i + 1] == b'*' {
            depth += 1;
            i += 2;
        } else if bytes[i] == b'*' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    if depth > 0 { bytes.len() } else { i }
}

fn skip_escaped_utf8(source: &str, backslash_idx: usize) -> usize {
    let next = backslash_idx + 1;
    match source.get(next..).and_then(|rest| rest.chars().next()) {
        Some(ch) => next + ch.len_utf8(),
        None => source.len(),
    }
}

fn scan_string_lit(source: &str, start: usize) -> usize {
    let bytes = source.as_bytes();
    if bytes[start..].starts_with(b"\"\"\"") {
        let mut i = start + 3;
        while i + 2 < bytes.len() {
            if bytes[i] == b'\\' {
                i = skip_escaped_utf8(source, i);
            } else if bytes[i] == b'"' && bytes[i + 1] == b'"' && bytes[i + 2] == b'"' {
                return i + 3;
            } else {
                i += 1;
            }
        }
        return bytes.len();
    }
    let mut i = start + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i = skip_escaped_utf8(source, i),
            b'"' => return i + 1,
            _ => i += 1,
        }
    }
    bytes.len()
}

fn scan_ident(bytes: &[u8], start: usize) -> usize {
    let mut i = start + 1;
    while i < bytes.len() && is_ident_cont(bytes[i]) {
        i += 1;
    }
    if bytes.get(i) == Some(&b'\'') {
        i += 1;
    }
    i
}

/// Formats Zed source code into a GFM-safe HTML fragment (`<b>`/`<i>` only, no `<pre><code>`).
#[must_use]
pub(crate) fn highlight_zed_gfm_inner(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = String::with_capacity(source.len() + source.len() / 4);
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            let end = scan_line_end(bytes, i + 2);
            if bytes.get(i + 2) == Some(&b'>') {
                push_wrapped(&mut out, "<i><b>", &source[i..end], "</b></i>");
            } else {
                push_wrapped(&mut out, "<i>", &source[i..end], "</i>");
            }
            i = end;
        } else if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            let end = scan_block_comment(bytes, i);
            push_wrapped(&mut out, "<i>", &source[i..end], "</i>");
            i = end;
        } else if b == b'"' {
            let end = scan_string_lit(source, i);
            push_escaped(&mut out, &source[i..end]);
            i = end;
        } else if b == b'@' && bytes.get(i + 1).is_some_and(|&c| is_ident_start(c)) {
            let end = scan_ident(bytes, i + 1);
            push_wrapped(&mut out, "<b><i>", &source[i..end], "</i></b>");
            i = end;
        } else if b == b'#' && bytes.get(i + 1).is_some_and(|&c| is_ident_start(c)) {
            let end = scan_ident(bytes, i + 1);
            push_wrapped(&mut out, "<b>", &source[i..end], "</b>");
            i = end;
        } else if is_ident_start(b) {
            let end = scan_ident(bytes, i);
            let tok = &source[i..end];
            let preceded_by_dot = i > 0 && bytes[i - 1] == b'.';
            if !preceded_by_dot
                && (ZED_KEYWORDS.binary_search(&tok).is_ok()
                    || ZED_TYPES.binary_search(&tok).is_ok())
            {
                push_wrapped(&mut out, "<b>", tok, "</b>");
            } else {
                push_escaped(&mut out, tok);
            }
            i = end;
        } else {
            let ch = source[i..].chars().next().unwrap_or('\0');
            push_escaped(&mut out, &source[i..i + ch.len_utf8()]);
            i += ch.len_utf8();
        }
    }
    out
}

/// Formats Zed source code as a complete GFM `<pre><code>...</code></pre>` block.
#[must_use]
pub(crate) fn format_zed_gfm_block(source: &str) -> String {
    let trimmed = source.strip_suffix('\n').unwrap_or(source);
    let inner = highlight_zed_gfm_inner(trimmed);
    format!("<pre><code>{inner}</code></pre>\n")
}

fn is_zed_fence_info(rest: &str) -> bool {
    let tag = rest.split([',', ' ', '\t']).next().unwrap_or("");
    tag == "zed"
}

fn strip_common_indent(line: &str, max_spaces: usize) -> &str {
    let spaces = line
        .bytes()
        .take(max_spaces)
        .take_while(|&b| b == b' ')
        .count();
    &line[spaces..]
}

/// Converts every fenced ```` ```zed ```` block in Markdown `text` into a GFM-safe
/// `<pre><code>...</code></pre>` block with `<b>`/`<i>` Zed syntax highlighting.
#[must_use]
pub(crate) fn convert_markdown_zed_blocks(text: &str) -> (String, usize) {
    let mut out = String::with_capacity(text.len() + text.len() / 8);
    let mut converted = 0usize;
    let mut fence: Option<(u8, usize, bool, String, String)> = None;
    for raw_line in text.split_inclusive('\n') {
        let line = raw_line.strip_suffix('\n').unwrap_or(raw_line);
        let line = line.strip_suffix('\r').unwrap_or(line);
        let trimmed = line.trim_start();
        if let Some((fch, flen, is_zed, ref indent, ref mut buf)) = fence {
            if let Some((ch, len, rest)) = fence_marker(trimmed)
                && ch == fch
                && len >= flen
                && rest.is_empty()
            {
                if is_zed {
                    out.push_str(indent);
                    out.push_str(&format_zed_gfm_block(buf));
                    converted += 1;
                } else {
                    out.push_str(raw_line);
                }
                fence = None;
            } else if is_zed {
                buf.push_str(strip_common_indent(line, indent.len()));
                buf.push('\n');
            } else {
                out.push_str(raw_line);
            }
            continue;
        }
        if let Some((ch, len, rest)) = fence_marker(trimmed) {
            let is_zed = is_zed_fence_info(rest);
            let indent = line[..line.len() - trimmed.len()].to_owned();
            if !is_zed {
                out.push_str(raw_line);
            }
            fence = Some((ch, len, is_zed, indent, String::new()));
            continue;
        }
        out.push_str(raw_line);
    }
    if let Some((fch, flen, is_zed, indent, buf)) = fence
        && is_zed
    {
        out.push_str(&indent);
        for _ in 0..flen {
            out.push(char::from(fch));
        }
        out.push_str("zed\n");
        out.push_str(&buf);
    }
    (out, converted)
}

fn should_skip_path(path: &Path) -> bool {
    let s = path.to_string_lossy();
    s.ends_with("design/ZED_AUTHORING_PROMPT.md")
        || s.contains("/crates/zed-driver/src/skills/")
        || s.starts_with("crates/zed-driver/src/skills/")
}

fn io_err(action: &str, path: &Path, err: std::io::Error) -> String {
    format!("failed {action} {}: {err}", path.display())
}

fn collect_md_targets(
    path: &Path,
    out: &mut Vec<PathBuf>,
    width_only: &mut Vec<PathBuf>,
) -> Result<(), String> {
    let meta = match fs::symlink_metadata(path) {
        Ok(m) => m,
        Err(e) => return Err(io_err("reading metadata for", path, e)),
    };
    if meta.file_type().is_symlink() {
        return Ok(());
    }
    if meta.is_file() {
        if path.extension().and_then(|e| e.to_str()) == Some("md") {
            if should_skip_path(path) {
                width_only.push(path.to_path_buf());
            } else {
                out.push(path.to_path_buf());
            }
        }
        return Ok(());
    }
    if !meta.is_dir() {
        return Ok(());
    }
    let dir_iter = match fs::read_dir(path) {
        Ok(it) => it,
        Err(e) => return Err(io_err("reading", path, e)),
    };
    let mut entries = Vec::new();
    for entry in dir_iter {
        entries.push(entry.map_err(|e| io_err("reading", path, e))?.path());
    }
    entries.sort();
    for entry in entries {
        let name = entry.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if matches!(
            name,
            ".git" | "build" | "target" | "node_modules" | ".zed-cache"
        ) {
            continue;
        }
        collect_md_targets(&entry, out, width_only)?;
    }
    Ok(())
}

/// Runs `highlight-gfm` across `targets` (or default human-facing docs if `targets` is empty).
pub(crate) fn run_highlight_gfm(
    root: &Path,
    targets: &[PathBuf],
    check_only: bool,
) -> Result<GfmHighlightSummary, String> {
    let (mut files, mut width_only) = (Vec::new(), Vec::new());
    if targets.is_empty() {
        for rel in ["README.md", "docs", "design"] {
            let p = root.join(rel);
            if p.exists() {
                collect_md_targets(&p, &mut files, &mut width_only)?;
            }
        }
    } else {
        for t in targets {
            let p = if t.is_absolute() {
                t.clone()
            } else {
                root.join(t)
            };
            collect_md_targets(&p, &mut files, &mut width_only)?;
        }
    }
    files.sort();
    files.dedup();
    width_only.sort();
    width_only.dedup();
    let (mut changed, mut blocks) = (0usize, 0usize);
    let mut dirty = Vec::new();
    for file in &files {
        let src = match fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => return Err(io_err("reading", file, e)),
        };
        if check_only {
            let rel = file
                .strip_prefix(root)
                .unwrap_or(file)
                .display()
                .to_string();
            validate_markdown_zed_line_widths(&rel, &src)?;
        }
        let (converted, count) = convert_markdown_zed_blocks(&src);
        if count > 0 && converted != src {
            changed += 1;
            blocks += count;
            if check_only {
                dirty.push(file.display().to_string());
            } else if let Err(e) = fs::write(file, converted) {
                return Err(io_err("writing", file, e));
            }
        }
    }
    if check_only {
        for file in &width_only {
            let src = match fs::read_to_string(file) {
                Ok(s) => s,
                Err(e) => return Err(io_err("reading", file, e)),
            };
            let rel = file
                .strip_prefix(root)
                .unwrap_or(file)
                .display()
                .to_string();
            validate_markdown_zed_line_widths(&rel, &src)?;
        }
    }
    if check_only && !dirty.is_empty() {
        return Err(format!(
            "{} Markdown file(s) contain unconverted ```zed blocks: {}",
            dirty.len(),
            dirty.join(", ")
        ));
    }
    Ok(GfmHighlightSummary {
        files_scanned: files.len(),
        files_changed: changed,
        blocks_converted: blocks,
    })
}
