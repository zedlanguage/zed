//! GitHub-GFM MathJax hazard guards and Markdown table column-consistency validator.
//!
//! Enforces GitHub Flavored Markdown (GFM) rules that silently corrupt rendered docs:
//! - Every Markdown table header, delimiter row, and body row must agree on column count
//!   (catching unescaped `|` characters in union types, `|||`, `||`, shell pipelines, etc.).
//! - Unescaped `|` inside backtick inline code spans on table rows is always rejected
//!   because GFM splits table cells on unescaped `|` *before* parsing inline code spans.
//! - Inline/display MathJax delimiters must satisfy GitHub's GFM-vs-MathJax rules.

use std::collections::BTreeSet;

fn has_gfm_backslash_escape(expr: &str) -> bool {
    let bytes = expr.as_bytes();
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        if bytes[i] == b'\\' {
            if matches!(
                bytes[i + 1],
                b'_' | b'&' | b';' | b'{' | b'}' | b'\\' | b'|' | b'*' | b'[' | b']'
            ) {
                return true;
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    false
}

pub(crate) fn check_gfm_plain_inline(
    label: &str,
    ln: usize,
    line: &str,
    open_idx: usize,
    close_idx: usize,
    is_table: bool,
) -> Result<(), String> {
    let expr = &line[open_idx + 1..close_idx];
    if expr.starts_with(' ') || expr.ends_with(' ') {
        return Err(format!(
            "{label}:{ln}: leading/trailing space inside plain `$...$` breaks GitHub MathJax"
        ));
    }
    let prev = line[..open_idx].chars().next_back().unwrap_or(' ');
    let next = line[close_idx + 1..].chars().next().unwrap_or(' ');
    if prev.is_alphanumeric() || next.is_alphanumeric() {
        return Err(format!(
            "{label}:{ln}: plain `$...$` glued to alphanumeric `{prev}`/`{next}` breaks GitHub"
        ));
    }
    if prev == '(' || next == ')' {
        return Err(format!(
            "{label}:{ln}: plain `$...$` inside `(...)` breaks GitHub MathJax (use backtick math)"
        ));
    }
    if expr.contains(['_', '*', '<', '>', '&', '~']) || has_gfm_backslash_escape(expr) {
        return Err(format!(
            "{label}:{ln}: GFM-sensitive punctuation/escape in plain `$...$` (use backtick math)"
        ));
    }
    if is_table && expr.contains('|') {
        return Err(format!(
            "{label}:{ln}: raw `|` inside table-row inline math splits GFM cell (use `\\vert`)"
        ));
    }
    Ok(())
}

pub(crate) fn check_gfm_backtick_inline(
    label: &str,
    ln: usize,
    expr: &str,
    is_table: bool,
) -> Result<(), String> {
    if expr.contains(['<', '>', '&']) {
        return Err(format!(
            "{label}:{ln}: raw `<`/`>`/`&` in backtick math double-escapes on GitHub (use `\\lt`)"
        ));
    }
    if is_table && expr.contains('|') {
        return Err(format!(
            "{label}:{ln}: raw `|` inside table-row inline math splits GFM cell (use `\\vert`)"
        ));
    }
    Ok(())
}

pub(crate) fn check_gfm_dollar_display(label: &str, ln: usize, expr: &str) -> Result<(), String> {
    if has_gfm_backslash_escape(expr) || expr.contains(['<', '>', '&']) {
        return Err(format!(
            "{label}:{ln}: `$$...$$` with escapes or `<`/`>`/`&` is mangled by GitHub (use ```math)"
        ));
    }
    Ok(())
}

fn strip_blockquote_prefix(line: &str) -> (usize, &str) {
    let mut rest = line.trim_start();
    let mut depth = 0usize;
    while let Some(after) = rest.strip_prefix('>') {
        depth += 1;
        rest = after.trim_start();
    }
    (depth, rest)
}

pub(crate) fn fence_marker(trimmed: &str) -> Option<(u8, usize, &str)> {
    let bytes = trimmed.as_bytes();
    let ch = *bytes.first()?;
    if ch != b'`' && ch != b'~' {
        return None;
    }
    let len = bytes.iter().take_while(|&&b| b == ch).count();
    (len >= 3).then_some((ch, len, trimmed[len..].trim()))
}

fn count_unescaped_pipes(s: &str) -> usize {
    let (mut count, mut bs) = (0usize, 0usize);
    for b in s.bytes() {
        if b == b'\\' {
            bs += 1;
        } else {
            if b == b'|' && bs % 2 == 0 {
                count += 1;
            }
            bs = 0;
        }
    }
    count
}

fn strip_outer_pipes(trimmed: &str) -> &str {
    let s = trimmed.strip_prefix('|').unwrap_or(trimmed);
    if let Some(before) = s.strip_suffix('|') {
        let trailing_bs = before.bytes().rev().take_while(|&b| b == b'\\').count();
        if trailing_bs % 2 == 0 {
            return before;
        }
    }
    s
}

fn count_gfm_columns(trimmed: &str) -> usize {
    1 + count_unescaped_pipes(strip_outer_pipes(trimmed))
}

fn is_delimiter_row(trimmed: &str) -> bool {
    if !trimmed.contains('|') {
        return false;
    }
    let inner = strip_outer_pipes(trimmed);
    let mut cells = 0usize;
    for raw in inner.split('|') {
        let cell = raw.trim();
        let core = cell.strip_prefix(':').unwrap_or(cell);
        let core = core.strip_suffix(':').unwrap_or(core);
        if core.is_empty() || !core.bytes().all(|b| b == b'-') {
            return false;
        }
        cells += 1;
    }
    cells > 0
}

fn has_unescaped_pipe_in_backticks(trimmed: &str) -> bool {
    let bytes = strip_outer_pipes(trimmed).as_bytes();
    let (mut i, mut in_ticks, mut bs) = (0usize, 0usize, 0usize);
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' {
            bs += 1;
            i += 1;
            continue;
        }
        if b == b'`' && (in_ticks > 0 || bs % 2 == 0) {
            let run = bytes[i..].iter().take_while(|&&c| c == b'`').count();
            if in_ticks == 0 {
                in_ticks = run;
            } else if run == in_ticks {
                in_ticks = 0;
            }
            bs = 0;
            i += run;
            continue;
        }
        if b == b'|' && bs % 2 == 0 && in_ticks > 0 {
            return true;
        }
        bs = 0;
        i += 1;
    }
    false
}

fn is_heading_or_rule(trimmed: &str) -> bool {
    let hashes = trimmed.bytes().take_while(|&b| b == b'#').count();
    (1..=6).contains(&hashes)
        && trimmed
            .as_bytes()
            .get(hashes)
            .is_none_or(|&b| b == b' ' || b == b'\t')
}

/// Validates every GFM Markdown table in `text` for uniform column counts and properly
/// escaped literal `|` characters, returning `(table_count, table_row_1based_lines)`.
pub(crate) fn validate_markdown_tables(
    label: &str,
    text: &str,
) -> Result<(usize, BTreeSet<usize>), String> {
    let lines: Vec<&str> = text.lines().collect();
    let (mut i, mut tables) = (0usize, 0usize);
    let mut table_lines = BTreeSet::new();
    let mut fence: Option<(u8, usize)> = None;
    let mut in_html_pre = false;
    while i < lines.len() {
        let (bq, trimmed) = strip_blockquote_prefix(lines[i]);
        if fence.is_none() {
            if !in_html_pre && (trimmed.starts_with("<pre>") || trimmed.starts_with("<pre ")) {
                if !trimmed.contains("</pre>") {
                    in_html_pre = true;
                }
                i += 1;
                continue;
            }
            if in_html_pre {
                if trimmed.contains("</pre>") {
                    in_html_pre = false;
                }
                i += 1;
                continue;
            }
        }
        if let Some((ch, len, rest)) = fence_marker(trimmed) {
            match fence {
                None => fence = Some((ch, len)),
                Some((fch, flen)) if fch == ch && len >= flen && rest.is_empty() => fence = None,
                _ => {}
            }
            i += 1;
            continue;
        }
        if fence.is_some() {
            i += 1;
            continue;
        }
        if i + 1 < lines.len() && count_unescaped_pipes(trimmed) > 0 {
            let (next_bq, next_trimmed) = strip_blockquote_prefix(lines[i + 1]);
            if next_bq == bq && is_delimiter_row(next_trimmed) {
                i = validate_single_table(
                    label,
                    &lines,
                    i,
                    bq,
                    trimmed,
                    next_trimmed,
                    &mut table_lines,
                )?;
                tables += 1;
                continue;
            }
        }
        i += 1;
    }
    Ok((tables, table_lines))
}

fn validate_single_table(
    label: &str,
    lines: &[&str],
    hdr_idx: usize,
    bq: usize,
    hdr: &str,
    delim: &str,
    table_lines: &mut BTreeSet<usize>,
) -> Result<usize, String> {
    let hdr_cols = count_gfm_columns(hdr);
    let delim_cols = count_gfm_columns(delim);
    if hdr_cols != delim_cols {
        return Err(format!(
            "{label}:{}: markdown table header has {hdr_cols} columns, delimiter has {delim_cols} (escape literal `|` as `\\|`)",
            hdr_idx + 1
        ));
    }
    if has_unescaped_pipe_in_backticks(hdr) {
        return Err(format!(
            "{label}:{}: unescaped `|` inside inline code span in markdown table header (escape as `\\|`)",
            hdr_idx + 1
        ));
    }
    table_lines.insert(hdr_idx + 1);
    let mut r = hdr_idx + 2;
    while r < lines.len() {
        let (rbq, rtrim) = strip_blockquote_prefix(lines[r]);
        if rbq != bq
            || rtrim.is_empty()
            || fence_marker(rtrim).is_some()
            || is_heading_or_rule(rtrim)
            || count_unescaped_pipes(rtrim) == 0
        {
            break;
        }
        let cols = count_gfm_columns(rtrim);
        if cols != delim_cols {
            return Err(format!(
                "{label}:{}: markdown table row has {cols} columns, expected {delim_cols} (escape literal `|` as `\\|`)",
                r + 1
            ));
        }
        if has_unescaped_pipe_in_backticks(rtrim) {
            return Err(format!(
                "{label}:{}: unescaped `|` inside inline code span in markdown table row (escape as `\\|`)",
                r + 1
            ));
        }
        table_lines.insert(r + 1);
        r += 1;
    }
    Ok(r)
}
