//! Block-level CommonMark + GFM table + display LaTeX `$$...$$` parser
//! (`R9-04c` `ZedDoc`).
//!
//! Bare fenced code blocks (```` ``` ````) default to `"zed"`.

#![forbid(unsafe_code)]

use super::md_inline::{MdInline, inlines_plain_text, parse_inlines};

/// Column alignment in a GFM Markdown table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TableAlign {
    /// Default / unspecified alignment.
    None,
    /// Left-aligned (`:---`).
    Left,
    /// Center-aligned (`:---:`).
    Center,
    /// Right-aligned (`---:`).
    Right,
}

/// Block-level CommonMark + GFM + LaTeX AST node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MdBlock {
    /// ATX heading (`#` through `######`).
    Heading {
        /// Heading level (`1..=6`).
        level: u8,
        /// Parsed inline heading content.
        text: Vec<MdInline>,
        /// Plain text for section matching and anchor slugs.
        plain: String,
    },
    /// Paragraph of inline elements.
    Paragraph(Vec<MdInline>),
    /// Fenced code block (` ``` ` or `~~~`). Bare fences default `lang` to `"zed"`.
    CodeBlock {
        /// Primary language identifier (`"zed"` when omitted).
        lang: String,
        /// Comma/space-separated modifier flags (`no-run`, `pseudo`, etc.).
        flags: Vec<String>,
        /// Exact code contents with fence lines stripped.
        code: String,
    },
    /// Display LaTeX math block (`$$...$$`).
    MathBlock(String),
    /// Ordered or unordered list with nested block items.
    List {
        /// `true` for ordered (`1.`), `false` for unordered (`-`, `*`, `+`).
        ordered: bool,
        /// Starting number for ordered lists (`1` default).
        start: u32,
        /// List items, each holding parsed block nodes.
        items: Vec<Vec<MdBlock>>,
    },
    /// Blockquote (`> ...`).
    BlockQuote(Vec<MdBlock>),
    /// GFM pipe table.
    Table {
        /// Header cell inlines.
        headers: Vec<Vec<MdInline>>,
        /// Per-column alignments.
        alignments: Vec<TableAlign>,
        /// Body rows.
        rows: Vec<Vec<Vec<MdInline>>>,
    },
    /// Horizontal thematic break (`---`, `***`, `___`).
    ThematicBreak,
}

const MAX_BLOCK_DEPTH: usize = 16;

/// Parses a Markdown document string into block-level [`MdBlock`] nodes.
#[must_use]
pub fn parse_commonmark(src: &str) -> Vec<MdBlock> {
    let lines: Vec<&str> = src.lines().collect();
    parse_blocks(&lines, 0)
}

fn parse_blocks(lines: &[&str], depth: usize) -> Vec<MdBlock> {
    if depth > MAX_BLOCK_DEPTH {
        let joined = lines.join("\n");
        let t = joined.trim();
        return if t.is_empty() {
            Vec::new()
        } else {
            vec![MdBlock::Paragraph(parse_inlines(t))]
        };
    }
    let mut blocks = Vec::new();
    let mut i = 0usize;
    while i < lines.len() {
        let line = lines[i];
        let trimmed = line.trim();
        if trimmed.is_empty() {
            i += 1;
            continue;
        }
        if let Some((block, next_i)) = try_fenced_code(lines, i) {
            blocks.push(block);
            i = next_i;
            continue;
        }
        if let Some((block, next_i)) = try_display_math(lines, i) {
            blocks.push(block);
            i = next_i;
            continue;
        }
        if is_thematic_break(trimmed) {
            blocks.push(MdBlock::ThematicBreak);
            i += 1;
            continue;
        }
        if let Some(heading) = try_atx_heading(trimmed) {
            blocks.push(heading);
            i += 1;
            continue;
        }
        if trimmed.starts_with('>') {
            let (bq, next_i) = parse_blockquote(lines, i, depth);
            blocks.push(bq);
            i = next_i;
            continue;
        }
        if let Some((tbl, next_i)) = try_gfm_table(lines, i) {
            blocks.push(tbl);
            i = next_i;
            continue;
        }
        if detect_list_marker(line).is_some() {
            let (list, next_i) = parse_list(lines, i, depth);
            blocks.push(list);
            i = next_i;
            continue;
        }
        let (para, next_i) = parse_paragraph(lines, i);
        blocks.push(para);
        i = next_i;
    }
    blocks
}

fn try_fenced_code(lines: &[&str], start: usize) -> Option<(MdBlock, usize)> {
    let trimmed = lines[start].trim_start();
    let fence_ch = if trimmed.starts_with("```") {
        '`'
    } else if trimmed.starts_with("~~~") {
        '~'
    } else {
        return None;
    };
    let fence_len = trimmed.chars().take_while(|&c| c == fence_ch).count();
    let info = trimmed[fence_len..].trim();
    let (lang, flags) = parse_fence_info(info);
    let mut code = String::new();
    let mut j = start + 1;
    while j < lines.len() {
        let lt = lines[j].trim();
        let close_len = lt.chars().take_while(|&c| c == fence_ch).count();
        if close_len >= fence_len && lt[close_len..].trim().is_empty() {
            j += 1;
            break;
        }
        if !code.is_empty() {
            code.push('\n');
        }
        code.push_str(lines[j]);
        j += 1;
    }
    Some((MdBlock::CodeBlock { lang, flags, code }, j))
}

fn parse_fence_info(info: &str) -> (String, Vec<String>) {
    if info.is_empty() {
        return ("zed".to_owned(), Vec::new());
    }
    let mut parts = info.split([',', ' ', '\t']).filter(|s| !s.is_empty());
    let first = parts.next().unwrap_or("zed").to_ascii_lowercase();
    let flags: Vec<String> = parts.map(|s| s.to_ascii_lowercase()).collect();
    if first == "no-run" || first == "pseudo" {
        let mut all_flags = vec![first];
        all_flags.extend(flags);
        return ("zed".to_owned(), all_flags);
    }
    (first, flags)
}

fn try_display_math(lines: &[&str], start: usize) -> Option<(MdBlock, usize)> {
    let trimmed = lines[start].trim();
    let after = trimmed.strip_prefix("$$")?;
    if let Some(inline_body) = after.strip_suffix("$$")
        && !after.is_empty()
        && after.len() >= 2
    {
        return Some((MdBlock::MathBlock(inline_body.trim().to_owned()), start + 1));
    }
    let mut body = String::new();
    if !after.trim().is_empty() {
        body.push_str(after.trim());
    }
    let mut j = start + 1;
    while j < lines.len() {
        let lt = lines[j].trim();
        if let Some(before) = lt.strip_suffix("$$") {
            if !before.trim().is_empty() {
                if !body.is_empty() {
                    body.push('\n');
                }
                body.push_str(before.trim());
            }
            j += 1;
            break;
        }
        if !body.is_empty() {
            body.push('\n');
        }
        body.push_str(lines[j]);
        j += 1;
    }
    Some((MdBlock::MathBlock(body), j))
}

fn is_thematic_break(trimmed: &str) -> bool {
    let mut marker: Option<char> = None;
    let mut count = 0usize;
    for ch in trimmed.chars() {
        if ch == ' ' || ch == '\t' {
            continue;
        }
        if ch == '-' || ch == '*' || ch == '_' {
            if let Some(m) = marker {
                if m != ch {
                    return false;
                }
            } else {
                marker = Some(ch);
            }
            count += 1;
        } else {
            return false;
        }
    }
    count >= 3
}

fn try_atx_heading(trimmed: &str) -> Option<MdBlock> {
    let level = trimmed.bytes().take_while(|&b| b == b'#').count();
    if !(1..=6).contains(&level) {
        return None;
    }
    let rest = &trimmed[level..];
    if !rest.is_empty() && !rest.starts_with(' ') && !rest.starts_with('\t') {
        return None;
    }
    let content = rest.trim().trim_end_matches('#').trim();
    let text = parse_inlines(content);
    let plain = inlines_plain_text(&text);
    Some(MdBlock::Heading {
        level: level as u8,
        text,
        plain,
    })
}

fn parse_blockquote(lines: &[&str], start: usize, depth: usize) -> (MdBlock, usize) {
    let mut inner_lines = Vec::new();
    let mut j = start;
    while j < lines.len() {
        let trimmed = lines[j].trim_start();
        if let Some(rest) = trimmed.strip_prefix('>') {
            inner_lines.push(rest.strip_prefix(' ').unwrap_or(rest));
            j += 1;
        } else {
            break;
        }
    }
    let inner = parse_blocks(&inner_lines, depth + 1);
    (MdBlock::BlockQuote(inner), j)
}

fn try_gfm_table(lines: &[&str], start: usize) -> Option<(MdBlock, usize)> {
    let hdr_line = lines.get(start)?.trim();
    let sep_line = lines.get(start + 1)?.trim();
    if !hdr_line.contains('|') || !sep_line.contains('|') {
        return None;
    }
    let aligns = parse_table_delimiter_row(sep_line)?;
    let hdr_cells = split_table_cells(hdr_line);
    if hdr_cells.is_empty() || hdr_cells.len() != aligns.len() {
        return None;
    }
    let headers: Vec<Vec<MdInline>> = hdr_cells.into_iter().map(parse_inlines).collect();
    let mut rows = Vec::new();
    let mut j = start + 2;
    while j < lines.len() {
        let row_t = lines[j].trim();
        if row_t.is_empty() || !row_t.contains('|') {
            break;
        }
        let mut cells: Vec<Vec<MdInline>> = split_table_cells(row_t)
            .into_iter()
            .map(parse_inlines)
            .collect();
        while cells.len() < headers.len() {
            cells.push(Vec::new());
        }
        cells.truncate(headers.len());
        rows.push(cells);
        j += 1;
    }
    Some((
        MdBlock::Table {
            headers,
            alignments: aligns,
            rows,
        },
        j,
    ))
}

fn parse_table_delimiter_row(line: &str) -> Option<Vec<TableAlign>> {
    let cells = split_table_cells(line);
    if cells.is_empty() {
        return None;
    }
    let mut aligns = Vec::with_capacity(cells.len());
    for cell in cells {
        let left = cell.starts_with(':');
        let right = cell.ends_with(':');
        let core = cell.trim_matches(':');
        if core.is_empty() || !core.bytes().all(|b| b == b'-') {
            return None;
        }
        let a = match (left, right) {
            (true, true) => TableAlign::Center,
            (true, false) => TableAlign::Left,
            (false, true) => TableAlign::Right,
            (false, false) => TableAlign::None,
        };
        aligns.push(a);
    }
    Some(aligns)
}

fn split_table_cells(line: &str) -> Vec<&str> {
    let trimmed = line.trim();
    let stripped = trimmed.strip_prefix('|').unwrap_or(trimmed);
    let stripped = stripped.strip_suffix('|').unwrap_or(stripped);
    stripped.split('|').map(str::trim).collect()
}

#[derive(Clone, Copy)]
struct ListMarker {
    indent: usize,
    ordered: bool,
    start: u32,
    content_col: usize,
}

fn detect_list_marker(line: &str) -> Option<ListMarker> {
    let indent = line.bytes().take_while(|&b| b == b' ').count();
    let rest = &line[indent..];
    let bytes = rest.as_bytes();
    if matches!(bytes.first(), Some(b'-' | b'*' | b'+'))
        && matches!(bytes.get(1), Some(b' ' | b'\t'))
    {
        return Some(ListMarker {
            indent,
            ordered: false,
            start: 1,
            content_col: indent + 2,
        });
    }
    let digits = bytes.iter().take_while(|b| b.is_ascii_digit()).count();
    if digits > 0
        && digits <= 9
        && matches!(bytes.get(digits), Some(b'.' | b')'))
        && matches!(bytes.get(digits + 1), Some(b' ' | b'\t'))
    {
        let start = rest[..digits].parse::<u32>().unwrap_or(1);
        return Some(ListMarker {
            indent,
            ordered: true,
            start,
            content_col: indent + digits + 2,
        });
    }
    None
}

fn parse_list(lines: &[&str], start: usize, depth: usize) -> (MdBlock, usize) {
    let first_m = detect_list_marker(lines[start]).unwrap_or(ListMarker {
        indent: 0,
        ordered: false,
        start: 1,
        content_col: 2,
    });
    let mut items = Vec::new();
    let mut j = start;
    while j < lines.len() {
        let Some(m) = detect_list_marker(lines[j]) else {
            break;
        };
        if m.indent != first_m.indent || m.ordered != first_m.ordered {
            break;
        }
        let mut item_lines = vec![&lines[j][m.content_col.min(lines[j].len())..]];
        j += 1;
        while j < lines.len() {
            let l = lines[j];
            if l.trim().is_empty() {
                if lines.get(j + 1).is_some_and(|nx| {
                    nx.bytes().take_while(|&b| b == b' ').count() >= m.content_col
                }) {
                    item_lines.push("");
                    j += 1;
                    continue;
                }
                break;
            }
            let l_indent = l.bytes().take_while(|&b| b == b' ').count();
            if l_indent >= m.content_col {
                item_lines.push(&l[m.content_col.min(l.len())..]);
                j += 1;
            } else if detect_list_marker(l).is_some()
                || starts_new_block(lines, j)
                || l_indent <= first_m.indent
            {
                break;
            } else {
                item_lines.push(l.trim_start());
                j += 1;
            }
        }
        items.push(parse_blocks(&item_lines, depth + 1));
    }
    (
        MdBlock::List {
            ordered: first_m.ordered,
            start: first_m.start,
            items,
        },
        j,
    )
}

fn starts_new_block(lines: &[&str], idx: usize) -> bool {
    let t = lines[idx].trim();
    t.starts_with("```")
        || t.starts_with("~~~")
        || t.starts_with("$$")
        || t.starts_with('>')
        || is_thematic_break(t)
        || try_atx_heading(t).is_some()
        || try_gfm_table(lines, idx).is_some()
}

fn parse_paragraph(lines: &[&str], start: usize) -> (MdBlock, usize) {
    let mut text = String::new();
    let mut j = start;
    while j < lines.len() {
        let line = lines[j];
        if line.trim().is_empty() {
            break;
        }
        if j > start && (starts_new_block(lines, j) || detect_list_marker(line).is_some()) {
            break;
        }
        if !text.is_empty() {
            text.push('\n');
        }
        text.push_str(line.trim_start());
        j += 1;
    }
    (MdBlock::Paragraph(parse_inlines(&text)), j)
}
