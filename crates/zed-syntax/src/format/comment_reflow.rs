//! Markdown-aware auto-wrap + auto-unwrap comment reflow and cursor-preserving
//! live LSP reflow engine (`design/02-03 §5`).

#![forbid(unsafe_code)]

use super::comment_reflow_parse::{
    CommentSegment, RawCommentLine, format_comment_line, parse_raw_comment_line,
    segment_comment_bodies, strip_blockquote_depth,
};
use super::comment_reflow_wrap::{
    MIN_PROSE_AVAIL, extract_paragraph_cursor, map_cursor_to_reflowed, tokenize_prose_lines,
    wrap_tokens_greedy,
};

/// Minimal line-range edit and post-reflow cursor location returned by
/// [`reflow_comment_at_cursor`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommentReflowEdit {
    /// 0-based inclusive start line in the original document.
    pub start_line: usize,
    /// 0-based exclusive end line in the original document.
    pub end_line_exclusive: usize,
    /// Replacement text for lines `start_line..end_line_exclusive` (LF-joined,
    /// no trailing newline).
    pub replacement: String,
    /// 0-based post-reflow cursor line in the document.
    pub new_cursor_line: usize,
    /// 0-based post-reflow cursor column in Unicode scalar (`char`) units.
    pub new_cursor_col: usize,
}

/// Reflows a contiguous run of same-prefix line-comment bodies (`"//"`, `"///"`,
/// or `"//!"`) at rendered indentation `indent` and target column width
/// `max_width`, returning formatted comment lines without outer `indent`.
#[must_use]
pub fn reflow_comment_block(
    prefix: &str,
    bodies: &[&str],
    indent: usize,
    max_width: usize,
) -> Vec<String> {
    let base_avail = max_width
        .saturating_sub(indent.saturating_add(prefix.len()).saturating_add(1))
        .max(MIN_PROSE_AVAIL);
    let inner_lines = reflow_bodies_inner(prefix, bodies, base_avail, true);
    inner_lines
        .into_iter()
        .map(|body| format_comment_line("", prefix, &body))
        .collect()
}

fn reflow_bodies_inner(
    prefix: &str,
    bodies: &[&str],
    base_avail: usize,
    allow_quote: bool,
) -> Vec<String> {
    let segs = segment_comment_bodies(prefix, bodies, allow_quote);
    let mut out = Vec::with_capacity(bodies.len());
    for seg in segs {
        emit_segment(&mut out, prefix, bodies, seg, base_avail);
    }
    out
}

fn emit_segment(
    out: &mut Vec<String>,
    prefix: &str,
    bodies: &[&str],
    seg: CommentSegment,
    base_avail: usize,
) {
    match seg {
        CommentSegment::Verbatim { start, end } => {
            for &line in &bodies[start..end] {
                out.push(line.trim_end_matches([' ', '\t']).to_owned());
            }
        }
        CommentSegment::Prose { start, end } => {
            let tokens = tokenize_prose_lines(&bodies[start..end]);
            let wrapped = wrap_tokens_greedy(&tokens, base_avail, base_avail);
            if wrapped.is_empty() {
                out.push(String::new());
            } else {
                out.extend(wrapped);
            }
        }
        CommentSegment::ListItem {
            start,
            end,
            lead,
            marker_len,
        } => {
            out.extend(reflow_list_item(
                &bodies[start..end],
                lead,
                marker_len,
                base_avail,
            ));
        }
        CommentSegment::Blockquote { start, end, depth } => {
            let inner: Vec<&str> = bodies[start..end]
                .iter()
                .map(|l| strip_blockquote_depth(l, depth).0)
                .collect();
            let q_avail = base_avail.saturating_sub(depth * 2).max(MIN_PROSE_AVAIL);
            let reflowed = reflow_bodies_inner(prefix, &inner, q_avail, false);
            for line in reflowed {
                out.push(prepend_blockquote(depth, &line));
            }
        }
    }
}

fn reflow_list_item(
    lines: &[&str],
    lead: usize,
    marker_len: usize,
    base_avail: usize,
) -> Vec<String> {
    let first = lines.first().copied().unwrap_or("");
    let marker_end = lead.saturating_add(marker_len).min(first.len());
    let marker = &first[lead..marker_end];
    let first_rest = &first[marker_end..];
    let mut prose_parts: Vec<&str> = Vec::with_capacity(lines.len());
    prose_parts.push(first_rest);
    prose_parts.extend_from_slice(&lines[1..]);

    let hang_cols = lead + marker.chars().count();
    let item_avail = base_avail.saturating_sub(hang_cols).max(MIN_PROSE_AVAIL);
    let tokens = tokenize_prose_lines(&prose_parts);
    let wrapped = wrap_tokens_greedy(&tokens, item_avail, item_avail);
    let lead_pad = " ".repeat(lead);
    if wrapped.is_empty() {
        return vec![format!("{lead_pad}{}", marker.trim_end())];
    }
    let hang_pad = " ".repeat(hang_cols);
    let mut out = Vec::with_capacity(wrapped.len());
    for (idx, row) in wrapped.into_iter().enumerate() {
        if idx == 0 {
            out.push(format!("{lead_pad}{marker}{row}"));
        } else {
            out.push(format!("{hang_pad}{row}"));
        }
    }
    out
}

fn prepend_blockquote(depth: usize, inner: &str) -> String {
    let trimmed = inner.trim_end_matches([' ', '\t']);
    let mut out = String::with_capacity(depth * 2 + trimmed.len());
    for i in 0..depth {
        if i > 0 {
            out.push(' ');
        }
        out.push('>');
    }
    if !trimmed.is_empty() {
        out.push(' ');
        out.push_str(trimmed);
    }
    out
}

/// Performs `O(paragraph_bytes)` cursor-preserving Markdown-aware reflow of
/// the contiguous `//`, `///`, or `//!` comment paragraph at
/// `(cursor_line, cursor_col)` (0-based line and Unicode scalar column).
///
/// Returns `None` when `cursor_line` is out of range, not a standalone line
/// comment, inside a non-reflowable block (code fence, `$$` math block,
/// heading, thematic break, table, indented code, blank comment line), or
/// already canonically formatted with no edit needed.
#[must_use]
pub fn reflow_comment_at_cursor(
    source: &str,
    cursor_line: usize,
    cursor_col: usize,
    max_width: usize,
) -> Option<CommentReflowEdit> {
    let (cur_start, cur_end) = nth_line_byte_bounds(source, cursor_line)?;
    let cur_parsed = parse_raw_comment_line(&source[cur_start..cur_end])?;
    let (block_start_line, block_bounds, block_rows) =
        collect_contiguous_comment_block(source, cursor_line, cur_start, cur_end, cur_parsed);
    let bodies: Vec<&str> = block_rows.iter().map(|r| r.body).collect();
    let rel_cursor = cursor_line - block_start_line;
    let segs = segment_comment_bodies(cur_parsed.prefix, &bodies, true);
    let seg = segs
        .into_iter()
        .find(|s| segment_contains(*s, rel_cursor))?;

    let indent = cur_parsed.indent;
    let prefix = cur_parsed.prefix;
    let base_avail = max_width
        .saturating_sub(indent.len().saturating_add(prefix.len()).saturating_add(1))
        .max(MIN_PROSE_AVAIL);

    match seg {
        CommentSegment::Verbatim { .. } => None,
        CommentSegment::Prose { start, end } => build_prose_cursor_edit(
            source,
            &block_bounds[start..end],
            &block_rows[start..end],
            block_start_line + start,
            rel_cursor - start,
            cursor_col,
            base_avail,
        ),
        CommentSegment::ListItem {
            start,
            end,
            lead,
            marker_len,
        } => build_list_cursor_edit(
            source,
            &block_bounds[start..end],
            &block_rows[start..end],
            block_start_line + start,
            rel_cursor - start,
            cursor_col,
            (lead, marker_len, base_avail),
        ),
        CommentSegment::Blockquote { start, end, depth } => build_blockquote_cursor_edit(
            source,
            &block_bounds[start..end],
            &block_rows[start..end],
            block_start_line + start,
            rel_cursor - start,
            cursor_col,
            (depth, base_avail),
        ),
    }
}

fn segment_contains(seg: CommentSegment, rel_line: usize) -> bool {
    let (s, e) = match seg {
        CommentSegment::Verbatim { start, end }
        | CommentSegment::Prose { start, end }
        | CommentSegment::ListItem { start, end, .. }
        | CommentSegment::Blockquote { start, end, .. } => (start, end),
    };
    rel_line >= s && rel_line < e
}

fn build_prose_cursor_edit(
    source: &str,
    bounds: &[(usize, usize)],
    rows: &[RawCommentLine<'_>],
    start_line: usize,
    rel_line: usize,
    cursor_col: usize,
    base_avail: usize,
) -> Option<CommentReflowEdit> {
    let first = rows.first()?;
    let bodies: Vec<&str> = rows.iter().map(|r| r.body).collect();
    let rel_col = cursor_col.saturating_sub(rows[rel_line].body_start_col);
    let cursor = extract_paragraph_cursor(&bodies, rel_line, rel_col);
    let tokens = tokenize_prose_lines(&bodies);
    let wrapped = wrap_tokens_greedy(&tokens, base_avail, base_avail);
    let content_col = first.indent.len() + first.prefix.len() + 1;
    let emitted: Vec<(usize, String)> = wrapped
        .into_iter()
        .map(|w| {
            (
                content_col,
                format_comment_line(first.indent, first.prefix, &w),
            )
        })
        .collect();
    finalize_cursor_edit(source, bounds, start_line, &emitted, cursor, None)
}

fn build_list_cursor_edit(
    source: &str,
    bounds: &[(usize, usize)],
    rows: &[RawCommentLine<'_>],
    start_line: usize,
    rel_line: usize,
    cursor_col: usize,
    params: (usize, usize, usize),
) -> Option<CommentReflowEdit> {
    let (lead, marker_len, base_avail) = params;
    let first = rows.first()?;
    let bodies: Vec<&str> = rows.iter().map(|r| r.body).collect();
    let marker_end = lead.saturating_add(marker_len).min(first.body.len());
    let marker = &first.body[lead..marker_end];
    let hang_cols = lead + marker.chars().count();
    let first_content_col = first.body_start_col + hang_cols;
    let in_marker = rel_line == 0 && cursor_col <= first_content_col;

    let mut content_slices: Vec<&str> = Vec::with_capacity(bodies.len());
    content_slices.push(&first.body[marker_end..]);
    content_slices.extend_from_slice(&bodies[1..]);
    let rel_col = if rel_line == 0 {
        cursor_col.saturating_sub(first_content_col)
    } else {
        cursor_col.saturating_sub(rows[rel_line].body_start_col)
    };
    let cursor = extract_paragraph_cursor(&content_slices, rel_line, rel_col);
    let reflowed = reflow_list_item(&bodies, lead, marker_len, base_avail);
    let canon_body_col = first.indent.len() + first.prefix.len() + 1;
    let base_col = canon_body_col + hang_cols;
    let emitted: Vec<(usize, String)> = reflowed
        .into_iter()
        .map(|b| {
            (
                base_col,
                format_comment_line(first.indent, first.prefix, &b),
            )
        })
        .collect();
    let shifted_col = if cursor_col >= first.body_start_col {
        cursor_col.saturating_add(canon_body_col.saturating_sub(first.body_start_col))
    } else {
        cursor_col
    };
    let max_col = emitted.first().map_or(0, |(_, l)| l.chars().count());
    let pinned = in_marker.then_some((0, shifted_col.min(max_col)));
    finalize_cursor_edit(source, bounds, start_line, &emitted, cursor, pinned)
}

fn build_blockquote_cursor_edit(
    source: &str,
    bounds: &[(usize, usize)],
    rows: &[RawCommentLine<'_>],
    start_line: usize,
    rel_line: usize,
    cursor_col: usize,
    params: (usize, usize),
) -> Option<CommentReflowEdit> {
    let (depth, base_avail) = params;
    let first = rows.first()?;
    let stripped: Vec<(&str, usize)> = rows
        .iter()
        .map(|r| strip_blockquote_depth(r.body, depth))
        .collect();
    let inner_bodies: Vec<&str> = stripped.iter().map(|&(s, _)| s).collect();
    let inner_segs = segment_comment_bodies(first.prefix, &inner_bodies, false);
    let inner_seg = inner_segs
        .into_iter()
        .find(|s| segment_contains(*s, rel_line))?;
    let (s_start, s_end) = match inner_seg {
        CommentSegment::Prose { start, end } => (start, end),
        CommentSegment::Verbatim { .. }
        | CommentSegment::ListItem { .. }
        | CommentSegment::Blockquote { .. } => return None,
    };
    let sub_bounds = &bounds[s_start..s_end];
    let sub_rows = &rows[s_start..s_end];
    let sub_stripped = &stripped[s_start..s_end];
    let sub_rel = rel_line - s_start;
    let sub_bodies: Vec<&str> = sub_stripped.iter().map(|&(s, _)| s).collect();
    let rel_col =
        cursor_col.saturating_sub(sub_rows[sub_rel].body_start_col + sub_stripped[sub_rel].1);
    let cursor = extract_paragraph_cursor(&sub_bodies, sub_rel, rel_col);
    let q_avail = base_avail.saturating_sub(depth * 2).max(MIN_PROSE_AVAIL);
    let tokens = tokenize_prose_lines(&sub_bodies);
    let wrapped = wrap_tokens_greedy(&tokens, q_avail, q_avail);
    let content_col = first.indent.len() + first.prefix.len() + 1 + depth * 2;
    let emitted: Vec<(usize, String)> = wrapped
        .into_iter()
        .map(|w| {
            let quoted = prepend_blockquote(depth, &w);
            (
                content_col,
                format_comment_line(first.indent, first.prefix, &quoted),
            )
        })
        .collect();
    finalize_cursor_edit(
        source,
        sub_bounds,
        start_line + s_start,
        &emitted,
        cursor,
        None,
    )
}

fn finalize_cursor_edit(
    source: &str,
    bounds: &[(usize, usize)],
    start_line: usize,
    emitted: &[(usize, String)],
    cursor: super::comment_reflow_wrap::ParagraphCursor,
    pinned: Option<(usize, usize)>,
) -> Option<CommentReflowEdit> {
    let &(first_b, _) = bounds.first()?;
    let &(_, last_e) = bounds.last()?;
    let mut replacement = String::with_capacity(last_e.saturating_sub(first_b) + 16);
    for (idx, (_, line)) in emitted.iter().enumerate() {
        if idx > 0 {
            replacement.push('\n');
        }
        replacement.push_str(line);
    }
    let original = source.get(first_b..last_e).unwrap_or("");
    if replacement == original {
        return None;
    }
    let (rel_new_line, new_col) = pinned.unwrap_or_else(|| map_cursor_to_reflowed(emitted, cursor));
    Some(CommentReflowEdit {
        start_line,
        end_line_exclusive: start_line + bounds.len(),
        replacement,
        new_cursor_line: start_line + rel_new_line,
        new_cursor_col: new_col,
    })
}

fn nth_line_byte_bounds(source: &str, target_line: usize) -> Option<(usize, usize)> {
    let bytes = source.as_bytes();
    let mut line_idx = 0usize;
    let mut start = 0usize;
    while line_idx < target_line {
        let nl = bytes[start..].iter().position(|&b| b == b'\n')?;
        start += nl + 1;
        line_idx += 1;
    }
    if start > bytes.len() {
        return None;
    }
    let end = bytes[start..]
        .iter()
        .position(|&b| b == b'\n')
        .map_or(bytes.len(), |nl| start + nl);
    Some((start, end))
}

fn collect_contiguous_comment_block<'a>(
    source: &'a str,
    cursor_line: usize,
    cur_start: usize,
    cur_end: usize,
    cur_parsed: RawCommentLine<'a>,
) -> (usize, Vec<(usize, usize)>, Vec<RawCommentLine<'a>>) {
    let bytes = source.as_bytes();
    let mut back_bounds = Vec::new();
    let mut back_rows = Vec::new();
    let mut scan_start = cur_start;
    while scan_start > 0 {
        let prev_end = scan_start - 1;
        let prev_start = bytes[..prev_end]
            .iter()
            .rposition(|&b| b == b'\n')
            .map_or(0, |nl| nl + 1);
        let Some(parsed) = parse_raw_comment_line(&source[prev_start..prev_end]) else {
            break;
        };
        if parsed.indent != cur_parsed.indent || parsed.prefix != cur_parsed.prefix {
            break;
        }
        back_bounds.push((prev_start, prev_end));
        back_rows.push(parsed);
        scan_start = prev_start;
    }
    let block_start_line = cursor_line - back_rows.len();
    back_bounds.reverse();
    back_rows.reverse();
    back_bounds.push((cur_start, cur_end));
    back_rows.push(cur_parsed);

    let mut scan_end = cur_end;
    while scan_end < bytes.len() {
        let next_start = scan_end + 1;
        let next_end = bytes[next_start..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(bytes.len(), |nl| next_start + nl);
        let Some(parsed) = parse_raw_comment_line(&source[next_start..next_end]) else {
            break;
        };
        if parsed.indent != cur_parsed.indent || parsed.prefix != cur_parsed.prefix {
            break;
        }
        back_bounds.push((next_start, next_end));
        back_rows.push(parsed);
        scan_end = next_end;
    }
    (block_start_line, back_bounds, back_rows)
}
