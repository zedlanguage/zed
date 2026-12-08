//! Markdown-aware block segmentation and line-prefix parsing for canonical
//! comment reflow (`design/02-03 §5`).

#![forbid(unsafe_code)]

/// Maximum leading spaces for a CommonMark non-indented block marker.
const MAX_BLOCK_LEAD: usize = 3;

/// Maximum leading spaces recognized before a list marker.
const MAX_LIST_LEAD: usize = 8;

/// Logical Markdown segment within a contiguous same-prefix line-comment block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CommentSegment {
    /// Emitted verbatim without reflow (blank line, code fence, `$$` math,
    /// indented code, ATX heading, thematic break, corpus directive, table).
    Verbatim { start: usize, end: usize },
    /// Plain prose paragraph that unwraps and rewraps cleanly.
    Prose { start: usize, end: usize },
    /// Ordered or unordered Markdown list item with hanging indent.
    ListItem {
        start: usize,
        end: usize,
        lead: usize,
        marker_len: usize,
    },
    /// Contiguous blockquote lines at identical quote nesting `depth >= 1`.
    Blockquote {
        start: usize,
        end: usize,
        depth: usize,
    },
}

/// Returns the canonical line-comment prefix (`"//"`, `"///"`, or `"//!"`)
/// when `raw` is a reflowable line comment, or `None` for block comments and
/// `////...` separator banners.
#[must_use]
pub(crate) fn line_comment_prefix(raw: &str) -> Option<&'static str> {
    if raw.starts_with("////") {
        None
    } else if raw.starts_with("///") {
        Some("///")
    } else if raw.starts_with("//!") {
        Some("//!")
    } else if raw.starts_with("//") {
        Some("//")
    } else {
        None
    }
}

/// Strips `prefix` and at most one canonical separating space from a single
/// line-comment token, trimming trailing horizontal whitespace.
#[must_use]
pub(crate) fn strip_comment_body<'a>(raw: &'a str, prefix: &str) -> &'a str {
    let rest = raw
        .strip_prefix(prefix)
        .unwrap_or(raw)
        .trim_end_matches([' ', '\t', '\r']);
    rest.strip_prefix(' ').unwrap_or(rest)
}

/// Parsed standalone line-comment row from raw source text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RawCommentLine<'a> {
    pub(crate) indent: &'a str,
    pub(crate) prefix: &'static str,
    pub(crate) body: &'a str,
    /// 0-based `char` column where `body` starts on the original line.
    pub(crate) body_start_col: usize,
}

/// Parses a raw source line as a standalone reflowable line comment (`//`,
/// `///`, or `//!` preceded solely by ASCII spaces). Returns `None` for code,
/// trailing comments, block comments, or `////...` banners.
#[must_use]
pub(crate) fn parse_raw_comment_line(raw_line: &str) -> Option<RawCommentLine<'_>> {
    let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
    let ind_len = line.bytes().take_while(|&b| b == b' ').count();
    let indent = &line[..ind_len];
    let after_ind = &line[ind_len..];
    let prefix = line_comment_prefix(after_ind)?;
    let after_prefix = &after_ind[prefix.len()..];
    let has_sp = after_prefix.starts_with(' ');
    let body_raw = if has_sp {
        &after_prefix[1..]
    } else {
        after_prefix
    };
    let body = body_raw.trim_end_matches([' ', '\t']);
    let body_start_col = ind_len + prefix.len() + usize::from(has_sp);
    Some(RawCommentLine {
        indent,
        prefix,
        body,
        body_start_col,
    })
}

/// Formats a single comment body with canonical prefix and zero trailing spaces.
#[must_use]
pub(crate) fn format_comment_line(indent: &str, prefix: &str, body: &str) -> String {
    let trimmed_end = body.trim_end_matches([' ', '\t']);
    if trimmed_end.is_empty() {
        let mut out = String::with_capacity(indent.len() + prefix.len());
        out.push_str(indent);
        out.push_str(prefix);
        out
    } else {
        let mut out = String::with_capacity(indent.len() + prefix.len() + 1 + trimmed_end.len());
        out.push_str(indent);
        out.push_str(prefix);
        out.push(' ');
        out.push_str(trimmed_end);
        out
    }
}

/// Segments a contiguous run of comment bodies sharing `prefix` into
/// Markdown-aware blocks in a single linear `O(n)` pass.
#[must_use]
pub(crate) fn segment_comment_bodies(
    prefix: &str,
    bodies: &[&str],
    allow_quote: bool,
) -> Vec<CommentSegment> {
    let n = bodies.len();
    let mut segs = Vec::new();
    let mut i = 0usize;
    let mut prev_blank_or_start = true;

    while i < n {
        let line = bodies[i];
        if line.trim().is_empty() {
            segs.push(CommentSegment::Verbatim {
                start: i,
                end: i + 1,
            });
            prev_blank_or_start = true;
            i += 1;
            continue;
        }
        if let Some((fch, flen)) = parse_fence_open(line) {
            let end = scan_fence_end(bodies, i, fch, flen);
            segs.push(CommentSegment::Verbatim { start: i, end });
            prev_blank_or_start = false;
            i = end;
            continue;
        }
        if let Some(end) = scan_display_math(bodies, i) {
            segs.push(CommentSegment::Verbatim { start: i, end });
            prev_blank_or_start = false;
            i = end;
            continue;
        }
        if prev_blank_or_start && is_indented_code_line(line) {
            let end = scan_indented_code_end(bodies, i);
            segs.push(CommentSegment::Verbatim { start: i, end });
            prev_blank_or_start = false;
            i = end;
            continue;
        }
        if let Some((seg, next_i)) = scan_non_prose_or_block(prefix, bodies, i, allow_quote) {
            segs.push(seg);
            prev_blank_or_start = false;
            i = next_i;
            continue;
        }
        let mut j = i + 1;
        while j < n && !is_hard_block_start(prefix, bodies[j], allow_quote) {
            j += 1;
        }
        segs.push(CommentSegment::Prose { start: i, end: j });
        prev_blank_or_start = false;
        i = j;
    }
    segs
}

fn scan_non_prose_or_block(
    prefix: &str,
    bodies: &[&str],
    i: usize,
    allow_quote: bool,
) -> Option<(CommentSegment, usize)> {
    let n = bodies.len();
    let line = bodies[i];
    if is_atx_heading(line)
        || is_thematic_or_banner_break(line)
        || (prefix == "//" && is_corpus_layer_directive(line))
    {
        return Some((
            CommentSegment::Verbatim {
                start: i,
                end: i + 1,
            },
            i + 1,
        ));
    }
    if is_table_row(line) {
        let mut j = i + 1;
        while j < n && is_table_row(bodies[j]) {
            j += 1;
        }
        return Some((CommentSegment::Verbatim { start: i, end: j }, j));
    }
    if allow_quote {
        let depth = blockquote_depth(line);
        if depth > 0 {
            let mut j = i + 1;
            while j < n && blockquote_depth(bodies[j]) == depth {
                j += 1;
            }
            return Some((
                CommentSegment::Blockquote {
                    start: i,
                    end: j,
                    depth,
                },
                j,
            ));
        }
    }
    let (lead, marker_len) = parse_list_marker(line)?;
    let mut j = i + 1;
    while j < n && !is_hard_block_start(prefix, bodies[j], allow_quote) {
        j += 1;
    }
    Some((
        CommentSegment::ListItem {
            start: i,
            end: j,
            lead,
            marker_len,
        },
        j,
    ))
}

fn is_hard_block_start(prefix: &str, line: &str, allow_quote: bool) -> bool {
    line.trim().is_empty()
        || parse_fence_open(line).is_some()
        || line.trim_start().starts_with("$$")
        || is_atx_heading(line)
        || is_thematic_or_banner_break(line)
        || (prefix == "//" && is_corpus_layer_directive(line))
        || is_table_row(line)
        || (allow_quote && blockquote_depth(line) > 0)
        || parse_list_marker(line).is_some()
}

fn scan_fence_end(bodies: &[&str], start: usize, fch: char, flen: usize) -> usize {
    let mut j = start + 1;
    while j < bodies.len() {
        let done = is_fence_close(bodies[j], fch, flen);
        j += 1;
        if done {
            break;
        }
    }
    j
}

fn scan_display_math(bodies: &[&str], start: usize) -> Option<usize> {
    let trimmed = bodies[start].trim();
    if !trimmed.starts_with("$$") {
        return None;
    }
    if trimmed.len() >= 4 && trimmed.ends_with("$$") {
        return Some(start + 1);
    }
    let mut j = start + 1;
    while j < bodies.len() {
        let done = bodies[j].trim().ends_with("$$");
        j += 1;
        if done {
            break;
        }
    }
    Some(j)
}

fn scan_indented_code_end(bodies: &[&str], start: usize) -> usize {
    let mut j = start + 1;
    while j < bodies.len() {
        if is_indented_code_line(bodies[j]) {
            j += 1;
        } else if bodies[j].trim().is_empty() {
            let mut k = j + 1;
            while k < bodies.len() && bodies[k].trim().is_empty() {
                k += 1;
            }
            if k < bodies.len() && is_indented_code_line(bodies[k]) {
                j = k + 1;
            } else {
                break;
            }
        } else {
            break;
        }
    }
    j
}

fn parse_fence_open(line: &str) -> Option<(char, usize)> {
    let lead = line.bytes().take_while(|&b| b == b' ').count();
    if lead > MAX_BLOCK_LEAD {
        return None;
    }
    let rest = &line[lead..];
    let first = rest.chars().next()?;
    if first != '`' && first != '~' {
        return None;
    }
    let run = rest.bytes().take_while(|&b| b == first as u8).count();
    if run < 3 {
        return None;
    }
    let info = &rest[run..];
    if first == '`' && info.contains('`') {
        return None;
    }
    Some((first, run))
}

fn is_fence_close(line: &str, fch: char, open_len: usize) -> bool {
    let lead = line.bytes().take_while(|&b| b == b' ').count();
    if lead > MAX_BLOCK_LEAD {
        return false;
    }
    let rest = &line[lead..];
    let run = rest.bytes().take_while(|&b| b == fch as u8).count();
    run >= open_len && rest[run..].trim().is_empty()
}

fn is_indented_code_line(line: &str) -> bool {
    !line.trim().is_empty() && (line.starts_with("    ") || line.starts_with('\t'))
}

fn is_atx_heading(line: &str) -> bool {
    let lead = line.bytes().take_while(|&b| b == b' ').count();
    if lead > MAX_BLOCK_LEAD {
        return false;
    }
    let rest = &line[lead..];
    let hashes = rest.bytes().take_while(|&b| b == b'#').count();
    if !(1..=6).contains(&hashes) {
        return false;
    }
    matches!(rest.as_bytes().get(hashes), None | Some(b' ' | b'\t'))
}

fn is_thematic_or_banner_break(line: &str) -> bool {
    let lead = line.bytes().take_while(|&b| b == b' ').count();
    if lead > MAX_BLOCK_LEAD {
        return false;
    }
    let rest = line[lead..].trim_end();
    let Some(first) = rest.as_bytes().first().copied() else {
        return false;
    };
    if !matches!(first, b'-' | b'*' | b'_' | b'=') {
        return false;
    }
    let mut count = 0usize;
    for b in rest.bytes() {
        if b == first {
            count += 1;
        } else if b != b' ' && b != b'\t' {
            return false;
        }
    }
    count >= 3
}

fn is_corpus_layer_directive(line: &str) -> bool {
    let Some(rest) = line.trim().strip_prefix("layer L") else {
        return false;
    };
    !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit())
}

fn is_table_row(line: &str) -> bool {
    line.trim_start().starts_with('|')
}

/// Counts leading Markdown blockquote `>` depth (0 if not a blockquote line).
/// Requires each `>` marker to be followed by EOL or ASCII space/tab so code
/// operators such as `>=`, `>>`, or `>0` remain ordinary prose.
#[must_use]
pub(crate) fn blockquote_depth(line: &str) -> usize {
    let mut s = line;
    let mut depth = 0usize;
    while depth < 16 {
        let lead = s.bytes().take_while(|&b| b == b' ').count();
        if lead > MAX_BLOCK_LEAD {
            break;
        }
        let rest = &s[lead..];
        let Some(after) = rest.strip_prefix('>') else {
            break;
        };
        if !matches!(after.as_bytes().first(), None | Some(b' ' | b'\t')) {
            break;
        }
        depth += 1;
        s = after.strip_prefix([' ', '\t']).unwrap_or(after);
    }
    depth
}

/// Strips `depth` levels of leading `>` blockquote markers, returning the
/// inner slice and the number of `char` columns stripped.
#[must_use]
pub(crate) fn strip_blockquote_depth(line: &str, depth: usize) -> (&str, usize) {
    let mut s = line;
    let mut cols = 0usize;
    for _ in 0..depth {
        let lead = s.bytes().take_while(|&b| b == b' ').count();
        cols += lead;
        let rest = &s[lead..];
        if let Some(after) = rest.strip_prefix('>')
            && matches!(after.as_bytes().first(), None | Some(b' ' | b'\t'))
        {
            cols += 1;
            if let Some(after_ws) = after.strip_prefix([' ', '\t']) {
                cols += 1;
                s = after_ws;
            } else {
                s = after;
            }
        } else {
            break;
        }
    }
    (s, cols)
}

/// Parses an unordered (`- `, `* `, `+ `) or ordered (`1. `, `1) `) list
/// marker, returning `(leading_spaces, marker_byte_len)`.
#[must_use]
pub(crate) fn parse_list_marker(line: &str) -> Option<(usize, usize)> {
    let lead = line.bytes().take_while(|&b| b == b' ').count();
    if lead > MAX_LIST_LEAD {
        return None;
    }
    let rest = &line[lead..];
    let bytes = rest.as_bytes();
    if bytes.len() >= 2 && matches!(bytes[0], b'-' | b'*' | b'+') && bytes[1] == b' ' {
        return Some((lead, 2));
    }
    let digits = bytes.iter().take_while(|b| b.is_ascii_digit()).count();
    if (1..=4).contains(&digits)
        && bytes.get(digits).is_some_and(|&b| b == b'.' || b == b')')
        && bytes.get(digits + 1) == Some(&b' ')
    {
        return Some((lead, digits + 2));
    }
    None
}
