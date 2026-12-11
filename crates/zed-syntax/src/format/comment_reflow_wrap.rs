//! Atomic inline-span tokenization, idempotent greedy `O(n)` line packing,
//! and cursor-position mapping for Markdown-aware comment reflow
//! (`design/02-03 §5`).

#![forbid(unsafe_code)]

/// Minimum available prose column width on deeply indented comments.
pub(crate) const MIN_PROSE_AVAIL: usize = 20;

/// Tokenizes joined prose lines into non-breaking tokens that preserve inline
/// code spans (`` `...` ``), inline LaTeX math (`$...$`), and Markdown links /
/// cross-links (`[sym]`, `[label][target]`, `[label](url)`) together with
/// directly attached punctuation.
#[must_use]
pub(crate) fn tokenize_prose_lines(lines: &[&str]) -> Vec<String> {
    let cap: usize = lines.iter().map(|l| l.len() + 1).sum();
    let mut joined = String::with_capacity(cap);
    for line in lines {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if !joined.is_empty() {
            joined.push(' ');
        }
        joined.push_str(trimmed);
    }
    tokenize_inline_spans(&joined)
}

/// Splits `text` on ASCII whitespace in strictly worst-case `O(n)` time while
/// keeping balanced inline `` `code` ``, `$math$`, and `[link](url)` /
/// `[label][target]` / `[sym]` spans atomic.
#[must_use]
pub(crate) fn tokenize_inline_spans(text: &str) -> Vec<String> {
    let bytes = text.as_bytes();
    let n = bytes.len();
    let span_end = build_span_end_table(bytes);
    let mut tokens = Vec::new();
    let mut pos = 0usize;
    let mut next_ws = 0usize;

    while pos < n {
        while pos < n && bytes[pos].is_ascii_whitespace() {
            pos += 1;
        }
        if pos >= n {
            break;
        }
        let mut tok = String::new();
        while pos < n && !bytes[pos].is_ascii_whitespace() {
            let b = bytes[pos];
            if b == b'\\' && pos + 1 < n && !bytes[pos + 1].is_ascii_whitespace() {
                tok.push('\\');
                pos += 1;
                let ch = text[pos..].chars().next().unwrap_or(' ');
                tok.push(ch);
                pos += ch.len_utf8();
                continue;
            }
            if b == b'`' {
                let end = span_end.get(pos).copied().unwrap_or(0);
                if end > pos {
                    tok.push_str(&text[pos..end]);
                    pos = end;
                } else {
                    let run = backtick_run_len(bytes, pos);
                    tok.push_str(&text[pos..pos + run]);
                    pos += run;
                }
                continue;
            }
            if b == b'$'
                && let Some(end) = scan_inline_math_span(text, pos)
            {
                push_collapsed_ws(&mut tok, &text[pos..end]);
                pos = end;
                continue;
            }
            if b == b'[' {
                if next_ws <= pos {
                    next_ws = pos + 1;
                    while next_ws < n && !bytes[next_ws].is_ascii_whitespace() {
                        next_ws += 1;
                    }
                }
                if let Some(end) = lookup_link_span(bytes, &span_end, pos, next_ws) {
                    push_collapsed_ws(&mut tok, &text[pos..end]);
                    pos = end;
                    continue;
                }
            }
            let ch = text[pos..].chars().next().unwrap_or(' ');
            tok.push(ch);
            pos += ch.len_utf8();
        }
        if !tok.is_empty() {
            tokens.push(tok);
        }
    }
    tokens
}

fn push_collapsed_ws(dst: &mut String, src: &str) {
    let mut prev_ws = false;
    for ch in src.chars() {
        if ch.is_ascii_whitespace() {
            if !prev_ws {
                dst.push(' ');
                prev_ws = true;
            }
        } else {
            dst.push(ch);
            prev_ws = false;
        }
    }
}

fn backtick_run_len(bytes: &[u8], start: usize) -> usize {
    bytes[start..].iter().take_while(|&&b| b == b'`').count()
}

fn index_backtick_spans(bytes: &[u8], span_end: &mut [usize]) {
    let mut runs: Vec<(usize, usize)> = Vec::new();
    let mut pos = 0usize;
    while pos < bytes.len() {
        if bytes[pos] == b'`' {
            let run = backtick_run_len(bytes, pos);
            runs.push((pos, run));
            pos += run;
        } else {
            pos += 1;
        }
    }
    if runs.len() < 2 {
        return;
    }
    let (mut max1, mut max2) = (0usize, 0usize);
    for &(_, len) in &runs {
        if len >= max1 {
            max2 = max1;
            max1 = len;
        } else if len > max2 {
            max2 = len;
        }
    }
    let mut next_of_len = vec![usize::MAX; max2 + 1];
    for (idx, &(start, len)) in runs.iter().enumerate().rev() {
        if len <= max2 {
            let next_idx = next_of_len[len];
            if next_idx != usize::MAX {
                span_end[start] = runs[next_idx].0 + len;
            }
            next_of_len[len] = idx;
        }
    }
}

fn index_bracket_spans(bytes: &[u8], span_end: &mut [usize]) {
    let mut stack: Vec<usize> = Vec::new();
    let mut pos = 0usize;
    while pos < bytes.len() {
        match bytes[pos] {
            b'\\' if pos + 1 < bytes.len() => pos += 2,
            b'`' => {
                let end = span_end[pos];
                pos = if end > pos {
                    end
                } else {
                    pos + backtick_run_len(bytes, pos)
                };
            }
            b'[' => {
                stack.push(pos);
                pos += 1;
            }
            b']' => {
                if let Some(open) = stack.pop() {
                    span_end[open] = pos + 1;
                }
                pos += 1;
            }
            _ => pos += 1,
        }
    }
}

fn index_paren_spans(bytes: &[u8], span_end: &mut [usize]) {
    let mut stack: Vec<usize> = Vec::new();
    let mut pos = 0usize;
    while pos < bytes.len() {
        match bytes[pos] {
            b'\\' if pos + 1 < bytes.len() => pos += 2,
            b'(' => {
                stack.push(pos);
                pos += 1;
            }
            b')' => {
                if let Some(open) = stack.pop() {
                    span_end[open] = pos + 1;
                }
                pos += 1;
            }
            _ => pos += 1,
        }
    }
}

fn build_span_end_table(bytes: &[u8]) -> Vec<usize> {
    let (mut has_bt, mut has_br, mut has_par) = (false, false, false);
    for &b in bytes {
        match b {
            b'`' => has_bt = true,
            b'[' => has_br = true,
            b'(' => has_par = true,
            _ => {}
        }
    }
    if !has_bt && !has_br {
        return Vec::new();
    }
    let mut span_end = vec![0usize; bytes.len()];
    if has_bt {
        index_backtick_spans(bytes, &mut span_end);
    }
    if has_br {
        index_bracket_spans(bytes, &mut span_end);
        if has_par {
            index_paren_spans(bytes, &mut span_end);
        }
    }
    span_end
}

fn scan_inline_math_span(text: &str, start: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    if bytes.get(start + 1) == Some(&b'$') {
        return None;
    }
    let next = *bytes.get(start + 1)?;
    if next.is_ascii_whitespace() {
        return None;
    }
    let mut pos = start + 1;
    let mut escaped = false;
    while pos < bytes.len() {
        let b = bytes[pos];
        if escaped {
            escaped = false;
            pos += 1;
            continue;
        }
        if b == b'\\' {
            escaped = true;
            pos += 1;
            continue;
        }
        if b == b'$' {
            let prev_ws = bytes[pos - 1].is_ascii_whitespace();
            let next_digit = bytes.get(pos + 1).is_some_and(u8::is_ascii_digit);
            if !prev_ws && !next_digit && bytes.get(pos + 1) != Some(&b'$') {
                return Some(pos + 1);
            }
            return None;
        }
        pos += 1;
    }
    None
}

fn lookup_link_span(
    bytes: &[u8],
    span_end: &[usize],
    start: usize,
    next_ws: usize,
) -> Option<usize> {
    let mid = span_end.get(start).copied().unwrap_or(0);
    if mid <= start + 2 {
        return None;
    }
    if matches!(bytes.get(mid), Some(b'(' | b'[')) {
        let end = span_end.get(mid).copied().unwrap_or(0);
        if end > mid {
            return Some(end);
        }
    }
    let inner_end = mid - 1;
    let inner_len = inner_end - (start + 1);
    if next_ws >= inner_end || inner_len <= 40 {
        Some(mid)
    } else {
        None
    }
}

/// Returns `true` iff placing `tok` at column 0 of a wrapped continuation line
/// could be re-parsed on pass 2 as a Markdown block marker (list item,
/// heading, blockquote, table, fence, math block, thematic break, or corpus
/// layer directive).
#[must_use]
fn starts_markdown_block_trigger(tok: &str) -> bool {
    if matches!(tok, "+" | ">" | "layer") {
        return true;
    }
    if tok.starts_with('|')
        || tok.starts_with("```")
        || tok.starts_with("~~~")
        || tok.starts_with("$$")
    {
        return true;
    }
    let bytes = tok.as_bytes();
    if !bytes.is_empty() && bytes.len() <= 6 && bytes.iter().all(|&b| b == b'#') {
        return true;
    }
    if !bytes.is_empty()
        && matches!(bytes[0], b'-' | b'*' | b'_' | b'=')
        && bytes.iter().all(|&b| b == bytes[0])
    {
        return true;
    }
    let digits = bytes.iter().take_while(|b| b.is_ascii_digit()).count();
    (1..=4).contains(&digits) && bytes.len() == digits + 1 && matches!(bytes[digits], b'.' | b')')
}

/// Greedily packs `tokens` onto lines up to `first_avail` (line 0) and
/// `cont_avail` (lines `1..`), avoiding placing a bare Markdown block-trigger
/// token at the start of a continuation line so formatting is strictly
/// idempotent (`wrap(wrap(x)) == wrap(x)`).
#[must_use]
pub(crate) fn wrap_tokens_greedy(
    tokens: &[String],
    first_avail: usize,
    cont_avail: usize,
) -> Vec<String> {
    if tokens.is_empty() {
        return Vec::new();
    }
    let mut lines: Vec<Vec<&str>> = Vec::new();
    let mut cur: Vec<&str> = Vec::new();
    let mut cur_w = 0usize;

    for tok in tokens {
        let tw = tok.chars().count();
        let avail = if lines.is_empty() {
            first_avail
        } else {
            cont_avail
        };
        if cur.is_empty() {
            cur.push(tok.as_str());
            cur_w = tw;
            continue;
        }
        if cur_w + 1 + tw <= avail {
            cur.push(tok.as_str());
            cur_w += 1 + tw;
            continue;
        }
        if starts_markdown_block_trigger(tok) {
            if cur.len() >= 2
                && cur
                    .last()
                    .is_some_and(|w| !starts_markdown_block_trigger(w))
            {
                let carried = cur.pop().unwrap_or("");
                lines.push(cur);
                cur = vec![carried, tok.as_str()];
                cur_w = carried.chars().count() + 1 + tw;
            } else {
                cur.push(tok.as_str());
                cur_w += 1 + tw;
            }
            continue;
        }
        lines.push(cur);
        cur = vec![tok.as_str()];
        cur_w = tw;
    }
    if !cur.is_empty() {
        lines.push(cur);
    }
    lines.into_iter().map(|ws| ws.join(" ")).collect()
}

/// Cursor metadata extracted from an editable paragraph prior to reflow.
pub(crate) struct ParagraphCursor {
    /// Number of non-whitespace `char`s strictly before the cursor in the segment.
    pub(crate) non_ws_before: usize,
    /// `true` iff the cursor sits immediately after horizontal whitespace on its line.
    pub(crate) after_space: bool,
    /// `true` iff at least one non-whitespace `char` follows the cursor in the segment.
    pub(crate) has_non_ws_after: bool,
}

/// Extracts [`ParagraphCursor`] from `content_lines` (one per source row, with
/// comment prefix, blockquote markers, and line-0 list marker already stripped)
/// at `(rel_line, rel_col)`.
#[must_use]
pub(crate) fn extract_paragraph_cursor(
    content_lines: &[&str],
    rel_line: usize,
    rel_col: usize,
) -> ParagraphCursor {
    let mut non_ws_before = 0usize;
    let mut after_space = false;
    let mut has_non_ws_after = false;

    for (idx, &line) in content_lines.iter().enumerate() {
        if idx < rel_line {
            non_ws_before += line.chars().filter(|c| !c.is_whitespace()).count();
        } else if idx == rel_line {
            let mut prev_ws = false;
            let mut seen_any_non_ws_on_line = false;
            let mut col = 0usize;
            for ch in line.chars() {
                if col < rel_col {
                    if ch.is_whitespace() {
                        prev_ws = true;
                    } else {
                        non_ws_before += 1;
                        seen_any_non_ws_on_line = true;
                        prev_ws = false;
                    }
                } else if !ch.is_whitespace() {
                    has_non_ws_after = true;
                }
                col += 1;
            }
            if rel_col > col {
                prev_ws = seen_any_non_ws_on_line || non_ws_before > 0;
            }
            after_space = prev_ws && non_ws_before > 0;
        } else if line.chars().any(|c| !c.is_whitespace()) {
            has_non_ws_after = true;
        }
    }
    ParagraphCursor {
        non_ws_before,
        after_space,
        has_non_ws_after,
    }
}

/// Maps `cursor` onto reflowed lines `(content_start_col, full_line)` returning
/// `(rel_new_line, new_col)`.
#[must_use]
pub(crate) fn map_cursor_to_reflowed(
    emitted: &[(usize, String)],
    cursor: ParagraphCursor,
) -> (usize, usize) {
    let Some((first_start, _)) = emitted.first() else {
        return (0, 0);
    };
    if cursor.non_ws_before == 0 {
        return (0, *first_start);
    }
    let want_next_word = cursor.after_space && cursor.has_non_ws_after;
    let mut seen = 0usize;
    let mut after_target: Option<(usize, usize)> = None;

    for (line_idx, (content_start, line)) in emitted.iter().enumerate() {
        for (col, ch) in line.chars().enumerate() {
            if col >= *content_start && !ch.is_whitespace() {
                if want_next_word && seen == cursor.non_ws_before {
                    return (line_idx, col);
                }
                seen += 1;
                if seen == cursor.non_ws_before {
                    after_target = Some((line_idx, col + 1));
                    if !want_next_word {
                        return (line_idx, col + 1);
                    }
                }
            }
        }
    }
    let last_idx = emitted.len() - 1;
    let end_pos = (last_idx, emitted[last_idx].1.chars().count());
    after_target.unwrap_or(end_pos)
}
