//! Triple-quoted canonical dedent validation and direct `${...}` interpolation
//! hole range extraction (`design/02-01 §6.2, §6.4`).

use zed_intern::Interner;
use zed_span::FileId;

use super::{Lexed, Scanner, make_span, make_tok};
use crate::token::{SyntaxError, TokenKind};

/// Lexes the sub-slice `source[start..end]` of an interpolation hole while
/// preserving exact original source byte offsets and avoiding duplicate hygiene
/// diagnostics already emitted by the outer string pass.
pub(crate) fn lex_hole_slice(
    file: FileId,
    source: &str,
    start: usize,
    end: usize,
    interner: &mut Interner,
) -> Lexed {
    let bounded = &source[..end.min(source.len())];
    let mut scanner = Scanner {
        file,
        src: bounded,
        bytes: bounded.as_bytes(),
        pos: start.min(bounded.len()),
        tokens: Vec::with_capacity(end.saturating_sub(start) / 4 + 1),
        errors: Vec::new(),
        suppress_outer_string_errors: true,
    };
    scanner.run(interner);
    scanner.tokens.push(make_tok(
        file,
        scanner.bytes.len(),
        scanner.bytes.len(),
        TokenKind::Eof,
    ));
    Lexed {
        tokens: scanner.tokens,
        errors: scanner.errors,
    }
}

/// Validates canonical dedent indentation rules for a closed `"""..."""` literal.
///
/// Per `design/02-01 §6.2`, dedent applies only when the opening `"""` is
/// followed immediately by a line break and the closing `"""` is preceded on
/// its line exclusively by spaces and tabs (`P`). Every non-blank content line
/// that began outside an interpolation hole must begin with the exact prefix `P`.
pub(super) fn validate_triple_string_dedent(
    file: FileId,
    src: &str,
    open_end: usize,
    close_start: usize,
    outside_line_starts: &[usize],
    errors: &mut Vec<SyntaxError>,
) {
    let bytes = src.as_bytes();
    let Some(first_line_start) = opening_break_end(bytes, open_end, close_start) else {
        return;
    };
    let mut close_line_start = close_start;
    while close_line_start > first_line_start
        && !matches!(bytes[close_line_start - 1], b'\n' | b'\r')
    {
        close_line_start -= 1;
    }
    let prefix = &bytes[close_line_start..close_start];
    if prefix.is_empty() || !prefix.iter().all(|&b| b == b' ' || b == b'\t') {
        return;
    }
    for &line_start in outside_line_starts {
        if line_start < first_line_start || line_start >= close_line_start {
            continue;
        }
        let mut ws_end = line_start;
        while ws_end < close_line_start && matches!(bytes[ws_end], b' ' | b'\t') {
            ws_end += 1;
        }
        if ws_end < close_line_start && matches!(bytes[ws_end], b'\n' | b'\r') {
            continue;
        }
        if !bytes[line_start..close_line_start].starts_with(prefix) {
            let err_end = if ws_end > line_start {
                ws_end
            } else {
                src.get(line_start..)
                    .and_then(|s| s.chars().next())
                    .map_or(line_start, |c| line_start + c.len_utf8())
            };
            errors.push(SyntaxError::InvalidStringIndent {
                reason: "non-blank line does not start with closing `\"\"\"` indentation prefix",
                span: make_span(file, line_start, err_end),
            });
        }
    }
}

fn opening_break_end(bytes: &[u8], open_end: usize, close_start: usize) -> Option<usize> {
    if open_end >= close_start {
        return None;
    }
    match bytes[open_end] {
        b'\r' if open_end + 1 < close_start && bytes[open_end + 1] == b'\n' => Some(open_end + 2),
        b'\n' | b'\r' => Some(open_end + 1),
        _ => None,
    }
}

/// Extracts byte ranges `(hole_start, hole_end)` of every direct top-level
/// `${...}` interpolation hole inside a complete string literal token.
///
/// Fast-exits with zero allocations when the token contains no `"${"`.
/// Uses an explicit stack so deeply nested holes inside inner strings never
/// recurse on the native call stack.
#[must_use]
pub(crate) fn extract_direct_string_holes(
    src: &str,
    tok_start: usize,
    tok_end: usize,
) -> Vec<(usize, usize)> {
    let Some(raw) = src.get(tok_start..tok_end) else {
        return Vec::new();
    };
    if !raw.contains("${") {
        return Vec::new();
    }
    let bytes = src.as_bytes();
    let triple = tok_end >= tok_start + 6 && &bytes[tok_start..tok_start + 3] == b"\"\"\"";
    let delim = if triple { 3 } else { 1 };
    let mut i = tok_start + delim;
    let content_end = tok_end.saturating_sub(delim);
    let mut holes = Vec::new();

    while i < content_end {
        match bytes[i] {
            b'\\' => i = skip_escape(src, i, content_end),
            b'$' if i + 1 < content_end && bytes[i + 1] == b'{' => {
                let hole_start = i + 2;
                let (hole_end, next_i) = skip_balanced_hole(src, hole_start, content_end);
                holes.push((hole_start, hole_end));
                i = next_i;
            }
            _ => i += 1,
        }
    }
    holes
}

fn skip_escape(src: &str, backslash_pos: usize, limit: usize) -> usize {
    let next = backslash_pos + 1;
    if next >= limit {
        return limit;
    }
    src.get(next..limit)
        .and_then(|s| s.chars().next())
        .map_or(limit, |c| (next + c.len_utf8()).min(limit))
}

/// Advances from right after `${` to its matching `}`, handling nested braces,
/// nested single/triple strings (with their own holes), and comments iteratively.
fn skip_balanced_hole(src: &str, hole_start: usize, limit: usize) -> (usize, usize) {
    let bytes = src.as_bytes();
    let mut i = hole_start;
    // Each entry represents an active nested string inside the hole: (triple, brace_depth).
    // When empty, we are directly inside the top-level hole with `outer_braces >= 1`.
    let mut outer_braces = 1usize;
    let mut inner_strings: Vec<(bool, usize)> = Vec::new();

    while i < limit {
        if let Some((triple, brace_depth)) = inner_strings.last_mut()
            && *brace_depth == 0
        {
            if *triple && i + 2 < limit && &bytes[i..i + 3] == b"\"\"\"" {
                i += 3;
                inner_strings.pop();
            } else if !*triple && bytes[i] == b'"' {
                i += 1;
                inner_strings.pop();
            } else if bytes[i] == b'\\' {
                i = skip_escape(src, i, limit);
            } else if bytes[i] == b'$' && i + 1 < limit && bytes[i + 1] == b'{' {
                *brace_depth = 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        match bytes[i] {
            b'{' => {
                if let Some((_, d)) = inner_strings.last_mut() {
                    *d += 1;
                } else {
                    outer_braces += 1;
                }
                i += 1;
            }
            b'}' => {
                if let Some((_, d)) = inner_strings.last_mut() {
                    *d -= 1;
                    i += 1;
                } else {
                    outer_braces -= 1;
                    if outer_braces == 0 {
                        return (i, i + 1);
                    }
                    i += 1;
                }
            }
            b'"' => {
                let inner_triple = i + 2 < limit && &bytes[i..i + 3] == b"\"\"\"";
                i += if inner_triple { 3 } else { 1 };
                inner_strings.push((inner_triple, 0));
            }
            b'/' if i + 1 < limit && bytes[i + 1] == b'/' => {
                i += 2;
                while i < limit && !matches!(bytes[i], b'\n' | b'\r') {
                    i += 1;
                }
            }
            b'/' if i + 1 < limit && bytes[i + 1] == b'*' => {
                i = skip_nested_block_comment(bytes, i, limit);
            }
            _ => i += 1,
        }
    }
    (limit, limit)
}

fn skip_nested_block_comment(bytes: &[u8], start: usize, limit: usize) -> usize {
    let mut i = start + 2;
    let mut depth = 1usize;
    while i < limit && depth > 0 {
        if i + 1 < limit && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            depth += 1;
            i += 2;
        } else if i + 1 < limit && bytes[i] == b'*' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    i
}
