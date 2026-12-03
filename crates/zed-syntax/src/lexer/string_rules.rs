//! Triple-quoted canonical dedent validation and single-pass `O(n)` nested
//! `${...}` interpolation scanning (`design/02-01 §6.2, §6.4`).

use zed_intern::Interner;
use zed_span::FileId;

use super::string_decode::analyze_triple_dedent;
use super::{Lexed, Scanner, make_span, make_tok};
use crate::token::{SyntaxError, Token, TokenKind};

/// Pre-lexed `${...}` interpolation hole produced during a single-pass string scan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ScannedHole {
    /// Original byte offset right after `${`.
    pub(crate) start: usize,
    /// Original byte offset of the matching `}`.
    pub(crate) end: usize,
    /// Hole tokens (terminated by `TokenKind::Eof`) with nested strings collapsed
    /// into single `TokenKind::StringLit` tokens.
    pub(crate) tokens: Vec<Token>,
    /// Hole-local lexical errors in source order.
    pub(crate) errors: Vec<SyntaxError>,
}

/// Raw piece of a scanned string literal prior to dedent/escape decoding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ScannedPiece {
    /// Raw byte range `(start, end)` of literal string text.
    Lit(usize, usize),
    /// Pre-lexed `${...}` interpolation hole.
    Hole(ScannedHole),
}

/// Single string literal node discovered during a single-pass `O(n)` scan of an
/// outer interpolated string token (sorted strictly by `span_start`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ScannedString {
    /// Opening quote byte offset.
    pub(crate) span_start: usize,
    /// Byte offset immediately after closing quote(s).
    pub(crate) span_end: usize,
    /// Byte offset immediately after opening quote(s).
    pub(crate) open_end: usize,
    /// Byte offset of closing quote(s).
    pub(crate) close_start: usize,
    /// True for `"""..."""`, false for `"..."`.
    pub(crate) triple: bool,
    /// True when this string contains at least one direct unescaped `${...}` hole.
    pub(crate) has_hole: bool,
    /// Alternating raw literal byte ranges and pre-lexed holes (empty when `!has_hole`).
    pub(crate) pieces: Vec<ScannedPiece>,
}

/// Lexes a non-string code sub-slice `source[start..end]` inside an interpolation
/// hole while preserving exact original source byte offsets and suppressing
/// duplicate outer-string hygiene diagnostics.
pub(crate) fn lex_hole_slice(
    file: FileId,
    source: &str,
    start: usize,
    end: usize,
    interner: &mut Interner,
) -> Lexed {
    let bounded = &source[..end.min(source.len())];
    let pos = start.min(bounded.len());
    let mut scanner = Scanner {
        file,
        src: bounded,
        bytes: bounded.as_bytes(),
        pos,
        tokens: Vec::with_capacity(bounded.len().saturating_sub(pos) / 4 + 1),
        errors: Vec::new(),
        suppress_outer_string_errors: true,
    };
    scanner.run(interner);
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
    let Some(dedent) = analyze_triple_dedent(bytes, open_end, close_start) else {
        return;
    };
    if dedent.prefix.is_empty() {
        return;
    }
    let first_line_start = dedent.first_line_start;
    let close_line_start = dedent.close_line_start;
    let prefix = dedent.prefix;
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

struct ScanFrame {
    node_idx: usize,
    span_start: usize,
    open_end: usize,
    triple: bool,
    brace_depth: usize,
    chunk_start: usize,
    hole_start: usize,
    code_start: usize,
    has_hole: bool,
    pieces: Vec<ScannedPiece>,
    hole_tokens: Vec<Token>,
    hole_errors: Vec<SyntaxError>,
}

impl ScanFrame {
    fn open(node_idx: usize, span_start: usize, triple: bool) -> Self {
        let open_end = span_start + if triple { 3 } else { 1 };
        Self {
            node_idx,
            span_start,
            open_end,
            triple,
            brace_depth: 0,
            chunk_start: open_end,
            hole_start: 0,
            code_start: 0,
            has_hole: false,
            pieces: Vec::new(),
            hole_tokens: Vec::new(),
            hole_errors: Vec::new(),
        }
    }

    fn into_node(mut self, close_start: usize, span_end: usize) -> ScannedString {
        if self.has_hole {
            self.pieces
                .push(ScannedPiece::Lit(self.chunk_start, close_start));
        } else {
            self.pieces.clear();
        }
        ScannedString {
            span_start: self.span_start,
            span_end,
            open_end: self.open_end,
            close_start,
            triple: self.triple,
            has_hole: self.has_hole,
            pieces: self.pieces,
        }
    }
}

struct ScanCtx<'a> {
    file: FileId,
    src: &'a str,
    bytes: &'a [u8],
    limit: usize,
}

/// Scans an outer string token `tok_start..tok_end` in a single `O(n)` forward
/// pass, extracting every direct and nested `${...}` interpolation hole and
/// pre-lexing each non-string hole code slice once without re-scanning inner
/// strings at any nesting depth.
///
/// Fast-exits with zero allocations when the token contains no unescaped `"${"`.
#[must_use]
pub(crate) fn extract_direct_string_holes(
    file: FileId,
    src: &str,
    tok_start: usize,
    tok_end: usize,
    interner: &mut Interner,
) -> Vec<ScannedString> {
    let Some(raw) = src.get(tok_start..tok_end) else {
        return Vec::new();
    };
    if !raw.contains("${") {
        return Vec::new();
    }
    let ctx = ScanCtx {
        file,
        src,
        bytes: src.as_bytes(),
        limit: tok_end,
    };
    let root_triple = tok_end >= tok_start + 6 && &ctx.bytes[tok_start..tok_start + 3] == b"\"\"\"";
    let mut nodes: Vec<Option<ScannedString>> = vec![None];
    let mut stack = vec![ScanFrame::open(0, tok_start, root_triple)];
    let mut i = stack[0].open_end;

    while i < ctx.limit {
        let Some(in_text) = stack.last().map(|f| f.brace_depth == 0) else {
            break;
        };
        i = if in_text {
            step_scan_text(&ctx, i, &mut stack, &mut nodes)
        } else {
            step_scan_hole(&ctx, i, interner, &mut stack, &mut nodes)
        };
    }
    while let Some(mut frame) = stack.pop() {
        if frame.brace_depth > 0 {
            close_hole_at(&ctx, ctx.limit, interner, &mut frame);
        }
        let idx = frame.node_idx;
        if let Some(slot) = nodes.get_mut(idx) {
            *slot = Some(frame.into_node(ctx.limit, ctx.limit));
        }
    }
    if !nodes[0].as_ref().is_some_and(|n| n.has_hole) {
        return Vec::new();
    }
    nodes.into_iter().flatten().collect()
}

fn step_scan_text(
    ctx: &ScanCtx<'_>,
    i: usize,
    stack: &mut Vec<ScanFrame>,
    nodes: &mut [Option<ScannedString>],
) -> usize {
    let triple = stack.last().is_some_and(|f| f.triple);
    let close_len = if triple && i + 2 < ctx.limit && &ctx.bytes[i..i + 3] == b"\"\"\"" {
        3
    } else if !triple && ctx.bytes[i] == b'"' {
        1
    } else {
        0
    };
    if close_len > 0 {
        let span_end = i + close_len;
        if let Some(frame) = stack.pop() {
            let span_start = frame.span_start;
            let idx = frame.node_idx;
            if let Some(slot) = nodes.get_mut(idx) {
                *slot = Some(frame.into_node(i, span_end));
            }
            if let Some(parent) = stack.last_mut() {
                parent.hole_tokens.push(make_tok(
                    ctx.file,
                    span_start,
                    span_end,
                    TokenKind::StringLit,
                ));
                parent.code_start = span_end;
            }
        }
        return span_end;
    }
    match ctx.bytes[i] {
        b'\\' => skip_escape(ctx.src, i, ctx.limit),
        b'$' if i + 1 < ctx.limit && ctx.bytes[i + 1] == b'{' => {
            let hole_start = i + 2;
            if let Some(frame) = stack.last_mut() {
                frame.has_hole = true;
                frame.pieces.push(ScannedPiece::Lit(frame.chunk_start, i));
                frame.brace_depth = 1;
                frame.hole_start = hole_start;
                frame.code_start = hole_start;
                frame.hole_tokens.clear();
                frame.hole_errors.clear();
            }
            hole_start
        }
        _ => i + 1,
    }
}

fn step_scan_hole(
    ctx: &ScanCtx<'_>,
    mut i: usize,
    interner: &mut Interner,
    stack: &mut Vec<ScanFrame>,
    nodes: &mut Vec<Option<ScannedString>>,
) -> usize {
    match ctx.bytes[i] {
        b'{' => {
            if let Some(frame) = stack.last_mut() {
                frame.brace_depth += 1;
            }
            i + 1
        }
        b'}' => {
            let closing_hole = stack.last().is_some_and(|f| f.brace_depth == 1);
            if let Some(frame) = stack.last_mut() {
                if closing_hole {
                    close_hole_at(ctx, i, interner, frame);
                    frame.brace_depth = 0;
                    frame.chunk_start = i + 1;
                } else {
                    frame.brace_depth = frame.brace_depth.saturating_sub(1);
                }
            }
            i + 1
        }
        b'"' => {
            if let Some(frame) = stack.last_mut() {
                flush_code_slice(ctx, i, interner, frame);
            }
            let inner_triple = i + 2 < ctx.limit && &ctx.bytes[i..i + 3] == b"\"\"\"";
            let child_idx = nodes.len();
            nodes.push(None);
            let child = ScanFrame::open(child_idx, i, inner_triple);
            let next_i = child.open_end;
            stack.push(child);
            next_i
        }
        b'/' if i + 1 < ctx.limit && ctx.bytes[i + 1] == b'/' => {
            i += 2;
            while i < ctx.limit && !matches!(ctx.bytes[i], b'\n' | b'\r') {
                i += 1;
            }
            i
        }
        b'/' if i + 1 < ctx.limit && ctx.bytes[i + 1] == b'*' => {
            skip_nested_block_comment(ctx.bytes, i, ctx.limit)
        }
        _ => i + 1,
    }
}

fn flush_code_slice(ctx: &ScanCtx<'_>, end: usize, interner: &mut Interner, frame: &mut ScanFrame) {
    if frame.code_start < end {
        let lexed =
            crate::lexer::lex_hole_slice(ctx.file, ctx.src, frame.code_start, end, interner);
        frame.hole_tokens.extend(lexed.tokens);
        frame.hole_errors.extend(lexed.errors);
    }
    frame.code_start = end;
}

fn close_hole_at(
    ctx: &ScanCtx<'_>,
    hole_end: usize,
    interner: &mut Interner,
    frame: &mut ScanFrame,
) {
    flush_code_slice(ctx, hole_end, interner, frame);
    frame
        .hole_tokens
        .push(make_tok(ctx.file, hole_end, hole_end, TokenKind::Eof));
    let tokens = std::mem::take(&mut frame.hole_tokens);
    let errors = std::mem::take(&mut frame.hole_errors);
    frame.pieces.push(ScannedPiece::Hole(ScannedHole {
        start: frame.hole_start,
        end: hole_end,
        tokens,
        errors,
    }));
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extract_direct_string_holes_handles_truncated_and_oob_inputs() {
        let mut interner = Interner::new();
        assert!(extract_direct_string_holes(FileId(0), "\"hi\"", 10, 20, &mut interner).is_empty());
        let trunc = "\"a${x";
        let nodes = extract_direct_string_holes(FileId(0), trunc, 0, trunc.len(), &mut interner);
        assert_eq!(nodes.len(), 1);
        assert!(nodes[0].has_hole);
        let trail_esc = "\"a\\";
        assert_eq!(skip_escape(trail_esc, 2, trail_esc.len()), trail_esc.len());
    }
}
