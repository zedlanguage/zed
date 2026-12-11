//! Single-pass `O(n)` comment and blank-line trivia extractor scanning strictly
//! within inter-token byte gaps (`R9-01b/canon-fmt`, `design/02-03 §§5–6`).
//!
//! Because comments are extracted solely from gaps between non-trivia tokens
//! emitted by [`crate::lex`], `//` and `/*` sequences inside string literals
//! (including triple-quoted and interpolated strings) can never be misread as
//! comments.

#![forbid(unsafe_code)]

use crate::token::{Token, TokenKind};

/// Single preserved source comment (`//`, `///`, or nested `/* ... */`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TriviaComment {
    /// Start byte offset in original source.
    pub(crate) start: u32,
    /// End byte offset in original source.
    pub(crate) end: u32,
    /// Verbatim comment text normalized to LF with trailing line-end spaces stripped.
    pub(crate) text: String,
    /// `true` for `//` or `///` line comments; `false` for `/* ... */` block comments.
    pub(crate) is_line: bool,
    /// `true` iff this comment began on the same line as the immediately preceding
    /// non-trivia token (no `\n` in between) and was the first comment after that token.
    pub(crate) trailing_same_line: bool,
    /// End byte offset of the immediately preceding non-trivia token (`0` if none).
    pub(crate) prev_tok_end: u32,
    /// `true` iff the immediately preceding non-trivia token was `,`.
    pub(crate) after_comma: bool,
    /// `true` iff `>= 2` newlines preceded this comment since the previous token or comment.
    pub(crate) blank_line_before: bool,
    /// `true` iff `>= 2` newlines followed this comment before the next token or comment.
    pub(crate) blank_line_after: bool,
}

/// Complete extracted trivia table for a source file.
#[derive(Clone, Debug, Default)]
pub(crate) struct SourceTrivia {
    pub(crate) comments: Vec<TriviaComment>,
    /// Sorted byte offsets of `\n` characters in the original source.
    newlines: Vec<u32>,
}

impl SourceTrivia {
    /// Extracts all comments and newline positions from `source` using `tokens`
    /// (which must be sorted and terminated by [`TokenKind::Eof`]).
    #[must_use]
    pub(crate) fn extract(source: &str, tokens: &[Token]) -> Self {
        let bytes = source.as_bytes();
        let mut newlines = Vec::with_capacity(bytes.len() / 32 + 1);
        for (i, &b) in bytes.iter().enumerate() {
            if b == b'\n' || (b == b'\r' && bytes.get(i + 1) != Some(&b'\n')) {
                newlines.push(u32::try_from(i).unwrap_or(u32::MAX));
            }
        }
        let mut comments = Vec::new();
        let mut prev_end: usize = 0;
        let mut has_prev_tok = false;
        let mut prev_is_comma = false;

        for tok in tokens {
            let gap_end = tok.span.start.as_usize().min(bytes.len());
            if prev_end < gap_end {
                scan_gap(
                    source,
                    prev_end,
                    gap_end,
                    has_prev_tok,
                    prev_is_comma,
                    &mut comments,
                );
            }
            if tok.kind == TokenKind::Eof {
                break;
            }
            prev_end = tok.span.end.as_usize().min(bytes.len());
            has_prev_tok = true;
            prev_is_comma = tok.kind == TokenKind::Comma;
        }

        Self { comments, newlines }
    }

    /// Returns `true` iff `>= 2` newlines appear in `source[start..end]` (meaning
    /// at least one blank line separated the two byte positions).
    #[must_use]
    pub(crate) fn has_blank_line_between(&self, start: u32, end: u32) -> bool {
        if start >= end {
            return false;
        }
        let lo = self.newlines.partition_point(|&nl| nl < start);
        let hi = self.newlines.partition_point(|&nl| nl < end);
        hi.saturating_sub(lo) >= 2
    }

    /// Returns `true` iff `start` and `end` lie on the same source line (0 newlines between them).
    #[must_use]
    pub(crate) fn same_line(&self, start: u32, end: u32) -> bool {
        if start >= end {
            return true;
        }
        let lo = self.newlines.partition_point(|&nl| nl < start);
        let hi = self.newlines.partition_point(|&nl| nl < end);
        lo == hi
    }
}

fn scan_gap(
    source: &str,
    gap_start: usize,
    gap_end: usize,
    has_prev_tok: bool,
    prev_is_comma: bool,
    out: &mut Vec<TriviaComment>,
) {
    let bytes = source.as_bytes();
    let prev_tok_end = u32::try_from(gap_start).unwrap_or(u32::MAX);
    let mut pos = gap_start;
    let mut nl_since_last: usize = 0;
    let mut first_in_gap = true;
    let first_idx = out.len();

    while pos < gap_end {
        let b = bytes[pos];
        if b == b'\n' || (b == b'\r' && bytes.get(pos + 1) != Some(&b'\n')) {
            nl_since_last += 1;
            pos += 1;
            continue;
        }
        if matches!(b, b' ' | b'\t' | b'\r') {
            pos += 1;
            continue;
        }
        if b == b'/' && pos + 1 < gap_end && bytes[pos + 1] == b'/' {
            let start = pos;
            pos = scan_line_comment_end(bytes, pos + 2, gap_end);
            push_comment(
                out,
                first_idx,
                TriviaComment {
                    start: u32::try_from(start).unwrap_or(u32::MAX),
                    end: u32::try_from(pos).unwrap_or(u32::MAX),
                    text: normalize_comment_text(&source[start..pos]),
                    is_line: true,
                    trailing_same_line: has_prev_tok && first_in_gap && nl_since_last == 0,
                    prev_tok_end,
                    after_comma: prev_is_comma,
                    blank_line_before: nl_since_last >= 2,
                    blank_line_after: false,
                },
            );
            nl_since_last = 0;
            first_in_gap = false;
            continue;
        }
        if b == b'/' && pos + 1 < gap_end && bytes[pos + 1] == b'*' {
            let start = pos;
            pos = scan_block_comment_end(bytes, pos + 2, gap_end);
            push_comment(
                out,
                first_idx,
                TriviaComment {
                    start: u32::try_from(start).unwrap_or(u32::MAX),
                    end: u32::try_from(pos).unwrap_or(u32::MAX),
                    text: normalize_comment_text(&source[start..pos]),
                    is_line: false,
                    trailing_same_line: has_prev_tok && first_in_gap && nl_since_last == 0,
                    prev_tok_end,
                    after_comma: prev_is_comma,
                    blank_line_before: nl_since_last >= 2,
                    blank_line_after: false,
                },
            );
            nl_since_last = 0;
            first_in_gap = false;
            continue;
        }
        pos += 1;
    }

    if out.len() > first_idx
        && nl_since_last >= 2
        && let Some(last) = out.last_mut()
    {
        last.blank_line_after = true;
    }
}

fn scan_line_comment_end(bytes: &[u8], mut pos: usize, gap_end: usize) -> usize {
    while pos < gap_end && !matches!(bytes[pos], b'\n' | b'\r') {
        pos += 1;
    }
    pos
}

fn scan_block_comment_end(bytes: &[u8], mut pos: usize, gap_end: usize) -> usize {
    let mut depth = 1usize;
    while pos < gap_end && depth > 0 {
        if bytes[pos] == b'/' && pos + 1 < gap_end && bytes[pos + 1] == b'*' {
            depth += 1;
            pos += 2;
        } else if bytes[pos] == b'*' && pos + 1 < gap_end && bytes[pos + 1] == b'/' {
            depth -= 1;
            pos += 2;
        } else {
            pos += 1;
        }
    }
    pos
}

fn push_comment(out: &mut Vec<TriviaComment>, first_idx: usize, comment: TriviaComment) {
    if out.len() > first_idx
        && comment.blank_line_before
        && let Some(prev) = out.last_mut()
    {
        prev.blank_line_after = true;
    }
    out.push(comment);
}

fn normalize_comment_text(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let norm = if raw.as_bytes().contains(&b'\r') {
        std::borrow::Cow::Owned(raw.replace("\r\n", "\n").replace('\r', "\n"))
    } else {
        std::borrow::Cow::Borrowed(raw)
    };
    for (idx, line) in norm.split('\n').enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        out.push_str(line.trim_end_matches([' ', '\t']));
    }
    out
}

fn is_anchor_token(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Ident(_)
            | TokenKind::Kw(_)
            | TokenKind::Underscore
            | TokenKind::Question
            | TokenKind::Atom(_)
            | TokenKind::WildAtom
            | TokenKind::Annot(_)
            | TokenKind::Infix(_)
            | TokenKind::IntLit
            | TokenKind::RatLit
            | TokenKind::FloatLit
            | TokenKind::StringLit
    )
}

/// Extracts `(anchor_count, normalized_comment_text)` pairs for every comment in
/// `source`, where `anchor_count` is the count of identifier, literal, and
/// keyword tokens preceding the comment (invariant under canonical formatting).
#[must_use]
pub(crate) fn comment_anchors(source: &str, tokens: &[Token]) -> Vec<(u32, String)> {
    let trivia = SourceTrivia::extract(source, tokens);
    comment_anchors_from_trivia(&trivia, tokens)
}

#[must_use]
pub(crate) fn comment_anchors_from_trivia(
    trivia: &SourceTrivia,
    tokens: &[Token],
) -> Vec<(u32, String)> {
    comment_anchors_excluding(trivia, tokens, &[])
}

#[must_use]
pub(crate) fn comment_anchors_excluding(
    trivia: &SourceTrivia,
    tokens: &[Token],
    excluded_tok_starts: &[u32],
) -> Vec<(u32, String)> {
    let mut out = Vec::with_capacity(trivia.comments.len());
    let mut tok_idx = 0usize;
    let mut excl_idx = 0usize;
    let mut anchor: u32 = 0;
    for comment in &trivia.comments {
        while let Some(tok) = tokens.get(tok_idx) {
            if tok.kind == TokenKind::Eof || tok.span.start.as_usize() >= comment.start as usize {
                break;
            }
            let start = tok.span.start.0;
            while excluded_tok_starts
                .get(excl_idx)
                .is_some_and(|&s| s < start)
            {
                excl_idx += 1;
            }
            let excluded = excluded_tok_starts.get(excl_idx) == Some(&start);
            if !excluded && is_anchor_token(tok.kind) {
                anchor = anchor.saturating_add(1);
            }
            tok_idx += 1;
        }
        out.push((anchor, comment.text.clone()));
    }
    out
}
