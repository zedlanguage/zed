//! Normative string literal dedent (`design/02-01 §6.2`), escape decoding
//! (`§6.3`), and interpolation segment splitting (`§6.4`) shared across the
//! lexer, parser, type checker, partial evaluator, and kernel/ZIR lowering.

use zed_intern::Interner;
use zed_span::FileId;

use super::string_rules::{ScannedPiece, ScannedString};
use crate::token::{SyntaxError, Token};

/// Validated triple-quoted canonical dedent geometry for a closed `"""..."""` literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct TripleDedent<'a> {
    /// Byte offset immediately after the opening structural line break.
    pub(crate) first_line_start: usize,
    /// Byte offset at the start of the closing `"""` line (beginning of `prefix`).
    pub(crate) close_line_start: usize,
    /// Byte offset at the end of content (before the closing structural line break).
    pub(crate) content_end: usize,
    /// Exact space/tab indentation prefix preceding the closing `"""`.
    pub(crate) prefix: &'a [u8],
}

/// One raw segment extracted from an interpolated string literal token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RawStringSegment {
    /// Dedented and escape-decoded literal text chunk.
    Literal(String),
    /// Pre-lexed `${...}` interpolation hole with exact source offsets,
    /// `Eof`-terminated tokens, and hole-local lexical errors.
    Hole {
        start: usize,
        end: usize,
        tokens: Vec<Token>,
        errors: Vec<SyntaxError>,
    },
}

/// Analyzes whether a closed `"""..."""` token (`open_end..close_start`) matches
/// the canonical dedent shape of `design/02-01 §6.2`.
pub(crate) fn analyze_triple_dedent(
    bytes: &[u8],
    open_end: usize,
    close_start: usize,
) -> Option<TripleDedent<'_>> {
    let first_line_start = opening_break_end(bytes, open_end, close_start)?;
    let mut close_line_start = close_start;
    while close_line_start > first_line_start
        && !matches!(bytes[close_line_start - 1], b'\n' | b'\r')
    {
        close_line_start -= 1;
    }
    let prefix = &bytes[close_line_start..close_start];
    if !prefix.iter().all(|&b| b == b' ' || b == b'\t') {
        return None;
    }
    let content_end = if close_line_start == first_line_start {
        first_line_start
    } else if close_line_start >= first_line_start + 2
        && bytes[close_line_start - 2] == b'\r'
        && bytes[close_line_start - 1] == b'\n'
    {
        close_line_start - 2
    } else {
        close_line_start - 1
    };
    Some(TripleDedent {
        first_line_start,
        close_line_start,
        content_end,
        prefix,
    })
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

/// Decodes a raw Zed string literal (`"..."` or `"""..."""`), applying canonical
/// triple-string dedent (`design/02-01 §6.2`) **before** escape decoding (`§6.3`).
#[must_use]
pub fn decode_string_literal(raw: &str) -> Option<String> {
    if raw.len() >= 6 && raw.starts_with("\"\"\"") && raw.ends_with("\"\"\"") {
        let open_end = 3;
        let close_start = raw.len() - 3;
        if let Some(dedent) = analyze_triple_dedent(raw.as_bytes(), open_end, close_start) {
            let mut at_line_start = true;
            let content = &raw[dedent.first_line_start..dedent.content_end];
            let stripped = dedent_chunk(content, dedent.prefix, &mut at_line_start, false);
            return decode_escapes(&stripped);
        }
        return decode_escapes(&normalize_line_breaks(&raw[open_end..close_start]));
    }
    let inner = if raw.len() >= 2 && raw.starts_with('"') && raw.ends_with('"') {
        &raw[1..raw.len() - 1]
    } else {
        raw
    };
    decode_escapes(inner)
}

fn normalize_line_breaks(s: &str) -> std::borrow::Cow<'_, str> {
    if !s.as_bytes().contains(&b'\r') {
        return std::borrow::Cow::Borrowed(s);
    }
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\r' {
            out.push('\n');
            i += if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                2
            } else {
                1
            };
        } else {
            let start = i;
            while i < bytes.len() && bytes[i] != b'\r' {
                i += 1;
            }
            out.push_str(&s[start..i]);
        }
    }
    std::borrow::Cow::Owned(out)
}

/// Splits an outer interpolated string token and all nested string literals inside
/// its `${...}` holes in a single `O(n)` pass, caching nested string segments in
/// a scoped RAII plan so recursive hole parsing never re-scans inner strings.
///
/// Returns `(segments, is_nested, plan_guard)` where `segments` is empty for
/// non-interpolated literals and `plan_guard` clears the nested plan on drop.
#[must_use]
pub(crate) fn extract_string_segments(
    file: FileId,
    src: &str,
    tok_start: usize,
    tok_end: usize,
    interner: &mut Interner,
) -> (Vec<RawStringSegment>, bool, InterpPlanGuard) {
    if let Some(segs) = take_planned_segments(tok_start, tok_end) {
        return (segs, true, InterpPlanGuard::noop());
    }
    let scanned =
        crate::lexer::extract_direct_string_holes(file, src, tok_start, tok_end, interner);
    if scanned.is_empty() {
        return (Vec::new(), false, InterpPlanGuard::noop());
    }
    let mut iter = scanned.into_iter();
    let root = iter
        .next()
        .map_or_else(Vec::new, |node| decode_scanned_string(src, node));
    let children: Vec<PlannedEntry> = iter
        .map(|node| {
            let (s, e) = (node.span_start, node.span_end);
            (s, e, Some(decode_scanned_string(src, node)))
        })
        .collect();
    let guard = if children.is_empty() {
        InterpPlanGuard::noop()
    } else {
        InterpPlanGuard::install(children)
    };
    (root, false, guard)
}

type PlannedEntry = (usize, usize, Option<Vec<RawStringSegment>>);

std::thread_local! {
    static ACTIVE_INTERP_PLAN: std::cell::RefCell<Option<Vec<PlannedEntry>>> =
        const { std::cell::RefCell::new(None) };
}

/// Scoped RAII guard restoring the thread-local nested interpolation plan on exit.
pub(crate) struct InterpPlanGuard {
    active: bool,
    prev: Option<Vec<PlannedEntry>>,
}

impl InterpPlanGuard {
    const fn noop() -> Self {
        Self {
            active: false,
            prev: None,
        }
    }

    fn install(entries: Vec<PlannedEntry>) -> Self {
        let prev = ACTIVE_INTERP_PLAN.with(|cell| cell.borrow_mut().replace(entries));
        Self { active: true, prev }
    }
}

impl Drop for InterpPlanGuard {
    fn drop(&mut self) {
        if self.active {
            let prev = self.prev.take();
            ACTIVE_INTERP_PLAN.with(|cell| {
                *cell.borrow_mut() = prev;
            });
        }
    }
}

fn take_planned_segments(start: usize, end: usize) -> Option<Vec<RawStringSegment>> {
    ACTIVE_INTERP_PLAN.with(|cell| {
        let mut guard = cell.borrow_mut();
        let entries = guard.as_mut()?;
        let idx = entries.binary_search_by_key(&start, |e| e.0).ok()?;
        let entry = entries.get_mut(idx)?;
        (entry.1 == end).then(|| entry.2.take()).flatten()
    })
}

fn decode_scanned_string(src: &str, node: ScannedString) -> Vec<RawStringSegment> {
    if !node.has_hole {
        return Vec::new();
    }
    let bytes = src.as_bytes();
    let (content_start, content_end, prefix) = if node.triple {
        if let Some(d) = analyze_triple_dedent(bytes, node.open_end, node.close_start) {
            (d.first_line_start, d.content_end, Some(d.prefix))
        } else {
            (node.open_end, node.close_start, None)
        }
    } else {
        (node.open_end, node.close_start, None)
    };
    let piece_count = node.pieces.len();
    let mut segments = Vec::with_capacity(piece_count);
    let mut at_line_start = true;
    for (idx, piece) in node.pieces.into_iter().enumerate() {
        match piece {
            ScannedPiece::Lit(raw_s, raw_e) => {
                let s = raw_s.clamp(content_start, content_end);
                let e = raw_e.clamp(s, content_end);
                let followed_by_hole = idx + 1 < piece_count;
                push_literal_chunk(
                    &src[s..e],
                    prefix,
                    &mut at_line_start,
                    followed_by_hole,
                    &mut segments,
                );
            }
            ScannedPiece::Hole(h) => {
                segments.push(RawStringSegment::Hole {
                    start: h.start,
                    end: h.end,
                    tokens: h.tokens,
                    errors: h.errors,
                });
                at_line_start = false;
            }
        }
    }
    segments
}

fn push_literal_chunk(
    chunk: &str,
    prefix: Option<&[u8]>,
    at_line_start: &mut bool,
    followed_by_hole: bool,
    out: &mut Vec<RawStringSegment>,
) {
    if chunk.is_empty() {
        return;
    }
    let decoded = if let Some(pref) = prefix {
        let stripped = dedent_chunk(chunk, pref, at_line_start, followed_by_hole);
        decode_escapes(&stripped).unwrap_or(stripped)
    } else {
        let norm = normalize_line_breaks(chunk);
        match decode_escapes(&norm) {
            Some(s) => s,
            None => norm.into_owned(),
        }
    };
    if !decoded.is_empty() {
        out.push(RawStringSegment::Literal(decoded));
    }
}

fn dedent_chunk(
    chunk: &str,
    prefix: &[u8],
    at_line_start: &mut bool,
    followed_by_hole: bool,
) -> String {
    let bytes = chunk.as_bytes();
    let mut out = String::with_capacity(chunk.len());
    let mut pos = 0usize;
    while pos < bytes.len() {
        let mut eol = pos;
        while eol < bytes.len() && !matches!(bytes[eol], b'\n' | b'\r') {
            eol += 1;
        }
        let brk_len = if eol < bytes.len() {
            if bytes[eol] == b'\r' && eol + 1 < bytes.len() && bytes[eol + 1] == b'\n' {
                2
            } else {
                1
            }
        } else {
            0
        };
        let has_break = brk_len > 0;
        if *at_line_start {
            let line = &bytes[pos..eol];
            let is_blank =
                (has_break || !followed_by_hole) && line.iter().all(|&b| b == b' ' || b == b'\t');
            if !is_blank {
                let start = if line.starts_with(prefix) {
                    pos + prefix.len()
                } else {
                    pos
                };
                out.push_str(&chunk[start..eol]);
            }
            if has_break {
                out.push('\n');
            }
        } else {
            out.push_str(&chunk[pos..eol]);
            if has_break {
                out.push('\n');
            }
        }
        *at_line_start = has_break;
        pos = eol + brk_len;
    }
    out
}

/// Decodes Zed string escape sequences (`design/02-01 §6.3`).
pub(crate) fn decode_escapes(inner: &str) -> Option<String> {
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        let esc = chars.next()?;
        match esc {
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            '0' => out.push('\0'),
            '\\' => out.push('\\'),
            '"' => out.push('"'),
            '$' => out.push('$'),
            'u' => decode_unicode_escape(&mut chars, &mut out),
            other => out.push(other),
        }
    }
    Some(out)
}

fn decode_unicode_escape(chars: &mut std::str::Chars<'_>, out: &mut String) {
    let saved = chars.clone();
    if chars.next() == Some('{') {
        let mut hex = String::new();
        let mut closed = false;
        for c in chars.by_ref() {
            if c == '}' {
                closed = true;
                break;
            }
            hex.push(c);
        }
        if closed
            && (1..=6).contains(&hex.len())
            && let Ok(code) = u32::from_str_radix(&hex, 16)
            && let Some(decoded) = char::from_u32(code)
        {
            out.push(decoded);
            return;
        }
    }
    *chars = saved;
    out.push('u');
}
