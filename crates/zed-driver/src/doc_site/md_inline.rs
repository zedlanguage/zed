//! Inline CommonMark, inline LaTeX `$...$`, checked `[sym]`/`[label][Target]`
//! cross-links, and `{@directive}` parser (`R9-04c` `ZedDoc`).
//!
//! Pre-matched bracket/paren tables, length-bucketed backtick cursors, and
//! EOF delimiter failure watermarks guarantee strictly worst-case `O(N)`
//! parsing even on adversarial unmatched-delimiter inputs.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;

use super::links::is_valid_cross_link_target;

/// Inline Markdown AST node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MdInline {
    /// Plain unformatted text.
    Text(String),
    /// Inline code span `` `code` ``.
    Code(String),
    /// Inline LaTeX math `$...$`.
    MathInline(String),
    /// Emphasis (`*em*` or `_em_`).
    Emph(Vec<MdInline>),
    /// Strong emphasis (`**strong**` or `__strong__`).
    Strong(Vec<MdInline>),
    /// Strikethrough (`~~strike~~`).
    Strike(Vec<MdInline>),
    /// Explicit Markdown link `[label](url)`.
    Link {
        /// Parsed inline label.
        label: Vec<MdInline>,
        /// Target URL or fragment.
        url: String,
    },
    /// Checked symbol / parameter / field / atom cross-link `[name]` or `[label][Target]`.
    CrossLink {
        /// Visible display text.
        label: String,
        /// Target symbol reference.
        target: String,
    },
    /// Legacy checked inline directive `{@link sym}`, `{@sig sym}`, `{@type T}`,
    /// `{@source sym}`, or `{@eval expr}`.
    Directive {
        /// Directive name without `@`.
        tag: String,
        /// Trimmed argument payload.
        arg: String,
    },
    /// Soft line break inside a paragraph.
    SoftBreak,
    /// Hard line break (`  \n` or `\\\n`).
    HardBreak,
}

const MAX_INLINE_DEPTH: usize = 12;

/// Parses a Markdown inline string into [`MdInline`] nodes in `O(N)` time.
#[must_use]
pub fn parse_inlines(src: &str) -> Vec<MdInline> {
    parse_inlines_depth(src, 0)
}

/// Extracts plain unformatted text from an inline slice.
#[must_use]
pub fn inlines_plain_text(inlines: &[MdInline]) -> String {
    let mut out = String::new();
    push_plain(&mut out, inlines);
    out
}

fn push_plain(out: &mut String, inlines: &[MdInline]) {
    for node in inlines {
        match node {
            MdInline::Text(s) | MdInline::Code(s) | MdInline::MathInline(s) => out.push_str(s),
            MdInline::Emph(c) | MdInline::Strong(c) | MdInline::Strike(c) => push_plain(out, c),
            MdInline::Link { label, .. } => push_plain(out, label),
            MdInline::CrossLink { label, .. } => out.push_str(label),
            MdInline::Directive { tag, arg } => {
                out.push_str("{@");
                out.push_str(tag);
                if !arg.is_empty() {
                    out.push(' ');
                    out.push_str(arg);
                }
                out.push('}');
            }
            MdInline::SoftBreak | MdInline::HardBreak => out.push(' '),
        }
    }
}

/// Lazily populated `O(N)` lookup tables preventing quadratic re-scans on
/// unmatched brackets, parentheses, backtick runs, directives, or emphasis.
#[derive(Default)]
struct InlineIndex {
    brackets_built: bool,
    bracket_close: FastHashMap<usize, usize>,
    paren_close: FastHashMap<usize, usize>,
    ticks_built: bool,
    tick_runs: FastHashMap<usize, Vec<usize>>,
    rbrace_fail_until: usize,
    no_delim: [bool; 5],
}

impl InlineIndex {
    fn ensure_brackets(&mut self, bytes: &[u8]) {
        if self.brackets_built {
            return;
        }
        self.brackets_built = true;
        let mut b_stack = Vec::new();
        let mut p_stack = Vec::new();
        let mut i = 0usize;
        while i < bytes.len() {
            match bytes[i] {
                b'\\' => i += 1,
                b'[' => b_stack.push(i),
                b']' => {
                    if let Some(open) = b_stack.pop() {
                        self.bracket_close.insert(open, i);
                    }
                }
                b'(' => p_stack.push(i),
                b')' => {
                    if let Some(open) = p_stack.pop() {
                        self.paren_close.insert(open, i);
                    }
                }
                b'\n' => p_stack.clear(),
                _ => {}
            }
            i += 1;
        }
    }

    fn ensure_ticks(&mut self, bytes: &[u8]) {
        if self.ticks_built {
            return;
        }
        self.ticks_built = true;
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i] == b'`' {
                let start = i;
                while i < bytes.len() && bytes[i] == b'`' {
                    i += 1;
                }
                self.tick_runs.entry(i - start).or_default().push(start);
            } else {
                i += 1;
            }
        }
    }

    fn next_tick_match(&mut self, bytes: &[u8], start: usize, ticks: usize) -> Option<usize> {
        self.ensure_ticks(bytes);
        let positions = self.tick_runs.get(&ticks)?;
        let pos = positions.partition_point(|&p| p <= start);
        positions.get(pos).copied()
    }
}

fn parse_inlines_depth(src: &str, depth: usize) -> Vec<MdInline> {
    if depth > MAX_INLINE_DEPTH {
        return vec![MdInline::Text(src.to_owned())];
    }
    let bytes = src.as_bytes();
    let mut idx = InlineIndex::default();
    let mut out = Vec::new();
    let mut buf = String::new();
    let mut i = 0usize;
    while i < bytes.len() {
        i = step_inline(src, bytes, i, depth, &mut idx, &mut buf, &mut out);
    }
    flush_text(&mut buf, &mut out);
    out
}

fn emit_or_lit(
    res: Option<(MdInline, usize)>,
    lit: char,
    i: usize,
    buf: &mut String,
    out: &mut Vec<MdInline>,
) -> usize {
    match res {
        Some((node, next_i)) => {
            flush_text(buf, out);
            out.push(node);
            next_i
        }
        None => {
            buf.push(lit);
            i + 1
        }
    }
}

fn step_inline(
    src: &str,
    bytes: &[u8],
    i: usize,
    depth: usize,
    idx: &mut InlineIndex,
    buf: &mut String,
    out: &mut Vec<MdInline>,
) -> usize {
    let b = bytes[i];
    match b {
        b'\\' => handle_backslash(bytes, i, buf, out),
        b'\n' => {
            flush_text(buf, out);
            out.push(MdInline::SoftBreak);
            i + 1
        }
        b'`' => match try_code_span(src, bytes, i, idx) {
            Some((code, next_i)) => {
                flush_text(buf, out);
                out.push(MdInline::Code(code));
                next_i
            }
            None => {
                let mut run = 0usize;
                while bytes.get(i + run) == Some(&b'`') {
                    buf.push('`');
                    run += 1;
                }
                i + run
            }
        },
        b'$' => emit_or_lit(
            try_inline_math(src, bytes, i).map(|(m, n)| (MdInline::MathInline(m), n)),
            '$',
            i,
            buf,
            out,
        ),
        b'{' if bytes.get(i + 1) == Some(&b'@') => emit_or_lit(
            try_directive(src, bytes, i, idx)
                .map(|(tag, arg, n)| (MdInline::Directive { tag, arg }, n)),
            '{',
            i,
            buf,
            out,
        ),
        b'[' => emit_or_lit(
            try_bracket_link(src, bytes, i, depth, idx),
            '[',
            i,
            buf,
            out,
        ),
        b'*' | b'_' | b'~' => emit_or_lit(
            try_delim_span(src, bytes, i, b, depth, idx),
            b as char,
            i,
            buf,
            out,
        ),
        _ => {
            let ch = src[i..].chars().next().unwrap_or(' ');
            if ch == ' ' && bytes.get(i + 1) == Some(&b' ') && bytes.get(i + 2) == Some(&b'\n') {
                flush_text(buf, out);
                out.push(MdInline::HardBreak);
                i + 3
            } else {
                buf.push(ch);
                i + ch.len_utf8()
            }
        }
    }
}

fn flush_text(buf: &mut String, out: &mut Vec<MdInline>) {
    if !buf.is_empty() {
        out.push(MdInline::Text(std::mem::take(buf)));
    }
}

fn handle_backslash(bytes: &[u8], i: usize, buf: &mut String, out: &mut Vec<MdInline>) -> usize {
    match bytes.get(i + 1).copied() {
        Some(b'\n') => {
            flush_text(buf, out);
            out.push(MdInline::HardBreak);
            i + 2
        }
        Some(next) if next.is_ascii_punctuation() => {
            buf.push(next as char);
            i + 2
        }
        _ => {
            buf.push('\\');
            i + 1
        }
    }
}

fn try_code_span(
    src: &str,
    bytes: &[u8],
    start: usize,
    idx: &mut InlineIndex,
) -> Option<(String, usize)> {
    let mut ticks = 0usize;
    while bytes.get(start + ticks) == Some(&b'`') {
        ticks += 1;
    }
    let close = idx.next_tick_match(bytes, start, ticks)?;
    let raw = &src[start + ticks..close];
    let trim_pad = raw.len() >= 2
        && raw.starts_with(' ')
        && raw.ends_with(' ')
        && raw.bytes().any(|c| c != b' ');
    let stripped = if trim_pad {
        &raw[1..raw.len() - 1]
    } else {
        raw
    };
    Some((stripped.to_owned(), close + ticks))
}

/// Parses inline `$...$` LaTeX math, refusing currency patterns like `$5 and $10`.
fn try_inline_math(src: &str, bytes: &[u8], start: usize) -> Option<(String, usize)> {
    let first = bytes.get(start + 1).copied()?;
    if first == b'$' || first.is_ascii_whitespace() {
        return None;
    }
    let mut j = start + 1;
    while j < bytes.len() {
        match bytes[j] {
            b'\\' => j = (j + 2).min(bytes.len()),
            b'\n' | b'`' => return None,
            b'$' => {
                let prev = bytes[j - 1];
                let bad_edge = bytes.get(j + 1) == Some(&b'$')
                    || prev == b' '
                    || prev == b'\t'
                    || bytes.get(j + 1).is_some_and(u8::is_ascii_digit);
                let inner = &src[start + 1..j];
                if bad_edge || looks_like_currency_span(inner) {
                    return None;
                }
                return Some((inner.to_owned(), j + 1));
            }
            _ => j += 1,
        }
    }
    None
}

fn looks_like_currency_span(inner: &str) -> bool {
    if !inner.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        return false;
    }
    let rest = inner.trim_start_matches(|c: char| c.is_ascii_digit() || c == '.');
    rest.starts_with(", ")
        || inner.contains(" and ")
        || inner.contains(" or ")
        || inner.contains(" to ")
}

fn try_directive(
    src: &str,
    bytes: &[u8],
    start: usize,
    idx: &mut InlineIndex,
) -> Option<(String, String, usize)> {
    if start < idx.rbrace_fail_until {
        return None;
    }
    let mut j = start + 2;
    while j < bytes.len() {
        match bytes[j] {
            b'}' => {
                let body = src[start + 2..j].trim();
                if body.is_empty() {
                    return None;
                }
                let (tag, arg) = body.split_once(' ').unwrap_or((body, ""));
                return Some((tag.to_owned(), arg.trim().to_owned(), j + 1));
            }
            b'\n' => {
                idx.rbrace_fail_until = j + 1;
                return None;
            }
            _ => j += 1,
        }
    }
    idx.rbrace_fail_until = bytes.len();
    None
}

fn try_bracket_link(
    src: &str,
    bytes: &[u8],
    start: usize,
    depth: usize,
    idx: &mut InlineIndex,
) -> Option<(MdInline, usize)> {
    idx.ensure_brackets(bytes);
    let close = idx.bracket_close.get(&start).copied()?;
    let label_raw = &src[start + 1..close];
    if label_raw.is_empty() || label_raw.contains('\n') {
        return None;
    }
    if bytes.get(close + 1) == Some(&b'(')
        && let Some(paren_end) = idx.paren_close.get(&(close + 1)).copied()
    {
        let url = src[close + 2..paren_end].trim().to_owned();
        let label = parse_inlines_depth(label_raw, depth + 1);
        return Some((MdInline::Link { label, url }, paren_end + 1));
    }
    if bytes.get(close + 1) == Some(&b'[')
        && let Some(target_end) = idx.bracket_close.get(&(close + 1)).copied()
    {
        let target = src[close + 2..target_end].trim();
        if !target.is_empty() && !target.contains('\n') {
            return Some((
                MdInline::CrossLink {
                    label: label_raw.to_owned(),
                    target: target.to_owned(),
                },
                target_end + 1,
            ));
        }
    }
    if is_valid_cross_link_target(label_raw) {
        return Some((
            MdInline::CrossLink {
                label: label_raw.to_owned(),
                target: label_raw.to_owned(),
            },
            close + 1,
        ));
    }
    None
}

fn try_delim_span(
    src: &str,
    bytes: &[u8],
    start: usize,
    delim: u8,
    depth: usize,
    idx: &mut InlineIndex,
) -> Option<(MdInline, usize)> {
    let doubled = bytes.get(start + 1) == Some(&delim);
    let slot = match (delim, doubled) {
        (b'*', false) => 0,
        (b'*', true) => 1,
        (b'_', false) => 2,
        (b'_', true) => 3,
        _ => 4,
    };
    let width = if doubled { 2 } else { 1 };
    let inner_start = start + width;
    if (delim == b'~' && !doubled)
        || (delim == b'_' && start > 0 && bytes[start - 1].is_ascii_alphanumeric())
        || idx.no_delim[slot]
        || bytes.get(inner_start).is_none_or(u8::is_ascii_whitespace)
    {
        return None;
    }
    let mut j = inner_start;
    while j + width <= bytes.len() {
        if bytes[j] == b'\\' {
            j += 2;
            continue;
        }
        if bytes[j] == b'`'
            && let Some((_, next_i)) = try_code_span(src, bytes, j, idx)
        {
            j = next_i;
            continue;
        }
        let matches_close = if doubled {
            bytes[j] == delim && bytes[j + 1] == delim
        } else {
            bytes[j] == delim && bytes.get(j + 1) != Some(&delim)
        };
        if matches_close && j > inner_start && !bytes[j - 1].is_ascii_whitespace() {
            if delim == b'_' && bytes.get(j + width).is_some_and(u8::is_ascii_alphanumeric) {
                j += 1;
                continue;
            }
            let inner = parse_inlines_depth(&src[inner_start..j], depth + 1);
            let node = match (delim, doubled) {
                (b'~', true) => MdInline::Strike(inner),
                (_, true) => MdInline::Strong(inner),
                (_, false) => MdInline::Emph(inner),
            };
            return Some((node, j + width));
        }
        j += 1;
    }
    idx.no_delim[slot] = true;
    None
}
