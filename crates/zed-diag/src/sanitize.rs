//! Terminal-safe escaping (`design/04-07 §3.2`, `design/02-01 §1.5`), 4-space
//! tab expansion, terminal display-cell width tracking, and `O(1)` bounded
//! source-line windowing with exact underline alignment.

use std::fmt::Write as _;

use zed_span::{ceil_char_boundary, floor_char_boundary};

/// Number of spaces emitted for each horizontal tab (`'\t'`) per `design/04-07 §3.2`.
pub(crate) const TAB_SPACES: usize = 4;

/// Maximum raw byte window of a single source line rendered verbatim before
/// eliding leading/trailing context around the active span (`O(1)` per diagnostic).
pub(crate) const MAX_LINE_WINDOW_BYTES: usize = 160;

/// Leading byte context kept before the focused label offset when windowing long lines.
const LEAD_CONTEXT_BYTES: usize = 40;

/// Ellipsis marker inserted at elided line boundaries.
const ELISION_MARKER: &str = "...";

/// Returns `true` when `ch` must be escaped as `\u{X}` in terminal output
/// per `design/04-07 §3.2` and `design/02-01 §1.5`:
/// - control characters (`Cc`, excluding `'\t'` which expands to 4 spaces);
/// - non-ASCII whitespace (`White_Space` other than ASCII `' '`);
/// - all 66 Unicode noncharacters (`U+FDD0..=U+FDEF` and `U+xxFFFE`/`U+xxFFFF`);
/// - Unicode Tags (`U+E0000..=U+E007F`), zero-width `Cf` controls, all 12
///   `Bidi_Control` code points, and variation selectors.
#[must_use]
pub(crate) fn is_terminal_unsafe(ch: char) -> bool {
    if ch == ' ' || ch == '\t' {
        return false;
    }
    if ch.is_control() || ch.is_whitespace() {
        return true;
    }
    let cp = u32::from(ch);
    if (cp & 0xFFFE) == 0xFFFE {
        return true;
    }
    matches!(
        ch,
        '\u{00AD}'
            | '\u{034F}'
            | '\u{061C}'
            | '\u{180E}'
            | '\u{200B}'..='\u{200F}'
            | '\u{202A}'..='\u{202E}'
            | '\u{2060}'..='\u{206F}'
            | '\u{FDD0}'..='\u{FDEF}'
            | '\u{FE00}'..='\u{FE0F}'
            | '\u{FEFF}'
            | '\u{FFF9}'..='\u{FFFB}'
            | '\u{110BD}'
            | '\u{110CD}'
            | '\u{13430}'..='\u{1343F}'
            | '\u{1BCA0}'..='\u{1BCA3}'
            | '\u{1D173}'..='\u{1D17A}'
            | '\u{E0000}'..='\u{E007F}'
            | '\u{E0100}'..='\u{E01EF}'
    )
}

/// Returns monospace terminal display-cell width for a printable scalar (`A1-16`).
///
/// Header `line:col` coordinates remain UTF-8 scalar columns (`zed-span`);
/// underline padding tracks visual cell width so East Asian wide / fullwidth
/// ideographs, combining marks, and emoji align cleanly.
#[must_use]
pub(crate) fn display_cell_width(ch: char) -> usize {
    let cp = u32::from(ch);
    if cp < 0x0300 {
        return 1;
    }
    if matches!(
        cp,
        0x0300..=0x036F
            | 0x1AB0..=0x1AFF
            | 0x1DC0..=0x1DFF
            | 0x20D0..=0x20FF
            | 0xFE20..=0xFE2F
    ) {
        return 0;
    }
    if matches!(
        cp,
        0x1100..=0x115F
            | 0x2329..=0x232A
            | 0x2E80..=0x303E
            | 0x3040..=0xA4CF
            | 0xA960..=0xA97C
            | 0xAC00..=0xD7A3
            | 0xF900..=0xFAFF
            | 0xFE10..=0xFE19
            | 0xFE30..=0xFE6F
            | 0xFF00..=0xFF60
            | 0xFFE0..=0xFFE6
            | 0x1F300..=0x1FAFF
            | 0x20000..=0x3FFFD
    ) {
        return 2;
    }
    1
}

/// Appends one terminal-safe representation of `ch` to `out` and returns the
/// rendered display-cell width contributed to the line.
pub(crate) fn write_escaped_char(out: &mut String, ch: char) -> usize {
    if ch == '\t' {
        out.push_str("    ");
        return TAB_SPACES;
    }
    if is_terminal_unsafe(ch) {
        let before = out.len();
        let _ = write!(out, "\\u{{{:X}}}", u32::from(ch));
        return out.len() - before;
    }
    out.push(ch);
    display_cell_width(ch)
}

/// Appends `text` to `out` with all terminal-unsafe characters escaped and tabs
/// expanded to 4 spaces. Uses a zero-overhead fast path for clean printable ASCII.
pub(crate) fn push_sanitized_inline(out: &mut String, text: &str) {
    if text.bytes().all(|b| (0x20..=0x7E).contains(&b)) {
        out.push_str(text);
        return;
    }
    for ch in text.chars() {
        let _ = write_escaped_char(out, ch);
    }
}

/// Sanitized, bounded slice of a single source line together with an `O(1)`
/// byte-offset-to-display-column lookup table for exact underline alignment.
pub(crate) struct SanitizedWindow {
    pub(crate) rendered: String,
    win_start: usize,
    win_end: usize,
    byte_to_col: Vec<usize>,
}

impl SanitizedWindow {
    /// Returns `true` when a label's focused locus is visible inside this window
    /// (not elided into leading/trailing `...`, `C1-01`/`A1-17`).
    #[must_use]
    pub(crate) fn contains_label_focus(
        &self,
        b_start: usize,
        b_end: usize,
        focus: usize,
        raw_len: usize,
    ) -> bool {
        if b_start < b_end {
            if focus == b_end {
                b_end > self.win_start && b_end <= self.win_end
            } else {
                b_start >= self.win_start && b_start < self.win_end
            }
        } else if self.win_end < raw_len {
            focus >= self.win_start && focus < self.win_end
        } else {
            focus >= self.win_start && focus <= self.win_end
        }
    }

    /// Returns the 0-based rendered cell column corresponding to a line-relative byte offset.
    #[must_use]
    pub(crate) fn col_for_byte(&self, line_byte: usize) -> usize {
        let clamped = line_byte.clamp(self.win_start, self.win_end);
        self.byte_to_col[clamped - self.win_start]
    }

    /// Computes `(leading_spaces, marker_width)` for a half-open line-relative byte span.
    #[must_use]
    pub(crate) fn span_pad_and_width(&self, start_byte: usize, end_byte: usize) -> (usize, usize) {
        let pad = self.col_for_byte(start_byte);
        let end_col = self.col_for_byte(end_byte.max(start_byte));
        (pad, end_col.saturating_sub(pad).max(1))
    }
}

/// Builds a terminal-safe, bounded [`SanitizedWindow`] around `focus_byte` in
/// strictly `O(min(raw_line.len(), MAX_LINE_WINDOW_BYTES))` time and memory.
#[must_use]
pub(crate) fn build_source_window(raw_line: &str, focus_byte: usize) -> SanitizedWindow {
    let (win_start, win_end) = if raw_line.len() <= MAX_LINE_WINDOW_BYTES {
        (0, raw_line.len())
    } else {
        let focus = floor_char_boundary(raw_line, focus_byte.min(raw_line.len()));
        let raw_start = focus.saturating_sub(LEAD_CONTEXT_BYTES);
        let ws = ceil_char_boundary(raw_line, raw_start).min(focus);
        let raw_end = ws.saturating_add(MAX_LINE_WINDOW_BYTES).min(raw_line.len());
        let we = floor_char_boundary(raw_line, raw_end).max(ws);
        (ws, we)
    };

    let slice = &raw_line[win_start..win_end];
    let elide_left = win_start > 0;
    let elide_right = win_end < raw_line.len();

    let mut rendered = String::with_capacity(slice.len() + 16);
    let mut col = 0usize;
    if elide_left {
        rendered.push_str(ELISION_MARKER);
        col += ELISION_MARKER.len();
    }

    let mut byte_to_col = vec![0usize; slice.len() + 1];
    for (idx, ch) in slice.char_indices() {
        let ch_len = ch.len_utf8();
        for slot in &mut byte_to_col[idx..idx + ch_len] {
            *slot = col;
        }
        col += write_escaped_char(&mut rendered, ch);
    }
    byte_to_col[slice.len()] = col;

    if elide_right {
        rendered.push_str(ELISION_MARKER);
    }

    SanitizedWindow {
        rendered,
        win_start,
        win_end,
        byte_to_col,
    }
}

/// Returns the base-10 digit count of `n` (`>= 1`).
pub(crate) fn decimal_digits(mut n: u32) -> usize {
    let mut d = 1usize;
    while n >= 10 {
        n /= 10;
        d += 1;
    }
    d
}
