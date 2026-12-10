//! Label resolution and `O(L)` bounded line-event scheduling for text diagnostics.
//!
//! Emits at most [`MAX_VERBATIM_MULTILINE`] line events per label and orders them
//! by line number using a stable 4-pass 8-bit LSD radix sort so overlapping
//! multi-line labels stay strictly linear in label count (`A1-05`/`C1-09`).

use zed_span::{LineCol, SourceFile};

use crate::model::Label;

/// Maximum number of consecutive lines printed verbatim for a single multi-line
/// label before eliding middle lines to guarantee `O(1)` output per diagnostic.
const MAX_VERBATIM_MULTILINE: u32 = 5;

/// Visual span segment resolved to 1-based line/column bounds and file-relative byte endpoints.
#[derive(Clone, Copy)]
pub(crate) struct ResolvedLabel<'a> {
    pub(crate) label: &'a Label,
    pub(crate) start: LineCol,
    pub(crate) end_line: u32,
    pub(crate) start_byte: usize,
    pub(crate) end_byte: usize,
    pub(crate) multiline: bool,
}

/// One bounded `(line_no, label_idx)` rendering event emitted for a resolved label.
#[derive(Clone, Copy)]
pub(crate) struct LineEvent {
    pub(crate) line_no: u32,
    pub(crate) label_idx: usize,
}

/// Resolves a label's half-open byte span against `file` into visual line/byte bounds.
///
/// Clamps manually constructed inverted spans (`end < start`) to `start` so
/// labels are never silently dropped during line-event emission.
pub(crate) fn resolve_label<'a>(label: &'a Label, file: &SourceFile) -> ResolvedLabel<'a> {
    let clamped_end_pos = if label.span.end.0 < label.span.start.0 {
        label.span.start
    } else {
        label.span.end
    };
    let start = file.line_col(label.span.start);
    let raw_end = file.line_col(clamped_end_pos);
    let start_byte = label.span.start.as_usize().min(file.text().len());
    let raw_end_byte = clamped_end_pos.as_usize().min(file.text().len());
    // Half-open `[start, end)` ending right after `\n` (col 1 of next line) visually
    // terminates at the end of the previous line in O(1) via `line_byte_range`.
    let (end_line, end_byte) = if raw_end.line > start.line && raw_end.col == 1 {
        let prev_line = raw_end.line - 1;
        let prev_end = file
            .line_index()
            .line_byte_range(file.text(), prev_line)
            .map_or(raw_end_byte, |(_, e)| e);
        (prev_line, prev_end)
    } else {
        (raw_end.line, raw_end_byte)
    };
    ResolvedLabel {
        label,
        start,
        end_line,
        start_byte,
        end_byte,
        multiline: end_line > start.line,
    }
}

/// Collects bounded line events for all labels in a file group, ordered stably by
/// `(line_no, !primary, resolved_idx)` in `O(L)` time.
pub(crate) fn collect_label_events(resolved: &[ResolvedLabel<'_>]) -> Vec<LineEvent> {
    let mut events = Vec::with_capacity(resolved.len().saturating_mul(3));
    // Emit primary labels first, then secondary, preserving `resolved`'s pre-sorted
    // `(start_byte, end_byte, orig_idx)` order through the stable LSD radix sort below.
    for (label_idx, r) in resolved.iter().enumerate() {
        if r.label.primary {
            push_label_events(&mut events, label_idx, r);
        }
    }
    for (label_idx, r) in resolved.iter().enumerate() {
        if !r.label.primary {
            push_label_events(&mut events, label_idx, r);
        }
    }
    radix_sort_events_by_line(&mut events);
    events
}

fn push_label_events(events: &mut Vec<LineEvent>, label_idx: usize, r: &ResolvedLabel<'_>) {
    if !r.multiline || r.end_line - r.start.line < MAX_VERBATIM_MULTILINE {
        for line_no in r.start.line..=r.end_line {
            events.push(LineEvent { line_no, label_idx });
        }
    } else {
        events.push(LineEvent {
            line_no: r.start.line,
            label_idx,
        });
        events.push(LineEvent {
            line_no: r.start.line + 1,
            label_idx,
        });
        events.push(LineEvent {
            line_no: r.end_line,
            label_idx,
        });
    }
}

fn radix_sort_events_by_line(events: &mut [LineEvent]) {
    let n = events.len();
    if n <= 1 {
        return;
    }
    let mut scratch = vec![events[0]; n];
    let mut src_is_events = true;
    for shift in (0..32u32).step_by(8) {
        let mut counts = [0usize; 256];
        let (src, dst) = if src_is_events {
            (&events[..], &mut scratch[..])
        } else {
            (&scratch[..], &mut events[..])
        };
        for ev in src {
            counts[((ev.line_no >> shift) & 0xff) as usize] += 1;
        }
        if counts.contains(&n) {
            continue;
        }
        let mut sum = 0usize;
        for c in &mut counts {
            let v = *c;
            *c = sum;
            sum += v;
        }
        for &ev in src {
            let b = ((ev.line_no >> shift) & 0xff) as usize;
            dst[counts[b]] = ev;
            counts[b] += 1;
        }
        src_is_events = !src_is_events;
    }
    if !src_is_events {
        events.copy_from_slice(&scratch);
    }
}

/// Computes the line-relative `[b_start, b_end)` byte interval and whether to display
/// the label message on `line_no`.
pub(crate) fn label_line_byte_span(
    r: &ResolvedLabel<'_>,
    line_no: u32,
    line_start: usize,
    raw_len: usize,
) -> (usize, usize, bool) {
    if !r.multiline {
        let s = r.start_byte.saturating_sub(line_start).min(raw_len);
        let e = r.end_byte.saturating_sub(line_start).min(raw_len).max(s);
        (s, e, true)
    } else if line_no == r.start.line {
        let s = r.start_byte.saturating_sub(line_start).min(raw_len);
        (s, raw_len, false)
    } else if line_no == r.end_line {
        let e = r.end_byte.saturating_sub(line_start).min(raw_len);
        (0, e, true)
    } else {
        (0, raw_len, false)
    }
}
