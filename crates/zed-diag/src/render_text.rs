//! Plain-text and ANSI colored diagnostic renderers with terminal-safe escaping
//! (`design/04-07 §3.2`), 4-space tab expansion, bounded long-line windowing,
//! multi-line underlines, bounded per-label line-event scheduling, bounded
//! derivations (`design/04-07 §3.1`), and repair menus.

use std::fmt::Write as _;

use zed_span::{LineCol, SourceFile, SourceMap};

use crate::model::{DiagDoc, Label, LabelStyle, Severity};
use crate::render_events::{
    LineEvent, ResolvedLabel, collect_label_events, label_line_byte_span, resolve_label,
};
use crate::render_sections::{
    Palette, RenderStyle, write_active_constraints, write_derivation, write_repairs,
    write_target_blocker,
};
use crate::sanitize::{
    MAX_LINE_WINDOW_BYTES, SanitizedWindow, build_source_window, decimal_digits,
    push_sanitized_inline,
};

/// Renders a single diagnostic in plain text against `sources`.
#[must_use]
pub fn render_plain(diag: &DiagDoc, sources: &SourceMap) -> String {
    let mut out = String::with_capacity(256);
    write_doc(
        &mut out,
        diag,
        sources,
        Palette::for_style(RenderStyle::Plain),
    );
    out
}

/// Renders a batch of diagnostics in plain text against `sources`.
#[must_use]
pub fn render_plain_batch(diags: &[DiagDoc], sources: &SourceMap) -> String {
    render_batch_with_style(diags, sources, RenderStyle::Plain)
}

/// Renders a single diagnostic with ANSI terminal colors against `sources`.
#[must_use]
pub fn render_ansi(diag: &DiagDoc, sources: &SourceMap) -> String {
    let mut out = String::with_capacity(256);
    write_doc(
        &mut out,
        diag,
        sources,
        Palette::for_style(RenderStyle::Ansi),
    );
    out
}

/// Renders a batch of diagnostics with ANSI terminal colors against `sources`.
#[must_use]
pub fn render_ansi_batch(diags: &[DiagDoc], sources: &SourceMap) -> String {
    render_batch_with_style(diags, sources, RenderStyle::Ansi)
}

/// Backwards-compatible single-file plain renderer.
///
/// Builds a one-file [`SourceMap`] preserving raw byte offsets and renders
/// `diag` against `(file_name, source)`.
#[must_use]
pub fn render(diag: &DiagDoc, file_name: &str, source: &str) -> String {
    let mut sources = SourceMap::new();
    let Ok(single_id) = sources.add_file_raw(file_name, source) else {
        return render_plain(diag, &sources);
    };
    let needs_remap = diag
        .labels
        .iter()
        .any(|l| !l.span.is_synthetic() && l.span.file != single_id)
        || diag.derivation.iter().any(|s| {
            s.span
                .is_some_and(|sp| !sp.is_synthetic() && sp.file != single_id)
        })
        || diag.repairs.iter().any(|r| {
            r.edits
                .iter()
                .any(|e| !e.span.is_synthetic() && e.span.file != single_id)
        });
    if !needs_remap {
        return render_plain(diag, &sources);
    }
    let mut remapped = diag.clone();
    for label in &mut remapped.labels {
        if !label.span.is_synthetic() {
            label.span.file = single_id;
        }
    }
    for step in &mut remapped.derivation {
        if let Some(span) = &mut step.span
            && !span.is_synthetic()
        {
            span.file = single_id;
        }
    }
    for repair in &mut remapped.repairs {
        for edit in &mut repair.edits {
            if !edit.span.is_synthetic() {
                edit.span.file = single_id;
            }
        }
    }
    render_plain(&remapped, &sources)
}

fn render_batch_with_style(diags: &[DiagDoc], sources: &SourceMap, style: RenderStyle) -> String {
    let palette = Palette::for_style(style);
    let mut out = String::with_capacity(diags.len().saturating_mul(320));
    for (idx, diag) in diags.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        write_doc(&mut out, diag, sources, palette);
    }
    out
}

fn write_doc(out: &mut String, diag: &DiagDoc, sources: &SourceMap, p: Palette) {
    let sev_color = p.severity_color(diag.severity);
    let _ = write!(out, "{sev_color}{}[", diag.severity.as_str());
    push_sanitized_inline(out, diag.code.as_str());
    let _ = write!(out, "]{}: {}", p.reset, p.bold);
    push_sanitized_inline(out, &diag.headline);
    out.push_str(p.reset);
    out.push('\n');

    write_labels(out, diag, sources, p);
    write_derivation(out, diag, sources, p);
    write_active_constraints(out, &diag.active_constraints, p);
    for note in &diag.notes {
        let _ = write!(out, "  {}note:{} ", p.note, p.reset);
        push_sanitized_inline(out, note);
        out.push('\n');
    }
    write_target_blocker(out, diag.target_blocker.as_ref(), p);
    write_repairs(out, &diag.repairs, sources, p);
}

fn write_labels(out: &mut String, diag: &DiagDoc, sources: &SourceMap, p: Palette) {
    let mut sorted: Vec<(usize, &Label)> = diag
        .labels
        .iter()
        .enumerate()
        .filter(|(_, l)| !l.span.is_synthetic())
        .collect();
    sorted
        .sort_unstable_by_key(|&(idx, l)| (l.span.file, l.span.start, l.span.end, !l.primary, idx));

    let mut i = 0usize;
    while i < sorted.len() {
        let file_id = sorted[i].1.span.file;
        let group_start = i;
        while i < sorted.len() && sorted[i].1.span.file == file_id {
            i += 1;
        }
        if let Some(file) = sources.get(file_id) {
            write_file_label_group(out, diag.severity, &sorted[group_start..i], file, p);
        }
    }
}

#[derive(Clone, Copy)]
struct LineSpan {
    label_idx: usize,
    b_start: usize,
    b_end: usize,
    focus: usize,
    show_msg: bool,
}

fn write_file_label_group(
    out: &mut String,
    severity: Severity,
    labels: &[(usize, &Label)],
    file: &SourceFile,
    p: Palette,
) {
    let resolved: Vec<ResolvedLabel<'_>> = labels
        .iter()
        .map(|&(_, l)| resolve_label(l, file))
        .collect();
    let max_line = resolved
        .iter()
        .map(|r| r.end_line)
        .max()
        .unwrap_or(1)
        .max(1);
    let gutter_w = decimal_digits(max_line).max(2);

    // Emit header arrow at the primary (or earliest) label in this file.
    let header_loc = resolved
        .iter()
        .find(|r| r.label.primary)
        .or_else(|| resolved.first())
        .map_or(LineCol { line: 1, col: 1 }, |r| r.start);
    let _ = write!(
        out,
        "{:>width$}{}-->{} ",
        "",
        p.gutter,
        p.reset,
        width = gutter_w
    );
    push_sanitized_inline(out, file.name());
    let _ = writeln!(out, ":{header_loc}");

    // Emit bounded per-label line events (`<= MAX_VERBATIM_MULTILINE` per label),
    // preventing Θ(m^2) underline blowup on overlapping multi-line labels (`A1-05`/`C1-09`).
    let events = collect_label_events(&resolved);
    out.reserve(events.len().saturating_mul(48));
    let mut spans_buf: Vec<LineSpan> = Vec::new();
    let mut prev_line: Option<u32> = None;
    let mut i = 0usize;
    while i < events.len() {
        let line_no = events[i].line_no;
        let group_start = i;
        while i < events.len() && events[i].line_no == line_no {
            i += 1;
        }
        if let Some(prev) = prev_line
            && line_no > prev + 1
        {
            let skipped = line_no - prev - 1;
            let suffix = if skipped == 1 { "" } else { "s" };
            let _ = writeln!(
                out,
                "{:>width$} {}...{} ({skipped} line{suffix} omitted)",
                "",
                p.gutter,
                p.reset,
                width = gutter_w
            );
        }
        write_source_line_with_underlines(
            out,
            severity,
            file,
            line_no,
            gutter_w,
            &resolved,
            &events[group_start..i],
            &mut spans_buf,
            p,
        );
        prev_line = Some(line_no);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "line renderer needs output buffer, severity, file, line number, gutter width, labels, line events, scratch buffer, and palette"
)]
fn write_source_line_with_underlines(
    out: &mut String,
    severity: Severity,
    file: &SourceFile,
    line_no: u32,
    gutter_w: usize,
    resolved: &[ResolvedLabel<'_>],
    line_events: &[LineEvent],
    spans: &mut Vec<LineSpan>,
    p: Palette,
) {
    let (line_start, line_end) = file
        .line_index()
        .line_byte_range(file.text(), line_no)
        .unwrap_or((0, 0));
    let raw_line = file.text().get(line_start..line_end).unwrap_or("");
    spans.clear();
    spans.extend(line_events.iter().map(|ev| {
        let r = &resolved[ev.label_idx];
        let (b_start, b_end, show_msg) =
            label_line_byte_span(r, line_no, line_start, raw_line.len());
        // Focus closing line of multi-line label on its end token (`C1-01(2)`).
        let focus = if r.multiline && line_no == r.end_line {
            b_end
        } else {
            b_start
        };
        LineSpan {
            label_idx: ev.label_idx,
            b_start,
            b_end,
            focus,
            show_msg,
        }
    }));

    if raw_line.len() <= MAX_LINE_WINDOW_BYTES {
        let win = build_source_window(raw_line, 0);
        write_window_with_underlines(out, severity, line_no, gutter_w, &win, resolved, spans, p);
    } else {
        write_long_line_windows(
            out, severity, raw_line, line_no, gutter_w, resolved, spans, p,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "long-line partitioner forwards output buffer, severity, raw line, line number, gutter width, labels, spans, and palette"
)]
fn write_long_line_windows(
    out: &mut String,
    severity: Severity,
    raw_line: &str,
    line_no: u32,
    gutter_w: usize,
    resolved: &[ResolvedLabel<'_>],
    spans: &mut [LineSpan],
    p: Palette,
) {
    // Partition long-line labels into bounded windows so out-of-window secondary
    // labels never clamp onto `...` (`C1-01(1)`/`A1-17`).
    spans.sort_unstable_by_key(|s| {
        (
            s.focus,
            !resolved[s.label_idx].label.primary,
            s.b_start,
            s.b_end,
            s.label_idx,
        )
    });
    let mut i = 0usize;
    while i < spans.len() {
        let win = build_source_window(raw_line, spans[i].focus);
        let group_start = i;
        i += 1;
        while i < spans.len()
            && win.contains_label_focus(
                spans[i].b_start,
                spans[i].b_end,
                spans[i].focus,
                raw_line.len(),
            )
        {
            i += 1;
        }
        let group = &mut spans[group_start..i];
        if group.len() > 1 {
            group.sort_unstable_by_key(|s| {
                (
                    !resolved[s.label_idx].label.primary,
                    s.b_start,
                    s.b_end,
                    s.label_idx,
                )
            });
        }
        write_window_with_underlines(out, severity, line_no, gutter_w, &win, resolved, group, p);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "window renderer writes one bounded source snippet and its in-window underline rows"
)]
fn write_window_with_underlines(
    out: &mut String,
    severity: Severity,
    line_no: u32,
    gutter_w: usize,
    win: &SanitizedWindow,
    resolved: &[ResolvedLabel<'_>],
    spans: &[LineSpan],
    p: Palette,
) {
    let _ = writeln!(
        out,
        "{}{line_no:>width$} |{} {}",
        p.gutter,
        p.reset,
        win.rendered,
        width = gutter_w
    );
    for span in spans {
        let r = &resolved[span.label_idx];
        let (pad, width) = win.span_pad_and_width(span.b_start, span.b_end);
        let (marker, color) = match r.label.style() {
            LabelStyle::Primary => ('^', p.severity_color(severity)),
            LabelStyle::Secondary => ('-', p.secondary),
        };
        let _ = write!(out, "{:>gw$} {}|{} ", "", p.gutter, p.reset, gw = gutter_w);
        push_repeat_ascii(out, b' ', pad);
        out.push_str(color);
        push_repeat_ascii(out, marker as u8, width);
        if span.show_msg && !r.label.message.is_empty() {
            out.push(' ');
            push_sanitized_inline(out, &r.label.message);
        }
        out.push_str(p.reset);
        out.push('\n');
    }
}

#[inline]
fn push_repeat_ascii(out: &mut String, byte: u8, mut count: usize) {
    let chunk = [byte; 64];
    if let Ok(chunk_str) = std::str::from_utf8(&chunk) {
        while count >= chunk.len() {
            out.push_str(chunk_str);
            count -= chunk.len();
        }
        if count > 0 {
            out.push_str(&chunk_str[..count]);
        }
    }
}
