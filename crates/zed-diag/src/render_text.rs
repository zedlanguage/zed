//! Plain-text and ANSI colored diagnostic renderers with terminal-safe escaping
//! (`design/04-07 §3.2`), 4-space tab expansion, bounded long-line windowing,
//! multi-line underlines, sweep-line overlapping label support, bounded
//! derivations (`design/04-07 §3.1`), and repair menus.

use std::fmt::Write as _;

use zed_span::{LineCol, SourceFile, SourceMap};

use crate::model::{DiagDoc, Label, LabelStyle, Severity};
use crate::render_sections::{
    write_active_constraints, write_derivation, write_repairs, write_target_blocker,
};
use crate::sanitize::{build_source_window, decimal_digits, push_sanitized_inline};

/// Maximum number of consecutive lines printed verbatim for a single multi-line
/// label before eliding middle lines to guarantee `O(1)` output per diagnostic.
const MAX_VERBATIM_MULTILINE: u32 = 5;

/// Output styling mode for text renderers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RenderStyle {
    /// Pure UTF-8 plain text with no terminal escape sequences.
    Plain,
    /// ANSI SGR color sequences for interactive terminals.
    Ansi,
}

#[derive(Clone, Copy)]
pub(crate) struct Palette {
    pub(crate) reset: &'static str,
    pub(crate) bold: &'static str,
    pub(crate) error: &'static str,
    pub(crate) warning: &'static str,
    pub(crate) note: &'static str,
    pub(crate) gutter: &'static str,
    pub(crate) secondary: &'static str,
    pub(crate) repair: &'static str,
}

impl Palette {
    const fn for_style(style: RenderStyle) -> Self {
        match style {
            RenderStyle::Plain => Self {
                reset: "",
                bold: "",
                error: "",
                warning: "",
                note: "",
                gutter: "",
                secondary: "",
                repair: "",
            },
            RenderStyle::Ansi => Self {
                reset: "\x1b[0m",
                bold: "\x1b[1m",
                error: "\x1b[1;31m",
                warning: "\x1b[1;33m",
                note: "\x1b[1;36m",
                gutter: "\x1b[1;34m",
                secondary: "\x1b[36m",
                repair: "\x1b[1;32m",
            },
        }
    }

    const fn severity_color(self, severity: Severity) -> &'static str {
        match severity {
            Severity::Error => self.error,
            Severity::Warning => self.warning,
            Severity::Note => self.note,
        }
    }
}

/// Visual span segment resolved to 1-based line/column bounds and file-relative byte endpoints.
#[derive(Clone, Copy)]
struct ResolvedLabel<'a> {
    label: &'a Label,
    start: LineCol,
    end_line: u32,
    start_byte: usize,
    end_byte: usize,
    multiline: bool,
}

/// Renders a single diagnostic in plain text against `sources`.
#[must_use]
pub fn render_plain(diag: &DiagDoc, sources: &SourceMap) -> String {
    let mut out = String::new();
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
    let mut out = String::new();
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
    let mut out = String::with_capacity(diags.len().saturating_mul(160));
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
    let _ = write!(
        out,
        "{sev_color}{}[{}]{}: {}",
        diag.severity.as_str(),
        diag.code.as_str(),
        p.reset,
        p.bold,
    );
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
    let mut sorted: Vec<&Label> = diag
        .labels
        .iter()
        .filter(|l| !l.span.is_synthetic())
        .collect();
    sorted.sort_by_key(|l| (l.span.file, l.span.start, l.span.end, !l.primary));

    let mut i = 0usize;
    while i < sorted.len() {
        let file_id = sorted[i].span.file;
        let group_start = i;
        while i < sorted.len() && sorted[i].span.file == file_id {
            i += 1;
        }
        if let Some(file) = sources.get(file_id) {
            write_file_label_group(out, diag.severity, &sorted[group_start..i], file, p);
        }
    }
}

fn resolve_label<'a>(label: &'a Label, file: &SourceFile) -> ResolvedLabel<'a> {
    let start = file.line_col(label.span.start);
    let raw_end = file.line_col(label.span.end);
    let start_byte = label.span.start.as_usize().min(file.text().len());
    let raw_end_byte = label.span.end.as_usize().min(file.text().len());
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

fn write_file_label_group(
    out: &mut String,
    severity: Severity,
    labels: &[&Label],
    file: &SourceFile,
    p: Palette,
) {
    let mut resolved: Vec<ResolvedLabel<'_>> =
        labels.iter().map(|l| resolve_label(l, file)).collect();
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

    // Sort labels once by start line for O(lines + labels) sweep-line traversal.
    resolved.sort_by_key(|r| (r.start.line, !r.label.primary, r.start_byte, r.end_byte));
    let lines_to_show = collect_display_lines(&resolved);

    let mut active: Vec<usize> = Vec::new();
    let mut next_idx = 0usize;
    let mut prev_line: Option<u32> = None;
    for line_no in lines_to_show {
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
        while next_idx < resolved.len() && resolved[next_idx].start.line <= line_no {
            if resolved[next_idx].end_line >= line_no {
                active.push(next_idx);
            }
            next_idx += 1;
        }
        active.retain(|&idx| resolved[idx].end_line >= line_no);
        if active.len() > 1 {
            active.sort_by_key(|&idx| {
                let r = &resolved[idx];
                (!r.label.primary, r.start_byte, r.end_byte)
            });
        }
        write_source_line_with_underlines(
            out, severity, file, line_no, gutter_w, &resolved, &active, p,
        );
        prev_line = Some(line_no);
    }
}

fn collect_display_lines(resolved: &[ResolvedLabel<'_>]) -> Vec<u32> {
    let mut lines = Vec::new();
    for r in resolved {
        if !r.multiline || r.end_line - r.start.line < MAX_VERBATIM_MULTILINE {
            for ln in r.start.line..=r.end_line {
                lines.push(ln);
            }
        } else {
            lines.push(r.start.line);
            lines.push(r.start.line + 1);
            lines.push(r.end_line);
        }
    }
    lines.sort_unstable();
    lines.dedup();
    lines
}

fn label_line_byte_span(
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

#[expect(
    clippy::too_many_arguments,
    reason = "line renderer needs output buffer, severity, file, line number, gutter width, labels, active indices, and palette"
)]
fn write_source_line_with_underlines(
    out: &mut String,
    severity: Severity,
    file: &SourceFile,
    line_no: u32,
    gutter_w: usize,
    resolved: &[ResolvedLabel<'_>],
    active: &[usize],
    p: Palette,
) {
    let (line_start, line_end) = file
        .line_index()
        .line_byte_range(file.text(), line_no)
        .unwrap_or((0, 0));
    let raw_line = file.text().get(line_start..line_end).unwrap_or("");
    let focus_byte = active.first().map_or(0, |&idx| {
        label_line_byte_span(&resolved[idx], line_no, line_start, raw_line.len()).0
    });
    let win = build_source_window(raw_line, focus_byte);

    let _ = writeln!(
        out,
        "{}{line_no:>width$} |{} {}",
        p.gutter,
        p.reset,
        win.rendered,
        width = gutter_w
    );

    for &idx in active {
        let r = &resolved[idx];
        let (b_start, b_end, show_msg) =
            label_line_byte_span(r, line_no, line_start, raw_line.len());
        let (pad, width) = win.span_pad_and_width(b_start, b_end);
        let (marker, color) = match r.label.style() {
            LabelStyle::Primary => ('^', p.severity_color(severity)),
            LabelStyle::Secondary => ('-', p.secondary),
        };
        let _ = write!(out, "{:>gw$} {}|{} ", "", p.gutter, p.reset, gw = gutter_w);
        for _ in 0..pad {
            out.push(' ');
        }
        out.push_str(color);
        for _ in 0..width {
            out.push(marker);
        }
        if show_msg && !r.label.message.is_empty() {
            out.push(' ');
            push_sanitized_inline(out, &r.label.message);
        }
        out.push_str(p.reset);
        out.push('\n');
    }
}
