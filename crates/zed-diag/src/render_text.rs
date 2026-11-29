//! Plain-text and ANSI colored diagnostic renderers with UTF-8 scalar column
//! alignment, multi-line underlines, overlapping label support, derivations, and
//! repair menus.

use std::fmt::Write as _;

use zed_span::{LineCol, SourceFile, SourceMap, Span};

use crate::model::{DiagDoc, Label, LabelStyle, Severity};
use crate::repair::RepairOption;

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
struct Palette {
    reset: &'static str,
    bold: &'static str,
    error: &'static str,
    warning: &'static str,
    note: &'static str,
    gutter: &'static str,
    secondary: &'static str,
    repair: &'static str,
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

/// Visual span segment resolved to 1-based UTF-8 scalar line/column bounds.
#[derive(Clone, Copy)]
struct ResolvedLabel<'a> {
    label: &'a Label,
    start: LineCol,
    end: LineCol,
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
    let _ = writeln!(
        out,
        "{sev_color}{}[{}]{}: {}{}{}",
        diag.severity.as_str(),
        diag.code.as_str(),
        p.reset,
        p.bold,
        diag.headline,
        p.reset,
    );

    write_labels(out, diag, sources, p);
    write_derivation(out, diag, sources, p);
    for note in &diag.notes {
        let _ = writeln!(out, "  {}note:{} {note}", p.note, p.reset);
    }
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
    // Half-open `[start, end)` ending right after `\n` (col 1 of next line) visually
    // terminates at the end of the previous line.
    let end = if raw_end.line > start.line && raw_end.col == 1 {
        let prev_line = raw_end.line - 1;
        let prev_len = line_scalar_len(file, prev_line);
        LineCol {
            line: prev_line,
            col: prev_len.saturating_add(1),
        }
    } else {
        raw_end
    };
    let multiline = end.line > start.line;
    ResolvedLabel {
        label,
        start,
        end,
        multiline,
    }
}

fn write_file_label_group(
    out: &mut String,
    severity: Severity,
    labels: &[&Label],
    file: &SourceFile,
    p: Palette,
) {
    let resolved: Vec<ResolvedLabel<'_>> = labels.iter().map(|l| resolve_label(l, file)).collect();
    let max_line = resolved
        .iter()
        .map(|r| r.end.line)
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
    let _ = writeln!(
        out,
        "{:>width$}{}-->{} {}:{header_loc}",
        "",
        p.gutter,
        p.reset,
        file.name(),
        width = gutter_w
    );

    // Collect every line touched by at least one single-line or bounded multi-line label.
    let lines_to_show = collect_display_lines(&resolved);
    let mut prev_line: Option<u32> = None;
    for line_no in lines_to_show {
        if let Some(prev) = prev_line
            && line_no > prev + 1
        {
            let skipped = line_no - prev - 1;
            let _ = writeln!(
                out,
                "{:>width$} {}...{} ({skipped} line{} omitted)",
                "",
                p.gutter,
                p.reset,
                if skipped == 1 { "" } else { "s" },
                width = gutter_w
            );
        }
        write_source_line_with_underlines(out, severity, file, line_no, gutter_w, &resolved, p);
        prev_line = Some(line_no);
    }
}

fn collect_display_lines(resolved: &[ResolvedLabel<'_>]) -> Vec<u32> {
    let mut lines = Vec::new();
    for r in resolved {
        if !r.multiline || r.end.line - r.start.line < MAX_VERBATIM_MULTILINE {
            for ln in r.start.line..=r.end.line {
                lines.push(ln);
            }
        } else {
            lines.push(r.start.line);
            lines.push(r.start.line + 1);
            lines.push(r.end.line);
        }
    }
    lines.sort_unstable();
    lines.dedup();
    lines
}

fn write_source_line_with_underlines(
    out: &mut String,
    severity: Severity,
    file: &SourceFile,
    line_no: u32,
    gutter_w: usize,
    resolved: &[ResolvedLabel<'_>],
    p: Palette,
) {
    let text = file.line_text(line_no).unwrap_or("");
    let line_len = text.chars().count() as u32;
    let _ = writeln!(
        out,
        "{}{line_no:>width$} |{} {text}",
        p.gutter,
        p.reset,
        width = gutter_w
    );

    // Emit one underline row per label touching `line_no`, primary labels first.
    let mut active: Vec<&ResolvedLabel<'_>> = resolved
        .iter()
        .filter(|r| line_no >= r.start.line && line_no <= r.end.line)
        .collect();
    active.sort_by_key(|r| (!r.label.primary, r.start.col, r.end.col));

    for r in active {
        let (col_start, col_end, show_msg) = if !r.multiline {
            (r.start.col, r.end.col, true)
        } else if line_no == r.start.line {
            (
                r.start.col,
                line_len.saturating_add(1).max(r.start.col),
                false,
            )
        } else if line_no == r.end.line {
            (1, r.end.col.max(2), true)
        } else {
            (1, line_len.saturating_add(1).max(2), false)
        };

        let pad = col_start.saturating_sub(1) as usize;
        let width = col_end.saturating_sub(col_start).max(1) as usize;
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
            out.push_str(&r.label.message);
        }
        out.push_str(p.reset);
        out.push('\n');
    }
}

fn write_derivation(out: &mut String, diag: &DiagDoc, sources: &SourceMap, p: Palette) {
    if diag.derivation.is_empty() {
        return;
    }
    let _ = writeln!(out, "  {}because:{}", p.note, p.reset);
    for (idx, step) in diag.derivation.iter().enumerate() {
        let num = idx + 1;
        if let Some((name, lc)) = step.span.and_then(|s| resolve_span_loc(s, sources)) {
            let _ = writeln!(out, "    {num}. [{name}:{lc}] {}", step.message);
        } else {
            let _ = writeln!(out, "    {num}. {}", step.message);
        }
    }
}

fn write_repairs(out: &mut String, repairs: &[RepairOption], sources: &SourceMap, p: Palette) {
    for (idx, repair) in repairs.iter().enumerate() {
        if repairs.len() > 1 {
            let _ = write!(out, "  {}try [{}]:{}", p.repair, idx + 1, p.reset);
        } else {
            let _ = write!(out, "  {}try:{}", p.repair, p.reset);
        }
        match repair.edits.as_slice() {
            [] => {
                let _ = writeln!(out, " {}", repair.description);
            }
            [only] => {
                let _ = writeln!(out, " {} (`{}`)", repair.description, only.replacement);
            }
            many => {
                let _ = writeln!(out, " {} ({} edits)", repair.description, many.len());
                for edit in many {
                    if let Some((name, lc)) = resolve_span_loc(edit.span, sources) {
                        let _ = writeln!(out, "    at {name}:{lc}: `{}`", edit.replacement);
                    } else {
                        let _ = writeln!(out, "    replace: `{}`", edit.replacement);
                    }
                }
            }
        }
    }
}

fn resolve_span_loc(span: Span, sources: &SourceMap) -> Option<(&str, LineCol)> {
    if span.is_synthetic() {
        return None;
    }
    let file = sources.get(span.file)?;
    Some((file.name(), file.line_col(span.start)))
}

fn line_scalar_len(file: &SourceFile, line: u32) -> u32 {
    file.line_text(line)
        .and_then(|s| u32::try_from(s.chars().count()).ok())
        .unwrap_or(0)
}

fn decimal_digits(mut n: u32) -> usize {
    let mut d = 1usize;
    while n >= 10 {
        n /= 10;
        d += 1;
    }
    d
}
