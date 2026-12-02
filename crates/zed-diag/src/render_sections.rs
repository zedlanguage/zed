//! Derivation-chain and repair-menu rendering helpers for text diagnostics.
//!
//! Enforces the normative 5-line derivation truncation rule from
//! `design/04-07 §3.1` (`... (additional lines not shown: N)`) while
//! preserving full chains on cycle diagnostics.

use std::fmt::Write as _;

use zed_span::{LineCol, SourceMap, Span};

use crate::model::{DiagDoc, Severity};
use crate::repair::RepairOption;
use crate::sanitize::push_sanitized_inline;
use crate::target_blocker::TargetBlocker;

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
    pub(crate) remark: &'static str,
    pub(crate) gutter: &'static str,
    pub(crate) secondary: &'static str,
    pub(crate) repair: &'static str,
}

impl Palette {
    pub(crate) const fn for_style(style: RenderStyle) -> Self {
        match style {
            RenderStyle::Plain => Self {
                reset: "",
                bold: "",
                error: "",
                warning: "",
                note: "",
                remark: "",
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
                remark: "\x1b[36m",
                gutter: "\x1b[1;34m",
                secondary: "\x1b[36m",
                repair: "\x1b[1;32m",
            },
        }
    }

    pub(crate) const fn severity_color(self, severity: Severity) -> &'static str {
        match severity {
            Severity::Error => self.error,
            Severity::Warning => self.warning,
            Severity::Note => self.note,
            Severity::Remark => self.remark,
        }
    }
}

/// Maximum derivation steps printed verbatim for non-cycle diagnostics
/// (`design/04-07 §3.1`).
const MAX_VERBATIM_DERIVATION: usize = 5;

fn is_cycle_diagnostic(diag: &DiagDoc) -> bool {
    diag.code.is_cycle_code()
}

pub(crate) fn write_derivation(out: &mut String, diag: &DiagDoc, sources: &SourceMap, p: Palette) {
    if diag.derivation.is_empty() {
        return;
    }
    let _ = writeln!(out, "  {}because:{}", p.note, p.reset);
    let total = diag.derivation.len();
    let omitted = if total > MAX_VERBATIM_DERIVATION && !is_cycle_diagnostic(diag) {
        total - MAX_VERBATIM_DERIVATION
    } else {
        0
    };
    for (idx, step) in diag.derivation.iter().enumerate().skip(omitted) {
        let num = idx + 1;
        if let Some((name, lc)) = step.span.and_then(|s| resolve_span_loc(s, sources)) {
            let _ = write!(out, "    {num}. [");
            push_sanitized_inline(out, name);
            let _ = write!(out, ":{lc}] ");
        } else {
            let _ = write!(out, "    {num}. ");
        }
        push_sanitized_inline(out, &step.message);
        out.push('\n');
    }
    if omitted > 0 {
        let _ = writeln!(out, "    ... (additional lines not shown: {omitted})");
    }
}

pub(crate) fn write_active_constraints(out: &mut String, constraints: &[String], p: Palette) {
    if constraints.is_empty() {
        return;
    }
    let _ = write!(out, "  {}constraints:{} ", p.note, p.reset);
    for (idx, c) in constraints.iter().enumerate() {
        if idx > 0 {
            out.push_str("; ");
        }
        push_sanitized_inline(out, c);
    }
    out.push('\n');
}

pub(crate) fn write_target_blocker(out: &mut String, blocker: Option<&TargetBlocker>, p: Palette) {
    let Some(tb) = blocker else {
        return;
    };
    let _ = write!(out, "  {}target-blocker:{} target=", p.note, p.reset);
    push_sanitized_inline(out, &tb.target);
    out.push_str(" backend=");
    push_sanitized_inline(out, &tb.backend);
    let _ = write!(out, " stage={} feature=", tb.stage.as_str());
    push_sanitized_inline(out, &tb.unsupported_feature);
    if let Some(req) = &tb.required_mode {
        out.push_str(" required=");
        push_sanitized_inline(out, req);
    }
    out.push('\n');
}

pub(crate) fn write_repairs(
    out: &mut String,
    repairs: &[RepairOption],
    sources: &SourceMap,
    p: Palette,
) {
    for (idx, repair) in repairs.iter().enumerate() {
        if repairs.len() > 1 {
            let _ = write!(out, "  {}try [{}]:{} ", p.repair, idx + 1, p.reset);
        } else {
            let _ = write!(out, "  {}try:{} ", p.repair, p.reset);
        }
        push_sanitized_inline(out, &repair.description);
        let safety = repair.safety.as_str();
        match repair.edits.as_slice() {
            [] => {
                let _ = writeln!(out, " [{safety}]");
            }
            [only] => {
                out.push_str(" (`");
                push_sanitized_inline(out, &only.replacement);
                let _ = writeln!(out, "`) [{safety}]");
            }
            many => {
                let _ = writeln!(out, " ({} edits) [{safety}]", many.len());
                for edit in many {
                    if let Some((name, lc)) = resolve_span_loc(edit.span, sources) {
                        out.push_str("    at ");
                        push_sanitized_inline(out, name);
                        let _ = write!(out, ":{lc}: `");
                    } else {
                        out.push_str("    replace: `");
                    }
                    push_sanitized_inline(out, &edit.replacement);
                    out.push_str("`\n");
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
