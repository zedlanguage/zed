//! Derivation-chain and repair-menu rendering helpers for text diagnostics.
//!
//! Enforces the normative 5-line derivation truncation rule from
//! `design/04-07 §3.1` (`... (additional lines not shown: N)`) while
//! preserving full chains on cycle diagnostics.

use std::fmt::Write as _;

use zed_span::{LineCol, SourceMap, Span};

use crate::model::DiagDoc;
use crate::render_text::Palette;
use crate::repair::RepairOption;
use crate::sanitize::{contains_ascii_ci, push_sanitized_inline};

/// Maximum derivation steps printed verbatim for non-cycle diagnostics
/// (`design/04-07 §3.1`).
const MAX_VERBATIM_DERIVATION: usize = 5;

fn is_cycle_diagnostic(diag: &DiagDoc) -> bool {
    contains_ascii_ci(diag.code.as_str(), "cycle")
        || contains_ascii_ci(&diag.headline, "cycle")
        || contains_ascii_ci(&diag.headline, "cyclic")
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
        match repair.edits.as_slice() {
            [] => out.push('\n'),
            [only] => {
                out.push_str(" (`");
                push_sanitized_inline(out, &only.replacement);
                out.push_str("`)\n");
            }
            many => {
                let _ = writeln!(out, " ({} edits)", many.len());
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
