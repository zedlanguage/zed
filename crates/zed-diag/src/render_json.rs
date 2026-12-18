//! Deterministic, zero-dependency RFC 8259 JSON renderer for LSP and Agent APIs.

use std::fmt::Write as _;

use zed_span::{SourceMap, Span};

use crate::model::{DerivationStep, DiagDoc, Label};
use crate::repair::{RepairOption, TextEdit};
use crate::target_blocker::write_target_blocker_json;

/// Renders a single [`DiagDoc`] as a deterministic JSON object.
#[must_use]
pub fn render_json(diag: &DiagDoc, sources: &SourceMap) -> String {
    let mut out = String::with_capacity(256);
    write_diag_json(&mut out, diag, sources);
    out
}

/// Renders a slice of [`DiagDoc`]s as a deterministic JSON array.
#[must_use]
pub fn render_json_batch(diags: &[DiagDoc], sources: &SourceMap) -> String {
    let mut out = String::with_capacity(diags.len().saturating_mul(420) + 2);
    out.push('[');
    for (idx, diag) in diags.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        write_diag_json(&mut out, diag, sources);
    }
    out.push(']');
    out
}

fn write_diag_json(out: &mut String, diag: &DiagDoc, sources: &SourceMap) {
    out.push_str("{\"code\":");
    write_json_str(out, diag.code.as_str());
    out.push_str(",\"severity\":");
    write_json_str(out, diag.severity.as_str());
    out.push_str(",\"headline\":");
    write_json_str(out, &diag.headline);

    out.push_str(",\"labels\":[");
    for (idx, label) in diag.labels.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        write_label_json(out, label, sources);
    }
    out.push_str("],\"derivation\":[");
    for (idx, step) in diag.derivation.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        write_derivation_json(out, step, sources);
    }
    out.push_str("],\"notes\":[");
    for (idx, note) in diag.notes.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        write_json_str(out, note);
    }
    out.push_str("],\"repairs\":[");
    for (idx, repair) in diag.repairs.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        write_repair_json(out, repair, sources);
    }
    out.push(']');
    if !diag.active_constraints.is_empty() {
        out.push_str(",\"active_constraints\":[");
        for (idx, constraint) in diag.active_constraints.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            write_json_str(out, constraint);
        }
        out.push(']');
    }
    if let Some(blocker) = &diag.target_blocker {
        out.push_str(",\"target_blocker\":");
        write_target_blocker_json(out, blocker);
    }
    out.push('}');
}

fn write_label_json(out: &mut String, label: &Label, sources: &SourceMap) {
    out.push_str("{\"primary\":");
    out.push_str(if label.primary { "true" } else { "false" });
    out.push(',');
    write_span_fields(out, label.span, sources);
    out.push_str(",\"message\":");
    write_json_str(out, &label.message);
    out.push('}');
}

fn write_derivation_json(out: &mut String, step: &DerivationStep, sources: &SourceMap) {
    out.push_str("{\"message\":");
    write_json_str(out, &step.message);
    out.push_str(",\"span\":");
    match step.span {
        Some(span) if !span.is_synthetic() => {
            out.push('{');
            write_span_fields(out, span, sources);
            out.push('}');
        }
        _ => out.push_str("null"),
    }
    out.push('}');
}

pub(crate) fn write_repair_json(out: &mut String, repair: &RepairOption, sources: &SourceMap) {
    out.push_str("{\"description\":");
    write_json_str(out, &repair.description);
    out.push_str(",\"safety\":");
    write_json_str(out, repair.safety.as_str());
    out.push_str(",\"edits\":[");
    for (idx, edit) in repair.edits.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        write_edit_json(out, edit, sources);
    }
    out.push_str("]}");
}

fn write_edit_json(out: &mut String, edit: &TextEdit, sources: &SourceMap) {
    out.push('{');
    write_span_fields(out, edit.span, sources);
    out.push_str(",\"replacement\":");
    write_json_str(out, &edit.replacement);
    out.push('}');
}

#[inline]
fn push_u32(out: &mut String, mut n: u32) {
    let mut buf = [0u8; 10];
    let mut i = buf.len();
    loop {
        i -= 1;
        buf[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if let Ok(s) = std::str::from_utf8(&buf[i..]) {
        out.push_str(s);
    }
}

#[inline]
fn write_span_fields(out: &mut String, span: Span, sources: &SourceMap) {
    out.push_str("\"file_id\":");
    push_u32(out, span.file.0);
    out.push_str(",\"start\":");
    push_u32(out, span.start.0);
    out.push_str(",\"end\":");
    push_u32(out, span.end.0);
    if let Some(file) = sources.get(span.file) {
        let start_lc = file.line_col(span.start);
        let end_lc = file.line_col(span.end);
        out.push_str(",\"file\":");
        write_json_str(out, file.name());
        out.push_str(",\"start_line\":");
        push_u32(out, start_lc.line);
        out.push_str(",\"start_col\":");
        push_u32(out, start_lc.col);
        out.push_str(",\"end_line\":");
        push_u32(out, end_lc.line);
        out.push_str(",\"end_col\":");
        push_u32(out, end_lc.col);
    } else {
        out.push_str(",\"file\":null,\"start_line\":null,\"start_col\":null,\"end_line\":null,\"end_col\":null");
    }
}

/// Escapes and quotes `text` as a valid RFC 8259 JSON string literal.
#[inline]
pub(crate) fn write_json_str(out: &mut String, text: &str) {
    out.push('"');
    let bytes = text.as_bytes();
    let mut seg_start = 0usize;
    for (i, &b) in bytes.iter().enumerate() {
        if b >= 0x20 && b != b'"' && b != b'\\' {
            continue;
        }
        if i > seg_start {
            out.push_str(&text[seg_start..i]);
        }
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            0x08 => out.push_str("\\b"),
            0x0C => out.push_str("\\f"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            c => {
                let _ = write!(out, "\\u{:04x}", u32::from(c));
            }
        }
        seg_start = i + 1;
    }
    if seg_start < bytes.len() {
        out.push_str(&text[seg_start..]);
    }
    out.push('"');
}
