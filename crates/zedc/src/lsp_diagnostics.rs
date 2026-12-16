//! LSP push (`textDocument/publishDiagnostics`) and pull (`textDocument/diagnostic`)
//! diagnostic encoding for `zedc lsp` with exact 0-based UTF-16 line/column positions.

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, Severity};
use zed_driver::JsonWriter;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, format_source_canonical_with_mode};

use crate::lsp_json::{RpcId, full_doc_end_position};
use crate::lsp_session_rpc::{
    begin_rpc_response, json_rpc_error, write_live_evolve_experimental,
    write_semantic_capabilities, write_text_edit,
};

/// Precomputed line-start byte offsets enabling `O(log L + line_len)` UTF-16 position lookups.
struct LineIndex {
    line_starts: Vec<usize>,
}

impl LineIndex {
    fn new(source: &str) -> Self {
        let mut line_starts = vec![0usize];
        for (i, &b) in source.as_bytes().iter().enumerate() {
            if b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        Self { line_starts }
    }

    fn byte_offset_to_lsp_pos(&self, source: &str, byte_offset: usize) -> (usize, usize) {
        let clamped = source.floor_char_boundary(byte_offset.min(source.len()));
        let line = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self.line_starts[line];
        let col_utf16 = source[line_start..clamped]
            .chars()
            .filter(|&c| c != '\r')
            .map(char::len_utf16)
            .sum();
        (line, col_utf16)
    }
}

/// Maps `zed_diag::Severity` to LSP `DiagnosticSeverity` (`1..=4`).
#[must_use]
const fn lsp_severity(sev: Severity) -> usize {
    match sev {
        Severity::Error => 1,
        Severity::Warning => 2,
        Severity::Note => 3,
        Severity::Remark => 4,
    }
}

/// Writes `"diagnosticProvider"` inside LSP `initialize` server capabilities.
pub(crate) fn write_diagnostic_capability(w: &mut JsonWriter) {
    w.begin_field_obj("diagnosticProvider");
    w.field_bool("interFileDependencies", true);
    w.field_bool("workspaceDiagnostics", false);
    w.end_obj();
}

/// Writes a single LSP `Diagnostic` object into an open JSON array.
fn write_lsp_diagnostic(w: &mut JsonWriter, source: &str, index: &LineIndex, diag: &DiagDoc) {
    let (start_b, end_b) = diag
        .primary_span()
        .map_or((0usize, 0usize), |s| (s.start.0 as usize, s.end.0 as usize));
    let (sl, sc) = index.byte_offset_to_lsp_pos(source, start_b);
    let (el, ec) = index.byte_offset_to_lsp_pos(source, end_b.max(start_b));
    w.begin_obj();
    w.begin_field_obj("range");
    w.begin_field_obj("start");
    w.field_usize("line", sl);
    w.field_usize("character", sc);
    w.end_obj();
    w.begin_field_obj("end");
    w.field_usize("line", el);
    w.field_usize("character", ec);
    w.end_obj();
    w.end_obj();
    w.field_usize("severity", lsp_severity(diag.severity));
    w.field_str("code", diag.code.as_str());
    w.field_str("source", "zedc");
    w.field_str("message", &diag.headline);
    w.end_obj();
}

/// Builds a JSON-RPC `textDocument/publishDiagnostics` notification for `uri`.
#[must_use]
pub(crate) fn build_publish_diagnostics_notification(
    uri: &str,
    source: &str,
    diags: &[DiagDoc],
) -> String {
    let mut w = JsonWriter::with_capacity(128 + diags.len() * 128);
    w.begin_obj();
    w.field_str("jsonrpc", "2.0");
    w.field_str("method", "textDocument/publishDiagnostics");
    w.begin_field_obj("params");
    w.field_str("uri", uri);
    w.begin_field_arr("diagnostics");
    if !diags.is_empty() {
        let index = LineIndex::new(source);
        for d in diags {
            write_lsp_diagnostic(&mut w, source, &index, d);
        }
    }
    w.end_arr();
    w.end_obj();
    w.end_obj();
    w.finish()
}

/// Builds an LSP 3.17 `textDocument/diagnostic` full document diagnostic report response.
#[must_use]
pub(crate) fn build_pull_diagnostics_response(
    id: &RpcId,
    source: &str,
    diags: &[DiagDoc],
) -> String {
    let mut w = begin_rpc_response(128 + diags.len() * 128, id);
    w.begin_field_obj("result");
    w.field_str("kind", "full");
    w.begin_field_arr("items");
    if !diags.is_empty() {
        let index = LineIndex::new(source);
        for d in diags {
            write_lsp_diagnostic(&mut w, source, &index, d);
        }
    }
    w.end_arr();
    w.end_obj();
    w.end_obj();
    w.finish()
}

/// Builds the LSP `initialize` capability response including diagnosticProvider.
#[must_use]
pub(crate) fn build_initialize_response(id: &RpcId, default_max_width: usize) -> String {
    let mut w = begin_rpc_response(512, id);
    w.begin_field_obj("result");
    w.begin_field_obj("capabilities");
    w.field_usize("textDocumentSync", 1);
    w.field_bool("documentFormattingProvider", true);
    write_semantic_capabilities(&mut w);
    write_diagnostic_capability(&mut w);
    w.begin_field_obj("documentOnTypeFormattingProvider");
    w.field_str("firstTriggerCharacter", " ");
    w.begin_field_arr("moreTriggerCharacter");
    ["\n", ".", ",", ";", ":", ")", "]", "}", "/"]
        .iter()
        .for_each(|c| w.str_val(c));
    w.end_arr();
    w.end_obj();
    w.begin_field_obj("experimental");
    w.begin_field_obj("zedCommentReflow");
    w.field_str("method", "zed/reflowComment");
    w.field_usize("defaultMaxWidth", default_max_width);
    w.end_obj();
    write_live_evolve_experimental(&mut w);
    w.end_obj();
    w.end_obj();
    w.begin_field_obj("serverInfo");
    w.field_str("name", "zedc-lsp");
    w.field_str("version", env!("CARGO_PKG_VERSION"));
    w.end_obj();
    w.end_obj();
    w.end_obj();
    w.finish()
}

/// Formats `src` canonically and builds the `textDocument/formatting` JSON-RPC response.
#[must_use]
pub(crate) fn build_formatting_response(id: &RpcId, src: &str, mode: SyntaxMode) -> String {
    let out = match format_source_canonical_with_mode(FileId(0), src, mode) {
        Ok(o) => o,
        Err(err) => return json_rpc_error(id, -32603, &format!("format failed: {err}")),
    };
    let mut w = begin_rpc_response(out.formatted.len() + 128, id);
    w.begin_field_arr("result");
    if out.formatted != src {
        let (end_line, end_char) = full_doc_end_position(src);
        write_text_edit(&mut w, (0, end_line, end_char), &out.formatted);
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

/// Builds the `textDocument/onTypeFormatting` JSON-RPC response from an optional reflow edit.
#[must_use]
pub(crate) fn build_on_type_formatting_response(
    id: &RpcId,
    edit: Option<(usize, usize, usize, &str)>,
) -> String {
    let mut w = begin_rpc_response(256, id);
    w.begin_field_arr("result");
    if let Some((sl, el, ec, txt)) = edit {
        write_text_edit(&mut w, (sl, el, ec), txt);
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

/// Builds the `zed/reflowComment` JSON-RPC response from edit range, text, and cursor.
#[must_use]
pub(crate) fn build_reflow_comment_response(
    id: &RpcId,
    range: (usize, usize, usize),
    new_text: &str,
    cursor: (usize, usize),
) -> String {
    let mut w = begin_rpc_response(new_text.len() + 192, id);
    w.begin_field_obj("result");
    w.begin_field_arr("edits");
    write_text_edit(&mut w, range, new_text);
    w.end_arr();
    w.begin_field_obj("cursor");
    w.field_usize("line", cursor.0);
    w.field_usize("character", cursor.1);
    w.end_obj();
    w.end_obj();
    w.end_obj();
    w.finish()
}
