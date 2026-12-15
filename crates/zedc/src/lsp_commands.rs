//! Stdio Language Server Protocol server (`zedc lsp`) with live Markdown-aware
//! comment auto-wrap/unwrap (`zed/reflowComment`, `textDocument/onTypeFormatting`,
//! and `textDocument/formatting`) backed by `zed_syntax` (`R9-04`, `design/02-03 §5`).

#![forbid(unsafe_code)]

use std::io::{self, BufRead, Write};
use std::path::PathBuf;

use anyhow::Result;
use clap::Args;
use zed_driver::{LivePatchCap, LspSessionConfig, LspWorkspaceSession, PortCaps};
use zed_hash::{FastHashMap, FastHashSet};
use zed_span::FileId;
use zed_syntax::{
    CANON_LINE_WIDTH, SyntaxMode, format_source_canonical_with_mode, reflow_comment_at_cursor,
};

use crate::commands::CliExitCode;
use crate::lsp_json::{
    JsonVal, RpcId, full_doc_end_position, line_span_at, lsp_pos_to_byte_offset, parse_json,
    read_lsp_frame, scalar_col_to_utf16_col, utf16_col_to_scalar_col, write_lsp_frame,
};
use crate::lsp_session_rpc::{
    begin_rpc_response, dispatch_session_request, extract_position, json_rpc_error,
    json_rpc_null_result, write_live_evolve_experimental, write_semantic_capabilities,
    write_text_edit,
};
use crate::lsp_workspace::{
    discover_roots_for_doc_uri, extract_workspace_roots, load_workspace_roots,
};

/// CLI arguments for `zedc lsp`.
#[derive(Debug, Args)]
pub(crate) struct LspArgs {
    /// Target maximum rendered line width for comment reflow (default: `110`).
    #[arg(long, default_value_t = CANON_LINE_WIDTH)]
    pub(crate) max_width: usize,
    /// Format documents using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
    /// Exit cleanly after processing a single framed JSON-RPC message.
    #[arg(long)]
    pub(crate) once: bool,
    /// Authorize W^X single-function live patching (`zed/livePatch`).
    #[arg(long)]
    pub(crate) live_patch: bool,
}

/// Computed LSP `TextEdit` and post-reflow UTF-16 cursor position.
pub(crate) struct LspReflowResult {
    pub(crate) start_line: usize,
    pub(crate) end_line: usize,
    pub(crate) end_utf16_char: usize,
    pub(crate) new_text: String,
    pub(crate) cursor_line: usize,
    pub(crate) cursor_utf16_char: usize,
}

/// Runs `zedc lsp [--max-width 110] [--dot-assign] [--once]` over stdio.
pub(crate) fn cmd_lsp(args: LspArgs) -> Result<String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut writer = stdout.lock();
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let clean_exit = serve_lsp_io(
        &mut reader,
        &mut writer,
        args.max_width,
        mode,
        args.once,
        args.live_patch,
    )?;
    if !clean_exit {
        return Err(CliExitCode(1).into());
    }
    Ok(String::new())
}

/// Stateful stdio JSON-RPC 2.0 LSP server.
pub struct LspServer {
    docs: FastHashMap<String, String>,
    scanned_roots: FastHashSet<PathBuf>,
    session: LspWorkspaceSession,
    default_max_width: usize,
    syntax_mode: SyntaxMode,
    shutdown_requested: bool,
    exited: bool,
}

impl LspServer {
    /// Creates a new LSP session with the given default comment width and syntax mode.
    #[must_use]
    pub fn new(default_max_width: usize, syntax_mode: SyntaxMode) -> Self {
        let cfg = LspSessionConfig {
            syntax_mode,
            ..LspSessionConfig::default()
        };
        Self {
            docs: FastHashMap::default(),
            scanned_roots: FastHashSet::default(),
            session: LspWorkspaceSession::new(cfg),
            default_max_width: default_max_width.max(20),
            syntax_mode,
            shutdown_requested: false,
            exited: false,
        }
    }

    /// Enables live W^X single-function hot-patching (`zed/livePatch`) on this LSP server.
    pub fn enable_live_patch(&mut self) {
        let pcap = zed_driver::live_patch::LivePatchCap::new(PortCaps::deny_all(), true);
        let ecap = LivePatchCap::new(1, "zedc-lsp");
        self.session.enable_live_patch(pcap, ecap);
    }

    /// Borrows the underlying incremental [`LspWorkspaceSession`].
    #[must_use]
    pub const fn session(&self) -> &LspWorkspaceSession {
        &self.session
    }

    /// Mutably borrows the underlying incremental [`LspWorkspaceSession`].
    pub fn session_mut(&mut self) -> &mut LspWorkspaceSession {
        &mut self.session
    }

    /// Processes a single JSON-RPC 2.0 payload; returns `None` for notifications.
    pub fn handle_message(&mut self, payload: &str) -> Option<String> {
        let root = match parse_json(payload) {
            Ok(v) => v,
            Err(_) => return Some(json_rpc_error(&RpcId::Null, -32700, "parse error")),
        };
        let Some(obj) = root.as_obj() else {
            return Some(json_rpc_error(&RpcId::Null, -32600, "invalid request"));
        };
        let id = obj.get("id").and_then(RpcId::from_val);
        let method = obj.get("method").and_then(JsonVal::as_str).unwrap_or("");
        let params = obj.get("params");

        let Some(req_id) = id else {
            self.handle_notification(method, params);
            return None;
        };
        if method == "shutdown" {
            self.shutdown_requested = true;
            return Some(json_rpc_null_result(&req_id));
        }
        if method == "initialize" {
            let roots = extract_workspace_roots(params);
            load_workspace_roots(
                &roots,
                &mut self.scanned_roots,
                &mut self.docs,
                &mut self.session,
            );
            return Some(self.build_initialize_response(&req_id));
        }
        if let Some(resp) =
            dispatch_session_request(&mut self.session, &self.docs, &req_id, method, params)
        {
            return Some(resp);
        }
        Some(self.dispatch_readonly_request(&req_id, method, params))
    }

    /// Processes a read-only JSON-RPC 2.0 request without mutating server state.
    #[must_use]
    pub fn handle_readonly_request(&self, payload: &str) -> String {
        let root = match parse_json(payload) {
            Ok(v) => v,
            Err(_) => return json_rpc_error(&RpcId::Null, -32700, "parse error"),
        };
        let Some(obj) = root.as_obj() else {
            return json_rpc_error(&RpcId::Null, -32600, "invalid request");
        };
        let req_id = obj
            .get("id")
            .and_then(RpcId::from_val)
            .unwrap_or(RpcId::Null);
        let method = obj.get("method").and_then(JsonVal::as_str).unwrap_or("");
        self.dispatch_readonly_request(&req_id, method, obj.get("params"))
    }

    fn handle_notification(&mut self, method: &str, params: Option<&JsonVal>) {
        match method {
            "initialized" => {}
            "exit" => self.exited = true,
            "textDocument/didOpen" => {
                if let Some(td) = params.and_then(|p| p.get("textDocument"))
                    && let Some(uri) = td.get("uri").and_then(JsonVal::as_str)
                    && let Some(text) = td.get("text").and_then(JsonVal::as_str)
                {
                    self.docs.insert(uri.to_owned(), text.to_owned());
                    let roots = discover_roots_for_doc_uri(uri);
                    load_workspace_roots(
                        &roots,
                        &mut self.scanned_roots,
                        &mut self.docs,
                        &mut self.session,
                    );
                }
            }
            "textDocument/didChange" => self.apply_did_change(params),
            "textDocument/didClose" => {
                if let Some(uri) = params.and_then(|p| p.get("textDocument")?.get("uri")?.as_str())
                {
                    self.docs.remove(uri);
                    let _ = self.session.close_unit(uri);
                }
            }
            _ => {}
        }
    }

    fn apply_did_change(&mut self, params: Option<&JsonVal>) {
        let Some(p) = params else {
            return;
        };
        let Some(uri) = p.get("textDocument").and_then(|td| td.get("uri")?.as_str()) else {
            return;
        };
        let Some(changes) = p.get("contentChanges").and_then(JsonVal::as_arr) else {
            return;
        };
        let doc = self.docs.entry(uri.to_owned()).or_default();
        for ch in changes {
            let Some(new_text) = ch.get("text").and_then(JsonVal::as_str) else {
                continue;
            };
            if let Some(range) = ch.get("range")
                && let Some((sl, sc)) = extract_position(range.get("start"))
                && let Some((el, ec)) = extract_position(range.get("end"))
            {
                let start_b = lsp_pos_to_byte_offset(doc, sl, sc);
                let end_b = lsp_pos_to_byte_offset(doc, el, ec).max(start_b);
                doc.replace_range(start_b..end_b, new_text);
            } else {
                doc.clear();
                doc.push_str(new_text);
            }
        }
    }

    fn dispatch_readonly_request(
        &self,
        id: &RpcId,
        method: &str,
        params: Option<&JsonVal>,
    ) -> String {
        match method {
            "initialize" => self.build_initialize_response(id),
            "textDocument/formatting" => self.handle_formatting(id, params),
            "textDocument/onTypeFormatting" => self.handle_on_type_formatting(id, params),
            "zed/reflowComment" => self.handle_reflow_comment(id, params),
            _ => json_rpc_error(id, -32601, "method not found"),
        }
    }

    fn build_initialize_response(&self, id: &RpcId) -> String {
        let mut w = begin_rpc_response(512, id);
        w.begin_field_obj("result");
        w.begin_field_obj("capabilities");
        w.field_usize("textDocumentSync", 1);
        w.field_bool("documentFormattingProvider", true);
        write_semantic_capabilities(&mut w);
        w.begin_field_obj("documentOnTypeFormattingProvider");
        w.field_str("firstTriggerCharacter", " ");
        w.begin_field_arr("moreTriggerCharacter");
        for ch in ["\n", ".", ",", ";", ":", ")", "]", "}", "/"] {
            w.str_val(ch);
        }
        w.end_arr();
        w.end_obj();
        w.begin_field_obj("experimental");
        w.begin_field_obj("zedCommentReflow");
        w.field_str("method", "zed/reflowComment");
        w.field_usize("defaultMaxWidth", self.default_max_width);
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

    fn resolve_doc_text<'a>(&'a self, params: Option<&'a JsonVal>) -> Option<&'a str> {
        if let Some(inline) = params.and_then(|p| p.get("text")).and_then(JsonVal::as_str) {
            return Some(inline);
        }
        let uri = params
            .and_then(|p| p.get("textDocument"))
            .and_then(|td| td.get("uri"))
            .and_then(JsonVal::as_str)?;
        self.docs.get(uri).map(String::as_str)
    }

    fn handle_formatting(&self, id: &RpcId, params: Option<&JsonVal>) -> String {
        let Some(src) = self.resolve_doc_text(params) else {
            return json_rpc_error(id, -32602, "unknown document uri");
        };
        let out = match format_source_canonical_with_mode(FileId(0), src, self.syntax_mode) {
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

    fn resolve_reflow_inputs<'a>(
        &'a self,
        id: &RpcId,
        params: Option<&'a JsonVal>,
        opt_width: Option<usize>,
    ) -> Result<(&'a str, usize, usize, usize), String> {
        let Some(src) = self.resolve_doc_text(params) else {
            return Err(json_rpc_error(id, -32602, "unknown document uri"));
        };
        let Some((line, utf16_char)) = extract_position(params.and_then(|p| p.get("position")))
        else {
            return Err(json_rpc_error(id, -32602, "missing position"));
        };
        Ok((
            src,
            line,
            utf16_char,
            opt_width.unwrap_or(self.default_max_width),
        ))
    }

    fn handle_on_type_formatting(&self, id: &RpcId, params: Option<&JsonVal>) -> String {
        let width = params
            .and_then(|p| p.get("options"))
            .and_then(|o| o.get("maxWidth"))
            .and_then(JsonVal::as_usize);
        let (src, line, utf16_char, width) = match self.resolve_reflow_inputs(id, params, width) {
            Ok(v) => v,
            Err(resp) => return resp,
        };
        let mut w = begin_rpc_response(256, id);
        w.begin_field_arr("result");
        if let Some(res) = reflow_comment_for_lsp(src, line, utf16_char, width) {
            let r = (res.start_line, res.end_line, res.end_utf16_char);
            write_text_edit(&mut w, r, &res.new_text);
        }
        w.end_arr();
        w.end_obj();
        w.finish()
    }

    fn handle_reflow_comment(&self, id: &RpcId, params: Option<&JsonVal>) -> String {
        let width = params
            .and_then(|p| p.get("maxWidth"))
            .and_then(JsonVal::as_usize);
        let (src, line, utf16_char, width) = match self.resolve_reflow_inputs(id, params, width) {
            Ok(v) => v,
            Err(resp) => return resp,
        };
        let Some(res) = reflow_comment_for_lsp(src, line, utf16_char, width) else {
            return json_rpc_null_result(id);
        };
        let mut w = begin_rpc_response(res.new_text.len() + 192, id);
        w.begin_field_obj("result");
        w.begin_field_arr("edits");
        let r = (res.start_line, res.end_line, res.end_utf16_char);
        write_text_edit(&mut w, r, &res.new_text);
        w.end_arr();
        w.begin_field_obj("cursor");
        w.field_usize("line", res.cursor_line);
        w.field_usize("character", res.cursor_utf16_char);
        w.end_obj();
        w.end_obj();
        w.end_obj();
        w.finish()
    }
}

/// Computes an LSP UTF-16 `TextEdit` and cursor position for a live comment
/// reflow in `O(bytes up to paragraph end)` time (zero allocation on non-comments).
#[must_use]
pub(crate) fn reflow_comment_for_lsp(
    source: &str,
    cursor_line: usize,
    cursor_utf16_char: usize,
    max_width: usize,
) -> Option<LspReflowResult> {
    let cur_span = line_span_at(source, cursor_line)?;
    let scalar_col = utf16_col_to_scalar_col(cur_span.text, cursor_utf16_char);
    let edit = reflow_comment_at_cursor(source, cursor_line, scalar_col, max_width)?;
    let last_line_idx = edit.end_line_exclusive.saturating_sub(1);
    let last_span = line_span_at(source, last_line_idx)?;
    let is_crlf = last_span.is_crlf
        || cur_span.is_crlf
        || (edit.start_line < last_line_idx
            && line_span_at(source, edit.start_line).is_some_and(|s| s.is_crlf));
    let eol = if is_crlf { "\r\n" } else { "\n" };

    // Preserve a trailing space when the user just pressed Spacebar at paragraph end.
    let trimmed_cur_scalars = cur_span.text.trim_end_matches([' ', '\t']).chars().count();
    let emitted_lines = edit.replacement.bytes().filter(|&b| b == b'\n').count() + 1;
    let last_emitted_line = edit.start_line + emitted_lines - 1;
    let last_emitted_cols = edit
        .replacement
        .rsplit('\n')
        .next()
        .map_or(0, |l| l.chars().count());
    let mut replacement = edit.replacement;
    let mut new_cursor_col = edit.new_cursor_col;
    if cursor_line == last_line_idx
        && scalar_col > trimmed_cur_scalars
        && edit.new_cursor_line == last_emitted_line
        && new_cursor_col == last_emitted_cols
    {
        replacement.push(' ');
        new_cursor_col += 1;
    }

    let mut new_text = if is_crlf {
        replacement.replace('\n', "\r\n")
    } else {
        replacement
    };
    let (end_line, end_utf16_char) = if last_span.has_newline {
        new_text.push_str(eol);
        (edit.end_line_exclusive, 0)
    } else {
        (last_line_idx, last_span.text.encode_utf16().count())
    };
    let orig_start = lsp_pos_to_byte_offset(source, edit.start_line, 0);
    let orig_end = lsp_pos_to_byte_offset(source, end_line, end_utf16_char);
    if source.get(orig_start..orig_end) == Some(new_text.as_str()) {
        return None;
    }

    let rel_cursor_line = edit.new_cursor_line.saturating_sub(edit.start_line);
    let cursor_line_str = line_span_at(&new_text, rel_cursor_line).map_or("", |s| s.text);
    let cursor_utf16_char = scalar_col_to_utf16_col(cursor_line_str, new_cursor_col);

    Some(LspReflowResult {
        start_line: edit.start_line,
        end_line,
        end_utf16_char,
        new_text,
        cursor_line: edit.new_cursor_line,
        cursor_utf16_char,
    })
}

/// Runs the stdio LSP framing loop; returns `Ok(true)` on clean exit.
pub(crate) fn serve_lsp_io(
    reader: &mut dyn BufRead,
    writer: &mut dyn Write,
    max_width: usize,
    mode: SyntaxMode,
    once: bool,
    enable_live_patch: bool,
) -> Result<bool> {
    let mut server = LspServer::new(max_width, mode);
    if enable_live_patch {
        server.enable_live_patch();
    }
    loop {
        let payload = match read_lsp_frame(reader) {
            Ok(Some(body)) => body,
            Ok(None) => return Ok(true),
            Err(err) => {
                let resp = json_rpc_error(&RpcId::Null, -32700, &err.to_string());
                let _ = write_lsp_frame(writer, &resp);
                return Ok(false);
            }
        };
        if let Some(resp) = server.handle_message(&payload) {
            write_lsp_frame(writer, &resp)?;
        }
        if server.exited {
            return Ok(server.shutdown_requested);
        }
        if once {
            return Ok(true);
        }
    }
}
