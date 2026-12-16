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
use zed_syntax::{CANON_LINE_WIDTH, SyntaxMode, format_source_canonical_with_mode};

use crate::commands::CliExitCode;
use crate::lsp_json::{
    JsonVal, RpcId, full_doc_end_position, lsp_pos_to_byte_offset, parse_json, read_lsp_frame,
    write_lsp_frame,
};
use crate::lsp_session_rpc::{
    begin_rpc_response, dispatch_session_request, extract_position, json_rpc_error,
    json_rpc_null_result, write_live_evolve_experimental, write_semantic_capabilities,
    write_text_edit,
};
pub(crate) use crate::lsp_workspace::reflow_comment_for_lsp;
use crate::lsp_workspace::{
    extract_workspace_roots, flush_dirty_docs_into_session, ident_at_lsp_pos, load_doc_on_demand,
    load_scoped_imports_for_doc,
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

/// Runs `zedc lsp [--max-width 110] [--dot-assign] [--once]` over stdio.
pub(crate) fn cmd_lsp(args: LspArgs) -> Result<String> {
    let (stdin, stdout) = (io::stdin(), io::stdout());
    let (mut reader, mut writer) = (stdin.lock(), stdout.lock());
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let clean_exit = serve_lsp_io(
        &mut reader,
        &mut writer,
        args.max_width,
        mode,
        args.once,
        args.live_patch,
    )?;
    if clean_exit {
        Ok(String::new())
    } else {
        Err(CliExitCode(1).into())
    }
}

/// Stateful stdio JSON-RPC 2.0 LSP server.
pub struct LspServer {
    docs: FastHashMap<String, String>,
    workspace_roots: Vec<PathBuf>,
    doc_imports: FastHashMap<String, Vec<String>>,
    dirty_uris: FastHashSet<String>,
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
            workspace_roots: Vec::new(),
            doc_imports: FastHashMap::default(),
            dirty_uris: FastHashSet::default(),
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
        if self.shutdown_requested {
            return Some(json_rpc_error(&req_id, -32600, "server is shutting down"));
        }
        if method == "shutdown" {
            self.shutdown_requested = true;
            return Some(json_rpc_null_result(&req_id));
        }
        if method == "initialize" {
            for r in extract_workspace_roots(params) {
                if !self.workspace_roots.contains(&r) {
                    self.workspace_roots.push(r);
                }
            }
            return Some(self.build_initialize_response(&req_id));
        }
        self.ensure_request_doc_loaded(params);
        flush_dirty_docs_into_session(
            Self::request_doc_uri(params),
            &mut self.dirty_uris,
            &self.workspace_roots,
            &mut self.docs,
            &mut self.doc_imports,
            &mut self.session,
        );
        if let Some(resp) =
            dispatch_session_request(&mut self.session, &self.docs, &req_id, method, params)
        {
            if self.needs_cross_file_retry(method, params, &resp)
                && self.open_scoped_import_deps(params)
                && let Some(retry) =
                    dispatch_session_request(&mut self.session, &self.docs, &req_id, method, params)
            {
                return Some(retry);
            }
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
        if self.shutdown_requested && method != "exit" {
            return;
        }
        match method {
            "initialized" => {}
            "exit" => self.exited = true,
            "textDocument/didOpen" => {
                if let Some(td) = params.and_then(|p| p.get("textDocument"))
                    && let Some(uri) = td.get("uri").and_then(JsonVal::as_str)
                    && let Some(text) = td.get("text").and_then(JsonVal::as_str)
                {
                    self.docs.insert(uri.to_owned(), text.to_owned());
                    let deps = load_scoped_imports_for_doc(
                        uri,
                        text,
                        &self.workspace_roots,
                        &mut self.docs,
                    );
                    self.doc_imports.insert(uri.to_owned(), deps);
                    let _ = self.session.open_unit(uri, text, &[]);
                }
            }
            "textDocument/didChange" => self.apply_did_change(params),
            "textDocument/didClose" => {
                if let Some(uri) = params.and_then(|p| p.get("textDocument")?.get("uri")?.as_str())
                {
                    self.docs.remove(uri);
                    self.doc_imports.remove(uri);
                    self.dirty_uris.remove(uri);
                    let _ = self.session.close_unit(uri);
                }
            }
            _ => {}
        }
    }

    fn request_doc_uri(p: Option<&JsonVal>) -> Option<&str> {
        let p = p?;
        p.get("textDocument")
            .and_then(|t| t.get("uri"))
            .or_else(|| p.get("uri"))?
            .as_str()
    }

    fn ensure_request_doc_loaded(&mut self, params: Option<&JsonVal>) {
        let Some(uri) = Self::request_doc_uri(params).map(str::to_owned) else {
            return;
        };
        if let Some(deps) = load_doc_on_demand(&uri, &self.workspace_roots, &mut self.docs) {
            self.doc_imports.insert(uri, deps);
        }
    }

    fn needs_cross_file_retry(&self, method: &str, params: Option<&JsonVal>, resp: &str) -> bool {
        if method != "textDocument/hover" && method != "textDocument/definition" {
            return false;
        }
        let Some(uri) = Self::request_doc_uri(params) else {
            return false;
        };
        let Some(src) = self.docs.get(uri) else {
            return false;
        };
        let Some((line, ch)) = extract_position(params.and_then(|p| p.get("position"))) else {
            return false;
        };
        let Some(ident) = ident_at_lsp_pos(src, line, ch) else {
            return false;
        };
        if resp.contains("\"result\":null") || resp.contains("\"inferredType\":\"never\"") {
            return true;
        }
        if method == "textDocument/hover" {
            return !resp.contains(&format!("\"symbol\":\"{ident}\""));
        }
        resp.contains(&format!("\"uri\":\"{uri}\""))
    }

    fn open_scoped_import_deps(&mut self, params: Option<&JsonVal>) -> bool {
        let Some(uri) = Self::request_doc_uri(params) else {
            return false;
        };
        let Some(deps) = self.doc_imports.get(uri).cloned() else {
            return false;
        };
        let mut opened_any = false;
        for dep_uri in deps {
            if let Some(dep_src) = self.docs.get(&dep_uri) {
                let before = self.session.open_unit_count();
                let _ = self.session.open_unit(&dep_uri, dep_src, &[]);
                if self.session.open_unit_count() > before {
                    opened_any = true;
                }
            }
        }
        opened_any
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
        self.dirty_uris.insert(uri.to_owned());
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
        ["\n", ".", ",", ";", ":", ")", "]", "}", "/"]
            .iter()
            .for_each(|c| w.str_val(c));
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
        self.docs
            .get(Self::request_doc_uri(params)?)
            .map(String::as_str)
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
        let width = params.and_then(|p| p.get("options")?.get("maxWidth")?.as_usize());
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
        let width = params.and_then(|p| p.get("maxWidth")?.as_usize());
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
