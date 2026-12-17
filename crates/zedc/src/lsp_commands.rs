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
use zed_syntax::{CANON_LINE_WIDTH, SyntaxMode};

use crate::commands::CliExitCode;
use crate::lsp_diagnostics::{
    build_formatting_response, build_initialize_response, build_on_type_formatting_response,
    build_publish_diagnostics_notification, build_pull_diagnostics_response,
    build_reflow_comment_response,
};
use crate::lsp_json::{
    JsonVal, RpcId, lsp_pos_to_byte_offset, parse_json, read_lsp_frame, write_lsp_frame,
};
use crate::lsp_session_rpc::{
    dispatch_session_request, extract_position, json_rpc_error, json_rpc_null_result,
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
    let clean_exit = serve_lsp_io(
        &mut reader,
        &mut writer,
        args.max_width,
        crate::syntax_mode_flag(args.dot_assign),
        args.once,
        args.live_patch,
    )?;
    clean_exit
        .then(String::new)
        .ok_or_else(|| CliExitCode(1).into())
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
    pending_notifications: Vec<String>,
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
            pending_notifications: Vec::new(),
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

    /// Drains queued server-to-client JSON-RPC notifications (e.g. `publishDiagnostics`).
    pub fn drain_notifications(&mut self) -> Vec<String> {
        std::mem::take(&mut self.pending_notifications)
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
            return Some(build_initialize_response(&req_id, self.default_max_width));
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
        if let Some(resp) = self.dispatch_session(&req_id, method, params) {
            if self.needs_cross_file_retry(method, params, &resp)
                && self.open_scoped_import_deps(params)
            {
                return self
                    .dispatch_session(&req_id, method, params)
                    .or(Some(resp));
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
                    self.queue_publish_diagnostics(uri);
                }
            }
            "textDocument/didChange" => self.apply_did_change(params),
            "textDocument/didSave" => {
                if let Some(uri) = Self::request_doc_uri(params).map(str::to_owned) {
                    if let Some(text) = params.and_then(|p| p.get("text")).and_then(JsonVal::as_str)
                    {
                        self.docs.insert(uri.clone(), text.to_owned());
                    }
                    self.dirty_uris.insert(uri.clone());
                    self.flush_and_publish(&uri);
                }
            }
            "textDocument/didClose" => {
                if let Some(uri) = Self::request_doc_uri(params).map(str::to_owned) {
                    self.docs.remove(&uri);
                    self.doc_imports.remove(&uri);
                    self.dirty_uris.remove(&uri);
                    let _ = self.session.close_unit(&uri);
                    self.pending_notifications
                        .push(build_publish_diagnostics_notification(&uri, "", &[]));
                }
            }
            _ => {}
        }
    }

    fn dispatch_session(&mut self, id: &RpcId, m: &str, p: Option<&JsonVal>) -> Option<String> {
        let r = &self.workspace_roots;
        dispatch_session_request(&mut self.session, &self.docs, r, id, m, p)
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
        let owned = uri.to_owned();
        self.dirty_uris.insert(owned.clone());
        self.flush_and_publish(&owned);
    }

    fn flush_and_publish(&mut self, uri: &str) {
        flush_dirty_docs_into_session(
            Some(uri),
            &mut self.dirty_uris,
            &self.workspace_roots,
            &mut self.docs,
            &mut self.doc_imports,
            &mut self.session,
        );
        for (other, deps) in &self.doc_imports {
            if other != uri && deps.iter().any(|d| d == uri) {
                let _ = self.session.refresh_unit_overlay(other);
            }
        }
        self.queue_publish_diagnostics(uri);
    }

    fn queue_publish_diagnostics(&mut self, uri: &str) {
        let src = self.docs.get(uri).map_or("", String::as_str);
        let diags = self.session.unit_diagnostics(uri).unwrap_or(&[]);
        self.pending_notifications
            .push(build_publish_diagnostics_notification(uri, src, diags));
    }

    fn dispatch_readonly_request(
        &self,
        id: &RpcId,
        method: &str,
        params: Option<&JsonVal>,
    ) -> String {
        match method {
            "initialize" => build_initialize_response(id, self.default_max_width),
            "textDocument/diagnostic" => {
                let uri = Self::request_doc_uri(params).unwrap_or("");
                let src = self.docs.get(uri).map_or("", String::as_str);
                let diags = self.session.unit_diagnostics(uri).unwrap_or(&[]);
                build_pull_diagnostics_response(id, src, diags)
            }
            "textDocument/formatting" => match self.resolve_doc_text(params) {
                Some(src) => build_formatting_response(id, src, self.syntax_mode),
                None => json_rpc_error(id, -32602, "unknown document uri"),
            },
            "textDocument/onTypeFormatting" => self.handle_on_type_formatting(id, params),
            "zed/reflowComment" => self.handle_reflow_comment(id, params),
            _ => json_rpc_error(id, -32601, "method not found"),
        }
    }

    fn resolve_doc_text<'a>(&'a self, params: Option<&'a JsonVal>) -> Option<&'a str> {
        if let Some(inline) = params.and_then(|p| p.get("text")).and_then(JsonVal::as_str) {
            return Some(inline);
        }
        self.docs
            .get(Self::request_doc_uri(params)?)
            .map(String::as_str)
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
        let res = reflow_comment_for_lsp(src, line, utf16_char, width);
        let edit = res.as_ref().map(|r| {
            (
                r.start_line,
                r.end_line,
                r.end_utf16_char,
                r.new_text.as_str(),
            )
        });
        build_on_type_formatting_response(id, edit)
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
        build_reflow_comment_response(
            id,
            (res.start_line, res.end_line, res.end_utf16_char),
            &res.new_text,
            (res.cursor_line, res.cursor_utf16_char),
        )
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
                let _ = write_lsp_frame(
                    writer,
                    &json_rpc_error(&RpcId::Null, -32700, &err.to_string()),
                );
                return Ok(false);
            }
        };
        if let Some(resp) = server.handle_message(&payload) {
            write_lsp_frame(writer, &resp)?;
        }
        for notif in server.drain_notifications() {
            write_lsp_frame(writer, &notif)?;
        }
        if server.exited || once {
            return Ok(!server.exited || server.shutdown_requested);
        }
    }
}
