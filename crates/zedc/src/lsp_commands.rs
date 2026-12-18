//! Stdio LSP server (`zedc lsp`) with live Markdown-aware comment reflow (`R9-04`).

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
use crate::lsp_json::{JsonVal, LineIndex, RpcId, parse_json, read_lsp_frame, write_lsp_frame};
use crate::lsp_session_rpc::{
    dispatch_session_request, extract_position, json_rpc_error, json_rpc_null_result,
};
pub(crate) use crate::lsp_workspace::reflow_comment_for_lsp;
use crate::lsp_workspace::{
    extract_import_module_paths, extract_workspace_roots, flush_dirty_docs_into_session,
    ident_at_lsp_pos_indexed, load_doc_on_demand, load_scoped_imports_for_doc,
};

/// CLI arguments for `zedc lsp`.
#[derive(Debug, Args)]
pub(crate) struct LspArgs {
    /// Target max rendered line width for comment reflow (default: `110`).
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
    let ok = serve_lsp_io(
        &mut stdin.lock(),
        &mut stdout.lock(),
        args.max_width,
        crate::syntax_mode_flag(args.dot_assign),
        args.once,
        args.live_patch,
    )?;
    ok.then(String::new).ok_or_else(|| CliExitCode(1).into())
}

#[derive(Default)]
struct LspDocState {
    docs: FastHashMap<String, String>,
    workspace_roots: Vec<PathBuf>,
    doc_imports: FastHashMap<String, Vec<String>>,
    doc_import_specs: FastHashMap<String, Vec<String>>,
    line_indices: FastHashMap<String, LineIndex>,
    dirty_uris: FastHashSet<String>,
    pending_notifications: Vec<String>,
}

impl LspDocState {
    fn clear_doc(&mut self, uri: &str) {
        self.docs.remove(uri);
        self.doc_imports.remove(uri);
        self.doc_import_specs.remove(uri);
        self.line_indices.remove(uri);
        self.dirty_uris.remove(uri);
    }
}

/// Stateful stdio JSON-RPC 2.0 LSP server.
pub struct LspServer {
    st: LspDocState,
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
            st: LspDocState::default(),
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
        self.session
            .enable_live_patch(pcap, LivePatchCap::new(1, "zedc-lsp"));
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
        std::mem::take(&mut self.st.pending_notifications)
    }

    /// Processes a single JSON-RPC 2.0 payload; returns `None` for notifications.
    pub fn handle_message(&mut self, payload: &str) -> Option<String> {
        let Ok(root) = parse_json(payload) else {
            return Some(json_rpc_error(&RpcId::Null, -32700, "parse error"));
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
                if !self.st.workspace_roots.contains(&r) {
                    self.st.workspace_roots.push(r);
                }
            }
            return Some(build_initialize_response(&req_id, self.default_max_width));
        }
        self.ensure_request_doc_loaded(params);
        self.flush_dirty(Self::request_doc_uri(params));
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
        let Ok(root) = parse_json(payload) else {
            return json_rpc_error(&RpcId::Null, -32700, "parse error");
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
                    && let (Some(uri), Some(text)) = (
                        td.get("uri").and_then(JsonVal::as_str),
                        td.get("text").and_then(JsonVal::as_str),
                    )
                {
                    self.st.docs.insert(uri.to_owned(), text.to_owned());
                    self.st.line_indices.remove(uri);
                    let specs = if text.contains("import ") {
                        extract_import_module_paths(text)
                    } else {
                        Vec::new()
                    };
                    let deps = if specs.is_empty() {
                        Vec::new()
                    } else {
                        let r = &self.st.workspace_roots;
                        load_scoped_imports_for_doc(uri, text, r, &mut self.st.docs)
                    };
                    self.st.doc_import_specs.insert(uri.to_owned(), specs);
                    self.st.doc_imports.insert(uri.to_owned(), deps);
                    let _ = self.session.open_unit(uri, text, &[]);
                    self.queue_publish_diagnostics(uri);
                }
            }
            "textDocument/didChange" => self.apply_did_change(params),
            "textDocument/didSave" => {
                if let Some(uri) = Self::request_doc_uri(params).map(str::to_owned) {
                    if let Some(t) = params.and_then(|p| p.get("text")).and_then(JsonVal::as_str) {
                        self.st.docs.insert(uri.clone(), t.to_owned());
                        self.st.line_indices.remove(&uri);
                    }
                    self.st.dirty_uris.insert(uri.clone());
                    self.flush_and_publish(&uri);
                }
            }
            "textDocument/didClose" => {
                if let Some(uri) = Self::request_doc_uri(params).map(str::to_owned) {
                    self.st.clear_doc(&uri);
                    let _ = self.session.close_unit(&uri);
                    let n = build_publish_diagnostics_notification(&uri, "", &[]);
                    self.st.pending_notifications.push(n);
                }
            }
            _ => {}
        }
    }

    fn dispatch_session(&mut self, id: &RpcId, m: &str, p: Option<&JsonVal>) -> Option<String> {
        let (d, r) = (&self.st.docs, &self.st.workspace_roots);
        dispatch_session_request(&mut self.session, d, r, id, m, p)
    }

    fn request_doc_uri(p: Option<&JsonVal>) -> Option<&str> {
        let p = p?;
        p.get("textDocument")
            .and_then(|t| t.get("uri"))
            .or_else(|| p.get("uri"))?
            .as_str()
    }

    fn ensure_request_doc_loaded(&mut self, params: Option<&JsonVal>) {
        let Some(uri) = Self::request_doc_uri(params) else {
            return;
        };
        if self.st.docs.contains_key(uri) {
            return;
        }
        let owned = uri.to_owned();
        let r = &self.st.workspace_roots;
        if let Some(deps) = load_doc_on_demand(&owned, r, &mut self.st.docs) {
            self.st.doc_imports.insert(owned, deps);
        }
    }

    fn needs_cross_file_retry(&mut self, m: &str, params: Option<&JsonVal>, resp: &str) -> bool {
        if m != "textDocument/hover" && m != "textDocument/definition" {
            return false;
        }
        let Some(uri) = Self::request_doc_uri(params) else {
            return false;
        };
        if self.st.doc_imports.get(uri).is_none_or(Vec::is_empty) {
            return false;
        }
        let Some((line, ch)) = extract_position(params.and_then(|p| p.get("position"))) else {
            return false;
        };
        let Some(src) = self.st.docs.get(uri) else {
            return false;
        };
        let idx = self
            .st
            .line_indices
            .entry(uri.to_owned())
            .or_insert_with(|| LineIndex::new(src));
        let Some(ident) = ident_at_lsp_pos_indexed(src, idx, line, ch) else {
            return false;
        };
        if resp.contains("\"result\":null") || resp.contains("\"inferredType\":\"never\"") {
            return true;
        }
        if m == "textDocument/hover" {
            !resp.contains(&format!("\"symbol\":\"{ident}\""))
        } else {
            resp.contains(&format!("\"uri\":\"{uri}\""))
        }
    }

    fn open_scoped_import_deps(&mut self, params: Option<&JsonVal>) -> bool {
        let Some(deps) = Self::request_doc_uri(params)
            .and_then(|u| self.st.doc_imports.get(u))
            .cloned()
        else {
            return false;
        };
        let mut opened = false;
        for dep_uri in deps {
            if let Some(dep_src) = self.st.docs.get(&dep_uri) {
                let before = self.session.open_unit_count();
                let _ = self.session.open_unit(&dep_uri, dep_src, &[]);
                opened |= self.session.open_unit_count() > before;
            }
        }
        opened
    }

    fn apply_did_change(&mut self, params: Option<&JsonVal>) {
        let Some(p) = params else {
            return;
        };
        let Some(uri) = Self::request_doc_uri(Some(p)) else {
            return;
        };
        let Some(changes) = p.get("contentChanges").and_then(JsonVal::as_arr) else {
            return;
        };
        let owned = uri.to_owned();
        let doc = self.st.docs.entry(owned.clone()).or_default();
        let mut idx = self.st.line_indices.remove(&owned);
        for ch in changes {
            let Some(new_text) = ch.get("text").and_then(JsonVal::as_str) else {
                continue;
            };
            if let Some(range) = ch.get("range")
                && let Some((sl, sc)) = extract_position(range.get("start"))
                && let Some((el, ec)) = extract_position(range.get("end"))
            {
                let cur = idx.get_or_insert_with(|| LineIndex::new(doc));
                let start_b = cur.lsp_pos_to_byte_offset(doc, sl, sc);
                let end_b = cur.lsp_pos_to_byte_offset(doc, el, ec).max(start_b);
                doc.replace_range(start_b..end_b, new_text);
                if sl == el && !new_text.contains('\n') {
                    cur.apply_single_line_edit(sl, end_b - start_b, new_text.len());
                } else {
                    idx = None;
                }
            } else {
                doc.clear();
                doc.push_str(new_text);
                idx = None;
            }
        }
        if let Some(kept) = idx {
            self.st.line_indices.insert(owned.clone(), kept);
        }
        self.st.dirty_uris.insert(owned.clone());
        self.flush_and_publish(&owned);
    }

    fn flush_dirty(&mut self, req_uri: Option<&str>) {
        let s = &mut self.st;
        flush_dirty_docs_into_session(
            req_uri,
            &mut s.dirty_uris,
            &s.workspace_roots,
            &mut s.docs,
            &mut s.doc_imports,
            &mut s.doc_import_specs,
            &mut self.session,
        );
    }

    fn flush_and_publish(&mut self, uri: &str) {
        self.flush_dirty(Some(uri));
        for (other, deps) in &self.st.doc_imports {
            if other != uri && deps.iter().any(|d| d == uri) {
                let _ = self.session.refresh_unit_overlay(other);
            }
        }
        self.queue_publish_diagnostics(uri);
    }

    fn queue_publish_diagnostics(&mut self, uri: &str) {
        let src = self.st.docs.get(uri).map_or("", String::as_str);
        let diags = self.session.unit_diagnostics(uri).unwrap_or(&[]);
        let n = build_publish_diagnostics_notification(uri, src, diags);
        self.st.pending_notifications.push(n);
    }

    fn dispatch_readonly_request(&self, id: &RpcId, m: &str, p: Option<&JsonVal>) -> String {
        match m {
            "initialize" => build_initialize_response(id, self.default_max_width),
            "textDocument/diagnostic" => {
                let u = Self::request_doc_uri(p).unwrap_or("");
                let s = self.st.docs.get(u).map_or("", String::as_str);
                let d = self.session.unit_diagnostics(u).unwrap_or(&[]);
                build_pull_diagnostics_response(id, s, d)
            }
            "textDocument/formatting" => self.resolve_doc_text(p).map_or_else(
                || json_rpc_error(id, -32602, "unknown document uri"),
                |src| build_formatting_response(id, src, self.syntax_mode),
            ),
            "textDocument/onTypeFormatting" => self.handle_reflow(id, p, true),
            "zed/reflowComment" => self.handle_reflow(id, p, false),
            _ => json_rpc_error(id, -32601, "method not found"),
        }
    }

    fn resolve_doc_text<'a>(&'a self, params: Option<&'a JsonVal>) -> Option<&'a str> {
        params
            .and_then(|p| p.get("text"))
            .and_then(JsonVal::as_str)
            .or_else(|| {
                self.st
                    .docs
                    .get(Self::request_doc_uri(params)?)
                    .map(String::as_str)
            })
    }

    fn handle_reflow(&self, id: &RpcId, params: Option<&JsonVal>, on_type: bool) -> String {
        let Some(src) = self.resolve_doc_text(params) else {
            return json_rpc_error(id, -32602, "unknown document uri");
        };
        let Some((line, ch)) = extract_position(params.and_then(|p| p.get("position"))) else {
            return json_rpc_error(id, -32602, "missing position");
        };
        let w = if on_type {
            params.and_then(|p| p.get("options")?.get("maxWidth")?.as_usize())
        } else {
            params.and_then(|p| p.get("maxWidth")?.as_usize())
        };
        let res = reflow_comment_for_lsp(src, line, ch, w.unwrap_or(self.default_max_width));
        if on_type {
            let e = res.as_ref().map(|r| {
                (
                    r.start_line,
                    r.end_line,
                    r.end_utf16_char,
                    r.new_text.as_str(),
                )
            });
            return build_on_type_formatting_response(id, e);
        }
        let Some(r) = res else {
            return json_rpc_null_result(id);
        };
        let rng = (r.start_line, r.end_line, r.end_utf16_char);
        build_reflow_comment_response(id, rng, &r.new_text, (r.cursor_line, r.cursor_utf16_char))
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
                let e = json_rpc_error(&RpcId::Null, -32700, &err.to_string());
                let _ = write_lsp_frame(writer, &e);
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
