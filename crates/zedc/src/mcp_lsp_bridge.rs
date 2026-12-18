//! Stateful LSP-backed semantic bridge (`McpLspBridge`) for `zedc mcp` tools.
//!
//! Wraps a live [`LspServer`] initialized with the canonical MCP `--root`,
//! caches loaded `.zed` documents by mtime/hash, caches workspace symbol tables
//! and doc-level LSP responses across unchanged hashes, invalidates on
//! `patch_apply`, and enforces fail-closed root confinement on every file/URI.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use anyhow::{Context, Result, bail};
use zed_driver::{
    DevSnapshot, JsonWriter, SyntaxMode, dev_snapshot_source, format_source_with_mode,
    hash_source_hex,
};
use zed_hash::FastHashMap;
use zed_syntax::CANON_LINE_WIDTH;

use crate::lsp_commands::LspServer;
use crate::lsp_json::{JsonVal, parse_json};
use crate::lsp_workspace::{file_uri_to_path, path_to_file_uri};
use crate::mcp_patch_rpc::resolve_confined_mcp_path;

pub(crate) struct CachedDoc {
    pub(crate) mtime: Option<SystemTime>,
    pub(crate) hash: String,
    pub(crate) text: String,
    pub(crate) snapshot: Option<DevSnapshot>,
}

/// Cached workspace symbol row with pre-lowercased name for allocation-free matching.
pub(crate) struct WorkspaceSymEntry {
    pub(crate) name: String,
    pub(crate) name_lower: String,
    pub(crate) kind: &'static str,
    pub(crate) uri: String,
    pub(crate) line: usize,
    pub(crate) character: usize,
}

/// Stateful LSP-backed workspace bridge held inside an MCP session.
pub(crate) struct McpLspBridge {
    pub(crate) lsp: LspServer,
    pub(crate) workspace_root: Option<PathBuf>,
    pub(crate) docs: FastHashMap<String, CachedDoc>,
    path_cache: FastHashMap<String, (PathBuf, String)>,
    doc_resp_cache: FastHashMap<(String, &'static str), (String, String)>,
    pub(crate) workspace_syms: Vec<WorkspaceSymEntry>,
    pub(crate) workspace_syms_valid: bool,
    next_id: i64,
}

impl McpLspBridge {
    /// Creates a new MCP-LSP bridge confined to optional `workspace_root`.
    pub(crate) fn new(workspace_root: Option<PathBuf>) -> Self {
        let mut lsp = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);
        if let Some(ref root) = workspace_root {
            let mut w = JsonWriter::with_capacity(160);
            w.begin_obj();
            w.field_str("jsonrpc", "2.0");
            w.field_raw("id", "0");
            w.field_str("method", "initialize");
            w.begin_field_obj("params");
            w.field_str("rootUri", &path_to_file_uri(root));
            w.end_obj();
            w.end_obj();
            let _ = lsp.handle_message(&w.finish());
            let _ = lsp.drain_notifications();
        }
        Self {
            lsp,
            workspace_root,
            docs: FastHashMap::default(),
            path_cache: FastHashMap::default(),
            doc_resp_cache: FastHashMap::default(),
            workspace_syms: Vec::new(),
            workspace_syms_valid: false,
            next_id: 1,
        }
    }

    /// Invalidates cached document state and workspace symbols after `patch_apply`.
    pub(crate) fn invalidate_file(&mut self, path: &Path) {
        let canon = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
        let uri = path_to_file_uri(&canon);
        let was_open = self.docs.remove(&uri).is_some();
        self.workspace_syms_valid = false;
        self.doc_resp_cache.retain(|(u, _), _| u != &uri);
        if let Ok(text) = fs::read_to_string(&canon) {
            self.push_open_or_change(&uri, &text, was_open);
            let mtime = fs::metadata(&canon).ok().and_then(|m| m.modified().ok());
            let hash = hash_source_hex(&text);
            self.docs.insert(
                uri,
                CachedDoc {
                    mtime,
                    hash,
                    text,
                    snapshot: None,
                },
            );
        }
    }

    /// Dispatches any `lsp_*` MCP tool call against the live stateful LSP session.
    pub(crate) fn dispatch_tool(&mut self, tool: &str, args: Option<&JsonVal>) -> Result<String> {
        match tool {
            "lsp_diagnostics" => self.tool_doc_lsp("textDocument/diagnostic", args),
            "lsp_hover" => self.tool_pos_lsp("textDocument/hover", args),
            "lsp_definition" => self.tool_pos_lsp("textDocument/definition", args),
            "lsp_completions" => self.tool_pos_lsp("textDocument/completion", args),
            "lsp_inlay_hints" => self.tool_inlay_hints(args),
            "lsp_format" => self.tool_format(args),
            "lsp_semantic_tokens" => self.tool_doc_lsp("textDocument/semanticTokens/full", args),
            "lsp_document_symbols" => self.tool_document_symbols(args),
            "lsp_workspace_symbols" => self.tool_workspace_symbols(args),
            "lsp_references" => self.tool_references(args),
            "lsp_code_actions" => self.tool_code_actions(args),
            "lsp_rename_preview" => self.tool_rename_preview(args),
            _ => bail!("unknown MCP tool `{tool}`"),
        }
    }

    pub(crate) fn resolve_confined_file(&self, raw: &str) -> Result<PathBuf> {
        let raw_path = if raw.starts_with("file://") {
            file_uri_to_path(raw).ok_or_else(|| anyhow::anyhow!("invalid file URI `{raw}`"))?
        } else {
            PathBuf::from(raw)
        };
        let Some(ref root) = self.workspace_root else {
            return Ok(fs::canonicalize(&raw_path).unwrap_or(raw_path));
        };
        resolve_confined_mcp_path(root, &raw_path)
    }

    fn resolve_cached_path_and_uri(&mut self, raw: &str) -> Result<(PathBuf, String)> {
        if let Some(hit) = self.path_cache.get(raw) {
            return Ok(hit.clone());
        }
        let path = self.resolve_confined_file(raw)?;
        let uri = path_to_file_uri(&path);
        self.path_cache
            .insert(raw.to_owned(), (path.clone(), uri.clone()));
        Ok((path, uri))
    }

    pub(crate) fn sync_document(
        &mut self,
        raw: &str,
        content_override: Option<&str>,
    ) -> Result<(String, PathBuf)> {
        let (path, uri) = self.resolve_cached_path_and_uri(raw)?;
        if let Some(override_text) = content_override {
            if self.docs.get(&uri).is_some_and(|c| c.text == override_text) {
                return Ok((uri, path));
            }
            let hash = hash_source_hex(override_text);
            let is_open = self.docs.contains_key(&uri);
            if self.docs.get(&uri).is_none_or(|c| c.hash != hash) {
                self.push_open_or_change(&uri, override_text, is_open);
                self.workspace_syms_valid = false;
                self.doc_resp_cache.retain(|(u, _), _| u != &uri);
                self.docs.insert(
                    uri.clone(),
                    CachedDoc {
                        mtime: None,
                        hash,
                        text: override_text.to_owned(),
                        snapshot: None,
                    },
                );
            }
            return Ok((uri, path));
        }
        let mtime = fs::metadata(&path).ok().and_then(|m| m.modified().ok());
        if let Some(cached) = self.docs.get(&uri)
            && cached.mtime.is_some()
            && cached.mtime == mtime
        {
            return Ok((uri, path));
        }
        let text = fs::read_to_string(&path)
            .with_context(|| format!("failed to read `{}`", path.display()))?;
        let hash = hash_source_hex(&text);
        if let Some(cached) = self.docs.get_mut(&uri)
            && cached.hash == hash
        {
            cached.mtime = mtime;
            return Ok((uri, path));
        }
        let is_open = self.docs.contains_key(&uri);
        self.push_open_or_change(&uri, &text, is_open);
        self.workspace_syms_valid = false;
        self.doc_resp_cache.retain(|(u, _), _| u != &uri);
        self.docs.insert(
            uri.clone(),
            CachedDoc {
                mtime,
                hash,
                text,
                snapshot: None,
            },
        );
        Ok((uri, path))
    }

    fn push_open_or_change(&mut self, uri: &str, text: &str, is_open: bool) {
        let mut w = JsonWriter::with_capacity(text.len() + uri.len() + 128);
        w.begin_obj();
        w.field_str("jsonrpc", "2.0");
        if is_open {
            w.field_str("method", "textDocument/didChange");
            w.begin_field_obj("params");
            w.begin_field_obj("textDocument");
            w.field_str("uri", uri);
            w.end_obj();
            w.begin_field_arr("contentChanges");
            w.begin_obj();
            w.field_str("text", text);
            w.end_obj();
            w.end_arr();
            w.end_obj();
        } else {
            w.field_str("method", "textDocument/didOpen");
            w.begin_field_obj("params");
            w.begin_field_obj("textDocument");
            w.field_str("uri", uri);
            w.field_str("text", text);
            w.end_obj();
            w.end_obj();
        }
        w.end_obj();
        let _ = self.lsp.handle_message(&w.finish());
        let _ = self.lsp.drain_notifications();
    }

    fn call_lsp(
        &mut self,
        method: &str,
        write_params: impl FnOnce(&mut JsonWriter),
    ) -> Result<String> {
        let id = self.next_id;
        self.next_id += 1;
        let mut w = JsonWriter::with_capacity(256);
        w.begin_obj();
        w.field_str("jsonrpc", "2.0");
        w.field_raw("id", &id.to_string());
        w.field_str("method", method);
        w.begin_field_obj("params");
        write_params(&mut w);
        w.end_obj();
        w.end_obj();
        let Some(raw_resp) = self.lsp.handle_message(&w.finish()) else {
            bail!("LSP `{method}` produced no response");
        };
        if raw_resp.starts_with('{') && !raw_resp.contains("\"error\"") {
            return Ok(raw_resp);
        }
        let Ok(parsed) = parse_json(&raw_resp) else {
            bail!("malformed LSP response for `{method}`");
        };
        if let Some(err) = parsed.get("error") {
            let msg = err
                .get("message")
                .and_then(JsonVal::as_str)
                .unwrap_or("LSP error");
            bail!("{msg}");
        }
        Ok(raw_resp)
    }

    fn tool_doc_lsp(&mut self, method: &'static str, args: Option<&JsonVal>) -> Result<String> {
        let (uri, _) = self.sync_from_args(args)?;
        let doc_hash = self
            .docs
            .get(&uri)
            .map(|c| c.hash.as_str())
            .unwrap_or_default();
        if let Some((cached_hash, cached_resp)) = self.doc_resp_cache.get(&(uri.clone(), method))
            && cached_hash == doc_hash
        {
            return Ok(cached_resp.clone());
        }
        let hash_owned = doc_hash.to_owned();
        let resp = self.call_lsp(method, |w| {
            w.begin_field_obj("textDocument");
            w.field_str("uri", &uri);
            w.end_obj();
        })?;
        self.doc_resp_cache
            .insert((uri, method), (hash_owned, resp.clone()));
        Ok(resp)
    }

    fn tool_pos_lsp(&mut self, method: &str, args: Option<&JsonVal>) -> Result<String> {
        let (uri, _) = self.sync_from_args(args)?;
        let (line, character) = req_pos(args)?;
        self.call_lsp(method, |w| {
            w.begin_field_obj("textDocument");
            w.field_str("uri", &uri);
            w.end_obj();
            w.begin_field_obj("position");
            w.field_usize("line", line);
            w.field_usize("character", character);
            w.end_obj();
        })
    }

    fn tool_inlay_hints(&mut self, args: Option<&JsonVal>) -> Result<String> {
        let (uri, _) = self.sync_from_args(args)?;
        let start_line = opt_usize(args, "start_line");
        let end_line = opt_usize(args, "end_line");
        self.call_lsp("textDocument/inlayHint", |w| {
            w.begin_field_obj("textDocument");
            w.field_str("uri", &uri);
            w.end_obj();
            if start_line.is_some() || end_line.is_some() {
                w.begin_field_obj("range");
                w.begin_field_obj("start");
                w.field_usize("line", start_line.unwrap_or(0));
                w.field_usize("character", 0);
                w.end_obj();
                w.begin_field_obj("end");
                w.field_usize("line", end_line.unwrap_or(u32::MAX as usize));
                w.field_usize("character", 0);
                w.end_obj();
                w.end_obj();
            }
        })
    }

    fn tool_format(&mut self, args: Option<&JsonVal>) -> Result<String> {
        let (uri, _) = self.sync_from_args(args)?;
        let formatted_rpc = self.call_lsp("textDocument/formatting", |w| {
            w.begin_field_obj("textDocument");
            w.field_str("uri", &uri);
            w.end_obj();
        })?;
        let text = self
            .docs
            .get(&uri)
            .map(|c| c.text.as_str())
            .unwrap_or_default();
        let formatted = match format_source_with_mode(&uri, text, SyntaxMode::DotAssign) {
            Ok(o) => o.formatted,
            Err(_) => text.to_owned(),
        };
        let mut w = JsonWriter::with_capacity(formatted.len() + 128);
        w.begin_obj();
        w.field_str("uri", &uri);
        w.field_str("formatted", &formatted);
        w.field_raw("lsp_response", &formatted_rpc);
        w.end_obj();
        Ok(w.finish())
    }

    pub(crate) fn ensure_snapshot(&mut self, uri: &str) -> Result<&DevSnapshot> {
        let needs = self.docs.get(uri).is_some_and(|c| c.snapshot.is_none());
        if needs && let Some(entry) = self.docs.get_mut(uri) {
            match dev_snapshot_source(uri, &entry.text) {
                Ok(snap) => entry.snapshot = Some(snap),
                Err(e) => bail!("snapshot failed for `{uri}`: {e}"),
            }
        }
        let Some(snap) = self.docs.get(uri).and_then(|c| c.snapshot.as_ref()) else {
            bail!("document `{uri}` not loaded");
        };
        Ok(snap)
    }

    pub(crate) fn sync_from_args(&mut self, args: Option<&JsonVal>) -> Result<(String, PathBuf)> {
        let raw = args
            .and_then(|a| a.get("file"))
            .and_then(JsonVal::as_str)
            .ok_or_else(|| anyhow::anyhow!("missing `file` argument"))?;
        let content = args
            .and_then(|a| a.get("content"))
            .and_then(JsonVal::as_str);
        self.sync_document(raw, content)
    }
}

pub(crate) fn opt_usize(args: Option<&JsonVal>, key: &str) -> Option<usize> {
    args?.get(key)?.as_usize()
}

pub(crate) fn req_pos(args: Option<&JsonVal>) -> Result<(usize, usize)> {
    let line = opt_usize(args, "line")
        .ok_or_else(|| anyhow::anyhow!("missing integer `line` argument"))?;
    let character = opt_usize(args, "character")
        .ok_or_else(|| anyhow::anyhow!("missing integer `character` argument"))?;
    Ok((line, character))
}
