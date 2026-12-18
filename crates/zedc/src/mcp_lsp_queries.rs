//! Symbol, reference, code-action, and rename-preview handlers for [`McpLspBridge`].

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Result, bail};
use zed_driver::{EditOp, EditOptions, JsonWriter, QueryMode, edit_source, query_source};

use crate::lsp_json::{JsonVal, lsp_pos_to_byte_offset};
use crate::lsp_workspace::{ident_at_lsp_pos, should_skip_dir};
use crate::mcp_lsp_bridge::{McpLspBridge, WorkspaceSymEntry, opt_usize, req_pos};

const MAX_WORKSPACE_SCAN_FILES: usize = 256;
const MAX_WORKSPACE_SCAN_DEPTH: usize = 10;

impl McpLspBridge {
    pub(crate) fn tool_document_symbols(&mut self, args: Option<&JsonVal>) -> Result<String> {
        let (uri, _) = self.sync_from_args(args)?;
        let snap = self.ensure_snapshot(&uri)?;
        let mut w = JsonWriter::with_capacity(512);
        w.begin_obj();
        w.field_str("uri", &uri);
        w.begin_field_arr("symbols");
        for sym in &snap.symbols {
            w.begin_obj();
            w.field_str("name", &sym.name);
            w.field_str("kind", sym.kind);
            w.field_bool("exported", sym.exported);
            if let Some(ref ty) = sym.inferred_type {
                w.field_str("type", ty);
            }
            w.field_usize("line", sym.line.saturating_sub(1));
            w.field_usize("character", sym.col.saturating_sub(1));
            w.end_obj();
        }
        w.end_arr();
        w.end_obj();
        Ok(w.finish())
    }

    fn ensure_workspace_symbols(&mut self) {
        if self.workspace_syms_valid {
            return;
        }
        let mut paths = Vec::new();
        if let Some(root) = self.workspace_root.clone() {
            collect_zed_files(&root, 0, &mut paths);
        }
        let mut uris = Vec::with_capacity(paths.len().max(self.docs.len()));
        for p in paths {
            if let Some(raw) = p.to_str()
                && let Ok((u, _)) = self.sync_document(raw, None)
            {
                uris.push(u);
            }
        }
        if uris.is_empty() {
            uris.extend(self.docs.keys().cloned());
        }
        uris.sort();
        uris.dedup();
        let mut entries = Vec::with_capacity(uris.len().saturating_mul(4));
        for uri in &uris {
            if let Ok(snap) = self.ensure_snapshot(uri) {
                for sym in &snap.symbols {
                    entries.push(WorkspaceSymEntry {
                        name_lower: sym.name.to_ascii_lowercase(),
                        name: sym.name.clone(),
                        kind: sym.kind,
                        uri: uri.clone(),
                        line: sym.line.saturating_sub(1),
                        character: sym.col.saturating_sub(1),
                    });
                }
            }
        }
        self.workspace_syms = entries;
        self.workspace_syms_valid = true;
    }

    pub(crate) fn tool_workspace_symbols(&mut self, args: Option<&JsonVal>) -> Result<String> {
        let query = args
            .and_then(|a| a.get("query"))
            .and_then(JsonVal::as_str)
            .ok_or_else(|| anyhow::anyhow!("missing `query` argument"))?;
        let needle = query.trim().to_ascii_lowercase();
        self.ensure_workspace_symbols();
        let mut w = JsonWriter::with_capacity(512);
        w.begin_obj();
        w.field_str("query", query);
        w.begin_field_arr("symbols");
        for sym in &self.workspace_syms {
            if needle.is_empty() || sym.name_lower.contains(&needle) {
                w.begin_obj();
                w.field_str("name", &sym.name);
                w.field_str("kind", sym.kind);
                w.field_str("uri", &sym.uri);
                w.field_usize("line", sym.line);
                w.field_usize("character", sym.character);
                w.end_obj();
            }
        }
        w.end_arr();
        w.end_obj();
        Ok(w.finish())
    }

    pub(crate) fn tool_references(&mut self, args: Option<&JsonVal>) -> Result<String> {
        let (uri, _) = self.sync_from_args(args)?;
        let (line, character) = req_pos(args)?;
        let include_decl = args
            .and_then(|a| a.get("include_declaration"))
            .and_then(JsonVal::as_bool)
            .unwrap_or(true);
        let text = self
            .docs
            .get(&uri)
            .map(|c| c.text.as_str())
            .unwrap_or_default();
        let Some(ident) = ident_at_lsp_pos(text, line, character).map(str::to_owned) else {
            bail!("no identifier at {line}:{character}");
        };
        let out = query_source(&uri, text, &QueryMode::Refs(ident.clone()))?;
        let mut w = JsonWriter::with_capacity(512);
        w.begin_obj();
        w.field_str("symbol", &ident);
        w.field_str("uri", &uri);
        w.begin_field_arr("references");
        for hit in &out.hits {
            if !include_decl && hit.kind == "def" {
                continue;
            }
            w.begin_obj();
            w.field_str("uri", &uri);
            w.field_str("kind", hit.kind);
            w.field_usize("line", hit.line.saturating_sub(1));
            w.field_usize("character", hit.col.saturating_sub(1));
            w.field_u64("span_start", u64::from(hit.span_start));
            w.field_u64("span_end", u64::from(hit.span_end));
            w.end_obj();
        }
        w.end_arr();
        w.end_obj();
        Ok(w.finish())
    }

    pub(crate) fn tool_code_actions(&mut self, args: Option<&JsonVal>) -> Result<String> {
        let (uri, _) = self.sync_from_args(args)?;
        let (line, character) = req_pos(args)?;
        let end_line = opt_usize(args, "end_line").unwrap_or(line);
        let end_char = opt_usize(args, "end_character").unwrap_or(character);
        let text = self
            .docs
            .get(&uri)
            .map(|c| c.text.as_str())
            .unwrap_or_default();
        let start_b = lsp_pos_to_byte_offset(text, line, character);
        let end_b = lsp_pos_to_byte_offset(text, end_line, end_char).max(start_b);
        let diags = self.lsp.session().unit_diagnostics(&uri).unwrap_or(&[]);
        let mut w = JsonWriter::with_capacity(512);
        w.begin_obj();
        w.field_str("uri", &uri);
        w.begin_field_arr("actions");
        for diag in diags {
            let overlaps = diag.labels.is_empty()
                || diag.labels.iter().any(|l| {
                    let s = l.span.start.0 as usize;
                    let e = l.span.end.0 as usize;
                    s <= end_b && e >= start_b
                });
            if !overlaps {
                continue;
            }
            for rep in &diag.repairs {
                w.begin_obj();
                w.field_str("title", &rep.description);
                w.field_str("kind", "quickfix");
                w.field_str("diagnostic_code", diag.code.as_str());
                w.field_str("safety", &format!("{:?}", rep.safety));
                w.begin_field_arr("edits");
                for ed in &rep.edits {
                    w.begin_obj();
                    w.field_u64("start", u64::from(ed.span.start.0));
                    w.field_u64("end", u64::from(ed.span.end.0));
                    w.field_str("replacement", &ed.replacement);
                    w.end_obj();
                }
                w.end_arr();
                w.end_obj();
            }
        }
        w.end_arr();
        w.end_obj();
        Ok(w.finish())
    }

    pub(crate) fn tool_rename_preview(&mut self, args: Option<&JsonVal>) -> Result<String> {
        let (uri, _) = self.sync_from_args(args)?;
        let (line, character) = req_pos(args)?;
        let new_name = args
            .and_then(|a| a.get("new_name"))
            .and_then(JsonVal::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| anyhow::anyhow!("missing `new_name` argument"))?;
        let Some(cached) = self.docs.get(&uri) else {
            bail!("document `{uri}` not loaded");
        };
        let text = cached.text.as_str();
        let Some(old_name) = ident_at_lsp_pos(text, line, character).map(str::to_owned) else {
            bail!("no identifier at {line}:{character}");
        };
        let opts = EditOptions {
            expect_hash: cached.hash.clone(),
            op: EditOp::Rename {
                old: old_name.clone(),
                new: new_name.to_owned(),
            },
            dry_run: true,
            force: false,
        };
        let out = edit_source(&uri, text, &opts)?;
        let mut w = JsonWriter::with_capacity(out.formatted.len() + 256);
        w.begin_obj();
        w.field_str("uri", &uri);
        w.field_str("old_name", &old_name);
        w.field_str("new_name", new_name);
        w.field_bool("dry_run", true);
        w.field_usize("edits_applied", out.edits_applied);
        w.field_usize("error_count", out.error_count);
        w.field_str("old_hash", &out.old_hash);
        w.field_str("new_hash", &out.new_hash);
        w.field_str("formatted", &out.formatted);
        w.end_obj();
        Ok(w.finish())
    }
}

pub(crate) fn collect_zed_files(dir: &Path, depth: usize, out: &mut Vec<PathBuf>) {
    if depth > MAX_WORKSPACE_SCAN_DEPTH || out.len() >= MAX_WORKSPACE_SCAN_FILES {
        return;
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut children: Vec<PathBuf> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
    children.sort();
    for path in children {
        if out.len() >= MAX_WORKSPACE_SCAN_FILES {
            break;
        }
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if !should_skip_dir(name) {
                collect_zed_files(&path, depth + 1, out);
            }
        } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(path);
        }
    }
}
