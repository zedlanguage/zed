//! JSON-RPC 2.0 handlers wiring [`zed_driver::LspWorkspaceSession`] into
//! `zedc lsp` for hover, go-to-definition, semantic tokens, inlay facts,
//! pure watch probes (`//> expr`), Fast Dev Link, and W^X live patching.

#![forbid(unsafe_code)]

use std::path::PathBuf;

use zed_driver::{JsonWriter, LspWorkspaceSession, SEMANTIC_TOKEN_TYPES, WatchProbeStatus};

use crate::lsp_json::{
    JsonVal, RpcId, line_span_at, scalar_col_to_utf16_col, utf16_col_to_scalar_col,
};
use crate::lsp_workspace as ws;

pub(crate) fn extract_position(val: Option<&JsonVal>) -> Option<(usize, usize)> {
    let pos = val?;
    let line = pos.get("line")?.as_usize()?;
    let ch = pos.get("character")?.as_usize()?;
    Some((line, ch))
}

pub(crate) fn begin_rpc_response(cap: usize, id: &RpcId) -> JsonWriter {
    let mut w = JsonWriter::with_capacity(cap);
    w.begin_obj();
    w.field_str("jsonrpc", "2.0");
    match id {
        RpcId::Null => w.field_raw("id", "null"),
        RpcId::Num(n) => w.field_raw("id", n),
        RpcId::Str(s) => w.field_str("id", s),
    }
    w
}

pub(crate) fn write_text_edit(w: &mut JsonWriter, range: (usize, usize, usize), new_text: &str) {
    let (start_line, end_line, end_char) = range;
    w.begin_obj();
    w.begin_field_obj("range");
    w.begin_field_obj("start");
    w.field_usize("line", start_line);
    w.field_usize("character", 0);
    w.end_obj();
    w.begin_field_obj("end");
    w.field_usize("line", end_line);
    w.field_usize("character", end_char);
    w.end_obj();
    w.end_obj();
    w.field_str("newText", new_text);
    w.end_obj();
}

pub(crate) fn json_rpc_null_result(id: &RpcId) -> String {
    let mut w = begin_rpc_response(64, id);
    w.field_raw("result", "null");
    w.end_obj();
    w.finish()
}

pub(crate) fn json_rpc_error(id: &RpcId, code: i32, msg: &str) -> String {
    let mut w = begin_rpc_response(msg.len() + 96, id);
    w.begin_field_obj("error");
    w.field_raw("code", &code.to_string());
    w.field_str("message", msg);
    w.end_obj();
    w.end_obj();
    w.finish()
}

/// Writes semantic LSP capabilities (`hoverProvider`, `definitionProvider`,
/// `semanticTokensProvider`, `inlayHintProvider`, and `zedLiveEvolve`) inside
/// `initialize.result.capabilities`.
pub(crate) fn write_semantic_capabilities(w: &mut JsonWriter) {
    w.field_bool("hoverProvider", true);
    w.field_bool("definitionProvider", true);
    w.field_bool("inlayHintProvider", true);
    w.begin_field_obj("completionProvider");
    w.begin_field_arr("triggerCharacters");
    w.str_val(".");
    w.str_val("?");
    w.end_arr();
    w.field_bool("resolveProvider", false);
    w.end_obj();
    w.begin_field_obj("semanticTokensProvider");
    w.begin_field_obj("legend");
    w.begin_field_arr("tokenTypes");
    for &tt in SEMANTIC_TOKEN_TYPES {
        w.str_val(tt);
    }
    w.end_arr();
    w.begin_field_arr("tokenModifiers");
    w.str_val("declaration");
    w.end_arr();
    w.end_obj();
    w.field_bool("full", true);
    w.end_obj();
}

/// Writes `zedLiveEvolve` experimental capability metadata inside `initialize`.
pub(crate) fn write_live_evolve_experimental(w: &mut JsonWriter) {
    w.begin_field_obj("zedLiveEvolve");
    w.field_str("livePatchMethod", "zed/livePatch");
    w.field_str("liveStatusMethod", "zed/liveStatus");
    w.field_str("watchProbesMethod", "zed/watchProbes");
    w.field_str("fastDevLinkMethod", "zed/fastDevLink");
    w.field_bool("zeroLldSingleFnPatch", true);
    w.end_obj();
}

/// Dispatches stateful semantic & live-evolution LSP methods against `session`.
/// Returns `None` if `method` is not owned by this handler.
pub(crate) fn dispatch_session_request(
    session: &mut LspWorkspaceSession,
    docs: &zed_hash::FastHashMap<String, String>,
    workspace_roots: &[PathBuf],
    id: &RpcId,
    method: &str,
    params: Option<&JsonVal>,
) -> Option<String> {
    match method {
        "textDocument/hover" => Some(handle_hover(session, docs, id, params)),
        "textDocument/definition" => Some(handle_definition(
            session,
            docs,
            workspace_roots,
            id,
            params,
        )),
        "textDocument/completion" => Some(handle_completion(session, docs, id, params)),
        "textDocument/semanticTokens/full" => {
            Some(handle_semantic_tokens(session, docs, id, params))
        }
        "textDocument/inlayHint" => Some(handle_inlay_hints(session, docs, id, params)),
        "zed/watchProbes" => Some(handle_watch_probes(session, docs, id, params)),
        "zed/livePatch" => Some(handle_live_patch(session, docs, id, params)),
        "zed/liveStatus" => Some(handle_live_status(session, id)),
        "zed/fastDevLink" => Some(handle_fast_dev_link(session, docs, id, params)),
        _ => None,
    }
}
fn sync_doc_from_params(
    session: &mut LspWorkspaceSession,
    docs: &zed_hash::FastHashMap<String, String>,
    id: &RpcId,
    params: Option<&JsonVal>,
) -> Result<(String, String), String> {
    let uri = params
        .and_then(|p| p.get("textDocument"))
        .and_then(|td| td.get("uri"))
        .and_then(JsonVal::as_str)
        .or_else(|| params.and_then(|p| p.get("uri")).and_then(JsonVal::as_str))
        .ok_or_else(|| json_rpc_error(id, -32602, "missing textDocument.uri"))?
        .to_owned();
    let inline = params
        .and_then(|p| p.get("text"))
        .and_then(JsonVal::as_str)
        .map(str::to_owned);
    let src = match inline.or_else(|| docs.get(&uri).cloned()) {
        Some(s) => s,
        None => return Err(json_rpc_error(id, -32602, "unknown document uri")),
    };
    session
        .apply_unit_edit(&uri, &src)
        .map_err(|e| json_rpc_error(id, -32603, &e.to_string()))?;
    Ok((uri, src))
}
fn resolve_scalar_pos(
    src: &str,
    id: &RpcId,
    params: Option<&JsonVal>,
) -> Result<(usize, usize), String> {
    let Some((line, utf16_col)) = extract_position(params.and_then(|p| p.get("position"))) else {
        return Err(json_rpc_error(id, -32602, "missing position"));
    };
    let scalar_col =
        line_span_at(src, line).map_or(utf16_col, |sp| utf16_col_to_scalar_col(sp.text, utf16_col));
    Ok((line, scalar_col))
}

fn scalar_col_on_line_to_utf16(src: &str, line: usize, scalar_col: usize) -> usize {
    line_span_at(src, line).map_or(scalar_col, |sp| {
        scalar_col_to_utf16_col(sp.text, scalar_col)
    })
}

fn byte_offset_to_utf16_pos(src: &str, byte_offset: usize) -> (usize, usize) {
    let mut clamped = byte_offset.min(src.len());
    while clamped > 0 && !src.is_char_boundary(clamped) {
        clamped -= 1;
    }
    let prefix = &src[..clamped];
    let line = prefix.bytes().filter(|&b| b == b'\n').count();
    let line_start = prefix.rfind('\n').map_or(0, |i| i + 1);
    let tail = prefix[line_start..].trim_end_matches('\r');
    (line, tail.encode_utf16().count())
}

fn handle_hover(
    session: &mut LspWorkspaceSession,
    docs: &zed_hash::FastHashMap<String, String>,
    id: &RpcId,
    params: Option<&JsonVal>,
) -> String {
    let (uri, src) = match sync_doc_from_params(session, docs, id, params) {
        Ok(v) => v,
        Err(r) => return r,
    };
    let (line, col) = match resolve_scalar_pos(&src, id, params) {
        Ok(v) => v,
        Err(r) => return r,
    };
    let Some(info) = session.hover(&uri, line, col) else {
        return json_rpc_null_result(id);
    };
    let mut w = begin_rpc_response(256 + info.markdown.len(), id);
    w.begin_field_obj("result");
    w.begin_field_obj("contents");
    w.field_str("kind", "markdown");
    w.field_str("value", &info.markdown);
    w.end_obj();
    w.field_str("symbol", &info.name);
    w.field_str("symbolKind", info.kind);
    w.field_opt_str("inferredType", info.inferred_type.as_deref());
    if let Some(ver) = info.live_version {
        w.field_u64("liveVersion", ver);
    }
    w.end_obj();
    w.end_obj();
    w.finish()
}

fn handle_definition(
    session: &mut LspWorkspaceSession,
    docs: &zed_hash::FastHashMap<String, String>,
    workspace_roots: &[PathBuf],
    id: &RpcId,
    params: Option<&JsonVal>,
) -> String {
    let (uri, src) = match sync_doc_from_params(session, docs, id, params) {
        Ok(v) => v,
        Err(r) => return r,
    };
    let (line, col) = match resolve_scalar_pos(&src, id, params) {
        Ok(v) => v,
        Err(r) => return r,
    };
    let Some(loc) = session.goto_definition(&uri, line, col) else {
        return json_rpc_null_result(id);
    };
    let disk_src: Option<String>;
    let target_src = if let Some(s) = docs.get(&loc.uri) {
        Some(s.as_str())
    } else if let Some(s) = session.unit_source(&loc.uri) {
        Some(s)
    } else if let Some(p) = ws::file_uri_to_path(&loc.uri)
        .and_then(|r| ws::is_path_within_allowed_roots(&r, workspace_roots))
    {
        disk_src = ws::read_bounded_utf8_file(&p, ws::WORKSPACE_MAX_FILE_BYTES).ok();
        disk_src.as_deref()
    } else {
        None
    };
    let (start_char, end_line, end_char) = if let Some(tsrc) = target_src {
        let sc = scalar_col_on_line_to_utf16(tsrc, loc.line, loc.col);
        let (el, ec) = byte_offset_to_utf16_pos(tsrc, loc.end_byte as usize);
        (sc, el.max(loc.line), if el < loc.line { sc } else { ec })
    } else {
        let span_len = loc.end_byte.saturating_sub(loc.start_byte) as usize;
        (loc.col, loc.line, loc.col.saturating_add(span_len))
    };
    let mut w = begin_rpc_response(220, id);
    w.begin_field_obj("result");
    w.field_str("uri", &loc.uri);
    w.begin_field_obj("range");
    w.begin_field_obj("start");
    w.field_usize("line", loc.line);
    w.field_usize("character", start_char);
    w.end_obj();
    w.begin_field_obj("end");
    w.field_usize("line", end_line);
    w.field_usize("character", end_char);
    w.end_obj();
    w.end_obj();
    w.end_obj();
    w.end_obj();
    w.finish()
}

fn handle_completion(
    session: &mut LspWorkspaceSession,
    docs: &zed_hash::FastHashMap<String, String>,
    id: &RpcId,
    params: Option<&JsonVal>,
) -> String {
    let (uri, src) = match sync_doc_from_params(session, docs, id, params) {
        Ok(v) => v,
        Err(r) => return r,
    };
    let (line, col) = match resolve_scalar_pos(&src, id, params) {
        Ok(v) => v,
        Err(r) => return r,
    };
    let items = session.complete(&uri, line, col);
    let mut w = begin_rpc_response(128 + items.len() * 128, id);
    w.begin_field_obj("result");
    w.field_bool("isIncomplete", false);
    w.begin_field_arr("items");
    for (rank, it) in items.iter().enumerate() {
        w.begin_obj();
        w.field_str("label", &it.label);
        w.field_usize("kind", it.kind.lsp_code() as usize);
        w.field_opt_str("detail", it.detail.as_deref());
        w.field_str("insertText", &it.insert_text);
        w.field_str("sortText", &format!("{rank:05}"));
        w.field_bool("subtypeCompatible", it.subtype_compatible);
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.end_obj();
    w.finish()
}

fn handle_semantic_tokens(
    session: &mut LspWorkspaceSession,
    docs: &zed_hash::FastHashMap<String, String>,
    id: &RpcId,
    params: Option<&JsonVal>,
) -> String {
    let (uri, _) = match sync_doc_from_params(session, docs, id, params) {
        Ok(v) => v,
        Err(resp) => return resp,
    };
    let toks = session.semantic_tokens(&uri);
    let mut w = begin_rpc_response(128 + toks.len() * 24, id);
    w.begin_field_obj("result");
    w.begin_field_arr("data");
    for t in &toks {
        w.raw_val(&t.delta_line.to_string());
        w.raw_val(&t.delta_start.to_string());
        w.raw_val(&t.length.to_string());
        w.raw_val(&t.token_type.to_string());
        w.raw_val(&t.modifiers.to_string());
    }
    w.end_arr();
    w.end_obj();
    w.end_obj();
    w.finish()
}

fn handle_inlay_hints(
    session: &mut LspWorkspaceSession,
    docs: &zed_hash::FastHashMap<String, String>,
    id: &RpcId,
    params: Option<&JsonVal>,
) -> String {
    let (uri, src) = match sync_doc_from_params(session, docs, id, params) {
        Ok(v) => v,
        Err(resp) => return resp,
    };
    let hints = session.inlay_facts(&uri);
    let lines: Vec<&str> = src.lines().collect();
    let mut w = begin_rpc_response(128 + hints.len() * 96, id);
    w.begin_field_arr("result");
    for h in &hints {
        w.begin_obj();
        w.begin_field_obj("position");
        w.field_usize("line", h.line);
        let utf16_col = lines
            .get(h.line)
            .map_or(h.col, |line| scalar_col_to_utf16_col(line, h.col));
        w.field_usize("character", utf16_col);
        w.end_obj();
        w.field_str("label", &h.label);
        w.field_str("kind", h.kind.as_str());
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

fn handle_watch_probes(
    session: &mut LspWorkspaceSession,
    docs: &zed_hash::FastHashMap<String, String>,
    id: &RpcId,
    params: Option<&JsonVal>,
) -> String {
    let (uri, _) = match sync_doc_from_params(session, docs, id, params) {
        Ok(v) => v,
        Err(resp) => return resp,
    };
    let probes = session.watch_probes(&uri);
    let mut w = begin_rpc_response(160 + probes.len() * 128, id);
    w.begin_field_arr("result");
    for p in &probes {
        w.begin_obj();
        w.field_usize("line", p.line);
        w.field_str("expr", &p.expr);
        w.field_bool("cacheHit", p.cache_hit);
        match &p.status {
            WatchProbeStatus::Ok { canonical, surface } => {
                w.field_str("status", "ok");
                w.field_str("canonical", canonical);
                w.field_str("surface", surface);
            }
            WatchProbeStatus::RejectedImpure { reason } => {
                w.field_str("status", "rejected_impure");
                w.field_str("reason", reason);
            }
            WatchProbeStatus::EvalError { reason } => {
                w.field_str("status", "eval_error");
                w.field_str("reason", reason);
            }
        }
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

fn handle_live_patch(
    session: &mut LspWorkspaceSession,
    docs: &zed_hash::FastHashMap<String, String>,
    id: &RpcId,
    params: Option<&JsonVal>,
) -> String {
    let (uri, _) = match sync_doc_from_params(session, docs, id, params) {
        Ok(v) => v,
        Err(resp) => return resp,
    };
    let Some(fn_name) = params
        .and_then(|p| p.get("function"))
        .and_then(JsonVal::as_str)
    else {
        return json_rpc_error(id, -32602, "missing `function` parameter for zed/livePatch");
    };
    match session.live_patch_function(&uri, fn_name) {
        Ok(rep) => {
            let mut w = begin_rpc_response(256, id);
            w.begin_field_obj("result");
            w.field_str("uri", &rep.uri);
            w.field_str("function", &rep.fn_name);
            w.field_str("checkpoint", &format!("{:?}", rep.checkpoint));
            w.field_usize("recompiledCount", rep.recompiled_count);
            w.field_u64("execVersion", rep.exec_version);
            w.field_usize("reclaimedCodePages", rep.reclaimed_code_pages);
            w.field_usize("retiredCodePages", rep.retired_code_pages);
            w.field_usize("lldInvocations", rep.lld_invocations);
            w.end_obj();
            w.end_obj();
            w.finish()
        }
        Err(e) => json_rpc_error(id, -32603, &e.to_string()),
    }
}

fn handle_live_status(session: &LspWorkspaceSession, id: &RpcId) -> String {
    let st = session.live_status();
    let mut w = begin_rpc_response(256, id);
    w.begin_field_obj("result");
    w.field_usize("openUnits", st.open_units);
    w.field_u64("epoch", st.epoch);
    w.field_bool("livePatchEnabled", st.live_patch_enabled);
    w.field_usize("totalLldInvocations", st.total_lld_invocations);
    w.field_usize("activeExecSlots", st.exec_stats.active_slots);
    w.field_usize("retiredCodePages", st.exec_stats.retired_code_pages);
    w.field_usize("engineSlots", st.engine_slots);
    w.end_obj();
    w.end_obj();
    w.finish()
}

fn handle_fast_dev_link(
    session: &mut LspWorkspaceSession,
    docs: &zed_hash::FastHashMap<String, String>,
    id: &RpcId,
    params: Option<&JsonVal>,
) -> String {
    let (uri, _) = match sync_doc_from_params(session, docs, id, params) {
        Ok(v) => v,
        Err(resp) => return resp,
    };
    match session.fast_dev_link_unit(&uri) {
        Ok(res) => {
            let mut w = begin_rpc_response(220, id);
            w.begin_field_obj("result");
            w.field_usize("linkedAtoms", res.linked_atoms);
            w.field_usize("resolvedRelocs", res.resolved_relocs);
            w.field_usize("lldInvocations", res.lld_invocations);
            w.field_usize("compilerSyms", res.compiler_syms);
            w.field_str("imageDigest", &res.image_digest.to_hex());
            w.end_obj();
            w.end_obj();
            w.finish()
        }
        Err(e) => json_rpc_error(id, -32603, &e.to_string()),
    }
}
