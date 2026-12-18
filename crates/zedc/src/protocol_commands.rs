//! Stdio Model Context Protocol server (`zedc mcp`, MCP 2024-11-05) backed by
//! a live stateful [`LspServer`] workspace session, embedded authoring prompt &
//! skills, plus interactive execution/inspection kernel (`zedc kernel`).

#![forbid(unsafe_code)]

use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use clap::Args;
use zed_driver::{
    CompileConfig, JsonWriter, RunConfig, SyntaxMode, compile_source_with_mode, dev_snapshot_file,
    dev_snapshot_source, explain_rule, render_dev_snapshot, render_skills_list, run_jit,
};

use crate::cover_and_ports::{CoverArgs, PortsArgs, cmd_cover, cmd_ports};
use crate::lsp_json::{JsonVal, parse_json};
use crate::mcp_lsp_bridge::McpLspBridge;
use crate::mcp_patch_rpc::{McpPatchSession, handle_mcp_patch_apply, resolve_confined_mcp_path};
use crate::mcp_resources_prompts::{
    get_mcp_prompt, handle_skill_prompt_tool, read_mcp_resource, write_mcp_prompt_get_result,
    write_mcp_prompts_list_result, write_mcp_resource_read_result, write_mcp_resources_list_result,
};
use crate::mcp_schemas::{
    write_mcp_initialize_result, write_mcp_tool_call_result, write_mcp_tools_list_result,
};

/// CLI arguments for `zedc mcp`.
#[derive(Debug, Args)]
pub(crate) struct McpArgs {
    /// Exit cleanly after processing a single JSON-RPC request (for scripting/tests).
    #[arg(long)]
    pub(crate) once: bool,
    /// Optional workspace root directory.
    #[arg(long)]
    pub(crate) root: Option<PathBuf>,
}

/// CLI arguments for `zedc kernel`.
#[derive(Debug, Args)]
pub(crate) struct KernelArgs {
    /// Optional Jupyter connection file path.
    #[arg(long)]
    pub(crate) connection_file: Option<PathBuf>,
    /// Exit cleanly after handling a single request.
    #[arg(long)]
    pub(crate) once: bool,
    /// Parse snippets using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
}

pub(crate) fn cmd_mcp(args: McpArgs) -> Result<String> {
    let root = args.root.map_or_else(
        || std::env::current_dir().context("failed to resolve current directory for `zedc mcp`"),
        Ok,
    )?;
    let (stdin, stdout) = (io::stdin(), io::stdout());
    serve_mcp_io_with_root(
        &mut stdin.lock(),
        &mut stdout.lock(),
        args.once,
        Some(&root),
    )?;
    Ok(String::new())
}

pub(crate) fn cmd_kernel(args: KernelArgs) -> Result<String> {
    let _ = args.connection_file;
    let (stdin, stdout) = (io::stdin(), io::stdout());
    serve_kernel_io(
        &mut stdin.lock(),
        &mut stdout.lock(),
        crate::syntax_mode_flag(args.dot_assign),
        args.once,
    )?;
    Ok(String::new())
}

/// Deterministic stdio JSON-RPC 2.0 MCP loop backed by live compiler queries.
#[cfg(test)]
pub(crate) fn serve_mcp_io(
    reader: &mut dyn BufRead,
    writer: &mut dyn Write,
    once: bool,
) -> Result<usize> {
    serve_mcp_io_with_root(reader, writer, once, None)
}

const MAX_RPC_LINE_BYTES: usize = 16 * 1024 * 1024;
const JSONRPC_PARSE_ERROR: i64 = -32700;
const JSONRPC_INVALID_PARAMS: i64 = -32602;

struct McpSession {
    patch: McpPatchSession,
    lsp: McpLspBridge,
}

impl McpSession {
    fn new(root: Option<&Path>) -> Result<Self> {
        let patch = root.map_or_else(|| Ok(McpPatchSession::new()), McpPatchSession::with_root)?;
        let lsp = McpLspBridge::new(patch.workspace_root().map(Path::to_path_buf));
        Ok(Self { patch, lsp })
    }
}

/// Deterministic stdio JSON-RPC 2.0 MCP loop with optional canonical `--root` confinement.
pub fn serve_mcp_io_with_root(
    reader: &mut dyn BufRead,
    writer: &mut dyn Write,
    once: bool,
    root: Option<&Path>,
) -> Result<usize> {
    let mut handled = 0usize;
    let mut raw_buf = Vec::new();
    let mut session = McpSession::new(root)?;
    while let Some(line) =
        crate::lsp_workspace::read_bounded_line(reader, &mut raw_buf, MAX_RPC_LINE_BYTES)?
    {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some(resp) = handle_mcp_request(trimmed, &mut session) {
            writeln!(writer, "{resp}")?;
            writer.flush()?;
        }
        handled += 1;
        if once {
            break;
        }
    }
    Ok(handled)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum JsonRpcId {
    Str(String),
    Num(String),
}

fn write_rpc_id(w: &mut JsonWriter, id: &JsonRpcId) {
    match id {
        JsonRpcId::Str(s) => w.field_str("id", s),
        JsonRpcId::Num(n) => w.field_raw("id", n),
    }
}

fn handle_mcp_request(req: &str, session: &mut McpSession) -> Option<String> {
    let Ok(parsed) = parse_json(req) else {
        return Some(parse_error_resp());
    };
    if parsed.as_obj().is_none() {
        return Some(parse_error_resp());
    }
    // JSON-RPC 2.0 notifications omit `"id"` and MUST NOT emit a response line.
    let method = parsed
        .get("method")
        .and_then(JsonVal::as_str)
        .unwrap_or_default();
    if parsed.get("id").is_none() && !method.is_empty() {
        return None;
    }
    let id = extract_json_id_from_val(&parsed);
    Some(match method {
        "initialize" => wrap_rpc_result(&id, 384, write_mcp_initialize_result),
        "ping" => wrap_rpc_result(&id, 64, |w| {
            w.begin_field_obj("result");
            w.end_obj();
        }),
        "tools/list" => wrap_rpc_result(&id, 4096, write_mcp_tools_list_result),
        "tools/call" => dispatch_mcp_tool(&id, &parsed, req, session),
        "resources/list" => wrap_rpc_result(&id, 2048, write_mcp_resources_list_result),
        "resources/read" => dispatch_mcp_resource_read(&id, &parsed),
        "prompts/list" => wrap_rpc_result(&id, 1024, write_mcp_prompts_list_result),
        "prompts/get" => dispatch_mcp_prompt_get(&id, &parsed),
        _ => json_rpc_error(&id, -32601, "method not found"),
    })
}

fn wrap_rpc_result(id: &JsonRpcId, cap: usize, write_body: impl FnOnce(&mut JsonWriter)) -> String {
    let mut w = JsonWriter::with_capacity(cap);
    w.begin_obj();
    w.field_str("jsonrpc", "2.0");
    write_rpc_id(&mut w, id);
    write_body(&mut w);
    w.end_obj();
    w.finish()
}

fn dispatch_mcp_resource_read(id: &JsonRpcId, parsed: &JsonVal) -> String {
    let Some(uri) = extract_json_str_from_val(parsed, "uri") else {
        return json_rpc_error(id, JSONRPC_INVALID_PARAMS, "missing `uri` parameter");
    };
    match read_mcp_resource(&uri) {
        Ok((mime, text)) => wrap_rpc_result(id, text.len() + 192, |w| {
            write_mcp_resource_read_result(w, &uri, mime, &text);
        }),
        Err((code, msg)) => json_rpc_error(id, code, &msg),
    }
}

fn dispatch_mcp_prompt_get(id: &JsonRpcId, parsed: &JsonVal) -> String {
    let Some(name) = extract_json_str_from_val(parsed, "name") else {
        return json_rpc_error(id, JSONRPC_INVALID_PARAMS, "missing `name` parameter");
    };
    let args = parsed.get("params").and_then(|p| p.get("arguments"));
    match get_mcp_prompt(&name, args) {
        Ok((desc, text)) => wrap_rpc_result(id, text.len() + 192, |w| {
            write_mcp_prompt_get_result(w, &desc, &text);
        }),
        Err((code, msg)) => json_rpc_error(id, code, &msg),
    }
}

fn dispatch_mcp_tool(
    id: &JsonRpcId,
    parsed: &JsonVal,
    req: &str,
    session: &mut McpSession,
) -> String {
    let tool = extract_json_str_from_val(parsed, "name").unwrap_or_default();
    let tool_args = parsed.get("params").and_then(|p| p.get("arguments"));
    let res: Result<String> = if tool.starts_with("lsp_") {
        session.lsp.dispatch_tool(&tool, tool_args)
    } else {
        dispatch_core_tool(&tool, parsed, tool_args, req, session)
    };
    let (payload, is_error) = match res {
        Ok(p) => (p, false),
        Err(err) => (err.to_string(), true),
    };
    wrap_rpc_result(id, 128 + payload.len(), |w| {
        write_mcp_tool_call_result(w, &payload, is_error);
    })
}

fn dispatch_core_tool(
    tool: &str,
    parsed: &JsonVal,
    tool_args: Option<&JsonVal>,
    req: &str,
    session: &mut McpSession,
) -> Result<String> {
    match tool {
        "explain" => {
            let rule = extract_json_str_from_val(parsed, "code")
                .or_else(|| extract_json_str_from_val(parsed, "rule_id"))
                .unwrap_or_else(|| "list".to_owned());
            explain_rule(&rule, true).map_err(Into::into)
        }
        "skills" => Ok(render_skills_list(true)),
        "skill_prompt" => {
            let topic = extract_json_str_from_val(parsed, "topic");
            let section = extract_json_str_from_val(parsed, "section");
            let full = tool_args
                .and_then(|a| a.get("full"))
                .and_then(JsonVal::as_bool);
            handle_skill_prompt_tool(topic.as_deref(), section.as_deref(), full)
        }
        "dev" => req_tool_file(parsed, &session.patch).and_then(|p| {
            dev_snapshot_file(&p)
                .map(|s| render_dev_snapshot(&s, true))
                .map_err(Into::into)
        }),
        "ports" => req_tool_file(parsed, &session.patch).and_then(|file| {
            cmd_ports(PortsArgs {
                file,
                json: true,
                dot_assign: false,
            })
        }),
        "cover" => req_tool_file(parsed, &session.patch).and_then(|file| {
            cmd_cover(CoverArgs {
                file,
                json: true,
                dot_assign: false,
            })
        }),
        "patch_apply" => {
            let out = handle_mcp_patch_apply(req, &mut session.patch)?;
            if let Some(f) = extract_json_str_from_val(parsed, "file")
                && let Ok(p) = resolve_mcp_tool_file(&f, &session.patch)
            {
                session.lsp.invalidate_file(&p);
            }
            Ok(out)
        }
        _ => Err(anyhow::anyhow!("unknown MCP tool `{tool}`")),
    }
}

fn req_tool_file(parsed: &JsonVal, session: &McpPatchSession) -> Result<PathBuf> {
    let f = extract_json_str_from_val(parsed, "file")
        .ok_or_else(|| anyhow::anyhow!("missing `file` argument"))?;
    resolve_mcp_tool_file(&f, session)
}

fn resolve_mcp_tool_file(raw: &str, session: &McpPatchSession) -> Result<PathBuf> {
    match session.workspace_root() {
        Some(root) => resolve_confined_mcp_path(root, Path::new(raw)),
        None => Ok(PathBuf::from(raw)),
    }
}

fn parse_error_resp() -> String {
    json_rpc_error(
        &JsonRpcId::Num("null".to_owned()),
        JSONRPC_PARSE_ERROR,
        "parse error",
    )
}

fn json_rpc_error(id: &JsonRpcId, code: i64, message: &str) -> String {
    let mut w = JsonWriter::with_capacity(160);
    w.begin_obj();
    w.field_str("jsonrpc", "2.0");
    write_rpc_id(&mut w, id);
    w.begin_field_obj("error");
    w.field_raw("code", &code.to_string());
    w.field_str("message", message);
    w.end_obj();
    w.end_obj();
    w.finish()
}

/// Deterministic JSON-framed Jupyter-compatible execution & inspection kernel loop.
pub(crate) fn serve_kernel_io(
    reader: &mut dyn BufRead,
    writer: &mut dyn Write,
    mode: SyntaxMode,
    once: bool,
) -> Result<usize> {
    let mut handled = 0usize;
    let mut exec_count = 0u64;
    let mut raw_buf = Vec::new();
    while let Some(line) =
        crate::lsp_workspace::read_bounded_line(reader, &mut raw_buf, MAX_RPC_LINE_BYTES)?
    {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let parsed = parse_json(trimmed).ok();
        let msg_type = parsed
            .as_ref()
            .and_then(|v| extract_json_str_from_val(v, "msg_type"))
            .unwrap_or_default();
        let (reply, should_exit) =
            handle_kernel_msg(&msg_type, parsed.as_ref(), mode, &mut exec_count);
        writeln!(writer, "{reply}")?;
        writer.flush()?;
        handled += 1;
        if once || should_exit {
            break;
        }
    }
    Ok(handled)
}

fn handle_kernel_msg(
    msg_type: &str,
    req: Option<&JsonVal>,
    mode: SyntaxMode,
    exec_count: &mut u64,
) -> (String, bool) {
    match msg_type {
        "kernel_info_request" => {
            let mut w = JsonWriter::with_capacity(220);
            w.begin_obj();
            w.field_str("msg_type", "kernel_info_reply");
            w.field_str("status", "ok");
            w.field_str("language", "zed");
            w.field_str("implementation", "zedc");
            w.field_str("version", env!("CARGO_PKG_VERSION"));
            w.end_obj();
            (w.finish(), false)
        }
        "execute_request" => {
            *exec_count += 1;
            let code = req
                .and_then(|v| extract_json_str_from_val(v, "code"))
                .unwrap_or_default();
            (execute_kernel_cell(&code, mode, *exec_count), false)
        }
        "inspect_request" => {
            let code = req
                .and_then(|v| extract_json_str_from_val(v, "code"))
                .unwrap_or_default();
            (inspect_kernel_cell(&code), false)
        }
        "shutdown_request" => (
            r#"{"msg_type":"shutdown_reply","status":"ok"}"#.to_owned(),
            true,
        ),
        _ => (
            r#"{"msg_type":"error_reply","status":"error","error":"unsupported msg_type"}"#
                .to_owned(),
            false,
        ),
    }
}

fn execute_kernel_cell(code: &str, mode: SyntaxMode, exec_count: u64) -> String {
    let wrapped = if code.contains("main(") {
        code.to_owned()
    } else {
        format!("main() = {code};\n")
    };
    let res = compile_source_with_mode("cell.zed", &wrapped, CompileConfig::default(), mode)
        .and_then(|unit| {
            if unit.has_errors() {
                return Err(zed_driver::DriverError::CompileFailed {
                    error_count: unit.diagnostics.error_count(),
                    rendered: unit.render_diagnostics(zed_driver::DiagFormat::Plain),
                });
            }
            run_jit(&unit, &RunConfig::default(), None)
        });
    let mut w = JsonWriter::with_capacity(256);
    w.begin_obj();
    w.field_str("msg_type", "execute_reply");
    w.field_u64("execution_count", exec_count);
    match res {
        Ok(out) => {
            w.field_str("status", "ok");
            w.field_str("value", &out.surface);
        }
        Err(err) => {
            w.field_str("status", "error");
            w.field_str("error", &err.to_string());
        }
    }
    w.end_obj();
    w.finish()
}

fn inspect_kernel_cell(code: &str) -> String {
    let mut w = JsonWriter::with_capacity(256);
    w.begin_obj();
    w.field_str("msg_type", "inspect_reply");
    match dev_snapshot_source("inspect.zed", code) {
        Ok(snap) => {
            w.field_str("status", "ok");
            w.field_bool("found", !snap.symbols.is_empty());
            w.field_str("snapshot", &render_dev_snapshot(&snap, true));
        }
        Err(err) => {
            w.field_str("status", "error");
            w.field_str("error", &err.to_string());
        }
    }
    w.end_obj();
    w.finish()
}

fn extract_json_id_from_val(val: &JsonVal) -> JsonRpcId {
    match val.get("id") {
        Some(JsonVal::Str(s)) => JsonRpcId::Str(s.clone()),
        Some(JsonVal::Num(n)) if n.parse::<i64>().is_ok() => JsonRpcId::Num(n.clone()),
        _ => JsonRpcId::Str("0".to_owned()),
    }
}

/// Extracts a top-level JSON-RPC 2.0 `"id"` supporting both quoted strings and raw integers.
#[cfg(test)]
pub(crate) fn extract_json_id(json: &str) -> JsonRpcId {
    parse_json(json).ok().map_or_else(
        || JsonRpcId::Str("0".to_owned()),
        |v| extract_json_id_from_val(&v),
    )
}

/// Structured RFC-8259 string-field extractor immune to substring spoofing inside string values.
fn extract_json_str_from_val(val: &JsonVal, key: &str) -> Option<String> {
    let direct = val.get(key).and_then(JsonVal::as_str);
    let in_params = val
        .get("params")
        .and_then(|p| {
            p.get(key)
                .or_else(|| p.get("arguments").and_then(|a| a.get(key)))
        })
        .and_then(JsonVal::as_str);
    let in_content = val
        .get("content")
        .and_then(|c| c.get(key))
        .and_then(JsonVal::as_str);
    direct.or(in_params).or(in_content).map(str::to_owned)
}

#[cfg(test)]
pub(crate) fn extract_json_str(json: &str, key: &str) -> Option<String> {
    let val = parse_json(json).ok()?;
    extract_json_str_from_val(&val, key)
}
