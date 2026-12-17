//! Stdio Model Context Protocol facade (`zedc mcp`) and interactive execution
//! / inspection kernel (`zedc kernel`) backed directly by live compiler queries
//! (`R9-04c` `A9`, `design/06-01 §§1.1, 1.5`).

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
use crate::mcp_patch_rpc::{McpPatchSession, handle_mcp_patch_apply, resolve_confined_mcp_path};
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

/// Runs `zedc mcp [--once] [--root <dir>]` over stdin/stdout JSON-RPC 2.0 lines.
pub(crate) fn cmd_mcp(args: McpArgs) -> Result<String> {
    let root = match args.root {
        Some(r) => r,
        None => {
            std::env::current_dir().context("failed to resolve current directory for `zedc mcp`")?
        }
    };
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut writer = stdout.lock();
    let _handled = serve_mcp_io_with_root(&mut reader, &mut writer, args.once, Some(&root))?;
    Ok(String::new())
}

/// Runs `zedc kernel [--connection-file <p>] [--once]` over JSON-framed stdio.
pub(crate) fn cmd_kernel(args: KernelArgs) -> Result<String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut writer = stdout.lock();
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let _ = args.connection_file;
    let _ = serve_kernel_io(&mut reader, &mut writer, mode, args.once)?;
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

/// Deterministic stdio JSON-RPC 2.0 MCP loop with optional canonical `--root` confinement.
const MAX_RPC_LINE_BYTES: usize = 16 * 1024 * 1024;
const JSONRPC_PARSE_ERROR: i64 = -32700;

pub(crate) fn serve_mcp_io_with_root(
    reader: &mut dyn BufRead,
    writer: &mut dyn Write,
    once: bool,
    root: Option<&Path>,
) -> Result<usize> {
    let mut handled = 0usize;
    let mut raw_buf = Vec::new();
    let mut patch_session = match root {
        Some(r) => McpPatchSession::with_root(r)?,
        None => McpPatchSession::new(),
    };
    while let Some(line) =
        crate::lsp_workspace::read_bounded_line(reader, &mut raw_buf, MAX_RPC_LINE_BYTES)?
    {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let resp = handle_mcp_request(trimmed, &mut patch_session);
        writeln!(writer, "{resp}")?;
        writer.flush()?;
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

fn handle_mcp_request(req: &str, patch_session: &mut McpPatchSession) -> String {
    let Ok(parsed) = crate::lsp_json::parse_json(req) else {
        return json_rpc_error(
            &JsonRpcId::Num("null".to_owned()),
            JSONRPC_PARSE_ERROR,
            "parse error",
        );
    };
    if parsed.as_obj().is_none() {
        return json_rpc_error(
            &JsonRpcId::Num("null".to_owned()),
            JSONRPC_PARSE_ERROR,
            "parse error",
        );
    }
    let id = extract_json_id_from_val(&parsed);
    let method = parsed
        .get("method")
        .and_then(crate::lsp_json::JsonVal::as_str)
        .unwrap_or_default()
        .to_owned();
    match method.as_str() {
        "initialize" => {
            let mut w = JsonWriter::with_capacity(256);
            w.begin_obj();
            w.field_str("jsonrpc", "2.0");
            write_rpc_id(&mut w, &id);
            write_mcp_initialize_result(&mut w);
            w.end_obj();
            w.finish()
        }
        "tools/list" => {
            let mut w = JsonWriter::with_capacity(1536);
            w.begin_obj();
            w.field_str("jsonrpc", "2.0");
            write_rpc_id(&mut w, &id);
            write_mcp_tools_list_result(&mut w);
            w.end_obj();
            w.finish()
        }
        "tools/call" => dispatch_mcp_tool(&id, &parsed, req, patch_session),
        _ => json_rpc_error(&id, -32601, "method not found"),
    }
}

fn dispatch_mcp_tool(
    id: &JsonRpcId,
    parsed: &crate::lsp_json::JsonVal,
    req: &str,
    patch_session: &mut McpPatchSession,
) -> String {
    let tool = extract_json_str_from_val(parsed, "name").unwrap_or_default();
    let res: Result<String> = match tool.as_str() {
        "explain" => {
            let rule = extract_json_str_from_val(parsed, "code")
                .or_else(|| extract_json_str_from_val(parsed, "rule_id"))
                .unwrap_or_else(|| "list".to_owned());
            match explain_rule(&rule, true) {
                Ok(s) => Ok(s),
                Err(e) => Err(e.into()),
            }
        }
        "skills" => Ok(render_skills_list(true)),
        "dev" => match extract_json_str_from_val(parsed, "file") {
            Some(f) => resolve_mcp_tool_file(&f, patch_session).and_then(|path| {
                dev_snapshot_file(&path)
                    .map(|s| render_dev_snapshot(&s, true))
                    .map_err(Into::into)
            }),
            None => Err(anyhow::anyhow!("missing `file` argument")),
        },
        "ports" => match extract_json_str_from_val(parsed, "file") {
            Some(f) => resolve_mcp_tool_file(&f, patch_session).and_then(|file| {
                cmd_ports(PortsArgs {
                    file,
                    json: true,
                    dot_assign: false,
                })
            }),
            None => Err(anyhow::anyhow!("missing `file` argument")),
        },
        "cover" => match extract_json_str_from_val(parsed, "file") {
            Some(f) => resolve_mcp_tool_file(&f, patch_session).and_then(|file| {
                cmd_cover(CoverArgs {
                    file,
                    json: true,
                    dot_assign: false,
                })
            }),
            None => Err(anyhow::anyhow!("missing `file` argument")),
        },
        "patch_apply" => handle_mcp_patch_apply(req, patch_session),
        _ => Err(anyhow::anyhow!("unknown MCP tool `{tool}`")),
    };
    let (payload, is_error) = match res {
        Ok(p) => (p, false),
        Err(err) => (err.to_string(), true),
    };
    let mut w = JsonWriter::with_capacity(128 + payload.len());
    w.begin_obj();
    w.field_str("jsonrpc", "2.0");
    write_rpc_id(&mut w, id);
    write_mcp_tool_call_result(&mut w, &payload, is_error);
    w.end_obj();
    w.finish()
}

fn resolve_mcp_tool_file(raw: &str, session: &McpPatchSession) -> Result<PathBuf> {
    match session.workspace_root() {
        Some(root) => resolve_confined_mcp_path(root, Path::new(raw)),
        None => Ok(PathBuf::from(raw)),
    }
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
        "shutdown_request" => {
            let mut w = JsonWriter::with_capacity(96);
            w.begin_obj();
            w.field_str("msg_type", "shutdown_reply");
            w.field_str("status", "ok");
            w.end_obj();
            (w.finish(), true)
        }
        _ => {
            let mut w = JsonWriter::with_capacity(128);
            w.begin_obj();
            w.field_str("msg_type", "error_reply");
            w.field_str("status", "error");
            w.field_str("error", "unsupported msg_type");
            w.end_obj();
            (w.finish(), false)
        }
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

fn extract_json_id_from_val(val: &crate::lsp_json::JsonVal) -> JsonRpcId {
    match val.get("id") {
        Some(crate::lsp_json::JsonVal::Str(s)) => JsonRpcId::Str(s.clone()),
        Some(crate::lsp_json::JsonVal::Num(n)) if n.parse::<i64>().is_ok() => {
            JsonRpcId::Num(n.clone())
        }
        _ => JsonRpcId::Str("0".to_owned()),
    }
}

/// Extracts a top-level JSON-RPC 2.0 `"id"` supporting both quoted strings and raw integers.
#[cfg(test)]
pub(crate) fn extract_json_id(json: &str) -> JsonRpcId {
    crate::lsp_json::parse_json(json).ok().map_or_else(
        || JsonRpcId::Str("0".to_owned()),
        |v| extract_json_id_from_val(&v),
    )
}

/// Structured RFC-8259 string-field extractor immune to substring spoofing inside string values.
fn extract_json_str_from_val(val: &crate::lsp_json::JsonVal, key: &str) -> Option<String> {
    let direct = val.get(key).and_then(crate::lsp_json::JsonVal::as_str);
    let in_params = val
        .get("params")
        .and_then(|p| {
            p.get(key)
                .or_else(|| p.get("arguments").and_then(|a| a.get(key)))
        })
        .and_then(crate::lsp_json::JsonVal::as_str);
    let in_content = val
        .get("content")
        .and_then(|c| c.get(key))
        .and_then(crate::lsp_json::JsonVal::as_str);
    direct.or(in_params).or(in_content).map(str::to_owned)
}

#[cfg(test)]
pub(crate) fn extract_json_str(json: &str, key: &str) -> Option<String> {
    let val = crate::lsp_json::parse_json(json).ok()?;
    extract_json_str_from_val(&val, key)
}
