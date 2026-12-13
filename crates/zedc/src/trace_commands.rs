//! Deterministic JSONL trace recording (`zedc trace <FILE>`) and `MockPortHost`
//! replay verification (`zedc replay --check <TRACE_FILE> <FILE>`).

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use clap::Args;
use zed_driver::{
    DEFAULT_STACK_LIMIT, JsonWriter, MockPortHost, PackageConfig, RunConfig, StdPortHost,
    SyntaxMode, build_mock_port_host, compile_workspace_file, derive_workspace_runtime_policy,
    diff_compat_paths, encode_trace_jsonl, record_trace_unit, render_compat_diff_json,
    render_compat_diff_plain, render_trace_check_json, render_trace_check_plain,
    replay_check_trace,
};

use crate::commands::{read_source, write_bytes};
use crate::port_cli::{RunPortArgs, resolve_run_policy};

/// CLI arguments for `zedc trace <FILE>`.
#[derive(Debug, Args)]
pub(crate) struct TraceArgs {
    /// Path to the `.zed` entry source file.
    pub(crate) file: PathBuf,
    /// Optional output path to write the canonical JSONL trace (prints to stdout when omitted).
    #[arg(short = 'o', long = "out")]
    pub(crate) out: Option<PathBuf>,
    /// Maximum recursion call depth.
    #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
    pub(crate) stack_limit: u32,
    /// Port test-double and budget options (`--mock-ports`, `--mock-spec`, ...).
    #[command(flatten)]
    pub(crate) port: RunPortArgs,
    /// Emit structured JSON summary (when `--out` is provided, writes JSONL to `--out`).
    #[arg(long)]
    pub(crate) json: bool,
    /// Parse using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
}

/// Executes `zedc trace <FILE>`.
pub(crate) fn cmd_trace(args: TraceArgs) -> Result<String> {
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let (_, src_text) = read_source(&args.file)?;
    let ws = compile_workspace_file(
        &args.file,
        PackageConfig {
            syntax_mode: mode,
            ..PackageConfig::default()
        },
    )?;
    let policy = resolve_run_policy(&ws, args.stack_limit, &args.port);
    let unit = ws.require_compiled()?;
    let cfg = RunConfig {
        stack_limit: policy
            .main_limits
            .max_stack_depth
            .unwrap_or(args.stack_limit),
        port_caps: policy.port_caps.clone(),
        main_limits: policy.main_limits,
        ..RunConfig::default()
    };
    let trace = if let Some(spec_path) = &args.port.mock_spec {
        let mock = build_mock_port_host(policy.port_caps, Some(spec_path.as_path()))?;
        record_trace_unit(unit, &src_text, &cfg, mock)?
    } else if args.port.mock_ports {
        let mock = MockPortHost::new(policy.port_caps);
        record_trace_unit(unit, &src_text, &cfg, mock)?
    } else {
        let host = StdPortHost::new(policy.port_caps);
        record_trace_unit(unit, &src_text, &cfg, host)?
    };
    let jsonl = encode_trace_jsonl(&trace);
    if let Some(out_path) = &args.out {
        write_bytes(out_path, jsonl.as_bytes())?;
        if args.json {
            return Ok(render_trace_summary_json(&args.file, out_path, &trace));
        }
        return Ok(format!(
            "traced {} -> {} ({} events, merkle={}, live_objects={})",
            args.file.display(),
            out_path.display(),
            trace.events.len(),
            trace.merkle_root,
            trace.live_objects
        ));
    }
    Ok(jsonl.trim_end_matches('\n').to_owned())
}

fn render_trace_summary_json(
    file: &Path,
    out_path: &Path,
    trace: &zed_driver::CanonicalTrace,
) -> String {
    let mut w = JsonWriter::with_capacity(320);
    w.begin_obj();
    w.field_str("schema", "zedc.trace_summary.v1");
    w.field_str("file", &file.display().to_string());
    w.field_str("trace_file", &out_path.display().to_string());
    w.field_usize("event_count", trace.events.len());
    w.field_str("return_surface", &trace.return_surface);
    w.field_str("return_canonical", &trace.return_canonical);
    w.field_u64("live_objects", trace.live_objects);
    w.field_str("merkle_root", &trace.merkle_root);
    w.field_str("trace_digest", &trace.trace_digest);
    w.end_obj();
    w.finish()
}

/// Executes `zedc replay --check <TRACE_FILE> <FILE> [--json]`.
pub(crate) fn cmd_replay_check(
    trace_file: &Path,
    file: &Path,
    stack_limit: u32,
    json: bool,
    syntax_mode: SyntaxMode,
) -> Result<String> {
    let trace_jsonl = fs::read_to_string(trace_file)
        .with_context(|| format!("failed to read trace file `{}`", trace_file.display()))?;
    let (_, src_text) = read_source(file)?;
    let ws = compile_workspace_file(
        file,
        PackageConfig {
            syntax_mode,
            ..PackageConfig::default()
        },
    )?;
    let policy = derive_workspace_runtime_policy(&ws);
    let unit = ws.require_compiled()?;
    let cfg = RunConfig {
        stack_limit: policy.main_limits.max_stack_depth.unwrap_or(stack_limit),
        port_caps: policy.port_caps,
        main_limits: policy.main_limits,
        ..RunConfig::default()
    };
    let report = replay_check_trace(unit, &src_text, &trace_jsonl, &cfg)?;
    let rendered = if json {
        render_trace_check_json(&report)
    } else {
        render_trace_check_plain(&report)
    };
    if !report.matched {
        bail!("{rendered}");
    }
    Ok(rendered)
}

/// Executes `zedc diff --compat <OLD> <NEW> [--json]` (exiting non-zero on breaking changes).
pub(crate) fn cmd_diff_compat(
    old_spec: &str,
    new_spec: &str,
    json: bool,
    mode: SyntaxMode,
) -> Result<String> {
    let rep = diff_compat_paths(old_spec, new_spec, mode)?;
    let out = if json {
        render_compat_diff_json(&rep)
    } else {
        render_compat_diff_plain(&rep)
    };
    if !rep.compatible {
        bail!("{out}");
    }
    Ok(out)
}
