//! CLI capability policy resolution (`R2-03/cap-grants`), deterministic
//! `--mock-ports` / `--record-log` / `--replay-log` execution (`R5-01a/test-doubles`),
//! and scaling-harness re-exports for `zedc`.

#![forbid(unsafe_code)]

use std::fs;
use std::io::Write as _;
use std::path::PathBuf;

use anyhow::{Context, Result};
use clap::Args;
use zed_codegen::c_abi::CTypeArena;
use zed_driver::{
    CompiledUnit, CompiledWorkspace, DEFAULT_STACK_LIMIT, MainLimits, ReplayLog, RunConfig,
    RuntimePolicy, StdPortHost, SyntaxMode, build_mock_port_host, derive_workspace_runtime_policy,
    replay_jit, run_jit_recorded, run_jit_with_cli_args,
};
use zed_intern::Interner;
use zed_syntax::ast::{AstArena, DeclId};
use zed_zir::ZirModule;

use crate::commands::{BuildArgs, CliExitCode, RunArgs, nonzero_exit_u8, write_bytes};
use crate::{abi_and_proof, cover_and_ports, doc_commands, lsp_commands, merge_driver};

/// Optional port test-double, replay, and resource-limit flags for `zedc run`.
#[derive(Clone, Debug, Default, Args)]
pub(crate) struct RunPortArgs {
    /// Run against a deterministic in-memory `MockPortHost` instead of ambient OS ports.
    #[arg(long)]
    pub(crate) mock_ports: bool,
    /// Optional line-based fixture file configuring `MockPortHost` (`stdin=`, `clock=`, `file:`, `proc:`).
    #[arg(long)]
    pub(crate) mock_spec: Option<PathBuf>,
    /// Deterministically replay execution offline from a `ZEDRLOG3` / `ZEDRLOG2` file.
    #[arg(long)]
    pub(crate) replay_log: Option<PathBuf>,
    /// Override deterministic `MainLimits.max_steps` step budget.
    #[arg(long)]
    pub(crate) max_steps: Option<u64>,
    /// Override `MainLimits.max_wall_ns` wall-clock budget in milliseconds.
    #[arg(long)]
    pub(crate) max_wall_ms: Option<u64>,
    /// Override `MainLimits.max_heap_bytes` live heap memory budget in bytes.
    #[arg(long)]
    pub(crate) max_heap_bytes: Option<usize>,
}

impl RunPortArgs {
    pub(crate) fn has_any(&self) -> bool {
        self.mock_ports
            || self.mock_spec.is_some()
            || self.replay_log.is_some()
            || self.max_steps.is_some()
            || self.max_wall_ms.is_some()
            || self.max_heap_bytes.is_some()
    }
}

/// Derives runtime `PortCaps` and `MainLimits` from `ws`'s `zed.manifest` (or
/// default single-file CLI grants when absent), applying explicit CLI overrides.
#[must_use]
pub(crate) fn resolve_run_policy(
    ws: &CompiledWorkspace,
    stack_limit: u32,
    port: &RunPortArgs,
) -> RuntimePolicy {
    let mut policy = derive_workspace_runtime_policy(ws);
    let mut lim: MainLimits = policy.main_limits;
    if let Some(steps) = port.max_steps {
        lim = lim.with_steps(steps);
    }
    if let Some(ms) = port.max_wall_ms {
        lim = lim.with_wall_ns(ms.saturating_mul(1_000_000));
    }
    if let Some(bytes) = port.max_heap_bytes {
        lim = lim.with_heap_bytes(bytes);
    }
    if stack_limit != DEFAULT_STACK_LIMIT || lim.max_stack_depth.is_none() {
        lim = lim.with_stack_depth(stack_limit);
    }
    policy.main_limits = lim;
    policy
}

/// Derives AOT build `PortCaps` and `MainLimits` from `ws`'s `zed.manifest`.
#[must_use]
pub(crate) fn resolve_build_policy(ws: &CompiledWorkspace, stack_limit: u32) -> RuntimePolicy {
    resolve_run_policy(ws, stack_limit, &RunPortArgs::default())
}

/// Executes a compiled unit under `policy`, supporting `--replay-log`,
/// `--record-log` / `--replay-record`, `--mock-ports`, and live `StdPortHost`.
pub(crate) fn run_with_port_mode(
    unit: &CompiledUnit,
    args: &RunArgs<'_>,
    policy: &RuntimePolicy,
    report_nan: impl FnOnce(&str),
) -> Result<String> {
    let (nan_surface, res) = run_with_port_mode_inner(unit, args, policy);
    if let Some(surface) = nan_surface {
        report_nan(&surface);
    }
    res
}

fn run_with_port_mode_inner(
    unit: &CompiledUnit,
    args: &RunArgs<'_>,
    policy: &RuntimePolicy,
) -> (Option<String>, Result<String>) {
    let eff_stack = policy
        .main_limits
        .max_stack_depth
        .unwrap_or(args.stack_limit);
    let run_cfg = RunConfig {
        stack_limit: eff_stack,
        port_caps: policy.port_caps.clone(),
        main_limits: policy.main_limits,
        opt_level: args.opt,
        enable_proof_opts: args.enable_proof_opts,
        use_residual: true,
        target: args.target,
    };
    if let Some(log_path) = args.port.replay_log.as_deref() {
        return run_replay_mode(unit, log_path, &run_cfg, args.debug_nan_origin);
    }
    let use_mock = args.port.mock_ports || args.port.mock_spec.is_some();
    if let Some(log_path) = args.replay_record {
        return run_record_mode(unit, args, policy, &run_cfg, use_mock, log_path);
    }
    run_live_mode(unit, args, policy, &run_cfg, use_mock)
}

fn run_replay_mode(
    unit: &CompiledUnit,
    log_path: &std::path::Path,
    run_cfg: &RunConfig,
    debug_nan_origin: bool,
) -> (Option<String>, Result<String>) {
    let raw = match fs::read(log_path)
        .with_context(|| format!("failed to read replay log `{}`", log_path.display()))
    {
        Ok(b) => b,
        Err(e) => return (None, Err(e)),
    };
    let log = match ReplayLog::decode(&raw)
        .with_context(|| format!("invalid replay log `{}`", log_path.display()))
    {
        Ok(l) => l,
        Err(e) => return (None, Err(e)),
    };
    let out = match replay_jit(unit, log, run_cfg) {
        Ok(o) => o,
        Err(e) => return (None, Err(e.into())),
    };
    let nan = debug_nan_origin.then(|| out.run.surface.clone());
    (nan, Ok(out.run.surface))
}

fn run_record_mode(
    unit: &CompiledUnit,
    args: &RunArgs<'_>,
    policy: &RuntimePolicy,
    run_cfg: &RunConfig,
    use_mock: bool,
    log_path: &std::path::Path,
) -> (Option<String>, Result<String>) {
    let rec = if use_mock {
        match build_mock_port_host(policy.port_caps.clone(), args.port.mock_spec.as_deref()) {
            Ok(host) => run_jit_recorded(unit, run_cfg, host),
            Err(e) => return (None, Err(e.into())),
        }
    } else {
        run_jit_recorded(unit, run_cfg, StdPortHost::new(policy.port_caps.clone()))
    };
    let (out, log) = match rec {
        Ok(v) => v,
        Err(e) => return (None, Err(e.into())),
    };
    if let Err(e) = write_bytes(log_path, &log.encode_v3()) {
        return (None, Err(e));
    }
    let nan = args.debug_nan_origin.then(|| out.surface.clone());
    (nan, Ok(out.surface))
}

fn run_live_mode(
    unit: &CompiledUnit,
    args: &RunArgs<'_>,
    policy: &RuntimePolicy,
    run_cfg: &RunConfig,
    use_mock: bool,
) -> (Option<String>, Result<String>) {
    let host: Box<dyn zed_rt::RtPortHost> = if use_mock {
        match build_mock_port_host(policy.port_caps.clone(), args.port.mock_spec.as_deref()) {
            Ok(h) => Box::new(h),
            Err(e) => return (None, Err(e.into())),
        }
    } else {
        Box::new(StdPortHost::new(policy.port_caps.clone()))
    };
    let arg0 = args.file.to_string_lossy().into_owned();
    let mut cli_refs: Vec<&str> = Vec::with_capacity(1 + args.cli_args.len());
    cli_refs.push(&arg0);
    for a in args.cli_args {
        cli_refs.push(a.as_str());
    }
    let out = match run_jit_with_cli_args(unit, run_cfg, &cli_refs, Some(host)) {
        Ok(o) => o,
        Err(e) => return (None, Err(e.into())),
    };
    let nan = args.debug_nan_origin.then(|| out.run.surface.clone());
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    if out.cli_entry && out.exit_code != 0 {
        return (nan, Err(CliExitCode(nonzero_exit_u8(out.exit_code)).into()));
    }
    let text = if out.suppress_return_print {
        String::new()
    } else {
        out.run.surface
    };
    (nan, Ok(text))
}

/// Scaling-harness entrypoint for `zedc doc` `@docHidden` attribute check (`O(1)`).
#[must_use]
pub fn bench_a9_has_doc_hidden(ast: &AstArena, id: DeclId, interner: &Interner) -> bool {
    doc_commands::has_doc_hidden(ast, id, interner)
}

/// Scaling-harness entrypoint for `zedc ports` `O(|V| + |E|)` call-graph BFS.
#[must_use]
pub fn bench_a9_audit_zir_ports(module: &ZirModule, interner: &Interner) -> usize {
    cover_and_ports::audit_zir_ports(module, interner).len()
}

/// Scaling-harness entrypoint for `zedc doc` public declaration + doc-comment indexing.
#[must_use]
pub fn bench_a9_collect_public_doc_items(
    source: &str,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> usize {
    doc_commands::collect_public_doc_items(source, ast, top_decls, interner).len()
}

/// Scaling-harness entrypoint for `zedc abi dump` C export specification construction.
#[must_use]
pub fn bench_a9_build_export_spec(
    arena: &mut CTypeArena,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    prefix: &str,
) -> usize {
    abi_and_proof::build_export_spec(arena, ast, top_decls, interner, prefix)
        .map_or(0, |s| s.functions.len())
}

/// Scaling-harness entrypoint for `zedc merge-driver` 3-way structural merge.
#[must_use]
pub fn bench_a9_merge_three_way(base: &str, ours: &str, theirs: &str, mode: SyntaxMode) -> usize {
    merge_driver::merge_three_way_sources(base, ours, theirs, mode)
        .map_or(0, |res| res.merged_decls)
}

/// Scaling-harness entrypoint for zero-allocation non-comment LSP reflow rejection (`O(1)`).
#[must_use]
pub fn bench_lsp_non_comment_reflow_check(
    source: &str,
    line: usize,
    utf16_char: usize,
    max_width: usize,
) -> bool {
    lsp_commands::reflow_comment_for_lsp(source, line, utf16_char, max_width).is_some()
}

#[cfg(test)]
#[path = "port_cli_tests.rs"]
mod tests;

pub(crate) fn make_build_config(args: &BuildArgs<'_>) -> zed_driver::BuildConfig {
    let mut bcfg = zed_driver::BuildConfig::new(args.output);
    bcfg.strip = if args.debug { false } else { args.strip };
    bcfg.emit_dwarf = args.debug || args.debug_info || args.emit_dwarf;
    bcfg.opt_level = if args.debug {
        zed_driver::OptLevel::Fast
    } else {
        args.opt
    };
    bcfg.enable_proof_opts = !args.debug && args.enable_proof_opts;
    bcfg.stack_limit = args.stack_limit;
    bcfg.port_caps = zed_driver::default_cli_caps();
    bcfg.output_mode = args.output_mode;
    bcfg.target = args.target;
    bcfg
}

pub(crate) fn resolve_build_target(c_library: bool, target: Option<&str>) -> Result<Option<&str>> {
    if !c_library {
        return Ok(target);
    }
    if let Some(t) = target
        && t != "c-library"
    {
        anyhow::bail!("conflicting flags: `--c-library` cannot be combined with `--target {t}`");
    }
    Ok(Some("c-library"))
}
