//! Subcommand helpers for `zedc` (`fmt`, `replay`, CLI enums, and shared I/O).

use std::ffi::OsString;
use std::fs;
use std::path::Path;

use anyhow::{Context, Result, bail};
use clap::ValueEnum;
use zed_codegen::strategy::TargetSpec;
use zed_driver::{
    AotOutputMode, DiagFormat, FormatFileStatus, JsonWriter, MiddleEndLevel, OptLevel,
    PackageConfig, ReplayLog, RunConfig, SyntaxMode, compile_workspace_file,
    derive_workspace_runtime_policy, format_path, replay_jit,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub(crate) enum CliDiagFormat {
    Plain,
    Ansi,
    Json,
}

impl From<CliDiagFormat> for DiagFormat {
    fn from(value: CliDiagFormat) -> Self {
        match value {
            CliDiagFormat::Plain => Self::Plain,
            CliDiagFormat::Ansi => Self::Ansi,
            CliDiagFormat::Json => Self::Json,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub(crate) enum CliOptLevel {
    Off,
    Debug,
    Release,
    Fast,
    Speed,
}

impl From<CliOptLevel> for OptLevel {
    fn from(value: CliOptLevel) -> Self {
        match value {
            CliOptLevel::Off | CliOptLevel::Debug | CliOptLevel::Fast => Self::Fast,
            CliOptLevel::Release | CliOptLevel::Speed => Self::Speed,
        }
    }
}

impl CliOptLevel {
    /// Maps the CLI `--opt` setting onto the corresponding driver middle-end level.
    pub(crate) const fn middle_end(self) -> MiddleEndLevel {
        match self {
            Self::Off => MiddleEndLevel::Off,
            Self::Debug | Self::Fast => MiddleEndLevel::Debug,
            Self::Release | Self::Speed => MiddleEndLevel::Release,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub(crate) enum CliOutputMode {
    Print,
    Silent,
    ExitCode,
}

impl From<CliOutputMode> for AotOutputMode {
    fn from(value: CliOutputMode) -> Self {
        match value {
            CliOutputMode::Print => Self::PrintResult,
            CliOutputMode::Silent => Self::Silent,
            CliOutputMode::ExitCode => Self::ExitCode,
        }
    }
}

/// Carries a non-zero exit code from a `main(m: MainArgs)` program executed via
/// `zedc run` so `zedc` propagates it silently without an extra `Error:` prefix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CliExitCode(pub(crate) u8);

/// Maps a non-zero process/program exit code to a non-zero POSIX `u8` status
/// (`1..=255`), preventing multiples of `256` from silently truncating to `0`.
#[inline]
pub(crate) const fn nonzero_exit_u8(code: i32) -> u8 {
    let low = (code & 0xff) as u8;
    if low == 0 { 1 } else { low }
}

impl std::fmt::Display for CliExitCode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "program exited with status {}", self.0)
    }
}

impl std::error::Error for CliExitCode {}

pub(crate) fn format_json_error_payload(msg: &str) -> String {
    let trimmed = msg.trim();
    let looks_json = (trimmed.starts_with('{') && trimmed.ends_with('}'))
        || (trimmed.starts_with('[') && trimmed.ends_with(']'));
    if looks_json {
        return trimmed.to_owned();
    }
    let mut w = JsonWriter::with_capacity(96 + trimmed.len());
    w.begin_obj();
    w.field_str("schema", "zedc.error.v1");
    w.field_str("error", trimmed);
    w.end_obj();
    w.finish()
}

pub(crate) fn normalize_top_level_format_args(
    args: impl IntoIterator<Item = OsString>,
) -> Vec<OsString> {
    let raw: Vec<OsString> = args.into_iter().collect();
    if raw.len() < 2 {
        return raw;
    }
    let first = raw[1].to_str();
    if first == Some("--format") {
        let mut out = Vec::with_capacity(raw.len());
        out.push(raw[0].clone());
        out.push(OsString::from("fmt"));
        out.extend_from_slice(&raw[2..]);
        return out;
    }
    if let Some(rest) = first.and_then(|s| s.strip_prefix("--format=")) {
        let mut out = Vec::with_capacity(raw.len() + 1);
        out.push(raw[0].clone());
        out.push(OsString::from("fmt"));
        if !rest.is_empty() {
            out.push(OsString::from(rest));
        }
        out.extend_from_slice(&raw[2..]);
        return out;
    }
    if first == Some("--check") {
        let second = raw.get(2).and_then(|s| s.to_str());
        if second == Some("--format") {
            let mut out = Vec::with_capacity(raw.len());
            out.push(raw[0].clone());
            out.push(OsString::from("fmt"));
            out.push(OsString::from("--check"));
            out.extend_from_slice(&raw[3..]);
            return out;
        }
        if let Some(rest) = second.and_then(|s| s.strip_prefix("--format=")) {
            let mut out = Vec::with_capacity(raw.len() + 1);
            out.push(raw[0].clone());
            out.push(OsString::from("fmt"));
            out.push(OsString::from("--check"));
            if !rest.is_empty() {
                out.push(OsString::from(rest));
            }
            out.extend_from_slice(&raw[3..]);
            return out;
        }
    }
    raw
}

pub(crate) struct RunArgs<'a> {
    pub(crate) file: &'a Path,
    pub(crate) stack_limit: u32,
    pub(crate) replay_record: Option<&'a Path>,
    pub(crate) port: crate::port_cli::RunPortArgs,
    pub(crate) opt: OptLevel,
    pub(crate) middle_end: MiddleEndLevel,
    pub(crate) enable_proof_opts: bool,
    pub(crate) remarks: Option<&'a str>,
    pub(crate) deny_warnings: bool,
    pub(crate) syntax_mode: SyntaxMode,
    pub(crate) interp: bool,
    pub(crate) diff_interp: bool,
    pub(crate) debug_nan_origin: bool,
    pub(crate) target: TargetSpec,
    pub(crate) cli_args: &'a [String],
}

pub(crate) struct BuildArgs<'a> {
    pub(crate) file: &'a Path,
    pub(crate) output: &'a Path,
    pub(crate) strip: bool,
    pub(crate) emit_dwarf: bool,
    pub(crate) no_dwarf_explicit: bool,
    pub(crate) opt: OptLevel,
    pub(crate) middle_end: MiddleEndLevel,
    pub(crate) enable_proof_opts: bool,
    pub(crate) stack_limit: u32,
    pub(crate) output_mode: AotOutputMode,
    pub(crate) remarks: Option<&'a str>,
    pub(crate) deny_warnings: bool,
    pub(crate) cpu_tiers: Option<&'a str>,
    pub(crate) syntax_mode: SyntaxMode,
    pub(crate) c_library: bool,
    pub(crate) debug: bool,
    pub(crate) debug_info: bool,
    pub(crate) strict: bool,
    pub(crate) target: TargetSpec,
}

pub(crate) fn read_source(file: &Path) -> Result<(String, String)> {
    let source =
        fs::read_to_string(file).with_context(|| format!("failed to read `{}`", file.display()))?;
    Ok((file.display().to_string(), source))
}

pub(crate) fn write_bytes(path: &Path, data: &[u8]) -> Result<()> {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent)
            .with_context(|| format!("failed to create `{}`", parent.display()))?;
    }
    fs::write(path, data).with_context(|| format!("failed to write `{}`", path.display()))
}

pub(crate) fn cmd_fmt(path: &Path, check: bool) -> Result<String> {
    let is_dir = fs::metadata(path).map(|m| m.is_dir()).unwrap_or(false);
    let report = format_path(path, check)?;
    if !is_dir && let [single] = report.files.as_slice() {
        return match &single.status {
            FormatFileStatus::Formatted => Ok(format!("formatted {}", single.path.display())),
            FormatFileStatus::Unchanged if check => {
                Ok(format!("{} is formatted", single.path.display()))
            }
            FormatFileStatus::Unchanged => Ok(format!("{} unchanged", single.path.display())),
            FormatFileStatus::NeedsFormat => bail!(
                "formatting check failed: `{}` needs formatting",
                single.path.display()
            ),
            FormatFileStatus::Failed(msg) => bail!("{msg}"),
        };
    }
    let summary = report.render_summary(check);
    if !report.is_clean(check) {
        bail!("{summary}");
    }
    Ok(summary)
}

pub(crate) fn cmd_replay(
    file: &Path,
    log_path: &Path,
    stack_limit: u32,
    syntax_mode: SyntaxMode,
) -> Result<String> {
    let raw = fs::read(log_path)
        .with_context(|| format!("failed to read replay log `{}`", log_path.display()))?;
    let log = ReplayLog::decode(&raw)
        .with_context(|| format!("invalid replay log `{}`", log_path.display()))?;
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
    let out = replay_jit(unit, log, &cfg)?;
    Ok(format!(
        "{}\nreplayed {} ({} events verified)",
        out.run.surface,
        file.display(),
        out.events_verified,
    ))
}

pub(crate) fn command_wants_json(command: &crate::Command) -> bool {
    use crate::abi_and_proof::{AbiAction, ProofAction};
    use crate::{Command, ToolingCommand};
    match command {
        Command::Build(a) => a.json,
        Command::Check { format, json, .. } => *json || *format == CliDiagFormat::Json,
        Command::Test(a) => a.json,
        Command::Skills(a) => a.json,
        Command::View(a) => a.json,
        Command::Query(a) => a.json,
        Command::Edit(a) => a.json,
        Command::Dev(a) => a.json,
        Command::Mem(a) => a.json,
        Command::Size(a) => a.json,
        Command::Targets(a) => a.json,
        Command::Explain(a) => a.json,
        Command::Inspect(a) => a.json,
        Command::Rewrite(a) => a.json,
        Command::Tooling(t) => match t {
            ToolingCommand::Doc(a) => a.json,
            ToolingCommand::Diff(a) => a.json,
            ToolingCommand::MergeDriver(a) => a.json,
            ToolingCommand::Proof(a) => match &a.action {
                ProofAction::Update { json, .. }
                | ProofAction::Check { json, .. }
                | ProofAction::Inspect { json, .. } => *json,
            },
            ToolingCommand::Abi(a) => match &a.action {
                AbiAction::Dump { header, .. } => !*header,
                AbiAction::Bindings { .. } => false,
            },
            ToolingCommand::Cover(a) => a.json,
            ToolingCommand::Ports(a) => a.json,
            ToolingCommand::Info(a) => a.json,
            ToolingCommand::LiveDebug(a) => a.json,
            ToolingCommand::Skill(a) => a.json,
            ToolingCommand::Spec(a) => a.json,
            ToolingCommand::Context(a) => a.json,
            ToolingCommand::CheckExe(a) => a.json,
            ToolingCommand::Mcp(_) | ToolingCommand::Lsp(_) | ToolingCommand::Kernel(_) => false,
        },
        Command::Replay { json, .. } => *json,
        Command::Run { .. } | Command::Pin { .. } | Command::Fmt { .. } => false,
    }
}

pub(crate) fn execute_build_command(b: crate::BuildCliArgs) -> Result<String> {
    if let Some(triple) = b
        .target
        .as_deref()
        .and_then(zed_driver::parse_explicit_release_triple)
    {
        return crate::pure_zed_cmd::cmd_build_cross_target(&b, triple, false, false);
    }
    let target = crate::gpu_commands::target_id(b.target.as_deref());
    if target == Some("wasm") {
        return build_wasm(&b, false);
    }
    if target == Some("gpu") || crate::gpu_commands::is_mlir(b.backend.as_deref()) {
        return crate::gpu_commands::build(b);
    }
    if crate::pure_zed_cmd::is_pure_zed(b.backend.as_deref()) {
        return crate::pure_zed_cmd::cmd_build_pure_zed(&b, false);
    }
    let middle_end = match b.opt {
        CliOptLevel::Off => MiddleEndLevel::Off,
        _ if b.debug => MiddleEndLevel::Debug,
        opt => opt.middle_end(),
    };
    let args = BuildArgs {
        file: &b.file,
        output: &b.output,
        strip: b.strip,
        emit_dwarf: !b.no_dwarf,
        no_dwarf_explicit: b.no_dwarf,
        opt: b.opt.into(),
        middle_end,
        enable_proof_opts: true,
        stack_limit: b.stack_limit,
        output_mode: b.output_mode.into(),
        remarks: b.remarks.as_deref(),
        deny_warnings: b.deny_warnings,
        cpu_tiers: b.cpu_tiers.as_deref(),
        syntax_mode: crate::syntax_mode_flag(b.dot_assign),
        c_library: b.c_library,
        debug: b.debug,
        debug_info: b.debug_info,
        strict: b.strict,
        target: b.target_spec.spec(),
    };
    crate::pkg_commands::cmd_build_pkg(
        &args,
        b.verify_pins,
        b.target.as_deref(),
        b.backend.as_deref(),
        b.json,
    )
}

pub(super) fn execute_target(cli: crate::Cli) -> Result<String> {
    use crate::Command;
    let target = cli.target.as_deref().unwrap_or("cpu");
    let wasm = zed_driver::find_target_spec(target).is_some_and(|t| t.id == "wasm");
    let release_triple = cli
        .target
        .as_deref()
        .and_then(zed_driver::parse_explicit_release_triple);
    let wasi_ok = wasm || release_triple == Some(zed_driver::ReleaseTargetTriple::Wasm32Wasi);
    anyhow::ensure!(
        !cli.standalone || wasm,
        "Wasm host options require --target wasm"
    );
    anyhow::ensure!(
        !cli.wasi || wasi_ok,
        "Wasm host options require --target wasm"
    );
    if let Some(result) = crate::gpu_commands::dispatch(&cli) {
        return result;
    }
    match &cli.command {
        Command::Run { .. } if wasm => {
            anyhow::ensure!(!cli.standalone, "run requires the WASI command host");
            crate::execute_pkg_command(cli.command, true)
        }
        Command::Build(b) if wasm => build_wasm(b, cli.standalone),
        Command::Run { .. } if let Some(triple) = release_triple => {
            crate::pure_zed_cmd::run_cross_target(&cli, triple)
        }
        Command::Build(b) if let Some(triple) = release_triple => {
            crate::pure_zed_cmd::cmd_build_cross_target(
                b,
                triple,
                cli.device.emit_obj,
                cli.device.debug_nan_origin,
            )
        }
        Command::Run { .. } => {
            if cli.target.is_some() {
                zed_driver::validate_target_request(target, None).map_err(|b| {
                    anyhow::anyhow!("{}", zed_driver::render_target_blocker(&b, false))
                })?;
            }
            crate::execute(cli.command)
        }
        Command::Build(_) => crate::execute(cli.command),
        _ if cli.target.is_some() => anyhow::bail!("--target requires build or run"),
        _ => crate::execute(cli.command),
    }
}

pub(super) fn build_wasm(b: &crate::BuildCliArgs, standalone: bool) -> Result<String> {
    zed_driver::validate_target_request("wasm", b.backend.as_deref()).map_err(|blocker| {
        anyhow::anyhow!("{}", zed_driver::render_target_blocker(&blocker, b.json))
    })?;
    anyhow::ensure!(
        !b.output.as_os_str().is_empty(),
        "missing required `-o <output>` path"
    );
    anyhow::ensure!(
        !b.c_library
            && b.cpu_tiers.is_none()
            && !b.debug
            && !b.debug_info
            && b.remarks.is_none()
            && b.stack_limit == zed_driver::DEFAULT_STACK_LIMIT
            && b.output_mode == CliOutputMode::Print,
        "unsupported build option for --target wasm"
    );
    let bytes = wasm_bytes(
        &b.file,
        b.verify_pins,
        crate::syntax_mode_flag(b.dot_assign),
        b.deny_warnings || b.strict,
        standalone,
    )?;
    write_bytes(&b.output, &bytes)?;
    Ok(format!("built {}", b.output.display()))
}

fn wasm_bytes(
    file: &std::path::Path,
    verify_pins: bool,
    syntax_mode: SyntaxMode,
    deny: bool,
    standalone: bool,
) -> Result<Vec<u8>> {
    use zed_codegen::wasm::{WasmHost, compile_wasm};
    let cfg = PackageConfig {
        verify_pins,
        syntax_mode,
        ..Default::default()
    };
    let ws = compile_workspace_file(file, cfg)?;
    if deny && ws.diagnostics.warning_count() > 0 {
        anyhow::bail!("{}", ws.render_diagnostics(zed_driver::DiagFormat::Plain));
    }
    let unit = ws.require_compiled()?;
    let module = &unit.elaborated().context("missing elaborated ZIR")?.module;
    let host = if standalone {
        WasmHost::Standalone
    } else {
        WasmHost::Wasi
    };
    Ok(compile_wasm(module, &unit.interner, unit.atoms, host)?)
}

pub(super) fn run_wasm(args: &RunArgs<'_>, verify_pins: bool) -> Result<String> {
    anyhow::ensure!(
        !args.interp
            && !args.diff_interp
            && args.replay_record.is_none()
            && !args.port.has_any()
            && args.remarks.is_none()
            && !args.debug_nan_origin
            && args.enable_proof_opts
            && args.stack_limit == zed_driver::DEFAULT_STACK_LIMIT,
        "unsupported run option for the WASI command host"
    );
    let bytes = wasm_bytes(
        args.file,
        verify_pins,
        args.syntax_mode,
        args.deny_warnings,
        false,
    )?;
    let status = zed_codegen::wasm::run_wasi(&bytes, args.file, args.cli_args)?;
    if !status.success() {
        return Err(CliExitCode(nonzero_exit_u8(status.code().unwrap_or(1))).into());
    }
    Ok(String::new())
}

#[cfg(test)]
#[path = "commands_fmt_tests.rs"]
mod format_cli_tests;
