//! Subcommand helpers for `zedc` (`fmt`, `test`, `replay`, and shared I/O).

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use anyhow::{Context, Result, bail};
use zed_driver::{
    AotOutputMode, OptLevel, PackageConfig, PortCaps, ReplayLog, RunConfig, atomic_write_file,
    compile_workspace_file, format_source, replay_jit, run_tests_file,
};

pub(crate) struct RunArgs<'a> {
    pub(crate) file: &'a Path,
    pub(crate) stack_limit: u32,
    pub(crate) replay_record: Option<&'a Path>,
    pub(crate) opt: OptLevel,
    pub(crate) enable_proof_opts: bool,
    pub(crate) remarks: Option<&'a str>,
    pub(crate) deny_warnings: bool,
}

pub(crate) struct BuildArgs<'a> {
    pub(crate) file: &'a Path,
    pub(crate) output: &'a Path,
    pub(crate) strip: bool,
    pub(crate) emit_dwarf: bool,
    pub(crate) opt: OptLevel,
    pub(crate) stack_limit: u32,
    pub(crate) output_mode: AotOutputMode,
    pub(crate) remarks: Option<&'a str>,
    pub(crate) deny_warnings: bool,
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

pub(crate) fn default_cli_caps() -> PortCaps {
    PortCaps {
        stdin: true,
        stdout: true,
        stderr: true,
        clock: true,
        ..PortCaps::default()
    }
}

pub(crate) fn cmd_fmt(file: &Path, check: bool) -> Result<String> {
    let (name, source) = read_source(file)?;
    let out = format_source(&name, &source)?;
    if check {
        if out.changed {
            bail!(
                "formatting check failed: `{}` needs formatting",
                file.display()
            );
        }
        return Ok(format!("{} is formatted", file.display()));
    }
    if out.changed {
        atomic_write_file(file, out.formatted.as_bytes())?;
        Ok(format!("formatted {}", file.display()))
    } else {
        Ok(format!("{} unchanged", file.display()))
    }
}

pub(crate) fn cmd_test(file: &Path, stack_limit: u32) -> Result<String> {
    let cfg = RunConfig {
        stack_limit,
        ..RunConfig::default()
    };
    let report = run_tests_file(file, &cfg)?;
    let mut out = String::new();
    for case in &report.cases {
        if case.passed {
            let _ = writeln!(out, "PASS {}", case.name);
        } else {
            let _ = writeln!(
                out,
                "FAIL {}: expected {}, got {}",
                case.name, case.expected, case.actual
            );
        }
    }
    let _ = write!(
        out,
        "test result: {} passed, {} failed",
        report.passed, report.failed
    );
    if report.failed > 0 {
        bail!("{out}");
    }
    Ok(out)
}

pub(crate) fn cmd_replay(file: &Path, log_path: &Path, stack_limit: u32) -> Result<String> {
    let raw = fs::read(log_path)
        .with_context(|| format!("failed to read replay log `{}`", log_path.display()))?;
    let log = ReplayLog::decode(&raw)
        .with_context(|| format!("invalid replay log `{}`", log_path.display()))?;
    let ws = compile_workspace_file(file, PackageConfig::default())?;
    let unit = ws.require_compiled()?;
    let cfg = RunConfig {
        stack_limit,
        port_caps: default_cli_caps(),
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
