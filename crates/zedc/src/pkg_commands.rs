//! Multi-unit `check`/`run`/`build` and `pin` subcommand handlers for `zedc` (`R2-03`).

use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Result, bail};
use zed_driver::{
    BuildConfig, DiagFormat, PackageConfig, RunConfig, StdPortHost, build_aot,
    compile_workspace_file, pin_workspace, run_jit, run_jit_recorded,
};

use crate::commands::{BuildArgs, RunArgs, default_cli_caps, write_bytes};

/// Runs `zedc pin <path> [--check] [--repin]`.
pub(crate) fn cmd_pin(path: &Path, check: bool, repin: bool) -> Result<String> {
    let report = pin_workspace(path, check, repin)?;
    if !report.mismatches.is_empty() {
        let mut msg = String::new();
        for mm in &report.mismatches {
            let actual = mm.actual.to_hex();
            match mm.expected {
                Some(exp) => {
                    let _ = writeln!(
                        msg,
                        "pin mismatch ({} `{}`): expected {}, actual {actual}",
                        mm.kind,
                        mm.key,
                        exp.to_hex()
                    );
                }
                None => {
                    let _ = writeln!(
                        msg,
                        "missing pin ({} `{}`): actual {actual}",
                        mm.kind, mm.key
                    );
                }
            }
        }
        bail!("{}", msg.trim_end());
    }
    if check {
        return Ok(format!(
            "verified {} pin(s) in {}",
            report.entries.len(),
            report.pins_path.display()
        ));
    }
    Ok(format!(
        "pinned {} entry(s) in {} (updated {} source file(s), lockfile_changed={})",
        report.entries.len(),
        report.pins_path.display(),
        report.updated_files.len(),
        report.pins_file_changed
    ))
}

/// Runs `zedc check <file> [--format ...] [--verify-pins]` with automatic
/// multi-unit discovery, capability grant checking, and `@hash` pin verification.
pub(crate) fn cmd_check_pkg(file: &Path, format: DiagFormat, verify_pins: bool) -> Result<String> {
    let cfg = PackageConfig {
        verify_pins,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(file, cfg)?;
    let rendered = ws.render_diagnostics(format);
    if ws.has_errors() {
        bail!("{rendered}");
    }
    if format == DiagFormat::Json {
        return Ok(rendered);
    }
    let max_exec = ws
        .compiled
        .as_ref()
        .map_or(0, |u| u.metrics().max_check_executions);
    let summary = if ws.unit_count() > 1 {
        format!(
            "checked {} ({} units, 0 errors, max_check_executions={max_exec})",
            file.display(),
            ws.unit_count()
        )
    } else {
        format!(
            "checked {} (0 errors, max_check_executions={max_exec})",
            file.display()
        )
    };
    if rendered.is_empty() {
        Ok(summary)
    } else {
        Ok(format!("{}\n{summary}", rendered.trim_end_matches('\n')))
    }
}

/// Runs `zedc run <file> ... [--verify-pins]` with multi-unit linking support.
pub(crate) fn cmd_run_pkg(args: &RunArgs<'_>, verify_pins: bool) -> Result<String> {
    let cfg = PackageConfig {
        verify_pins,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(args.file, cfg)?;
    let unit = ws.require_compiled()?;
    let caps = default_cli_caps();
    let run_cfg = RunConfig {
        stack_limit: args.stack_limit,
        port_caps: caps.clone(),
        opt_level: args.opt,
        enable_proof_opts: args.enable_proof_opts,
        use_residual: true,
    };
    let out = if let Some(log_path) = args.replay_record {
        let (out, log) = run_jit_recorded(unit, &run_cfg, StdPortHost::new(caps))?;
        write_bytes(log_path, &log.encode())?;
        out
    } else {
        run_jit(unit, &run_cfg, Some(Box::new(StdPortHost::new(caps))))?
    };
    Ok(out.surface)
}

/// Runs `zedc build <file> -o <out> ... [--verify-pins]` with multi-unit linking support.
pub(crate) fn cmd_build_pkg(args: &BuildArgs<'_>, verify_pins: bool) -> Result<String> {
    let cfg = PackageConfig {
        verify_pins,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(args.file, cfg)?;
    let unit = ws.require_compiled()?;
    let mut bcfg = BuildConfig::new(args.output);
    bcfg.strip = args.strip;
    bcfg.emit_dwarf = args.emit_dwarf;
    bcfg.opt_level = args.opt;
    bcfg.stack_limit = args.stack_limit;
    bcfg.port_caps = default_cli_caps();
    bcfg.output_mode = args.output_mode;
    let built = build_aot(unit, &bcfg)?;
    Ok(format!(
        "built {} ({} bytes, stripped={}, dwarf_lines={})",
        built.binary.path.display(),
        built.binary.size_bytes,
        built.binary.stripped,
        built.debug_summary.line_rows,
    ))
}
