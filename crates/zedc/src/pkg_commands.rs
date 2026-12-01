//! Multi-unit `check`/`run`/`build` and `pin` subcommand handlers for `zedc` (`R2-03`).

use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Result, bail};
use zed_driver::{
    BuildConfig, DiagFormat, PackageConfig, RepairSafety, RunConfig, StdPortHost, build_aot,
    compile_workspace_file, fix_plan_workspace, parse_max_safety, pin_workspace,
    render_target_blocker, run_jit, run_jit_recorded, validate_target_request,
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

/// Options for `zedc check`.
pub(crate) struct CheckOpts<'a> {
    pub(crate) file: &'a Path,
    pub(crate) format: DiagFormat,
    pub(crate) verify_pins: bool,
    pub(crate) fix_plan: bool,
    pub(crate) max_safety: Option<&'a str>,
    pub(crate) json: bool,
}

/// Runs `zedc check <file> [--format ...] [--json] [--fix-plan [--max-safety <tier>]] [--verify-pins]`
/// with automatic multi-unit discovery, capability grant checking, and `@hash` pin verification.
pub(crate) fn cmd_check_pkg(opts: &CheckOpts<'_>) -> Result<String> {
    let cfg = PackageConfig {
        verify_pins: opts.verify_pins,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(opts.file, cfg)?;
    let effective_fmt = if opts.json {
        DiagFormat::Json
    } else {
        opts.format
    };
    if opts.fix_plan {
        let ceiling = match opts.max_safety {
            Some(raw) => parse_max_safety(raw)?,
            None => RepairSafety::ProofWaiver,
        };
        let report = fix_plan_workspace(&ws, ceiling, effective_fmt == DiagFormat::Json);
        return Ok(report.rendered);
    }
    let rendered = ws.render_diagnostics(effective_fmt);
    if ws.has_errors() {
        bail!("{rendered}");
    }
    if effective_fmt == DiagFormat::Json {
        return Ok(rendered);
    }
    let max_exec = ws
        .compiled
        .as_ref()
        .map_or(0, |u| u.metrics().max_check_executions);
    let summary = if ws.unit_count() > 1 {
        format!(
            "checked {} ({} units, 0 errors, max_check_executions={max_exec})",
            opts.file.display(),
            ws.unit_count()
        )
    } else {
        format!(
            "checked {} (0 errors, max_check_executions={max_exec})",
            opts.file.display()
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

/// Runs `zedc build <file> -o <out> ... [--target ...] [--backend ...] [--verify-pins]`.
pub(crate) fn cmd_build_pkg(
    args: &BuildArgs<'_>,
    verify_pins: bool,
    target: Option<&str>,
    backend: Option<&str>,
    json: bool,
) -> Result<String> {
    if target.is_some() || backend.is_some() {
        let req_target = target.unwrap_or("cpu");
        if let Err(blocker) = validate_target_request(req_target, backend) {
            bail!("{}", render_target_blocker(&blocker, json));
        }
    }
    let cfg = PackageConfig {
        verify_pins,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(args.file, cfg)?;
    if ws.has_errors() && json {
        bail!("{}", ws.render_diagnostics(DiagFormat::Json));
    }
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
