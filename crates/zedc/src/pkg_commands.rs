//! Multi-unit `check`/`run`/`build` and `pin` subcommand handlers for `zedc` (`R2-03`).

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::Path;

use anyhow::{Result, bail};
use zed_driver::{
    BuildConfig, DiagFormat, OptLevel, PackageConfig, RemarkFilter, RepairSafety, RunConfig,
    StdPortHost, SyntaxMode, build_aot, build_aot_with_cpu_tiers, compile_workspace_file,
    fix_plan_workspace, parse_cpu_tiers_flag, parse_max_safety, pin_workspace,
    render_target_blocker, render_unit_opt_remarks, render_workspace_diagnostics_with_remarks,
    run_jit_recorded, run_jit_with_cli_args, validate_target_request,
};

use crate::commands::{BuildArgs, CliExitCode, RunArgs, default_cli_caps, write_bytes};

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
    pub(crate) opt: OptLevel,
    pub(crate) remarks: Option<&'a str>,
    pub(crate) deny_warnings: bool,
    pub(crate) syntax_mode: SyntaxMode,
}

/// Runs `zedc check <file> [--format ...] [--json] [--fix-plan [--max-safety <tier>]] [--verify-pins] [--remarks <filter>] [--deny-warnings]`
/// with automatic multi-unit discovery, capability grant checking, and `@hash` pin verification.
pub(crate) fn cmd_check_pkg(opts: &CheckOpts<'_>) -> Result<String> {
    let remark_filter = RemarkFilter::parse(opts.remarks.unwrap_or("none"))?;
    let cfg = PackageConfig {
        verify_pins: opts.verify_pins,
        syntax_mode: opts.syntax_mode,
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
    let rendered = render_workspace_diagnostics_with_remarks(
        &ws,
        effective_fmt,
        opts.opt,
        true,
        remark_filter,
    )?;
    if ws.has_errors() || (opts.deny_warnings && ws.diagnostics.warning_count() > 0) {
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

/// Runs `zedc run <file> ... [--verify-pins] [--remarks <filter>] [--deny-warnings]` with multi-unit linking support.
pub(crate) fn cmd_run_pkg(args: &RunArgs<'_>, verify_pins: bool) -> Result<String> {
    let remark_filter = RemarkFilter::parse(args.remarks.unwrap_or("none"))?;
    let cfg = PackageConfig {
        verify_pins,
        syntax_mode: args.syntax_mode,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(args.file, cfg)?;
    if args.deny_warnings && ws.diagnostics.warning_count() > 0 {
        bail!("{}", ws.render_diagnostics(DiagFormat::Plain));
    }
    let unit = ws.require_compiled()?;
    if remark_filter.is_enabled() {
        let remarks = render_unit_opt_remarks(
            unit,
            DiagFormat::Plain,
            args.opt,
            args.enable_proof_opts,
            remark_filter,
        )?;
        if !remarks.is_empty() {
            eprint!("{remarks}");
        }
    }
    let caps = default_cli_caps();
    let run_cfg = RunConfig {
        stack_limit: args.stack_limit,
        port_caps: caps.clone(),
        opt_level: args.opt,
        enable_proof_opts: args.enable_proof_opts,
        use_residual: true,
    };
    if let Some(log_path) = args.replay_record {
        let (out, log) = run_jit_recorded(unit, &run_cfg, StdPortHost::new(caps))?;
        write_bytes(log_path, &log.encode())?;
        return Ok(out.surface);
    }
    let arg0 = args.file.to_string_lossy().into_owned();
    let mut cli_refs: Vec<&str> = Vec::with_capacity(1 + args.cli_args.len());
    cli_refs.push(&arg0);
    for a in args.cli_args {
        cli_refs.push(a.as_str());
    }
    let out = run_jit_with_cli_args(
        unit,
        &run_cfg,
        &cli_refs,
        Some(Box::new(StdPortHost::new(caps))),
    )?;
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    if out.cli_entry && out.exit_code != 0 {
        return Err(CliExitCode((out.exit_code & 0xff) as u8).into());
    }
    if out.suppress_return_print {
        Ok(String::new())
    } else {
        Ok(out.run.surface)
    }
}

/// Runs `zedc build <file> -o <out> ... [--target ...] [--backend ...] [--verify-pins] [--remarks <filter>] [--deny-warnings]`.
pub(crate) fn cmd_build_pkg(
    args: &BuildArgs<'_>,
    verify_pins: bool,
    target: Option<&str>,
    backend: Option<&str>,
    json: bool,
) -> Result<String> {
    let remark_filter = RemarkFilter::parse(args.remarks.unwrap_or("none"))?;
    if target.is_some() || backend.is_some() {
        let req_target = target.unwrap_or("cpu");
        if let Err(blocker) = validate_target_request(req_target, backend) {
            bail!("{}", render_target_blocker(&blocker, json));
        }
    }
    let cfg = PackageConfig {
        verify_pins,
        syntax_mode: args.syntax_mode,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(args.file, cfg)?;
    if ws.has_errors() && json {
        bail!("{}", ws.render_diagnostics(DiagFormat::Json));
    }
    if args.deny_warnings && ws.diagnostics.warning_count() > 0 {
        let fmt = if json {
            DiagFormat::Json
        } else {
            DiagFormat::Plain
        };
        bail!("{}", ws.render_diagnostics(fmt));
    }
    let unit = ws.require_compiled()?;
    let remarks = if remark_filter.is_enabled() {
        render_unit_opt_remarks(unit, DiagFormat::Plain, args.opt, true, remark_filter)?
    } else {
        String::new()
    };
    let mut bcfg = BuildConfig::new(args.output);
    bcfg.strip = args.strip;
    bcfg.emit_dwarf = args.emit_dwarf;
    bcfg.opt_level = args.opt;
    bcfg.stack_limit = args.stack_limit;
    bcfg.port_caps = default_cli_caps();
    bcfg.output_mode = args.output_mode;
    let built = if let Some(tier_spec) = args.cpu_tiers {
        let tiers = parse_cpu_tiers_flag(tier_spec)?;
        let (fname, src) = crate::commands::read_source(args.file)?;
        build_aot_with_cpu_tiers(&fname, &src, &tiers, &bcfg)?.0
    } else {
        build_aot(unit, &bcfg)?
    };
    let summary = format!(
        "built {} ({} bytes, stripped={}, dwarf_lines={})",
        built.binary.path.display(),
        built.binary.size_bytes,
        built.binary.stripped,
        built.debug_summary.line_rows,
    );
    if remarks.is_empty() {
        Ok(summary)
    } else {
        Ok(format!("{}\n{summary}", remarks.trim_end_matches('\n')))
    }
}
