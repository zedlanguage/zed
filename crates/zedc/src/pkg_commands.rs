//! Multi-unit `check`/`run`/`build` and `pin` subcommand handlers for `zedc` (`R2-03`, `R9-04c`).
#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context, Result, bail};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MiddleEndLevel, NanOriginConfig,
    OptLevel, OracleConfig, PackageConfig, RemarkFilter, RepairSafety, RuntimePolicy, SyntaxMode,
    build_aot, compile_source_with_cpu_tiers_with_mode, compile_workspace_file, default_cli_caps,
    entry_arity, fix_plan_workspace, format_word_surface, inspect_nan_origin_unit, kernel_to_word,
    parse_cpu_tiers_flag, parse_max_safety, pin_workspace, render_target_blocker,
    render_unit_opt_remarks, render_workspace_diagnostics_with_remarks, validate_target_request,
    verify_cli_differential_with_mode, verify_differential_with_mode,
};
use zed_rt::RtContext;
use zed_zir::CpuTierSpec;

use crate::commands::{BuildArgs, RunArgs, read_source};
use crate::port_cli::{resolve_build_policy, resolve_run_policy, run_with_port_mode};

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
    pub(crate) middle_end: MiddleEndLevel,
    pub(crate) remarks: Option<&'a str>,
    pub(crate) deny_warnings: bool,
    pub(crate) syntax_mode: SyntaxMode,
    pub(crate) incremental: bool,
}

/// Runs `zedc check <file> ...` with multi-unit discovery, grant checking, and pin verification.
pub(crate) fn cmd_check_pkg(opts: &CheckOpts<'_>) -> Result<String> {
    let remark_filter = RemarkFilter::parse(opts.remarks.unwrap_or("none"))?;
    let cfg = PackageConfig {
        verify_pins: opts.verify_pins,
        syntax_mode: opts.syntax_mode,
        middle_end: opts.middle_end,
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
    let mut rendered = render_workspace_diagnostics_with_remarks(
        &ws,
        effective_fmt,
        opts.opt,
        true,
        remark_filter,
    )?;
    if effective_fmt != DiagFormat::Json
        && let Some(unit) = ws.compiled.as_ref()
    {
        rendered.push_str(&middle_end_line(unit, remark_filter));
    }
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
    let summary = if opts.incremental {
        let inc = crate::incremental_cmd::run_incremental_check(opts.file, cfg, &ws)?;
        format!("{summary} [{inc}]")
    } else {
        summary
    };
    if rendered.is_empty() {
        Ok(summary)
    } else {
        Ok(format!("{}\n{summary}", rendered.trim_end_matches('\n')))
    }
}

/// Runs `zedc run <file> ...` including `--interp`, `--diff-interp`, and `--debug-nan-origin`.
pub(crate) fn cmd_run_pkg(args: &RunArgs<'_>, verify_pins: bool) -> Result<String> {
    let remark_filter = RemarkFilter::parse(args.remarks.unwrap_or("none"))?;
    let (mut ws, source) = run_workspace(args, verify_pins)?;
    if args.deny_warnings && ws.diagnostics.warning_count() > 0 {
        bail!("{}", ws.render_diagnostics(DiagFormat::Plain));
    }
    if args.interp {
        if ws.has_errors() {
            bail!("{}", ws.render_diagnostics(DiagFormat::Plain));
        }
        let unit = ws.compiled.as_mut().context("missing compiled entry")?;
        return run_interp_mode(args, unit);
    }
    let policy = resolve_run_policy(&ws, args.stack_limit, &args.port);
    let unit = ws.require_compiled()?;
    if args.diff_interp {
        return run_diff_interp_mode(args, unit, &source, &policy);
    }
    if remark_filter.is_enabled() {
        let remarks = render_unit_opt_remarks(
            unit,
            DiagFormat::Plain,
            args.opt,
            args.enable_proof_opts,
            remark_filter,
        )?;
        eprint!("{remarks}{}", middle_end_line(unit, remark_filter));
    }
    run_with_port_mode(unit, args, &policy, |surf| {
        report_nan_origin(args.file, unit, surf);
    })
}

fn run_workspace(
    args: &RunArgs<'_>,
    verify_pins: bool,
) -> Result<(zed_driver::CompiledWorkspace, String)> {
    let cfg = PackageConfig {
        verify_pins,
        syntax_mode: args.syntax_mode,
        middle_end: args.middle_end,
        ..PackageConfig::default()
    };
    let (_label, mut source) = read_source(args.file)?;
    let has_shebang = source.starts_with("#!");
    if has_shebang {
        source.replace_range(..2, "//");
    }
    let ws = compile_workspace_file(args.file, cfg)?;
    if has_shebang
        && verify_pins
        && ws
            .workspace
            .as_ref()
            .and_then(|w| w.manifest.as_ref())
            .is_none()
    {
        anyhow::bail!("pin verification requires a package entry");
    }
    Ok((ws, source))
}

fn run_interp_mode(args: &RunArgs<'_>, unit: &mut zed_driver::CompiledUnit) -> Result<String> {
    let val = unit
        .staged
        .elaborated
        .as_ref()
        .context("missing kernel oracle")?
        .kernel
        .eval_entry(&mut unit.interner)?
        .context("missing entry function")?;
    let mut rt = RtContext::new(args.stack_limit);
    let word = kernel_to_word(&mut rt, &val)?;
    let wref = word.as_ref(&rt.heap)?;
    let surface = format_word_surface(&rt, wref, &unit.interner);
    let _ = rt.heap.release(word);
    if args.debug_nan_origin {
        report_nan_origin(args.file, unit, &surface);
    }
    Ok(surface)
}

fn run_diff_interp_mode(
    args: &RunArgs<'_>,
    unit: &zed_driver::CompiledUnit,
    source: &str,
    policy: &RuntimePolicy,
) -> Result<String> {
    let ocfg = OracleConfig {
        stack_limit: policy
            .main_limits
            .max_stack_depth
            .unwrap_or(args.stack_limit),
        opt_level: args.opt,
        enable_proof_opts: args.enable_proof_opts,
        strip_aot: true,
        port_caps: policy.port_caps.clone(),
        main_limits: policy.main_limits,
        ..OracleConfig::default()
    };
    if entry_arity(unit, true) == Some(1) {
        let arg0 = args.file.to_string_lossy().into_owned();
        let mut refs: Vec<&str> = Vec::with_capacity(1 + args.cli_args.len());
        refs.push(&arg0);
        for a in args.cli_args {
            refs.push(a.as_str());
        }
        let rep = verify_cli_differential_with_mode(
            "zedc_diff_interp_cli",
            source,
            &refs,
            &ocfg,
            args.syntax_mode,
        )?;
        return Ok(format!(
            "diff-interp OK (4-way parity verified: exit={}, aot_bytes={})",
            rep.exit_code, rep.aot_size_bytes
        ));
    }
    let rep = verify_differential_with_mode("zedc_diff_interp", source, &ocfg, args.syntax_mode)?;
    if args.debug_nan_origin {
        report_nan_origin(args.file, unit, &rep.kernel_canonical);
    }
    Ok(format!(
        "diff-interp OK: {} (4-way parity verified, aot_bytes={})",
        rep.kernel_canonical, rep.aot_size_bytes
    ))
}

pub(crate) fn report_nan_origin(file: &Path, unit: &CompiledUnit, value: &str) {
    let label = file.display().to_string();
    if let Ok(rep) = inspect_nan_origin_unit(unit, NanOriginConfig::enabled()) {
        eprintln!("{}", rep.render_plain(&label));
        return;
    }
    if value.contains("NaN") {
        eprintln!("nan-origin[debug]: detected NaN in `{label}` (value={value})");
    } else {
        eprintln!("nan-origin[debug]: clean finite result in `{label}` (0 NaN stages)");
    }
}

/// Runs `zedc build <file> -o <out> ...` including `--c-library`, `--debug`, `--debug-info`, `--strict`.
pub(crate) fn cmd_build_pkg(
    args: &BuildArgs<'_>,
    verify_pins: bool,
    target: Option<&str>,
    backend: Option<&str>,
    json: bool,
) -> Result<String> {
    let remark_filter = RemarkFilter::parse(args.remarks.unwrap_or("none"))?;
    if args.debug_info && args.no_dwarf_explicit {
        bail!("conflicting flags: `--debug-info` cannot be combined with `--no-dwarf`");
    }
    let eff_target = resolve_build_target(args.c_library, target)?;
    if eff_target.is_some() || backend.is_some() {
        let req_target = eff_target.unwrap_or("cpu");
        if let Err(blocker) = validate_target_request(req_target, backend) {
            bail!("{}", render_target_blocker(&blocker, json));
        }
    }
    if args.output.as_os_str().is_empty() {
        bail!("missing required `-o <output>` path");
    }
    if args.cpu_tiers.is_some() && eff_target == Some("c-library") {
        bail!("conflicting flags: `--cpu-tiers` cannot be combined with `--c-library`");
    }
    let cpu_tiers = args.cpu_tiers.map(parse_cpu_tiers_flag).transpose()?;
    let mut bcfg = make_build_config(args);
    let deny_warns = args.deny_warnings || args.strict;
    let diag_fmt = if json {
        DiagFormat::Json
    } else {
        DiagFormat::Plain
    };
    let ws = load_build_workspace(
        args,
        verify_pins,
        cpu_tiers.is_some(),
        deny_warns,
        diag_fmt,
        json,
    )?;
    let policy = resolve_build_policy(&ws, args.stack_limit);
    bcfg.port_caps = policy.port_caps;
    bcfg.main_limits = policy.main_limits;
    bcfg.stack_limit = policy
        .main_limits
        .max_stack_depth
        .unwrap_or(args.stack_limit);
    let unit = ws.require_compiled()?;
    let (built, remarks) = if let Some(tiers) = cpu_tiers.as_deref() {
        build_cpu_tiers_pkg(args, &ws, tiers, &bcfg, remark_filter, deny_warns, diag_fmt)?
    } else {
        let remarks = build_remarks(unit, bcfg.opt_level, bcfg.enable_proof_opts, remark_filter)?;
        if eff_target == Some("c-library") {
            let out = crate::abi_and_proof::cmd_build_c_library(unit, args, json)?;
            return if remarks.is_empty() || json {
                Ok(out)
            } else {
                Ok(format!("{}\n{out}", remarks.trim_end_matches('\n')))
            };
        }
        (build_aot(unit, &bcfg)?, remarks)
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

fn load_build_workspace(
    args: &BuildArgs<'_>,
    verify_pins: bool,
    has_cpu_tiers: bool,
    deny_warns: bool,
    diag_fmt: DiagFormat,
    json: bool,
) -> Result<zed_driver::CompiledWorkspace> {
    let cfg = PackageConfig {
        verify_pins,
        syntax_mode: args.syntax_mode,
        middle_end: if has_cpu_tiers {
            MiddleEndLevel::Off
        } else {
            args.middle_end
        },
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(args.file, cfg)?;
    if ws.has_errors() && json {
        bail!("{}", ws.render_diagnostics(DiagFormat::Json));
    }
    if deny_warns && ws.diagnostics.warning_count() > 0 {
        bail!("{}", ws.render_diagnostics(diag_fmt));
    }
    Ok(ws)
}

fn make_build_config(args: &BuildArgs<'_>) -> BuildConfig {
    let mut bcfg = BuildConfig::new(args.output);
    bcfg.strip = if args.debug { false } else { args.strip };
    bcfg.emit_dwarf = args.debug || args.debug_info || args.emit_dwarf;
    bcfg.opt_level = if args.debug { OptLevel::Fast } else { args.opt };
    bcfg.enable_proof_opts = !args.debug && args.enable_proof_opts;
    bcfg.stack_limit = args.stack_limit;
    bcfg.port_caps = default_cli_caps();
    bcfg.output_mode = args.output_mode;
    bcfg.target = args.target;
    bcfg
}

fn build_cpu_tiers_pkg(
    args: &BuildArgs<'_>,
    ws: &zed_driver::CompiledWorkspace,
    tiers: &[CpuTierSpec],
    bcfg: &BuildConfig,
    remark_filter: RemarkFilter,
    deny_warns: bool,
    diag_fmt: DiagFormat,
) -> Result<(zed_driver::BuildOutput, String)> {
    let fname = args.file.display().to_string();
    let fallback;
    let src = match ws.linked_source.as_deref() {
        Some(linked) => linked,
        None => {
            let (_lbl, raw) = read_source(args.file)?;
            fallback = raw;
            &fallback
        }
    };
    let (eff_mode, use_prelude) = match ws.workspace.as_ref() {
        Some(loaded) => (
            loaded.syntax_mode,
            loaded
                .manifest
                .as_ref()
                .and_then(|m| m.prelude.as_ref())
                .is_none(),
        ),
        None => (args.syntax_mode, true),
    };
    let mut ccfg = CompileConfig::at(args.middle_end);
    ccfg.use_prelude = use_prelude;
    let compiled = compile_source_with_cpu_tiers_with_mode(&fname, src, tiers, ccfg, eff_mode)?;
    if compiled.unit.has_errors() || (deny_warns && compiled.unit.diagnostics.warning_count() > 0) {
        bail!("{}", compiled.unit.render_diagnostics(diag_fmt));
    }
    let remarks = build_remarks(
        &compiled.unit,
        bcfg.opt_level,
        bcfg.enable_proof_opts,
        remark_filter,
    )?;
    Ok((build_aot(&compiled.unit, bcfg)?, remarks))
}

/// Renders the optimization remarks and the middle-end line that `zedc build --remarks` prints.
fn build_remarks(
    unit: &CompiledUnit,
    opt: OptLevel,
    enable_proof_opts: bool,
    filter: RemarkFilter,
) -> Result<String> {
    if !filter.is_enabled() {
        return Ok(String::new());
    }
    let rendered =
        render_unit_opt_remarks(unit, DiagFormat::Plain, opt, enable_proof_opts, filter)?;
    Ok(format!("{rendered}{}", middle_end_line(unit, filter)))
}

/// Renders the middle-end counter line shown with `--remarks=all|opt`.
fn middle_end_line(unit: &CompiledUnit, filter: RemarkFilter) -> String {
    match (filter, unit.middle_end) {
        (RemarkFilter::All | RemarkFilter::Opt | RemarkFilter::Reactive, Some(report)) => {
            format!("{report}\n")
        }
        _ => String::new(),
    }
}

fn resolve_build_target(c_library: bool, target: Option<&str>) -> Result<Option<&str>> {
    if !c_library {
        return Ok(target);
    }
    if let Some(t) = target
        && t != "c-library"
    {
        bail!("conflicting flags: `--c-library` cannot be combined with `--target {t}`");
    }
    Ok(Some("c-library"))
}

#[cfg(test)]
#[path = "pkg_commands_cov_tests.rs"]
mod cov_tests;
