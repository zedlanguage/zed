//! Artifact introspection, codegen inspection, target capability matrix, and
//! offline diagnostic catalog subcommands for `zedc` (`mem`, `size`, `targets`,
//! `explain`, `inspect`).

use std::path::PathBuf;

use anyhow::{Result, bail};
use clap::Args;
use zed_driver::{
    EmitKind, InspectConfig, SyntaxMode, explain_rule, find_backend_spec, inspect_compiled_file,
    inspect_file_with_cpu_tiers, mem_report_file, parse_cpu_tiers_flag,
    parse_explicit_release_triple, query_relevant_laws, render_inspect_report, render_mem_report,
    render_relevant_laws, render_size_report, render_target_blocker, render_targets_report,
    size_path, validate_release_triple_request, validate_target_request,
};

use crate::CliOptLevel;
use crate::commands::read_source;

/// CLI arguments for `zedc mem`.
#[derive(Debug, Args)]
pub(crate) struct MemArgs {
    /// Path to the canonical `.zed` file.
    pub(crate) file: PathBuf,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

/// CLI arguments for `zedc size`.
#[derive(Debug, Args)]
pub(crate) struct SizeArgs {
    /// Path to either a canonical `.zed` file or a compiled ELF binary/object.
    pub(crate) target: PathBuf,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

/// CLI arguments for `zedc targets`.
#[derive(Debug, Args)]
pub(crate) struct TargetsArgs {
    /// Optional target slug to check readiness against (fails with `TargetBlocker` if blocked).
    #[arg(long)]
    pub(crate) check: Option<String>,
    /// Optional backend slug paired with `--check` (e.g. `cranelift`, `pure-zed`, `mlir-llvm`, `wami`).
    #[arg(long)]
    pub(crate) backend: Option<String>,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

/// CLI arguments for `zedc explain`.
#[derive(Debug, Args)]
pub(crate) struct ExplainArgs {
    /// Permanent diagnostic rule identifier (e.g. `E_TYPE_MISMATCH`, `E_UNHANDLED_FAILURE`, or `list`).
    pub(crate) rule_id: String,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

/// CLI arguments for `zedc inspect` (`A3`: per-function lowered CLIF and native `vcode`).
#[derive(Debug, Args)]
pub(crate) struct InspectArgs {
    /// Output tier (`clif` or `vcode`).
    #[arg(long, default_value = "vcode")]
    pub(crate) emit: String,
    /// Path to the `.zed` entry source file.
    pub(crate) file: PathBuf,
    /// Optional top-level function name to inspect (defaults to all top-level functions).
    #[arg(long = "fn")]
    pub(crate) func: Option<String>,
    /// Cranelift optimization level (`fast` or `speed`).
    #[arg(long, value_enum, default_value_t = CliOptLevel::Speed)]
    pub(crate) opt: CliOptLevel,
    /// Disable proof-driven lowering optimizations.
    #[arg(long)]
    pub(crate) no_proof_opts: bool,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
    /// Optional comma-separated CPU tiers (`baseline,v3`, `baseline,v3+,v4+`, `multi`).
    #[arg(long)]
    pub(crate) cpu_tiers: Option<String>,
    /// Return algebraic, refinement, and security laws active on a named declaration or expression.
    #[arg(long = "relevant-laws", alias = "relevant_laws", value_name = "TARGET")]
    pub(crate) relevant_laws: Option<String>,
}

pub(crate) fn cmd_mem(args: MemArgs) -> Result<String> {
    let report = mem_report_file(&args.file)?;
    Ok(render_mem_report(&report, args.json))
}

pub(crate) fn cmd_size(args: SizeArgs) -> Result<String> {
    let report = size_path(&args.target)?;
    Ok(render_size_report(&report, args.json))
}

pub(crate) fn cmd_targets(args: TargetsArgs) -> Result<String> {
    if let Some(target) = args.check {
        if let Some(triple) = parse_explicit_release_triple(&target) {
            return check_release_triple(triple, args.backend.as_deref(), args.json);
        }
        match validate_target_request(&target, args.backend.as_deref()) {
            Ok(spec) => {
                let active_backend = args
                    .backend
                    .as_deref()
                    .and_then(find_backend_spec)
                    .map_or(spec.default_backend, |b| b.id);
                if args.json {
                    return Ok(format!(
                        "{{\"schema\":\"zedc.target_check.v1\",\"ready\":true,\"target\":\"{}\",\"atom\":\"{}\",\"backend\":\"{}\",\"lifecycle\":\"{}\"}}",
                        spec.id, spec.atom, active_backend, spec.lifecycle
                    ));
                }
                return Ok(format!(
                    "target {} ({}) ready on backend {} (lifecycle={})",
                    spec.id, spec.atom, active_backend, spec.lifecycle
                ));
            }
            Err(blocker) => {
                bail!("{}", render_target_blocker(&blocker, args.json));
            }
        }
    }
    Ok(render_targets_report(args.json))
}

fn check_release_triple(
    triple: zed_driver::ReleaseTargetTriple,
    backend: Option<&str>,
    json: bool,
) -> Result<String> {
    let spec = validate_release_triple_request(triple, backend)
        .map_err(|blocker| anyhow::anyhow!("{}", render_target_blocker(&blocker, json)))?;
    if json {
        return Ok(format!(
            "{{\"schema\":\"zedc.target_check.v1\",\"ready\":true,\"target\":\"{}\",\"target_triple\":\"{}\",\"arch\":\"{}\",\"os\":\"{}\",\"format\":\"{}\",\"abi_profile\":\"{}\",\"backend\":\"pure-zed\",\"lifecycle\":\"release\",\"zero_external_sdk\":true}}",
            spec.slug, spec.slug, spec.arch, spec.os, spec.bin_format, spec.abi_profile
        ));
    }
    Ok(format!(
        "target {} ready on backend pure-zed (format={}, lifecycle=release, zero_external_sdk=true)",
        spec.slug, spec.bin_format
    ))
}

pub(crate) fn cmd_explain(args: ExplainArgs) -> Result<String> {
    Ok(explain_rule(&args.rule_id, args.json)?)
}

pub(crate) fn cmd_inspect(args: InspectArgs) -> Result<String> {
    if let Some(target) = args.relevant_laws {
        let (name, source) = read_source(&args.file)?;
        let rep = query_relevant_laws(&name, &source, &target, SyntaxMode::DotAssign)?;
        return Ok(render_relevant_laws(&rep, args.json));
    }
    let emit = EmitKind::parse(&args.emit)?;
    let cfg = InspectConfig {
        opt_level: args.opt.into(),
        enable_proof_opts: !args.no_proof_opts,
        emit,
    };
    let items = if let Some(tier_spec) = args.cpu_tiers.as_deref() {
        let tiers = parse_cpu_tiers_flag(tier_spec)?;
        inspect_file_with_cpu_tiers(&args.file, &tiers, args.func.as_deref(), &cfg)?
    } else {
        inspect_compiled_file(&args.file, args.func.as_deref(), &cfg)?
    };
    Ok(render_inspect_report(&items, emit, args.json))
}
