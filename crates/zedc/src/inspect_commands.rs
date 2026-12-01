//! Artifact introspection, target capability matrix, and offline diagnostic
//! catalog subcommands for `zedc` (`mem`, `size`, `targets`, `explain`).

use std::path::PathBuf;

use anyhow::{Result, bail};
use clap::Args;
use zed_driver::{
    explain_rule, mem_report_source, render_mem_report, render_size_report, render_target_blocker,
    render_targets_report, size_path, validate_target_request,
};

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
    /// Optional backend slug paired with `--check` (e.g. `cranelift`, `mlir-llvm`, `wami`).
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

pub(crate) fn cmd_mem(args: MemArgs) -> Result<String> {
    let (name, source) = read_source(&args.file)?;
    let report = mem_report_source(&name, &source)?;
    Ok(render_mem_report(&report, args.json))
}

pub(crate) fn cmd_size(args: SizeArgs) -> Result<String> {
    let report = size_path(&args.target)?;
    Ok(render_size_report(&report, args.json))
}

pub(crate) fn cmd_targets(args: TargetsArgs) -> Result<String> {
    if let Some(target) = args.check {
        match validate_target_request(&target, args.backend.as_deref()) {
            Ok(spec) => {
                if args.json {
                    return Ok(format!(
                        "{{\"schema\":\"zedc.target_check.v1\",\"ready\":true,\"target\":\"{}\",\"atom\":\"{}\",\"backend\":\"{}\",\"lifecycle\":\"{}\"}}",
                        spec.id, spec.atom, spec.default_backend, spec.lifecycle
                    ));
                }
                return Ok(format!(
                    "target {} ({}) ready on backend {} (lifecycle={})",
                    spec.id, spec.atom, spec.default_backend, spec.lifecycle
                ));
            }
            Err(blocker) => {
                bail!("{}", render_target_blocker(&blocker, args.json));
            }
        }
    }
    Ok(render_targets_report(args.json))
}

pub(crate) fn cmd_explain(args: ExplainArgs) -> Result<String> {
    Ok(explain_rule(&args.rule_id, args.json)?)
}
