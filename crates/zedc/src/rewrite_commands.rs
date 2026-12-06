//! Proof-backed structural rewrite subcommand (`zedc rewrite --verify-equiv`)
//! (`R7-01/mix-eval`, `design/06-01`).
//!
//! Supports both structural `$A..$Z` metavariable AST rewrites
//! (`zedc rewrite '$A + 0' --to '$A' file.zed --verify-equiv`) and explicit
//! file-to-file semantic verification (`zedc rewrite file.zed --after-file new.zed --verify-equiv`).
//! Runs in dry-run mode by default; `--apply` atomically updates disk ONLY after
//! equivalence verification succeeds.

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Result, bail};
use clap::Args;
use zed_driver::{JsonWriter, atomic_write_file};
use zed_intern::Interner;
use zed_stage::{
    DEFAULT_MEM_LIMIT_BYTES, DEFAULT_WORK_LIMIT, EquivConfig, EquivStatus, EquivalenceCert,
    EquivalenceMismatch, StageLimits, apply_structural_rewrite, verify_source_rewrite_equivalence,
};

use crate::commands::read_source;

/// CLI arguments for `zedc rewrite` (`design/06-01`).
#[derive(Debug, Args)]
pub(crate) struct RewriteArgs {
    /// Structural AST pattern with `$A..$Z` metavariables (or target `.zed` file when `--after-file` is used without a second positional argument).
    #[arg(value_name = "PATTERN_OR_FILE")]
    pub(crate) target: String,
    /// Target `.zed` source file (required when using `<pattern> --to <template>`).
    #[arg(value_name = "FILE")]
    pub(crate) file: Option<PathBuf>,
    /// Replacement AST template with `$A..$Z` metavariables.
    #[arg(long)]
    pub(crate) to: Option<String>,
    /// Candidate rewritten `.zed` file to verify against the target file.
    #[arg(long)]
    pub(crate) after_file: Option<PathBuf>,
    /// Optional top-level declaration/function name restricting rewrite and equivalence proof scope.
    #[arg(long)]
    pub(crate) scope: Option<String>,
    /// Certify semantic equivalence via direct partial evaluation (`mix`) and single-semantic kernel verification.
    #[arg(long)]
    pub(crate) verify_equiv: bool,
    /// Atomically write the rewritten source to disk (dry-run by default; gated on `--verify-equiv` when enabled).
    #[arg(long)]
    pub(crate) apply: bool,
    /// Explicit partial-evaluation work bound `W`.
    #[arg(long, default_value_t = DEFAULT_WORK_LIMIT)]
    pub(crate) work_limit: u64,
    /// Explicit partial-evaluation memory bound `M` in bytes.
    #[arg(long, default_value_t = DEFAULT_MEM_LIMIT_BYTES)]
    pub(crate) mem_limit: usize,
    /// Emit deterministic `zedc.rewrite.v1` JSON instead of plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

pub(crate) fn cmd_rewrite(args: RewriteArgs) -> Result<String> {
    let (file_path, before_src, after_src, match_count) = resolve_rewrite_inputs(&args)?;
    let changed = before_src != after_src;
    let mut interner = Interner::new();
    let cert = if args.verify_equiv {
        let cfg = EquivConfig {
            limits: StageLimits {
                work_limit: args.work_limit,
                mem_limit_bytes: args.mem_limit,
            },
            ..EquivConfig::default()
        };
        match verify_source_rewrite_equivalence(
            &before_src,
            &after_src,
            args.scope.as_deref(),
            &mut interner,
            cfg,
        ) {
            Ok(c) => Some(c),
            Err(mismatch) => {
                if args.json {
                    bail!("{}", render_mismatch_json(&file_path, &mismatch, &interner));
                }
                bail!("{mismatch}");
            }
        }
    } else {
        None
    };

    let applied = if args.apply && changed {
        atomic_write_file(&file_path, after_src.as_bytes())?;
        true
    } else {
        false
    };

    if args.json {
        Ok(render_rewrite_json(
            &file_path,
            match_count,
            changed,
            applied,
            cert.as_ref(),
            &after_src,
        ))
    } else {
        Ok(render_rewrite_text(
            &file_path,
            match_count,
            changed,
            applied,
            cert.as_ref(),
        ))
    }
}

fn resolve_rewrite_inputs(args: &RewriteArgs) -> Result<(PathBuf, String, String, usize)> {
    if let Some(after_path) = args.after_file.as_ref() {
        let file_path = args
            .file
            .clone()
            .unwrap_or_else(|| PathBuf::from(&args.target));
        let (_, before_src) = read_source(&file_path)?;
        let (_, after_src) = read_source(after_path)?;
        return Ok((file_path, before_src, after_src, 0));
    }
    let Some(template) = args.to.as_deref() else {
        bail!("rewrite requires either `--to <template>` or `--after-file <path>`");
    };
    let Some(file_path) = args.file.clone() else {
        bail!("rewrite `<pattern> --to <template>` requires a target `<FILE>`");
    };
    let (_, before_src) = read_source(&file_path)?;
    let mut interner = Interner::new();
    let plan = apply_structural_rewrite(
        &before_src,
        &args.target,
        template,
        args.scope.as_deref(),
        &mut interner,
    )
    .map_err(|e| anyhow::anyhow!(e))?;
    Ok((
        file_path,
        before_src,
        plan.rewritten_source,
        plan.match_count,
    ))
}

fn status_label(status: EquivStatus) -> &'static str {
    match status {
        EquivStatus::AlphaIdentical => "alpha-identical",
        EquivStatus::ResidualAlphaIdentical => "residual-alpha-identical",
        EquivStatus::ExhaustiveDomainVerified { .. } => "exhaustive-domain-verified",
    }
}

fn render_rewrite_text(
    file: &Path,
    match_count: usize,
    changed: bool,
    applied: bool,
    cert: Option<&EquivalenceCert>,
) -> String {
    let mut out = String::new();
    let mode = if applied { "applied" } else { "dry-run" };
    let _ = write!(
        out,
        "rewrite {} ({mode}, matches={match_count}, changed={changed})",
        file.display()
    );
    if let Some(c) = cert {
        let _ = write!(out, "\nequiv-verified cert={}", c.cert_digest);
        for p in &c.proofs {
            let _ = write!(out, "\n  {} {}", p.func_name, status_label(p.status));
        }
    }
    out
}

fn render_rewrite_json(
    file: &Path,
    match_count: usize,
    changed: bool,
    applied: bool,
    cert: Option<&EquivalenceCert>,
    rewritten_source: &str,
) -> String {
    let mut w = JsonWriter::with_capacity(256 + rewritten_source.len());
    w.begin_obj();
    w.field_str("schema", "zedc.rewrite.v1");
    w.field_str("file", &file.display().to_string());
    w.field_usize("matches", match_count);
    w.field_bool("changed", changed);
    w.field_bool("applied", applied);
    w.field_bool("verified", cert.is_some());
    if let Some(c) = cert {
        w.field_str("cert_digest", &c.cert_digest.to_string());
        w.begin_field_arr("proofs");
        for p in &c.proofs {
            w.begin_obj();
            w.field_str("func", &p.func_name);
            w.field_str("status", status_label(p.status));
            w.field_str("before_hash", &p.before_residual_hash.to_string());
            w.field_str("after_hash", &p.after_residual_hash.to_string());
            w.end_obj();
        }
        w.end_arr();
    }
    w.field_str("rewritten_source", rewritten_source);
    w.end_obj();
    w.finish()
}

fn render_mismatch_json(
    file: &Path,
    mismatch: &EquivalenceMismatch,
    interner: &Interner,
) -> String {
    let mut w = JsonWriter::with_capacity(256);
    w.begin_obj();
    w.field_str("schema", "zedc.rewrite.error.v1");
    w.field_str("file", &file.display().to_string());
    w.field_bool("verified", false);
    w.field_str("error", &mismatch.to_string());
    if let EquivalenceMismatch::ValueDivergence {
        func_name,
        inputs,
        before_val,
        after_val,
    } = mismatch
    {
        w.field_str("func", func_name);
        w.begin_field_arr("counterexample_inputs");
        for v in inputs {
            w.str_val(&zed_stage::mix::format_const_witness(v, interner));
        }
        w.end_arr();
        w.field_str(
            "before_val",
            &zed_stage::mix::format_const_witness(before_val, interner),
        );
        w.field_str(
            "after_val",
            &zed_stage::mix::format_const_witness(after_val, interner),
        );
    }
    w.end_obj();
    w.finish()
}
