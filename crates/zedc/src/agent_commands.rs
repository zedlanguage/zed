//! Agent-facing source inspection, skills, edit, and stateless dev subcommands
//! for `zedc` (`skills`, `view`, `query`, `edit`, `dev`).

use std::fs;
use std::path::PathBuf;

use anyhow::{Context, Result, bail};
use clap::{Args, Subcommand};
use zed_driver::{
    DEFAULT_AROUND_RADIUS, EditOp, EditOptions, QueryMode, ViewMode, ViewOptions,
    dev_snapshot_file, edit_file, get_skill_topic, parse_param_spec, query_file,
    query_relevant_laws, query_typed_holes_file, render_dev_snapshot, render_edit, render_query,
    render_relevant_laws, render_skill_slice, render_skills_list, render_typed_holes, render_view,
    view_source,
};

use crate::commands::read_source;

/// CLI arguments for `zedc skills`.
#[derive(Debug, Args)]
pub(crate) struct SkillsArgs {
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long, global = true)]
    pub(crate) json: bool,
    /// Optional subcommand (`list` or `get`); defaults to `list`.
    #[command(subcommand)]
    pub(crate) action: Option<SkillsAction>,
}

/// Subcommands under `zedc skills`.
#[derive(Debug, Subcommand)]
pub(crate) enum SkillsAction {
    /// List all embedded version-matched skill topics with token budgets.
    List,
    /// Fetch a specific embedded skill topic (optionally filtered by heading prefix).
    Get {
        /// Skill topic slug (`core`, `types`, `collections`, `diagnostics`, `cli`, `prelude`).
        topic: String,
        /// Optional `##`/`###` section heading prefix filter.
        #[arg(long)]
        section: Option<String>,
    },
}

/// CLI arguments for `zedc view`.
#[derive(Debug, Args)]
pub(crate) struct ViewArgs {
    /// Path to the canonical `.zed` file.
    pub(crate) file: PathBuf,
    /// Print declaration outline (signatures and doc summaries without bodies).
    #[arg(long, conflicts_with_all = ["decl", "around"])]
    pub(crate) outline: bool,
    /// Print the exact source slice for a single declaration name or `#handle`.
    #[arg(long, conflicts_with_all = ["outline", "around"])]
    pub(crate) decl: Option<String>,
    /// Print lines centered on a 1-based line number or matching source text.
    #[arg(long, conflicts_with_all = ["outline", "decl"])]
    pub(crate) around: Option<String>,
    /// Context line radius above and below `--around` (default: 10).
    #[arg(long, default_value_t = DEFAULT_AROUND_RADIUS)]
    pub(crate) radius: usize,
    /// Annotate declarations with deterministic `O(n log n)` BLAKE3 `#handle` tags.
    #[arg(long)]
    pub(crate) handles: bool,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

/// CLI arguments for `zedc query`.
#[derive(Debug, Args)]
pub(crate) struct QueryArgs {
    /// Path to the canonical `.zed` file.
    pub(crate) file: PathBuf,
    /// Find all definition and resolved reference sites for symbol `name`.
    #[arg(long, conflicts_with_all = ["calls", "uses_port", "handle", "type_sig", "by_hash", "duplicates", "holes"])]
    pub(crate) refs: Option<String>,
    /// Find all incoming callers and outgoing callees for function/method `name`.
    #[arg(long, conflicts_with_all = ["refs", "uses_port", "handle", "type_sig", "by_hash", "duplicates", "holes"])]
    pub(crate) calls: Option<String>,
    /// Find all push/reference sites interacting with port `port`.
    #[arg(long, conflicts_with_all = ["refs", "calls", "handle", "type_sig", "by_hash", "duplicates", "holes"])]
    pub(crate) uses_port: Option<String>,
    /// Resolve a shortest-unique-prefix structural handle (`#a3f1`).
    #[arg(long, conflicts_with_all = ["refs", "calls", "uses_port", "type_sig", "by_hash", "duplicates", "holes"])]
    pub(crate) handle: Option<String>,
    /// Search declarations whose type is a subtype of `SIG` (`F <: Q`).
    #[arg(long = "type", value_name = "SIG", conflicts_with_all = ["refs", "calls", "uses_port", "handle", "by_hash", "duplicates", "holes"])]
    pub(crate) type_sig: Option<String>,
    /// Restrict `--type` matches to pure declarations (`!readsExternal && !writesExternal`).
    #[arg(long = "pure", requires = "type_sig")]
    pub(crate) pure_only: bool,
    /// Restrict `--type` matches to declarations without external writes (`!writesExternal`).
    #[arg(long = "no-writes", requires = "type_sig")]
    pub(crate) no_writes: bool,
    /// Lookup declarations matching an α-invariant ZIR/AST BLAKE3 hex prefix.
    #[arg(long = "by-hash", value_name = "HEX", conflicts_with_all = ["refs", "calls", "uses_port", "handle", "type_sig", "duplicates", "holes"])]
    pub(crate) by_hash: Option<String>,
    /// Detect α-invariant structurally duplicate declarations (`O(N log N)`).
    #[arg(long, conflicts_with_all = ["refs", "calls", "uses_port", "handle", "type_sig", "by_hash", "holes"])]
    pub(crate) duplicates: bool,
    /// Report all typed `?` expression and type-annotation holes with candidates and repairs.
    #[arg(long, conflicts_with_all = ["refs", "calls", "uses_port", "handle", "type_sig", "by_hash", "duplicates", "relevant_laws"])]
    pub(crate) holes: bool,
    /// Return algebraic, refinement, and security laws active on a named declaration or expression.
    #[arg(long = "relevant-laws", alias = "relevant_laws", value_name = "TARGET", conflicts_with_all = ["refs", "calls", "uses_port", "handle", "type_sig", "by_hash", "duplicates", "holes"])]
    pub(crate) relevant_laws: Option<String>,
    /// Parse input using default-local / dot-exposed (`R9-04`) syntax mode.
    #[arg(long)]
    pub(crate) dot_assign: bool,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

/// CLI arguments for `zedc edit`.
#[derive(Debug, Args)]
pub(crate) struct EditArgs {
    /// Path to the canonical `.zed` file to edit atomically.
    pub(crate) file: PathBuf,
    /// Required exact BLAKE3 hex digest of the existing file (fail-closed on drift).
    #[arg(long)]
    pub(crate) expect_hash: String,
    /// Replace top-level declaration matched by name or `#handle`.
    #[arg(long, conflicts_with_all = ["rename", "add_param"])]
    pub(crate) replace_decl: Option<String>,
    /// Inline replacement source text for `--replace-decl`.
    #[arg(long, conflicts_with = "body_file")]
    pub(crate) body: Option<String>,
    /// Path to file containing replacement source text for `--replace-decl`.
    #[arg(long, conflicts_with = "body")]
    pub(crate) body_file: Option<PathBuf>,
    /// Rename symbol `<old> <new>` across definitions and resolved references.
    #[arg(long, num_args = 2, value_names = ["OLD", "NEW"], conflicts_with_all = ["replace_decl", "add_param"])]
    pub(crate) rename: Option<Vec<String>>,
    /// Add parameter `<fn> <name:Type>` and update every resolved call site with `--default`.
    #[arg(long, num_args = 2, value_names = ["FN", "PARAM"], conflicts_with_all = ["replace_decl", "rename"])]
    pub(crate) add_param: Option<Vec<String>>,
    /// Default argument expression inserted at call sites for `--add-param`.
    #[arg(long)]
    pub(crate) default: Option<String>,
    /// Preview canonically formatted edit without modifying the file on disk.
    #[arg(long)]
    pub(crate) dry_run: bool,
    /// Allow writing even when post-edit type checking reports errors.
    #[arg(long)]
    pub(crate) force: bool,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

/// CLI arguments for `zedc dev`.
#[derive(Debug, Args)]
pub(crate) struct DevArgs {
    /// Path to the canonical `.zed` file.
    pub(crate) file: PathBuf,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

pub(crate) fn cmd_skills(args: SkillsArgs) -> Result<String> {
    match args.action {
        None | Some(SkillsAction::List) => Ok(render_skills_list(args.json)),
        Some(SkillsAction::Get { topic, section }) => {
            let slice = get_skill_topic(&topic, section.as_deref())?;
            Ok(render_skill_slice(&slice, args.json))
        }
    }
}

pub(crate) fn cmd_view(args: ViewArgs) -> Result<String> {
    let (name, source) = read_source(&args.file)?;
    let mode = if args.outline {
        ViewMode::Outline
    } else if let Some(decl) = args.decl {
        ViewMode::Decl(decl)
    } else if let Some(target) = args.around {
        ViewMode::Around {
            target,
            radius: args.radius,
        }
    } else {
        ViewMode::Full
    };
    let out = view_source(
        &name,
        &source,
        &ViewOptions {
            mode,
            handles: args.handles,
        },
    )?;
    Ok(render_view(&out, args.json))
}

pub(crate) fn cmd_query(args: QueryArgs) -> Result<String> {
    if let Some(target) = args.relevant_laws {
        let (name, source) = read_source(&args.file)?;
        let syntax_mode = crate::syntax_mode_flag(args.dot_assign);
        let rep = query_relevant_laws(&name, &source, &target, syntax_mode)?;
        return Ok(render_relevant_laws(&rep, args.json));
    }
    if args.holes {
        let syntax_mode = crate::syntax_mode_flag(args.dot_assign);
        let out = query_typed_holes_file(&args.file, syntax_mode)?;
        return Ok(render_typed_holes(&out, args.json));
    }
    let mode = if let Some(r) = args.refs {
        QueryMode::Refs(r)
    } else if let Some(c) = args.calls {
        QueryMode::Calls(c)
    } else if let Some(p) = args.uses_port {
        QueryMode::UsesPort(p)
    } else if let Some(h) = args.handle {
        QueryMode::Handle(h)
    } else if let Some(sig) = args.type_sig {
        QueryMode::TypeSig {
            sig,
            pure_only: args.pure_only,
            no_writes: args.no_writes,
        }
    } else if let Some(hex) = args.by_hash {
        QueryMode::ByHash(hex)
    } else if args.duplicates {
        QueryMode::Duplicates
    } else {
        bail!(concat!(
            "specify one of --refs, --calls, --uses-port, --handle, --type, ",
            "--by-hash, --duplicates, --holes, or --relevant-laws"
        ));
    };
    let out = query_file(&args.file, &mode)?;
    Ok(render_query(&out, args.json))
}

pub(crate) fn cmd_edit(args: EditArgs) -> Result<String> {
    let op = if let Some(decl_name) = args.replace_decl {
        let body = match (args.body, args.body_file) {
            (Some(inline), None) => inline,
            (None, Some(path)) => fs::read_to_string(&path)
                .with_context(|| format!("failed to read `--body-file` `{}`", path.display()))?,
            _ => bail!("`--replace-decl` requires either `--body <text>` or `--body-file <path>`"),
        };
        EditOp::ReplaceDecl {
            name: decl_name,
            body,
        }
    } else if let Some(pair) = args.rename {
        EditOp::Rename {
            old: pair[0].clone(),
            new: pair[1].clone(),
        }
    } else if let Some(pair) = args.add_param {
        let Some(default_expr) = args.default else {
            bail!("`--add-param` requires `--default <expr>`");
        };
        let (param_name, param_type) = parse_param_spec(&pair[1])?;
        EditOp::AddParam {
            func: pair[0].clone(),
            param_name,
            param_type,
            default_expr,
        }
    } else {
        bail!("specify one edit operation: --replace-decl, --rename, or --add-param");
    };

    let out = edit_file(
        &args.file,
        &EditOptions {
            expect_hash: args.expect_hash,
            op,
            dry_run: args.dry_run,
            force: args.force,
        },
    )?;
    Ok(render_edit(&out, args.json))
}

pub(crate) fn cmd_dev(args: DevArgs) -> Result<String> {
    let snap = dev_snapshot_file(&args.file)?;
    Ok(render_dev_snapshot(&snap, args.json))
}
