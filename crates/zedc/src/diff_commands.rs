//! Alpha-invariant semantic revision diff (`zedc diff [--impact]`)
//! (`R9-04c` `A9`, `design/06-01 §1.2`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Result, bail};
use clap::Args;
use zed_driver::{CompileConfig, JsonWriter, SyntaxMode, compile_source_with_mode};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{BindTarget, Decl, InterfaceMember, StructField};
use zed_syntax::format::{format_expr_with_mode, format_type};

use crate::agent_review_extract::extract_module_spec;
use crate::agent_review_pack::{
    AuthorityDiffSummary, DryRunEffectStep, compute_authority_diff, preview_dry_run_effects,
};
use crate::commands::read_source;
use crate::doc_commands::unwrap_annotated_id;

/// Extra CLI options augmented onto `zedc diff`.
#[derive(Debug, Args, Default, Clone, Copy)]
pub(crate) struct DiffExtraOptions {
    /// Emit a deterministic `--dry-run` external effect plan preview for `<new>`.
    #[arg(long)]
    pub(crate) dry_run: bool,
}

/// CLI arguments for `zedc diff`.
#[derive(Debug, Args)]
pub(crate) struct DiffArgs {
    /// Base `.zed` file path, or `old..new` pair.
    pub(crate) old: String,
    /// Revised `.zed` file path (omit when passing `old..new`).
    pub(crate) new: Option<PathBuf>,
    /// Emit topological breaking-change impact worklist with `RepairSafety` tags.
    #[arg(long)]
    pub(crate) impact: bool,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
    /// Parse using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct SemanticChange {
    pub(crate) name: String,
    pub(crate) kind: &'static str,
    pub(crate) change: &'static str,
    pub(crate) breaking: bool,
    pub(crate) repair_safety: &'static str,
}

/// Executes `zedc diff <old> <new> [--impact] [--json] [--dot-assign]`.
pub(crate) fn cmd_diff(args: DiffArgs) -> Result<String> {
    cmd_diff_with_options(args, DiffExtraOptions::default())
}

/// Executes `zedc diff` with optional `--dry-run` effect-plan preview and
/// `capability_escalation` authority auditing.
pub(crate) fn cmd_diff_with_options(args: DiffArgs, extra: DiffExtraOptions) -> Result<String> {
    let (old_path, new_path) = resolve_diff_paths(&args.old, args.new.as_deref())?;
    let (_, old_src) = read_source(&old_path)?;
    let (_, new_src) = read_source(&new_path)?;
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let changes = compute_semantic_diff(&old_src, &new_src, mode)?;
    let old_spec = extract_module_spec(&old_path.display().to_string(), &old_src, mode).ok();
    let new_spec = extract_module_spec(&new_path.display().to_string(), &new_src, mode).ok();
    let authority = match (&old_spec, &new_spec) {
        (Some(o), Some(n)) => compute_authority_diff(o, n),
        _ => AuthorityDiffSummary::default(),
    };
    let effect_plan = if extra.dry_run {
        new_spec
            .as_ref()
            .map(preview_dry_run_effects)
            .unwrap_or_default()
    } else {
        Vec::new()
    };
    if args.json {
        return Ok(render_diff_json(
            &old_path,
            &new_path,
            &changes,
            args.impact,
            &authority,
            extra.dry_run,
            &effect_plan,
        ));
    }
    if changes.is_empty() && !authority.capability_escalation && !extra.dry_run {
        return Ok(format!(
            "diff {}..{}: 0 semantic changes",
            old_path.display(),
            new_path.display()
        ));
    }
    let mut out = format!(
        "diff {}..{}: {} semantic change(s) (capability_escalation={})",
        old_path.display(),
        new_path.display(),
        changes.len(),
        authority.capability_escalation
    );
    for c in &changes {
        if args.impact {
            let _ = write!(
                out,
                "\n  [{}] {} {} (breaking={}, safety={})",
                c.change, c.kind, c.name, c.breaking, c.repair_safety
            );
        } else {
            let _ = write!(out, "\n  [{}] {} {}", c.change, c.kind, c.name);
        }
    }
    if extra.dry_run {
        let _ = write!(
            out,
            "\n  dry-run effect plan: {} step(s)",
            effect_plan.len()
        );
        for step in &effect_plan {
            let _ = write!(
                out,
                "\n    #{}: {} -> {} (writes={}, idempotent={})",
                step.seq, step.function, step.capability, step.writes_external, step.idempotent
            );
        }
    }
    Ok(out)
}

fn resolve_diff_paths(old: &str, new: Option<&Path>) -> Result<(PathBuf, PathBuf)> {
    if let Some(n) = new {
        return Ok((PathBuf::from(old), n.to_path_buf()));
    }
    if let Some((a, b)) = old.split_once("..")
        && !a.is_empty()
        && !b.is_empty()
    {
        return Ok((PathBuf::from(a), PathBuf::from(b)));
    }
    bail!("expected `<old> <new>` or `<old>..<new>` for `zedc diff`")
}

/// Computes an alpha-invariant declaration-level semantic diff ignoring
/// formatting, comments, and local binder renaming.
pub(crate) fn compute_semantic_diff(
    old_src: &str,
    new_src: &str,
    mode: SyntaxMode,
) -> Result<Vec<SemanticChange>> {
    let old_map = index_canonical_decls(old_src, mode)?;
    let new_map = index_canonical_decls(new_src, mode)?;
    let old_zir = try_alpha_func_hashes(old_src, mode);
    let new_zir = try_alpha_func_hashes(new_src, mode);
    let mut changes = Vec::new();
    for (name, (kind, old_sigs, old_bodies)) in &old_map {
        match new_map.get(name) {
            None => changes.push(SemanticChange {
                name: name.clone(),
                kind,
                change: "removed",
                breaking: true,
                repair_safety: "manual-review",
            }),
            Some((new_kind, new_sigs, _)) if new_kind != kind || old_sigs != new_sigs => {
                changes.push(SemanticChange {
                    name: name.clone(),
                    kind,
                    change: "signature-changed",
                    breaking: true,
                    repair_safety: "needs-callsite-update",
                });
            }
            Some((_, _, new_bodies)) => {
                let body_changed = match (old_zir.get(name), new_zir.get(name)) {
                    (Some(a), Some(b)) => a != b,
                    _ => old_bodies != new_bodies,
                };
                if body_changed {
                    changes.push(SemanticChange {
                        name: name.clone(),
                        kind,
                        change: "body-changed",
                        breaking: false,
                        repair_safety: "auto-safe",
                    });
                }
            }
        }
    }
    for (name, (kind, _, _)) in &new_map {
        if !old_map.contains_key(name) {
            changes.push(SemanticChange {
                name: name.clone(),
                kind,
                change: "added",
                breaking: false,
                repair_safety: "auto-safe",
            });
        }
    }
    Ok(changes)
}

fn try_alpha_func_hashes(source: &str, mode: SyntaxMode) -> BTreeMap<String, Vec<String>> {
    let mut hashes: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let Ok(unit) = compile_source_with_mode("diff.zed", source, CompileConfig::default(), mode)
    else {
        return hashes;
    };
    if unit.has_errors() {
        return hashes;
    }
    let Some(res) = unit.residual() else {
        return hashes;
    };
    let Ok(digests) = zed_zir::hash::alpha_hash_funcs(&res.residual_module, &unit.interner) else {
        return hashes;
    };
    for (fid, func) in res.residual_module.funcs.iter_enumerated() {
        if let Some(d) = digests.get(fid) {
            let name = unit.interner.resolve_or_empty(func.name).to_owned();
            hashes.entry(name).or_default().push(d.to_hex());
        }
    }
    for list in hashes.values_mut() {
        list.sort();
    }
    hashes
}

type IndexedDecls = BTreeMap<String, (&'static str, Vec<String>, Vec<String>)>;

fn index_canonical_decls(source: &str, mode: SyntaxMode) -> Result<IndexedDecls> {
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module_with_mode(FileId(0), source, &mut interner, mode);
    if !parsed.errors.is_empty() {
        bail!(
            "failed to parse source for semantic diff ({} error(s))",
            parsed.errors.len()
        );
    }
    let mut map: IndexedDecls = BTreeMap::new();
    for &raw in &parsed.top_decls {
        let id = unwrap_annotated_id(&parsed.arena, raw);
        let entries = extract_public_decl_entries(&parsed.arena, id, &interner, mode);
        for (kind, name, sig, body) in entries {
            let slot = map
                .entry(name)
                .or_insert_with(|| (kind, Vec::new(), Vec::new()));
            slot.1.push(sig);
            slot.2.push(body);
        }
    }
    for (_, sigs, bodies) in map.values_mut() {
        sigs.sort();
        bodies.sort();
    }
    Ok(map)
}

fn extract_public_decl_entries(
    arena: &zed_syntax::ast::AstArena,
    id: zed_syntax::ast::DeclId,
    interner: &Interner,
    mode: SyntaxMode,
) -> Vec<(&'static str, String, String, String)> {
    match arena.decl(id) {
        Some(Decl::Function {
            name,
            params,
            ret_ty,
            body,
            local: false,
            ..
        }) => {
            let n = interner.resolve_or_empty(*name).to_owned();
            let (sig, b) = format_callable_sig_body(arena, interner, params, *ret_ty, *body, mode);
            vec![("fn", n, sig, b)]
        }
        Some(Decl::Method {
            receiver,
            name,
            params,
            ret_ty,
            body,
            local: false,
            ..
        }) => {
            let n = format!(
                "{}.{}",
                interner.resolve_or_empty(*receiver),
                interner.resolve_or_empty(*name),
            );
            let (sig, b) = format_callable_sig_body(arena, interner, params, *ret_ty, *body, mode);
            vec![("method", n, sig, b)]
        }
        Some(Decl::Struct {
            name,
            fields,
            local: false,
            ..
        }) => {
            vec![extract_struct_decl_entry(arena, interner, *name, fields)]
        }
        Some(Decl::TypeAlias {
            name,
            ty,
            local: false,
            ..
        }) => {
            let n = interner.resolve_or_empty(*name).to_owned();
            let t = format_type(arena, interner, *ty);
            vec![("type", n, t.clone(), t)]
        }
        Some(Decl::Interface {
            name,
            members,
            local: false,
            ..
        }) => {
            vec![extract_interface_decl_entry(
                arena, interner, *name, members,
            )]
        }
        Some(Decl::Bind {
            targets,
            ty,
            value,
            local: false,
        }) => extract_bind_decl_entries(arena, interner, targets, *ty, *value, mode),
        _ => Vec::new(),
    }
}

fn extract_struct_decl_entry(
    arena: &zed_syntax::ast::AstArena,
    interner: &Interner,
    name: zed_intern::SymId,
    fields: &[StructField],
) -> (&'static str, String, String, String) {
    let n = interner.resolve_or_empty(name).to_owned();
    let f_str: Vec<String> = fields
        .iter()
        .filter_map(|f| match f {
            StructField::Typed { name, ty, .. } => Some(format!(
                "{}:{}",
                interner.resolve_or_empty(*name),
                format_type(arena, interner, *ty)
            )),
            _ => None,
        })
        .collect();
    let sig = f_str.join(",");
    ("struct", n, sig.clone(), sig)
}

fn extract_interface_decl_entry(
    arena: &zed_syntax::ast::AstArena,
    interner: &Interner,
    name: zed_intern::SymId,
    members: &[InterfaceMember],
) -> (&'static str, String, String, String) {
    let n = interner.resolve_or_empty(name).to_owned();
    let m_str: Vec<String> = members
        .iter()
        .filter_map(|m| match m {
            InterfaceMember::Field { name, ty, .. } => Some(format!(
                "{}:{}",
                interner.resolve_or_empty(*name),
                format_type(arena, interner, *ty)
            )),
            InterfaceMember::Law { name, .. } => {
                Some(format!("law:{}", interner.resolve_or_empty(*name)))
            }
            InterfaceMember::Import { .. } => None,
        })
        .collect();
    let sig = m_str.join(",");
    ("interface", n, sig.clone(), sig)
}

fn extract_bind_decl_entries(
    arena: &zed_syntax::ast::AstArena,
    interner: &Interner,
    targets: &[BindTarget],
    ty: Option<zed_syntax::ast::TypeId>,
    value: zed_syntax::ast::ExprId,
    mode: SyntaxMode,
) -> Vec<(&'static str, String, String, String)> {
    let sig = ty.map_or_else(|| "_".to_owned(), |t| format_type(arena, interner, t));
    let b_str = format_expr_with_mode(arena, interner, value, mode);
    targets
        .iter()
        .filter_map(|t| match t {
            BindTarget::Name(sym) => Some((
                "value",
                interner.resolve_or_empty(*sym).to_owned(),
                sig.clone(),
                b_str.clone(),
            )),
            BindTarget::Wild => None,
        })
        .collect()
}

fn format_callable_sig_body(
    arena: &zed_syntax::ast::AstArena,
    interner: &Interner,
    params: &[zed_syntax::ast::Param],
    ret_ty: Option<zed_syntax::ast::TypeId>,
    body: zed_syntax::ast::ExprId,
    mode: SyntaxMode,
) -> (String, String) {
    let p_str: Vec<String> = params
        .iter()
        .map(|p| {
            p.ty.map_or_else(|| "_".to_owned(), |t| format_type(arena, interner, t))
        })
        .collect();
    let r_str = ret_ty.map_or_else(|| "()".to_owned(), |t| format_type(arena, interner, t));
    let b_str = format_expr_with_mode(arena, interner, body, mode);
    (format!("({})->{r_str}", p_str.join(",")), b_str)
}

fn render_diff_json(
    old_path: &Path,
    new_path: &Path,
    changes: &[SemanticChange],
    impact: bool,
    authority: &AuthorityDiffSummary,
    dry_run: bool,
    effect_plan: &[DryRunEffectStep],
) -> String {
    let mut w = JsonWriter::with_capacity(640);
    w.begin_obj();
    w.field_str("schema", "zedc.diff.v1");
    w.field_str("old", &old_path.display().to_string());
    w.field_str("new", &new_path.display().to_string());
    w.field_bool("impact", impact);
    w.field_bool("dry_run", dry_run);
    w.field_bool("capability_escalation", authority.capability_escalation);
    for (field, items) in [
        ("widened_capabilities", &authority.widened_capabilities),
        ("narrowed_capabilities", &authority.narrowed_capabilities),
        ("widened_effects", &authority.widened_effects),
        ("added_foreign", &authority.added_foreign),
        ("added_assume", &authority.added_assume),
        ("added_bug", &authority.added_bug),
    ] {
        write_str_arr(&mut w, field, items);
    }
    let breaking = changes.iter().filter(|c| c.breaking).count() as u64;
    w.field_u64("breaking_count", breaking);
    w.begin_field_arr("changes");
    for c in changes {
        w.begin_obj();
        w.field_str("name", &c.name);
        w.field_str("kind", c.kind);
        w.field_str("change", c.change);
        w.field_bool("breaking", c.breaking);
        w.field_str("repair_safety", c.repair_safety);
        w.end_obj();
    }
    w.end_arr();
    if dry_run {
        w.begin_field_arr("effect_plan");
        for step in effect_plan {
            w.begin_obj();
            w.field_usize("seq", step.seq);
            w.field_str("function", &step.function);
            w.field_str("capability", &step.capability);
            w.field_bool("writes_external", step.writes_external);
            w.field_bool("idempotent", step.idempotent);
            w.end_obj();
        }
        w.end_arr();
    }
    w.end_obj();
    w.finish()
}

fn write_str_arr(w: &mut JsonWriter, field: &str, items: &[String]) {
    w.begin_field_arr(field);
    for item in items {
        w.str_val(item);
    }
    w.end_arr();
}
