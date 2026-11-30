//! Deterministic multi-unit linker and end-to-end `check` / `run` / `build`
//! orchestration (`R2-03` `unit-loader`).
//!
//! Combines verified multi-unit workspaces in dependency-first `compile_order`
//! into a single hygiene-preserving canonical Zed module via `O(N log N)`
//! span-directed rewriting backed by [`zed_resolve::ResolvedWorkspace`], then
//! compiles through the interleaved `Check <-> PE` pipeline to Cranelift JIT
//! or standalone native AOT ELF executables.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use zed_diag::DiagBag;
use zed_intern::Interner;
use zed_resolve::{
    DefId, DefKind, Resolution, ResolvedWorkspace, UnitId, UnitResolution, Visibility,
    extract_all_imports_from_ast,
};
use zed_rt::RtPortHost;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Pat, PatId, Type, TypeId};

use crate::diag_bridge::{DiagFormat, render_diagnostics};
use crate::pipeline::{
    BuildConfig, BuildOutput, CompileConfig, CompiledUnit, RunConfig, RunOutput, build_aot,
    compile_source, run_jit,
};
use crate::workspace_fs::{
    apply_non_overlapping_edits, find_ident_offset, push_valid_edit, source_has_imports,
};
use crate::workspace_loader::{
    LoadedUnit, LoadedWorkspace, PackageConfig, discover_package_root, load_workspace_from_file,
};
use crate::{DriverError, io_err};

/// Complete multi-unit compilation output produced by [`compile_workspace_file`].
#[derive(Debug)]
pub struct CompiledWorkspace {
    /// Multi-unit loaded workspace (`None` on single-file fast path).
    pub workspace: Option<LoadedWorkspace>,
    /// Linked canonical source text fed into the interleaved `Check <-> PE` pipeline.
    pub linked_source: Option<String>,
    /// Downstream compiled unit (populated when front-end / grant / pin checks pass).
    pub compiled: Option<CompiledUnit>,
    /// Unified diagnostics across multi-file workspace and linked compilation.
    pub diagnostics: DiagBag,
}

impl CompiledWorkspace {
    /// Returns `true` if any error diagnostic prevented compilation.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diagnostics.has_errors()
    }

    /// Renders all diagnostics in `format` against the owning source map.
    #[must_use]
    pub fn render_diagnostics(&self, format: DiagFormat) -> String {
        if let Some(ws) = &self.workspace
            && ws.has_errors()
        {
            return render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, format);
        }
        if let Some(unit) = &self.compiled {
            return unit.render_diagnostics(format);
        }
        String::new()
    }

    /// Returns the compiled unit or returns [`DriverError::CompileFailed`].
    pub fn require_compiled(&self) -> Result<&CompiledUnit, DriverError> {
        if self.has_errors() {
            return Err(DriverError::CompileFailed {
                error_count: self.diagnostics.error_count(),
                rendered: self.render_diagnostics(DiagFormat::Plain),
            });
        }
        self.compiled.as_ref().ok_or(DriverError::MissingEntry)
    }

    /// Returns the number of loaded units (`1` on single-file fast path).
    #[must_use]
    pub fn unit_count(&self) -> usize {
        self.workspace.as_ref().map_or(1, |ws| ws.units.len())
    }
}

/// Compiles `entry_file` through either the fast single-file pipeline (when no
/// `import`, no `zed.manifest`, and `!config.verify_pins`) or the full
/// multi-unit loader -> cycle check -> resolver -> grant checker -> pin
/// verifier -> monomorphic linker -> interleaved `Check <-> PE` pipeline.
pub fn compile_workspace_file(
    entry_file: &Path,
    config: PackageConfig,
) -> Result<CompiledWorkspace, DriverError> {
    let source = fs::read_to_string(entry_file).map_err(io_err)?;
    let has_manifest = discover_package_root(entry_file).is_some();
    if !has_manifest && !config.verify_pins && !source_has_imports(&source) {
        let unit = compile_source(
            &entry_file.display().to_string(),
            &source,
            CompileConfig {
                stage_limits: config.stage_limits,
            },
        )?;
        let diagnostics = unit.diagnostics.clone();
        return Ok(CompiledWorkspace {
            workspace: None,
            linked_source: None,
            compiled: Some(unit),
            diagnostics,
        });
    }

    let ws = load_workspace_from_file(entry_file, &config)?;
    if ws.has_errors() {
        let diagnostics = ws.diagnostics.clone();
        return Ok(CompiledWorkspace {
            workspace: Some(ws),
            linked_source: None,
            compiled: None,
            diagnostics,
        });
    }

    let linked = link_workspace_to_source(&ws);
    let unit = compile_source(
        &entry_file.display().to_string(),
        &linked,
        CompileConfig {
            stage_limits: config.stage_limits,
        },
    )?;
    let diagnostics = unit.diagnostics.clone();
    Ok(CompiledWorkspace {
        workspace: Some(ws),
        linked_source: Some(linked),
        compiled: Some(unit),
        diagnostics,
    })
}

/// Compiles and executes a multi-unit Zed entry file via Cranelift JIT.
pub fn run_workspace_jit(
    entry_file: &Path,
    pkg_config: PackageConfig,
    run_config: &RunConfig,
    host: Option<Box<dyn RtPortHost>>,
) -> Result<RunOutput, DriverError> {
    let compiled = compile_workspace_file(entry_file, pkg_config)?;
    let unit = compiled.require_compiled()?;
    run_jit(unit, run_config, host)
}

/// Compiles and links a multi-unit Zed entry file into a standalone native ELF binary.
pub fn build_workspace_aot(
    entry_file: &Path,
    pkg_config: PackageConfig,
    build_config: &BuildConfig,
) -> Result<BuildOutput, DriverError> {
    let compiled = compile_workspace_file(entry_file, pkg_config)?;
    let unit = compiled.require_compiled()?;
    build_aot(unit, build_config)
}

/// Rewrites all units in a verified [`LoadedWorkspace`] in dependency-first
/// `compile_order` into a single collision-free canonical Zed source module.
#[must_use]
pub fn link_workspace_to_source(ws: &LoadedWorkspace) -> String {
    let Some(resolved) = &ws.resolved else {
        return ws
            .units
            .get(ws.entry_unit.index())
            .map_or_else(String::new, |u| u.source.clone());
    };

    let mangled = build_mangle_table(ws.entry_unit, resolved, &ws.interner);
    let mut out = String::new();
    for &uid in &ws.compile_order {
        if let (Some(unit), Some(unit_res)) = (ws.units.get(uid.index()), resolved.units.get(uid)) {
            let rewritten = rewrite_unit_source(
                unit,
                uid == ws.entry_unit,
                unit_res,
                resolved,
                &mangled,
                &ws.interner,
            );
            let trimmed = rewritten.trim();
            if !trimmed.is_empty() {
                if !out.is_empty() {
                    out.push_str("\n\n");
                }
                out.push_str(trimmed);
            }
        }
    }
    out.push('\n');
    out
}

fn build_mangle_table(
    entry_unit: UnitId,
    resolved: &ResolvedWorkspace,
    interner: &Interner,
) -> BTreeMap<DefId, String> {
    let mut table = BTreeMap::new();
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if !info.is_top || info.unit == entry_unit || matches!(info.kind, DefKind::Method { .. }) {
            continue;
        }
        let raw_name = interner.resolve_or_empty(info.name);
        let vis_tag = match info.visibility {
            Visibility::Public => "",
            Visibility::Local => "loc_",
        };
        table.insert(
            def_id,
            format!("__zed_u{}_{vis_tag}{raw_name}", info.unit.0),
        );
    }
    table
}

fn rewrite_unit_source(
    unit: &LoadedUnit,
    is_entry: bool,
    unit_res: &UnitResolution,
    resolved: &ResolvedWorkspace,
    mangled: &BTreeMap<DefId, String>,
    interner: &Interner,
) -> String {
    let source = &unit.source;
    let arena = &unit.parsed.arena;
    let mut edits: Vec<(usize, usize, String)> = Vec::new();

    for spec in extract_all_imports_from_ast(arena, &unit.parsed.top_decls) {
        push_valid_edit(
            source,
            spec.span.start.as_usize(),
            spec.span.end.as_usize(),
            String::new(),
            &mut edits,
        );
    }
    if !is_entry {
        for &raw_id in &unit.parsed.top_decls {
            collect_decl_rename_edit(
                raw_id, source, arena, unit_res, mangled, interner, &mut edits,
            );
        }
    }
    collect_expr_edits(
        source, arena, unit_res, resolved, mangled, interner, &mut edits,
    );
    collect_type_and_pat_edits(source, arena, unit_res, resolved, mangled, &mut edits);
    apply_non_overlapping_edits(source, edits)
}

fn collect_expr_edits(
    source: &str,
    arena: &AstArena,
    unit_res: &UnitResolution,
    resolved: &ResolvedWorkspace,
    mangled: &BTreeMap<DefId, String>,
    interner: &Interner,
    edits: &mut Vec<(usize, usize, String)>,
) {
    for raw in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        let eid = ExprId(raw);
        let (Some(res), Some(span)) = (unit_res.expr_resolution(eid), arena.expr_span(eid)) else {
            continue;
        };
        let (s, e) = (span.start.as_usize(), span.end.as_usize());
        match arena.expr(eid) {
            Some(Expr::Name(_)) => {
                if let Some(target) = resolve_mangled_target(res, resolved, mangled) {
                    push_valid_edit(source, s, e, target, edits);
                }
            }
            Some(Expr::Field { receiver, .. })
                if matches!(
                    unit_res.expr_resolution(*receiver),
                    Some(Resolution::UnitQual(_))
                ) =>
            {
                if let Some(target) = resolve_mangled_target(res, resolved, mangled) {
                    push_valid_edit(source, s, e, target, edits);
                }
            }
            Some(Expr::MethodCall {
                receiver, method, ..
            }) => {
                let Some(target) = resolve_mangled_target(res, resolved, mangled) else {
                    continue;
                };
                if matches!(
                    unit_res.expr_resolution(*receiver),
                    Some(Resolution::UnitQual(_))
                ) {
                    if let Some(paren_rel) = source.get(s..e).and_then(|sl| sl.find('(')) {
                        push_valid_edit(source, s, s + paren_rel, target, edits);
                    }
                } else if let Some(r_span) = arena.expr_span(*receiver)
                    && let Some(tail) = source.get(r_span.end.as_usize()..e)
                    && let Some(dot_rel) = tail.find('.')
                {
                    let orig = interner.resolve_or_empty(*method);
                    if let Some(ident_rel) = find_ident_offset(&tail[dot_rel + 1..], orig) {
                        let start = r_span.end.as_usize() + dot_rel + 1 + ident_rel;
                        push_valid_edit(source, start, start + orig.len(), target, edits);
                    }
                }
            }
            Some(Expr::InfixCall { op, lhs, rhs }) => {
                if let Some(target) = resolve_mangled_target(res, resolved, mangled)
                    && let (Some(ls), Some(rs)) = (arena.expr_span(*lhs), arena.expr_span(*rhs))
                    && let Some(mid) = source.get(ls.end.as_usize()..rs.start.as_usize())
                {
                    let orig = interner.resolve_or_empty(*op);
                    if let Some(ident_rel) = find_ident_offset(mid, orig) {
                        let start = ls.end.as_usize() + ident_rel;
                        push_valid_edit(source, start, start + orig.len(), target, edits);
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_type_and_pat_edits(
    source: &str,
    arena: &AstArena,
    unit_res: &UnitResolution,
    resolved: &ResolvedWorkspace,
    mangled: &BTreeMap<DefId, String>,
    edits: &mut Vec<(usize, usize, String)>,
) {
    for raw in 0..u32::try_from(arena.type_count()).unwrap_or(u32::MAX) {
        let tid = TypeId(raw);
        let (Some(target), Some(span)) = (
            unit_res
                .type_resolution(tid)
                .and_then(|r| resolve_mangled_target(r, resolved, mangled)),
            arena.type_span(tid),
        ) else {
            continue;
        };
        let (s, e) = (span.start.as_usize(), span.end.as_usize());
        if matches!(arena.ty(tid), Some(Type::Name(_))) {
            push_valid_edit(source, s, e, target, edits);
        } else if matches!(arena.ty(tid), Some(Type::Apply { .. }))
            && let Some(paren_rel) = source.get(s..e).and_then(|sl| sl.find('('))
        {
            push_valid_edit(source, s, s + paren_rel, target, edits);
        }
    }
    for raw in 0..u32::try_from(arena.pat_count()).unwrap_or(u32::MAX) {
        let pid = PatId(raw);
        if matches!(arena.pat(pid), Some(Pat::Ctor { .. }))
            && let Some(target) = unit_res
                .pat_resolution(pid)
                .and_then(|r| resolve_mangled_target(r, resolved, mangled))
            && let Some(span) = arena.pat_span(pid)
        {
            let (s, e) = (span.start.as_usize(), span.end.as_usize());
            if let Some(paren_rel) = source.get(s..e).and_then(|sl| sl.find('(')) {
                push_valid_edit(source, s, s + paren_rel, target, edits);
            }
        }
    }
}

fn collect_decl_rename_edit(
    raw_id: DeclId,
    source: &str,
    arena: &AstArena,
    unit_res: &UnitResolution,
    mangled: &BTreeMap<DefId, String>,
    interner: &Interner,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut inner = raw_id;
    while let Some(Decl::Annotated { decl, .. }) = arena.decl(inner) {
        inner = *decl;
    }
    let Some(new_name) = unit_res
        .decl_def(inner)
        .or_else(|| unit_res.decl_def(raw_id))
        .and_then(|def_id| mangled.get(&def_id))
    else {
        return;
    };
    if let (Some(span), Some((kw_prefix, orig_name))) = (
        arena.decl_span(inner),
        decl_header_parts(arena, inner, interner),
    ) && let Some(slice) = source.get(span.start.as_usize()..span.end.as_usize())
        && let Some(pos) = find_ident_offset(slice, &orig_name)
    {
        let s = span.start.as_usize();
        push_valid_edit(
            source,
            s,
            s + pos + orig_name.len(),
            format!("{kw_prefix}{new_name}"),
            edits,
        );
    }
}

fn decl_header_parts(
    arena: &AstArena,
    id: DeclId,
    interner: &Interner,
) -> Option<(&'static str, String)> {
    match arena.decl(id)? {
        Decl::Function { name, .. } | Decl::Signature { name, .. } => {
            Some(("", interner.resolve_or_empty(*name).to_owned()))
        }
        Decl::Bind { targets, .. } => match targets.first()? {
            BindTarget::Name(sym) => Some(("", interner.resolve_or_empty(*sym).to_owned())),
            BindTarget::Wild => None,
        },
        Decl::Struct { name, .. } => Some(("struct ", interner.resolve_or_empty(*name).to_owned())),
        Decl::TypeAlias { name, .. } => {
            Some(("type ", interner.resolve_or_empty(*name).to_owned()))
        }
        _ => None,
    }
}

fn resolve_mangled_target(
    res: &Resolution,
    resolved: &ResolvedWorkspace,
    mangled: &BTreeMap<DefId, String>,
) -> Option<String> {
    match res {
        Resolution::Single(def_id) => mangled.get(def_id).cloned(),
        Resolution::Overload(set_id) => {
            let set = resolved.overloads.get(*set_id)?;
            let first = mangled.get(set.candidates.first()?)?;
            set.candidates
                .iter()
                .all(|d| mangled.get(d) == Some(first))
                .then(|| first.clone())
        }
        Resolution::Ufcs { candidates, .. } => {
            let first = mangled.get(candidates.first()?)?;
            candidates
                .iter()
                .all(|d| mangled.get(d) == Some(first))
                .then(|| first.clone())
        }
        Resolution::UnitQual(_) | Resolution::Error => None,
    }
}

#[cfg(test)]
#[path = "unit_link_tests.rs"]
mod tests;
