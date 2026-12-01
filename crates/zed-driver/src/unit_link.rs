//! Deterministic multi-unit linker and end-to-end `check` / `run` / `build`
//! orchestration (`R2-03` `unit-loader`).
//!
//! Combines verified multi-unit workspaces in dependency-first `compile_order`
//! into a single hygiene-preserving canonical Zed module via `O(N log N)`
//! span-directed rewriting backed by [`zed_resolve::ResolvedWorkspace`], then
//! compiles through the interleaved `Check <-> PE` pipeline to Cranelift JIT
//! or standalone native AOT ELF executables.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use zed_diag::DiagBag;
use zed_resolve::{Resolution, UnitResolution, extract_all_imports_from_ast};
use zed_rt::RtPortHost;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId};

use crate::diag_bridge::{DiagFormat, render_diagnostics};
use crate::pipeline::{
    BuildConfig, BuildOutput, CompileConfig, CompiledUnit, RunConfig, RunOutput, build_aot,
    compile_source, run_jit,
};
use crate::unit_link_map::{
    LinkedSpanMap, collect_field_link_edit, collect_pun_edits, collect_type_and_pat_edits,
    remap_compiled_unit_spans,
};
use crate::unit_link_shims::{
    OverloadShimRegistry, collect_bind_rename_edits, collect_method_header_edit,
    collect_struct_import_edits,
};
use crate::unit_link_ufcs::{
    FieldUfcsCandidate, LinkCtx, UnitDraftSpec, assemble_units_mapped, build_mangle_table,
    collect_unary_mangled_defs, decl_header_parts, find_member_ident_span,
    resolve_field_ufcs_rewrites, resolve_mangled_or_shim,
};
use crate::workspace_fs::{find_ident_offset, push_valid_edit, source_has_imports};
use crate::workspace_loader::{
    LoadedUnit, LoadedWorkspace, PackageConfig, discover_package_root,
    load_workspace_with_overlays_opts,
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
        if let Some(ws) = &self.workspace {
            if ws.has_errors() {
                return render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, format);
            }
            return render_diagnostics(self.diagnostics.as_slice(), &ws.sources, format);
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
    compile_workspace_with_overlays(entry_file, config, &BTreeMap::new()).map(|(ws, _)| ws)
}

pub(crate) fn compile_workspace_file_mapped(
    entry_file: &Path,
    config: PackageConfig,
) -> Result<(CompiledWorkspace, Option<LinkedSpanMap>), DriverError> {
    compile_workspace_with_overlays(entry_file, config, &BTreeMap::new())
}

pub(crate) fn compile_workspace_with_overlays(
    entry_file: &Path,
    config: PackageConfig,
    overlays: &BTreeMap<PathBuf, String>,
) -> Result<(CompiledWorkspace, Option<LinkedSpanMap>), DriverError> {
    compile_workspace_with_overlays_opts(entry_file, config, overlays, false)
}

pub(crate) fn compile_workspace_with_overlays_opts(
    entry_file: &Path,
    config: PackageConfig,
    overlays: &BTreeMap<PathBuf, String>,
    allow_test_harness: bool,
) -> Result<(CompiledWorkspace, Option<LinkedSpanMap>), DriverError> {
    let canon_entry = fs::canonicalize(entry_file).unwrap_or_else(|_| entry_file.to_path_buf());
    let source = match overlays
        .get(&canon_entry)
        .or_else(|| overlays.get(entry_file))
    {
        Some(text) => text.clone(),
        None => fs::read_to_string(entry_file).map_err(io_err)?,
    };
    let has_manifest = discover_package_root(entry_file).is_some();
    if !has_manifest && !config.verify_pins && !source_has_imports(&source) {
        let unit = compile_source(
            &entry_file.display().to_string(),
            &source,
            CompileConfig {
                stage_limits: config.stage_limits,
                use_prelude: true,
            },
        )?;
        let diagnostics = unit.diagnostics.clone();
        return Ok((
            CompiledWorkspace {
                workspace: None,
                linked_source: None,
                compiled: Some(unit),
                diagnostics,
            },
            None,
        ));
    }

    let ws = load_workspace_with_overlays_opts(entry_file, &config, overlays, allow_test_harness)?;
    if ws.has_errors() {
        let diagnostics = ws.diagnostics.clone();
        return Ok((
            CompiledWorkspace {
                workspace: Some(ws),
                linked_source: None,
                compiled: None,
                diagnostics,
            },
            None,
        ));
    }

    let (linked, mut span_map) = link_workspace_to_source_mapped(&ws);
    let use_embedded_prelude = ws
        .manifest
        .as_ref()
        .and_then(|m| m.prelude.as_ref())
        .is_none();
    let mut unit = compile_source(
        &entry_file.display().to_string(),
        &linked,
        CompileConfig {
            stage_limits: config.stage_limits,
            use_prelude: use_embedded_prelude,
        },
    )?;
    remap_compiled_unit_spans(&mut span_map, &ws, &mut unit);
    let diagnostics = unit.diagnostics.clone();
    Ok((
        CompiledWorkspace {
            workspace: Some(ws),
            linked_source: Some(linked),
            compiled: Some(unit),
            diagnostics,
        },
        Some(span_map),
    ))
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
    link_workspace_to_source_mapped(ws).0
}

pub(crate) fn link_workspace_to_source_mapped(ws: &LoadedWorkspace) -> (String, LinkedSpanMap) {
    let Some(resolved) = &ws.resolved else {
        let fallback = ws
            .units
            .get(ws.entry_unit.index())
            .map_or_else(String::new, |u| u.source.clone());
        return (fallback, LinkedSpanMap::new());
    };

    let (mangled, mut used_names) = build_mangle_table(ws.entry_unit, resolved, &ws.interner);
    let unary_mangled = collect_unary_mangled_defs(&ws.units, resolved, &mangled, &ws.interner);
    let ctx = LinkCtx {
        resolved,
        mangled: &mangled,
        unary_mangled: &unary_mangled,
        interner: &ws.interner,
        graph: &ws.graph,
    };
    let mut shims = OverloadShimRegistry::default();
    let mut drafts: Vec<UnitDraftSpec<'_>> = Vec::with_capacity(ws.compile_order.len());
    let mut field_cands: Vec<FieldUfcsCandidate> = Vec::new();
    for &uid in &ws.compile_order {
        if let (Some(unit), Some(unit_res)) = (ws.units.get(uid.index()), resolved.units.get(uid)) {
            let draft_idx = drafts.len();
            let base_edits = collect_unit_edits(
                unit,
                uid == ws.entry_unit,
                unit_res,
                &ctx,
                draft_idx,
                &mut shims,
                &mut used_names,
                &mut field_cands,
            );
            drafts.push(UnitDraftSpec {
                unit_id: uid,
                file_id: unit.file_id,
                source: &unit.source,
                base_edits,
            });
        }
    }
    if !field_cands.is_empty() {
        let use_embedded_prelude = ws
            .manifest
            .as_ref()
            .and_then(|m| m.prelude.as_ref())
            .is_none();
        return resolve_field_ufcs_rewrites(
            ws,
            &ctx,
            &drafts,
            &field_cands,
            &shims,
            use_embedded_prelude,
        );
    }

    assemble_units_mapped(ws, &ctx, &drafts, &shims)
}

#[expect(
    clippy::too_many_arguments,
    reason = "per-unit linker edit collector threads shared workspace tables and registries"
)]
fn collect_unit_edits(
    unit: &LoadedUnit,
    is_entry: bool,
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    draft_idx: usize,
    shims: &mut OverloadShimRegistry,
    used_names: &mut BTreeSet<String>,
    field_cands: &mut Vec<FieldUfcsCandidate>,
) -> Vec<(usize, usize, String)> {
    let source = &unit.source;
    let arena = &unit.parsed.arena;
    let mut edits: Vec<(usize, usize, String)> = Vec::new();

    let top_import_spans: BTreeSet<(usize, usize)> = unit
        .parsed
        .top_decls
        .iter()
        .filter_map(|&did| {
            let mut inner = did;
            while let Some(Decl::Annotated { decl, .. }) = arena.decl(inner) {
                inner = *decl;
            }
            matches!(arena.decl(inner), Some(Decl::Import { .. }))
                .then(|| arena.decl_span(inner))
                .flatten()
                .map(|sp| (sp.start.as_usize(), sp.end.as_usize()))
        })
        .collect();
    for spec in extract_all_imports_from_ast(arena, &unit.parsed.top_decls) {
        let key = (spec.span.start.as_usize(), spec.span.end.as_usize());
        // Preserve block classification (`&('{' Item)`) when erasing nested
        // block-level imports so `{ import m; m.f() }` stays a `Block`.
        let repl = if top_import_spans.contains(&key) {
            String::new()
        } else {
            "_ = ();".to_owned()
        };
        push_valid_edit(source, key.0, key.1, repl, &mut edits);
    }
    for &raw_id in &unit.parsed.top_decls {
        collect_decl_edits(unit, raw_id, is_entry, unit_res, ctx, &mut edits);
    }
    collect_expr_edits(
        source,
        arena,
        unit_res,
        ctx,
        draft_idx,
        shims,
        used_names,
        &mut edits,
        field_cands,
    );
    collect_type_and_pat_edits(source, arena, unit_res, ctx, &mut edits);
    edits
}

#[expect(
    clippy::too_many_arguments,
    reason = "expression linker rewrite pass shares resolution, shim registry, and UFCS queue"
)]
fn collect_expr_edits(
    source: &str,
    arena: &AstArena,
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    draft_idx: usize,
    shims: &mut OverloadShimRegistry,
    used_names: &mut BTreeSet<String>,
    edits: &mut Vec<(usize, usize, String)>,
    field_cands: &mut Vec<FieldUfcsCandidate>,
) {
    for raw in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        let eid = ExprId(raw);
        let Some(span) = arena.expr_span(eid) else {
            continue;
        };
        collect_pun_edits(eid, source, arena, unit_res, ctx, shims, used_names, edits);
        let Some(res) = unit_res.expr_resolution(eid) else {
            continue;
        };
        let (s, e) = (span.start.as_usize(), span.end.as_usize());
        let Some(target) = resolve_mangled_or_shim(res, ctx, shims, used_names) else {
            continue;
        };
        match arena.expr(eid) {
            Some(Expr::Name(_)) => push_valid_edit(source, s, e, target, edits),
            Some(Expr::Field { receiver, field }) => collect_field_link_edit(
                source,
                arena,
                unit_res,
                ctx,
                draft_idx,
                *receiver,
                *field,
                (s, e),
                res,
                target,
                edits,
                field_cands,
            ),
            Some(Expr::MethodCall {
                receiver, method, ..
            }) => {
                if matches!(
                    unit_res.expr_resolution(*receiver),
                    Some(Resolution::UnitQual(_))
                ) {
                    if let Some(paren_rel) = source.get(s..e).and_then(|sl| sl.find('(')) {
                        push_valid_edit(source, s, s + paren_rel, target, edits);
                    }
                } else if let Some((start, end)) =
                    find_member_ident_span(source, arena, *receiver, e, *method, ctx.interner)
                {
                    push_valid_edit(source, start, end, target, edits);
                }
            }
            Some(Expr::InfixCall { op, lhs, rhs }) => {
                if let (Some(ls), Some(rs)) = (arena.expr_span(*lhs), arena.expr_span(*rhs))
                    && let Some(mid) = source.get(ls.end.as_usize()..rs.start.as_usize())
                {
                    let orig = ctx.interner.resolve_or_empty(*op);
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

fn collect_decl_edits(
    unit: &LoadedUnit,
    raw_id: DeclId,
    is_entry: bool,
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let source = &unit.source;
    let arena = &unit.parsed.arena;
    let mut inner = raw_id;
    while let Some(Decl::Annotated { decl, .. }) = arena.decl(inner) {
        inner = *decl;
    }
    match arena.decl(inner) {
        Some(Decl::Method {
            local,
            receiver,
            name,
            ..
        }) => {
            collect_method_header_edit(
                unit,
                (inner, raw_id),
                (is_entry, *local),
                (*receiver, *name),
                unit_res,
                ctx,
                edits,
            );
            return;
        }
        Some(Decl::Struct { fields, .. }) => {
            collect_struct_import_edits(inner, fields, source, unit_res, ctx, edits);
        }
        Some(Decl::Bind { targets, .. }) if !is_entry => {
            collect_bind_rename_edits((inner, raw_id), targets, unit, unit_res, ctx, edits);
            return;
        }
        _ => {}
    }
    if is_entry {
        return;
    }
    let Some(new_name) = unit_res
        .decl_def(inner)
        .or_else(|| unit_res.decl_def(raw_id))
        .and_then(|def_id| ctx.mangled.get(&def_id))
    else {
        return;
    };
    if let (Some(span), Some((kw_prefix, orig_name))) = (
        arena.decl_span(inner),
        decl_header_parts(arena, inner, ctx.interner),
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

#[cfg(test)]
#[path = "unit_link_tests.rs"]
mod tests;
