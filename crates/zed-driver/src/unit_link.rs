//! Deterministic multi-unit linker and `check` / `run` / `build` orchestration (`R2-03`).

mod build;
mod frontier;
mod interp;

pub use self::build::{compile_workspace_for_build, compile_workspace_for_check};

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use zed_diag::DiagBag;
use zed_resolve::{Resolution, UnitResolution};
use zed_rt::RtPortHost;
use zed_syntax::SyntaxMode;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId};

pub(crate) use self::interp::LinkAccum;
use self::interp::{collect_import_erasure_edits, collect_unit_string_interp_edits};

use crate::DriverError;
use crate::diag_bridge::{DiagFormat, render_diagnostics};
use crate::pipeline::{
    BuildConfig, BuildOutput, CompileConfig, CompiledUnit, RunConfig, RunOutput,
    build_aot_consuming, run_jit,
};
use crate::unit_link_map::{
    LinkedSpanMap, collect_field_link_edit, collect_pun_edits, collect_type_and_pat_edits,
    remap_compiled_unit_spans,
};
use crate::unit_link_shims::{
    MethodRecvCache, collect_bind_rename_edits, collect_method_header_edit_cached,
    collect_struct_import_edits,
};
use crate::unit_link_ufcs::{
    LinkCtx, UnitDraftSpec, assemble_draft_mapped, build_mangle_table, collect_unary_mangled_defs,
    decl_header_parts, find_member_ident_span, resolve_field_ufcs_rewrites,
    resolve_mangled_or_shim_cached,
};
use crate::workspace_ext::{
    apply_erased_decl_spans, compute_erased_decl_spans, compute_reachable_libzed_defs,
    span_in_erased,
};
use crate::workspace_fs::{
    collect_legacy_block_local_strip_edits, find_ident_offset, push_valid_edit, source_has_imports,
};
use crate::workspace_loader::{
    LoadedUnit, LoadedWorkspace, PackageConfig, discover_package_root,
    load_workspace_with_overlays_opts,
};

/// Complete multi-unit compilation output produced by [`compile_workspace_file`].
#[derive(Debug)]
pub struct CompiledWorkspace {
    /// Multi-unit loaded workspace (`None` on single-file fast path).
    pub workspace: Option<LoadedWorkspace>,
    /// Linked canonical source text fed into the `Check <-> PE` pipeline.
    pub linked_source: Option<String>,
    /// Downstream compiled unit (populated when front-end checks pass).
    pub compiled: Option<CompiledUnit>,
    /// Unified diagnostics across workspace and linked compilation.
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
            let bag = if ws.has_errors() {
                &ws.diagnostics
            } else {
                &self.diagnostics
            };
            return render_diagnostics(bag.as_slice(), &ws.sources, format);
        }
        self.compiled
            .as_ref()
            .map_or_else(String::new, |u| u.render_diagnostics(format))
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
        self.workspace.as_ref().map_or_else(
            || build::compiled_unit_count(self.compiled.as_ref()),
            |ws| ws.units.len(),
        )
    }
}

/// Compiles `entry_file` via single-file fast path or full multi-unit linker pipeline.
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

fn ok_ws(
    workspace: Option<LoadedWorkspace>,
    linked_source: Option<String>,
    compiled: Option<CompiledUnit>,
    diagnostics: DiagBag,
    span_map: Option<LinkedSpanMap>,
) -> Result<(CompiledWorkspace, Option<LinkedSpanMap>), DriverError> {
    let cw = CompiledWorkspace {
        workspace,
        linked_source,
        compiled,
        diagnostics,
    };
    Ok((cw, span_map))
}

pub(super) fn ws_uses_prelude(ws: &LoadedWorkspace) -> bool {
    ws.manifest
        .as_ref()
        .and_then(|m| m.prelude.as_ref())
        .is_none()
}

pub(super) fn try_single_file_fast_path(
    entry_file: &Path,
    config: &PackageConfig,
    overlays: &BTreeMap<PathBuf, String>,
    cfg: CompileConfig,
    keep_source: bool,
) -> Result<Option<CompiledWorkspace>, DriverError> {
    let canon = fs::canonicalize(entry_file).unwrap_or_else(|_| entry_file.to_path_buf());
    let source = crate::workspace_fs::read_unit_source(overlays, &canon, entry_file)?;
    if discover_package_root(entry_file).is_some()
        || config.verify_pins
        || source_has_imports(&source)
    {
        return Ok(None);
    }
    let name = entry_file.display().to_string();
    let unit = crate::compile_source_with_mode(&name, &source, cfg, config.syntax_mode)?;
    let diagnostics = unit.diagnostics.clone();
    Ok(Some(CompiledWorkspace {
        workspace: None,
        linked_source: keep_source.then_some(source),
        compiled: Some(unit),
        diagnostics,
    }))
}

pub(crate) fn compile_workspace_with_overlays_opts(
    entry_file: &Path,
    config: PackageConfig,
    overlays: &BTreeMap<PathBuf, String>,
    allow_test_harness: bool,
) -> Result<(CompiledWorkspace, Option<LinkedSpanMap>), DriverError> {
    let mut cfg = CompileConfig {
        stage_limits: config.stage_limits,
        use_prelude: true,
        middle_end: config.middle_end,
    };
    if let Some(cw) = try_single_file_fast_path(entry_file, &config, overlays, cfg, true)? {
        return Ok((cw, None));
    }
    let ws = load_workspace_with_overlays_opts(entry_file, &config, overlays, allow_test_harness)?;
    if ws.has_errors() {
        let diags = ws.diagnostics.clone();
        return ok_ws(Some(ws), None, None, diags, None);
    }
    let mut parallel_units = 0;
    let (linked, mut span_map) = link_workspace_to_source_mapped(
        &ws,
        config.link_workers,
        ws.syntax_mode,
        &mut parallel_units,
    );
    cfg.use_prelude = ws_uses_prelude(&ws);
    let name = entry_file.display().to_string();
    let mut unit = crate::compile_source_with_mode(&name, &linked, cfg, ws.syntax_mode)?;
    unit.staged.staging.parallel_link_units = parallel_units;
    remap_compiled_unit_spans(&mut span_map, &ws, &mut unit);
    let diags = unit.diagnostics.clone();
    ok_ws(Some(ws), Some(linked), Some(unit), diags, Some(span_map))
}

/// Compiles and executes a multi-unit Zed entry file via Cranelift JIT.
pub fn run_workspace_jit(
    entry_file: &Path,
    pkg_config: PackageConfig,
    run_config: &RunConfig,
    host: Option<Box<dyn RtPortHost>>,
) -> Result<RunOutput, DriverError> {
    let cw = compile_workspace_file(entry_file, pkg_config)?;
    run_jit(cw.require_compiled()?, run_config, host)
}

/// Compiles and links a multi-unit Zed entry file into a standalone native ELF binary.
pub fn build_workspace_aot(
    entry_file: &Path,
    pkg_config: PackageConfig,
    build_config: &BuildConfig,
) -> Result<BuildOutput, DriverError> {
    let (mut cw, _) = compile_workspace_for_build(entry_file, pkg_config)?;
    cw.require_compiled()?;
    let unit = cw.compiled.take().ok_or(DriverError::MissingEntry)?;
    build_aot_consuming(unit, build_config)
}

/// Rewrites all units in a verified [`LoadedWorkspace`] into a single canonical Zed module.
#[must_use]
pub fn link_workspace_to_source(ws: &LoadedWorkspace) -> String {
    link_workspace_to_source_mapped(ws, 1, ws.syntax_mode, &mut 0).0
}

pub(super) fn link_workspace_to_source_mapped(
    ws: &LoadedWorkspace,
    workers: usize,
    syntax_mode: SyntaxMode,
    parallel_units: &mut usize,
) -> (String, LinkedSpanMap) {
    let Some(resolved) = &ws.resolved else {
        let fb = ws
            .units
            .get(ws.entry_unit.index())
            .map_or_else(String::new, |u| u.source.clone());
        return (fb, LinkedSpanMap::new());
    };
    let (mangled, used_names) = build_mangle_table(ws.entry_unit, resolved, &ws.interner);
    let unary_mangled = collect_unary_mangled_defs(&ws.units, resolved, &mangled, &ws.interner);
    let ctx = LinkCtx {
        resolved,
        mangled: &mangled,
        unary_mangled: &unary_mangled,
        interner: &ws.interner,
        graph: &ws.graph,
    };
    let mut accum = LinkAccum {
        used_names,
        ..LinkAccum::default()
    };
    let reachable = compute_reachable_libzed_defs(ws, resolved);
    let (mut prepared, submitted) = frontier::prepare(ws, &ctx, reachable.as_ref(), workers);
    *parallel_units = submitted;
    let mut drafts: Vec<UnitDraftSpec<'_>> = Vec::with_capacity(ws.compile_order.len());
    for &uid in &ws.compile_order {
        if let (Some(unit), Some(ures)) = (ws.units.get(uid.index()), resolved.units.get(uid)) {
            let local = std::mem::take(&mut prepared[uid.index()]);
            let base_edits = collect_unit_edits(
                ws,
                unit,
                uid == ws.entry_unit,
                (ures, &ctx),
                drafts.len(),
                &mut accum,
                local,
            );
            drafts.push(UnitDraftSpec {
                unit_id: uid,
                file_id: unit.file_id,
                source: &unit.source,
                base_edits,
            });
        }
    }
    if !accum.interp_shims.is_empty()
        && let Some(last) = drafts.last_mut()
    {
        let len = last.source.len();
        last.base_edits
            .push((len, len, accum.interp_shims.render()));
    }
    if !accum.field_cands.is_empty() {
        let (fc, sh, up) = (&accum.field_cands, &accum.shims, ws_uses_prelude(ws));
        return resolve_field_ufcs_rewrites(ws, &ctx, &drafts, fc, sh, (up, syntax_mode));
    }
    let (out, _, map) = assemble_draft_mapped(ws, &ctx, &drafts, &[], &[], &[], &accum.shims);
    (out, map)
}

fn collect_unit_edits(
    ws: &LoadedWorkspace,
    unit: &LoadedUnit,
    is_entry: bool,
    (ures, ctx): (&UnitResolution, &LinkCtx<'_>),
    draft_idx: usize,
    accum: &mut LinkAccum,
    local: frontier::LocalEdits,
) -> Vec<(usize, usize, String)> {
    let (src, arena, er) = (
        unit.source.as_str(),
        &unit.parsed.arena,
        local.erased.as_slice(),
    );
    let mut edits = local.declarations;
    collect_expr_edits_cached(src, arena, (ures, ctx, er), draft_idx, accum, &mut edits);
    collect_unit_string_interp_edits(ws, src, arena, is_entry, ures, ctx, er, accum, &mut edits);
    edits.extend(local.types);
    if ws.syntax_mode == SyntaxMode::DotAssign
        && unit.parsed.arena.syntax_mode() == SyntaxMode::Legacy
    {
        collect_legacy_block_local_strip_edits(src, arena, &mut edits);
    }
    apply_erased_decl_spans(er, &mut edits);
    edits
}

fn collect_expr_edits_cached(
    source: &str,
    arena: &AstArena,
    (unit_res, ctx, erased): (&UnitResolution, &LinkCtx<'_>, &[(usize, usize)]),
    draft_idx: usize,
    accum: &mut LinkAccum,
    edits: &mut Vec<(usize, usize, String)>,
) {
    for raw in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        let eid = ExprId(raw);
        let Some(span) = arena.expr_span(eid) else {
            continue;
        };
        let (s, e) = (span.start.as_usize(), span.end.as_usize());
        if span_in_erased(erased, s, e) {
            continue;
        }
        collect_pun_edits(eid, source, arena, unit_res, ctx, accum, edits);
        let Some(res) = unit_res.expr_resolution(eid) else {
            continue;
        };
        if matches!(arena.expr(eid), Some(Expr::StringInterp { .. })) {
            continue;
        }
        let Some(target) = resolve_mangled_or_shim_cached(
            res,
            ctx,
            &mut accum.shims,
            &mut accum.used_names,
            &mut accum.chain_cache,
        ) else {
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
                &mut accum.field_cands,
            ),
            Some(Expr::MethodCall { .. } | Expr::InfixCall { .. }) => {
                collect_call_or_infix_edit(source, arena, unit_res, ctx, (eid, s, e), target, edits)
            }
            _ => {}
        }
    }
}

fn collect_call_or_infix_edit(
    source: &str,
    arena: &AstArena,
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    (eid, s, e): (ExprId, usize, usize),
    target: String,
    edits: &mut Vec<(usize, usize, String)>,
) {
    match arena.expr(eid) {
        Some(Expr::MethodCall {
            receiver, method, ..
        }) => {
            if matches!(
                unit_res.expr_resolution(*receiver),
                Some(Resolution::UnitQual(_))
            ) {
                if let Some(rel) = source.get(s..e).and_then(|sl| sl.find('(')) {
                    push_valid_edit(source, s, s + rel, target, edits);
                }
            } else if let Some((st, en)) =
                find_member_ident_span(source, arena, *receiver, e, *method, ctx.interner)
            {
                push_valid_edit(source, st, en, target, edits);
            }
        }
        Some(Expr::InfixCall { op, lhs, rhs }) => {
            if let (Some(ls), Some(rs)) = (arena.expr_span(*lhs), arena.expr_span(*rhs))
                && let Some(mid) = source.get(ls.end.as_usize()..rs.start.as_usize())
                && let orig = ctx.interner.resolve_or_empty(*op)
                && let Some(rel) = find_ident_offset(mid, orig)
            {
                let start = ls.end.as_usize() + rel;
                push_valid_edit(source, start, start + orig.len(), target, edits);
            }
        }
        _ => {}
    }
}

fn collect_decl_edits_cached(
    unit: &LoadedUnit,
    raw_id: DeclId,
    is_entry: bool,
    (unit_res, ctx): (&UnitResolution, &LinkCtx<'_>),
    recv_cache: &mut MethodRecvCache,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let (source, arena, mut inner) = (&unit.source, &unit.parsed.arena, raw_id);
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
            collect_method_header_edit_cached(
                unit,
                (inner, raw_id),
                (is_entry, *local),
                (*receiver, *name),
                (unit_res, ctx),
                recv_cache,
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
    if !is_entry
        && let Some(new_name) = unit_res
            .decl_def(inner)
            .or_else(|| unit_res.decl_def(raw_id))
            .and_then(|d| ctx.mangled.get(&d))
        && let (Some(span), Some((kw, orig))) = (
            arena.decl_span(inner),
            decl_header_parts(arena, inner, ctx.interner),
        )
        && let Some(slice) = source.get(span.start.as_usize()..span.end.as_usize())
        && let Some(pos) = find_ident_offset(slice, &orig)
    {
        let s = span.start.as_usize();
        push_valid_edit(
            source,
            s,
            s + pos + orig.len(),
            format!("{kw}{new_name}"),
            edits,
        );
    }
}

#[cfg(test)]
#[path = "unit_link_tests.rs"]
mod tests;
