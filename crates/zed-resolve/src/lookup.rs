//! Top-level unit and workspace name resolution producing immutable
//! [`ResolvedUnit`] and [`ResolvedWorkspace`] lookup tables.

use std::collections::BTreeMap;

use zed_ds::{Arena, DenseMap};
use zed_intern::{StringInterner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId, ExprId, PatId, TypeId};

pub use crate::overload::{
    CandidateIter, CandidateView, ChainSlice, OverloadArena, OverloadSetView,
};

use crate::imports::{bind_unit_imports, collect_top_decls};
use crate::imports_walk::{build_workspace_topo_graph, register_workspace_inputs};
use crate::model::{
    DefId, DefInfo, OverloadSetId, Resolution, ResolveError, Scope, ScopeId, ScopeKind, UnitId,
};
use crate::prelude::PreludeConfig;
use crate::prelude_load::{
    UnitPreludeSource, bind_unit_prelude_tier, collect_prelude_reach, order_prelude_first,
};
use crate::scope_graph::{ScopeGraph, ScopeGraphView, ScopeRefRecord};
use crate::scope_graph_build::resolve_unit_in_env;
use crate::scopes::LexicalEnv;
use crate::units::{ImportSpec, UnitExports, UnitGraph};
use crate::walk::WalkCtx;

#[derive(Clone, Debug)]
struct ResolutionTables {
    expr_res: DenseMap<u32, Resolution>,
    type_res: DenseMap<u32, Resolution>,
    pat_res: DenseMap<u32, Resolution>,
    decl_defs: DenseMap<u32, DefId>,
    decl_all_defs: DenseMap<u32, Vec<DefId>>,
    call_arg_pun_res: BTreeMap<(u32, u32), Resolution>,
    record_field_pun_res: BTreeMap<(u32, u32), Resolution>,
    struct_import_res: BTreeMap<(u32, u32), Resolution>,
}

/// Immutable resolution tables produced for a single compilation unit.
#[derive(Clone, Debug)]
pub struct ResolvedUnit {
    /// Unit handle resolved.
    pub unit: UnitId,
    /// Root lexical scope for this unit.
    pub root_scope: ScopeId,
    /// Arena of all definitions (prelude + unit + locals).
    pub defs: Arena<DefId, DefInfo>,
    /// Arena of all lexical scopes.
    pub scopes: Arena<ScopeId, Scope>,
    /// Arena of canonical deduplicated overload sets.
    pub overloads: OverloadArena,
    /// Public export surface and private-name guard of this unit.
    pub exports: UnitExports,
    scope_graph: ScopeGraph,
    tables: ResolutionTables,
    /// Deterministically sorted resolution errors.
    pub errors: Vec<ResolveError>,
}

impl ResolvedUnit {
    /// Returns the resolution recorded for `expr`, if any.
    #[must_use]
    pub fn expr_resolution(&self, expr: ExprId) -> Option<&Resolution> {
        self.tables.expr_res.get(expr.0)
    }
    /// Returns the interned [`OverloadSetId`] recorded for a UFCS call/field `expr`, if any.
    #[must_use]
    pub fn expr_ufcs_set(&self, expr: ExprId) -> Option<OverloadSetId> {
        match self.tables.expr_res.get(expr.0) {
            Some(Resolution::Ufcs { candidates, .. }) => Some(*candidates),
            _ => None,
        }
    }
    /// Returns the resolution recorded for `ty`, if any.
    #[must_use]
    pub fn type_resolution(&self, ty: TypeId) -> Option<&Resolution> {
        self.tables.type_res.get(ty.0)
    }
    /// Returns the resolution recorded for `pat`, if any.
    #[must_use]
    pub fn pat_resolution(&self, pat: PatId) -> Option<&Resolution> {
        self.tables.pat_res.get(pat.0)
    }
    /// Returns the primary [`DefId`] allocated for declaration `decl`, if any.
    #[must_use]
    pub fn decl_def(&self, decl: DeclId) -> Option<DefId> {
        self.tables.decl_defs.get(decl.0).copied()
    }
    /// Returns all [`DefId`]s allocated for declaration `decl` (including every
    /// named target of a multi-target `Decl::Bind`).
    #[must_use]
    pub fn decl_all_defs(&self, decl: DeclId) -> &[DefId] {
        self.tables
            .decl_all_defs
            .get(decl.0)
            .map_or(&[], Vec::as_slice)
    }
    /// Returns the resolution recorded for punned call argument `arg_idx` of `expr`.
    #[must_use]
    pub fn call_arg_pun_resolution(&self, expr: ExprId, arg_idx: usize) -> Option<&Resolution> {
        let idx = u32::try_from(arg_idx).ok()?;
        self.tables.call_arg_pun_res.get(&(expr.0, idx))
    }
    /// Returns the resolution recorded for punned record field `field_idx` of `expr`.
    #[must_use]
    pub fn record_field_pun_resolution(
        &self,
        expr: ExprId,
        field_idx: usize,
    ) -> Option<&Resolution> {
        let idx = u32::try_from(field_idx).ok()?;
        self.tables.record_field_pun_res.get(&(expr.0, idx))
    }
    /// Returns the resolution recorded for `StructField::Import` at `field_idx` of `decl`.
    #[must_use]
    pub fn struct_import_resolution(&self, decl: DeclId, field_idx: usize) -> Option<&Resolution> {
        let idx = u32::try_from(field_idx).ok()?;
        self.tables.struct_import_res.get(&(decl.0, idx))
    }
    /// Borrows definition metadata by handle.
    #[must_use]
    pub fn def(&self, id: DefId) -> Option<&DefInfo> {
        self.defs.get(id)
    }
    /// Borrows lexical scope metadata by handle.
    #[must_use]
    pub fn scope(&self, id: ScopeId) -> Option<&Scope> {
        self.scopes.get(id)
    }

    /// Borrows a zero-copy [`OverloadSetView`] by handle.
    #[must_use]
    pub fn overload_set(&self, id: OverloadSetId) -> Option<OverloadSetView<'_>> {
        self.overloads.get(id)
    }

    /// Borrows a zero-copy candidate view of an [`OverloadSetId`] (empty if missing).
    #[must_use]
    pub fn overload_candidates(&self, id: OverloadSetId) -> CandidateView<'_> {
        self.overloads.candidates_of(id)
    }

    /// Borrows the underlying `(chain_id, prefix_slice)` descriptors of `id` in `O(1)`.
    #[must_use]
    pub fn overload_chains(
        &self,
        id: OverloadSetId,
    ) -> Option<(ChainSlice<'_>, Option<ChainSlice<'_>>)> {
        self.overloads.entry_chains(id)
    }

    /// Iterates over all expression resolutions in deterministic ascending [`ExprId`] order.
    pub fn expr_resolutions(&self) -> impl DoubleEndedIterator<Item = (ExprId, &Resolution)> {
        self.tables
            .expr_res
            .iter()
            .map(|(raw, res)| (ExprId(raw), res))
    }
    /// Iterates over all type resolutions in deterministic ascending [`TypeId`] order.
    pub fn type_resolutions(&self) -> impl DoubleEndedIterator<Item = (TypeId, &Resolution)> {
        self.tables
            .type_res
            .iter()
            .map(|(raw, res)| (TypeId(raw), res))
    }
    /// Iterates over all pattern resolutions in deterministic ascending [`PatId`] order.
    pub fn pat_resolutions(&self) -> impl DoubleEndedIterator<Item = (PatId, &Resolution)> {
        self.tables
            .pat_res
            .iter()
            .map(|(raw, res)| (PatId(raw), res))
    }
    pub(crate) fn extra_resolutions(&self) -> impl Iterator<Item = &Resolution> {
        let t = &self.tables;
        t.call_arg_pun_res
            .values()
            .chain(t.record_field_pun_res.values())
            .chain(t.struct_import_res.values())
    }
    /// Resolves a documentation/external reference strictly against public exports.
    #[must_use]
    pub fn lookup_public_doc(&self, name: SymId) -> Option<Vec<DefId>> {
        self.exports.lookup_public_doc(name)
    }
    /// Returns `true` when resolution emitted at least one error.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        !self.errors.is_empty()
    }
    /// Borrows the immutable Scope Graph query view for this resolved unit.
    #[inline]
    #[must_use]
    pub const fn scope_graph(&self) -> ScopeGraphView<'_> {
        self.scope_graph.view(&self.defs, &self.scopes)
    }
}

/// Per-unit AST input slice for multi-unit workspace resolution.
#[derive(Clone, Copy, Debug)]
pub struct WorkspaceUnitInput<'a> {
    /// Unit handle registered in [`UnitGraph`].
    pub unit: UnitId,
    /// Parsed AST arena for this unit.
    pub arena: &'a AstArena,
    /// Top-level declarations of this unit.
    pub top_decls: &'a [DeclId],
}

/// Per-unit resolution tables stored inside [`ResolvedWorkspace`].
#[derive(Clone, Debug)]
pub struct UnitResolution {
    /// Root lexical scope for this unit.
    pub root_scope: ScopeId,
    /// Public export surface of this unit.
    pub exports: UnitExports,
    tables: ResolutionTables,
    /// Errors emitted specifically while resolving this unit.
    pub errors: Vec<ResolveError>,
}

impl UnitResolution {
    /// Returns the resolution recorded for `expr`, if any.
    #[must_use]
    pub fn expr_resolution(&self, expr: ExprId) -> Option<&Resolution> {
        self.tables.expr_res.get(expr.0)
    }

    /// Returns the interned [`OverloadSetId`] recorded for a UFCS call/field `expr`, if any.
    #[must_use]
    pub fn expr_ufcs_set(&self, expr: ExprId) -> Option<OverloadSetId> {
        match self.tables.expr_res.get(expr.0) {
            Some(Resolution::Ufcs { candidates, .. }) => Some(*candidates),
            _ => None,
        }
    }

    /// Returns the resolution recorded for `ty`, if any.
    #[must_use]
    pub fn type_resolution(&self, ty: TypeId) -> Option<&Resolution> {
        self.tables.type_res.get(ty.0)
    }

    /// Returns the resolution recorded for `pat`, if any.
    #[must_use]
    pub fn pat_resolution(&self, pat: PatId) -> Option<&Resolution> {
        self.tables.pat_res.get(pat.0)
    }

    /// Returns the primary [`DefId`] allocated for declaration `decl`, if any.
    #[must_use]
    pub fn decl_def(&self, decl: DeclId) -> Option<DefId> {
        self.tables.decl_defs.get(decl.0).copied()
    }

    /// Returns all [`DefId`]s allocated for declaration `decl`.
    #[must_use]
    pub fn decl_all_defs(&self, decl: DeclId) -> &[DefId] {
        self.tables
            .decl_all_defs
            .get(decl.0)
            .map_or(&[], Vec::as_slice)
    }

    /// Returns the resolution recorded for punned call argument `arg_idx` of `expr`.
    #[must_use]
    pub fn call_arg_pun_resolution(&self, expr: ExprId, arg_idx: usize) -> Option<&Resolution> {
        let idx = u32::try_from(arg_idx).ok()?;
        self.tables.call_arg_pun_res.get(&(expr.0, idx))
    }

    /// Returns the resolution recorded for punned record field `field_idx` of `expr`.
    #[must_use]
    pub fn record_field_pun_resolution(
        &self,
        expr: ExprId,
        field_idx: usize,
    ) -> Option<&Resolution> {
        let idx = u32::try_from(field_idx).ok()?;
        self.tables.record_field_pun_res.get(&(expr.0, idx))
    }

    /// Returns the resolution recorded for `StructField::Import` at `field_idx` of `decl`.
    #[must_use]
    pub fn struct_import_resolution(&self, decl: DeclId, field_idx: usize) -> Option<&Resolution> {
        let idx = u32::try_from(field_idx).ok()?;
        self.tables.struct_import_res.get(&(decl.0, idx))
    }

    pub(crate) fn into_resolved(
        unit: UnitId,
        env: LexicalEnv,
        scope_graph: ScopeGraph,
        res: Self,
    ) -> ResolvedUnit {
        ResolvedUnit {
            unit,
            root_scope: res.root_scope,
            defs: env.defs,
            scopes: env.scopes,
            overloads: env.overloads.into_arena(),
            exports: res.exports,
            scope_graph,
            tables: res.tables,
            errors: res.errors,
        }
    }
}

/// Complete multi-unit resolution output sharing unified workspace-wide handles.
#[derive(Clone, Debug)]
pub struct ResolvedWorkspace {
    /// Dependency-first topological compilation order of all units.
    pub compile_order: Vec<UnitId>,
    /// Workspace-wide definition arena.
    pub defs: Arena<DefId, DefInfo>,
    /// Workspace-wide lexical scope arena.
    pub scopes: Arena<ScopeId, Scope>,
    /// Workspace-wide canonical overload-set arena.
    pub overloads: OverloadArena,
    /// Per-unit resolution tables indexed by [`UnitId`].
    pub units: DenseMap<UnitId, UnitResolution>,
    /// All graph, capability, and per-unit errors in deterministic canonical order.
    pub errors: Vec<ResolveError>,
}

impl ResolvedWorkspace {
    /// Returns `true` if any graph, capability, or unit error was recorded.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        !self.errors.is_empty()
    }

    /// Borrows a zero-copy candidate view of an [`OverloadSetId`] (empty if missing).
    #[must_use]
    pub fn overload_candidates(&self, id: OverloadSetId) -> CandidateView<'_> {
        self.overloads.candidates_of(id)
    }
}

/// Resolves a standalone compilation unit against `prelude`.
#[must_use]
pub fn resolve_unit(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
    prelude: &PreludeConfig,
) -> ResolvedUnit {
    let graph = UnitGraph::new();
    resolve_unit_with_graph(UnitId(0), arena, top_decls, interner, prelude, &graph)
}

/// Resolves a single unit against `prelude` and pre-populated dependency exports in `units`.
#[must_use]
pub fn resolve_unit_with_graph(
    unit: UnitId,
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
    prelude: &PreludeConfig,
    units: &UnitGraph,
) -> ResolvedUnit {
    let env = LexicalEnv::with_prelude(prelude);
    let input = WorkspaceUnitInput {
        unit,
        arena,
        top_decls,
    };
    resolve_unit_in_env(input, interner, prelude, units, &[], env)
}

/// Resolves an entire multi-unit workspace in topological dependency order.
#[must_use]
pub fn resolve_workspace(
    graph: &mut UnitGraph,
    inputs: &[WorkspaceUnitInput<'_>],
    interner: &StringInterner,
    prelude: &PreludeConfig,
) -> ResolvedWorkspace {
    resolve_workspace_with_prelude(graph, inputs, interner, prelude, &[])
}

/// Resolves an entire multi-unit workspace in topological dependency order,
/// injecting public exports from `prelude_units` (or `prelude.unit_*` when
/// `prelude_units` is empty) at Tier 4 for every non-prelude unit.
#[must_use]
pub fn resolve_workspace_with_prelude(
    graph: &mut UnitGraph,
    inputs: &[WorkspaceUnitInput<'_>],
    interner: &StringInterner,
    prelude: &PreludeConfig,
    prelude_units: &[UnitId],
) -> ResolvedWorkspace {
    let input_map = register_workspace_inputs(graph, inputs);
    let mut env = LexicalEnv::with_prelude(prelude);
    let mut resolved_units = DenseMap::with_capacity(graph.len());
    let mut all_errors = Vec::new();

    let topo_graph = build_workspace_topo_graph(graph, &input_map);
    let raw_order = match topo_graph.topo_order() {
        Ok(order) => order,
        Err(errs) => {
            all_errors.extend(errs);
            return ResolvedWorkspace {
                compile_order: Vec::new(),
                defs: env.defs,
                scopes: env.scopes,
                overloads: env.overloads.into_arena(),
                units: resolved_units,
                errors: all_errors,
            };
        }
    };

    let prelude_reach = collect_prelude_reach(&topo_graph, prelude_units);
    let compile_order = order_prelude_first(&raw_order, &prelude_reach);

    for &unit_id in &compile_order {
        let Some(&inp) = input_map.get(unit_id) else {
            continue;
        };
        let imports = graph
            .unit(unit_id)
            .map_or_else(Vec::new, |u| u.imports.clone());
        let prelude_src = if prelude_reach.contains(&unit_id) {
            UnitPreludeSource::None
        } else if !prelude_units.is_empty() {
            UnitPreludeSource::Units(prelude_units)
        } else {
            UnitPreludeSource::Config(prelude)
        };
        let (unit_res, _) =
            resolve_single_in_env(inp, &imports, interner, graph, prelude_src, &mut env);
        if let Some(info) = graph.unit_mut(unit_id) {
            info.exports = unit_res.exports.clone();
        }
        all_errors.extend(unit_res.errors.iter().cloned());
        let _ = resolved_units.insert(unit_id, unit_res);
    }

    all_errors.sort_by_key(ResolveError::sort_key);
    ResolvedWorkspace {
        compile_order,
        defs: env.defs,
        scopes: env.scopes,
        overloads: env.overloads.into_arena(),
        units: resolved_units,
        errors: all_errors,
    }
}

pub(crate) fn resolve_single_in_env(
    input: WorkspaceUnitInput<'_>,
    imports: &[ImportSpec],
    interner: &StringInterner,
    units: &UnitGraph,
    prelude_src: UnitPreludeSource<'_>,
    env: &mut LexicalEnv,
) -> (UnitResolution, Vec<ScopeRefRecord>) {
    // Tier 4 (prelude) < Tier 3 (top-level imports) < Tier 2 (unit top level) < Tier 1 (blocks).
    let _prelude_tier = env.enter_scope(ScopeKind::Prelude, input.unit, Span::synthetic());
    let mut exports = UnitExports::new();
    let mut ctx = WalkCtx::new(input.arena, interner, units, input.unit, env);
    bind_unit_prelude_tier(&mut ctx, prelude_src);
    let _import_tier = ctx
        .env
        .enter_scope(ScopeKind::Unit, input.unit, Span::synthetic());
    bind_unit_imports(&mut ctx, imports);
    let root_scope = ctx
        .env
        .enter_scope(ScopeKind::Unit, input.unit, Span::synthetic());
    collect_top_decls(&mut ctx, input.top_decls, &mut exports);
    ctx.resolve_top_decls(input.top_decls);
    ctx.env.exit_scope();
    ctx.env.exit_scope();
    ctx.env.exit_scope();
    ctx.errors.sort_by_key(ResolveError::sort_key);

    let unit_res = UnitResolution {
        root_scope,
        exports,
        tables: ResolutionTables {
            expr_res: ctx.expr_res,
            type_res: ctx.type_res,
            pat_res: ctx.pat_res,
            decl_defs: ctx.decl_defs,
            decl_all_defs: ctx.decl_all_defs,
            call_arg_pun_res: ctx.call_arg_pun_res,
            record_field_pun_res: ctx.record_field_pun_res,
            struct_import_res: ctx.struct_import_res,
        },
        errors: ctx.errors,
    };
    (unit_res, ctx.ref_records)
}
