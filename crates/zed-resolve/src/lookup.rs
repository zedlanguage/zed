//! Top-level unit and workspace name resolution producing immutable
//! [`ResolvedUnit`] and [`ResolvedWorkspace`] lookup tables.

use zed_ds::{Arena, DenseMap};
use zed_intern::{StringInterner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId, ExprId, PatId, TypeId};

use crate::imports::{
    bind_unit_imports, collect_top_decls, extract_all_imports_from_ast, extract_imports_from_ast,
};
use crate::model::{
    DefId, DefInfo, OverloadSet, OverloadSetId, Resolution, ResolveError, Scope, ScopeId,
    ScopeKind, UnitId,
};
use crate::prelude::PreludeConfig;
use crate::prelude_load::{
    UnitPreludeSource, bind_unit_prelude_tier, collect_prelude_reach, order_prelude_first,
};
use crate::scopes::LexicalEnv;
use crate::units::{ImportSpec, UnitExports, UnitGraph};
use crate::walk::WalkCtx;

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
    pub overloads: Arena<OverloadSetId, OverloadSet>,
    /// Public export surface and private-name guard of this unit.
    pub exports: UnitExports,
    expr_res: DenseMap<u32, Resolution>,
    type_res: DenseMap<u32, Resolution>,
    pat_res: DenseMap<u32, Resolution>,
    decl_defs: DenseMap<u32, DefId>,
    /// Deterministically sorted resolution errors.
    pub errors: Vec<ResolveError>,
}

impl ResolvedUnit {
    /// Returns the resolution recorded for `expr`, if any.
    #[must_use]
    pub fn expr_resolution(&self, expr: ExprId) -> Option<&Resolution> {
        self.expr_res.get(expr.0)
    }

    /// Returns the resolution recorded for `ty`, if any.
    #[must_use]
    pub fn type_resolution(&self, ty: TypeId) -> Option<&Resolution> {
        self.type_res.get(ty.0)
    }

    /// Returns the resolution recorded for `pat`, if any.
    #[must_use]
    pub fn pat_resolution(&self, pat: PatId) -> Option<&Resolution> {
        self.pat_res.get(pat.0)
    }

    /// Returns the primary [`DefId`] allocated for declaration `decl`, if any.
    #[must_use]
    pub fn decl_def(&self, decl: DeclId) -> Option<DefId> {
        self.decl_defs.get(decl.0).copied()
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

    /// Borrows an [`OverloadSet`] by handle.
    #[must_use]
    pub fn overload_set(&self, id: OverloadSetId) -> Option<&OverloadSet> {
        self.overloads.get(id)
    }

    /// Iterates over all expression resolutions in deterministic ascending [`ExprId`] order.
    pub fn expr_resolutions(&self) -> impl DoubleEndedIterator<Item = (ExprId, &Resolution)> {
        self.expr_res.iter().map(|(raw, res)| (ExprId(raw), res))
    }

    /// Iterates over all type resolutions in deterministic ascending [`TypeId`] order.
    pub fn type_resolutions(&self) -> impl DoubleEndedIterator<Item = (TypeId, &Resolution)> {
        self.type_res.iter().map(|(raw, res)| (TypeId(raw), res))
    }

    /// Iterates over all pattern resolutions in deterministic ascending [`PatId`] order.
    pub fn pat_resolutions(&self) -> impl DoubleEndedIterator<Item = (PatId, &Resolution)> {
        self.pat_res.iter().map(|(raw, res)| (PatId(raw), res))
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
    expr_res: DenseMap<u32, Resolution>,
    type_res: DenseMap<u32, Resolution>,
    pat_res: DenseMap<u32, Resolution>,
    decl_defs: DenseMap<u32, DefId>,
    /// Errors emitted specifically while resolving this unit.
    pub errors: Vec<ResolveError>,
}

impl UnitResolution {
    /// Returns the resolution recorded for `expr`, if any.
    #[must_use]
    pub fn expr_resolution(&self, expr: ExprId) -> Option<&Resolution> {
        self.expr_res.get(expr.0)
    }

    /// Returns the resolution recorded for `ty`, if any.
    #[must_use]
    pub fn type_resolution(&self, ty: TypeId) -> Option<&Resolution> {
        self.type_res.get(ty.0)
    }

    /// Returns the resolution recorded for `pat`, if any.
    #[must_use]
    pub fn pat_resolution(&self, pat: PatId) -> Option<&Resolution> {
        self.pat_res.get(pat.0)
    }

    /// Returns the primary [`DefId`] allocated for declaration `decl`, if any.
    #[must_use]
    pub fn decl_def(&self, decl: DeclId) -> Option<DefId> {
        self.decl_defs.get(decl.0).copied()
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
    pub overloads: Arena<OverloadSetId, OverloadSet>,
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
    let mut env = LexicalEnv::with_prelude(prelude);
    let imports = units
        .unit(unit)
        .filter(|u| !u.imports.is_empty())
        .map_or_else(
            || extract_imports_from_ast(arena, top_decls),
            |u| u.imports.clone(),
        );
    let mut unit_res = resolve_single_in_env(
        WorkspaceUnitInput {
            unit,
            arena,
            top_decls,
        },
        &imports,
        interner,
        units,
        UnitPreludeSource::Config(prelude),
        &mut env,
    );
    unit_res.errors.sort_by_key(ResolveError::sort_key);
    ResolvedUnit {
        unit,
        root_scope: unit_res.root_scope,
        defs: env.defs,
        scopes: env.scopes,
        overloads: env.overloads.into_arena(),
        exports: unit_res.exports,
        expr_res: unit_res.expr_res,
        type_res: unit_res.type_res,
        pat_res: unit_res.pat_res,
        decl_defs: unit_res.decl_defs,
        errors: unit_res.errors,
    }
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
///
/// Prelude units and any units they transitively import see only compiler
/// built-ins (`prelude.types` / `prelude.funcs`) so preludes can never close
/// an import cycle.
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
        let unit_res = resolve_single_in_env(inp, &imports, interner, graph, prelude_src, &mut env);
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

fn register_workspace_inputs<'a>(
    graph: &mut UnitGraph,
    inputs: &[WorkspaceUnitInput<'a>],
) -> DenseMap<UnitId, WorkspaceUnitInput<'a>> {
    let mut input_map: DenseMap<UnitId, WorkspaceUnitInput<'a>> =
        DenseMap::with_capacity(inputs.len());
    for &inp in inputs {
        let _ = input_map.insert(inp.unit, inp);
        if graph
            .unit(inp.unit)
            .is_some_and(|info| info.imports.is_empty())
        {
            for spec in extract_imports_from_ast(inp.arena, inp.top_decls) {
                graph.add_import(inp.unit, spec);
            }
        }
    }
    input_map
}

fn build_workspace_topo_graph(
    graph: &UnitGraph,
    input_map: &DenseMap<UnitId, WorkspaceUnitInput<'_>>,
) -> UnitGraph {
    let mut topo = UnitGraph::new();
    for (uid, info) in graph.iter() {
        let tid = topo.add_unit(info.path.clone());
        for cap in info.granted_capabilities.iter() {
            topo.grant_capability(tid, cap);
        }
        for cap in info.required_capabilities.iter() {
            topo.require_capability(tid, cap);
        }
        let mut seen_spans = zed_hash::FastHashSet::default();
        for spec in &info.imports {
            seen_spans.insert(spec.span);
            topo.add_import(tid, spec.clone());
        }
        if let Some(&inp) = input_map.get(uid) {
            for spec in extract_all_imports_from_ast(inp.arena, inp.top_decls) {
                if seen_spans.insert(spec.span) {
                    topo.add_import(tid, spec);
                }
            }
        }
    }
    topo
}

fn resolve_single_in_env(
    input: WorkspaceUnitInput<'_>,
    imports: &[ImportSpec],
    interner: &StringInterner,
    units: &UnitGraph,
    prelude_src: UnitPreludeSource<'_>,
    env: &mut LexicalEnv,
) -> UnitResolution {
    let root_scope = env.enter_scope(ScopeKind::Unit, input.unit, Span::synthetic());
    let mut exports = UnitExports::new();
    let mut ctx = WalkCtx {
        arena: input.arena,
        interner,
        units,
        unit: input.unit,
        env,
        expr_res: DenseMap::with_capacity(input.arena.expr_count()),
        type_res: DenseMap::with_capacity(input.arena.type_count()),
        pat_res: DenseMap::with_capacity(input.arena.pat_count()),
        decl_defs: DenseMap::with_capacity(input.arena.decl_count()),
        prelude_struct_defs: zed_hash::FastHashSet::default(),
        errors: Vec::new(),
    };

    collect_top_decls(&mut ctx, input.top_decls, &mut exports);
    bind_unit_imports(&mut ctx, imports);
    bind_unit_prelude_tier(&mut ctx, prelude_src);
    ctx.resolve_top_decls(input.top_decls);
    ctx.env.exit_scope();
    ctx.errors.sort_by_key(ResolveError::sort_key);

    UnitResolution {
        root_scope,
        exports,
        expr_res: ctx.expr_res,
        type_res: ctx.type_res,
        pat_res: ctx.pat_res,
        decl_defs: ctx.decl_defs,
        errors: ctx.errors,
    }
}
