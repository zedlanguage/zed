//! Top-level declaration pre-collection and import binding helpers (Pass 1).

use std::collections::BTreeMap;

use zed_ds::{DiGraphBuilder, NodeId, topo_sort};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, ImportKind, StructField};

use crate::model::{DefId, DefInfo, DefKind, ResolveError, UnitId, Visibility};
use crate::units::{ImportItem, ImportSpec, ImportTarget, PublicLookup, UnitExports};
use crate::walk::{MAX_TYPO_SUGGESTIONS, WalkCtx};

/// Pass 1a: order-independent top-level declarations (preserving `is_top` across `@annot`).
pub(crate) fn collect_top_decls(
    ctx: &mut WalkCtx<'_>,
    top_decls: &[DeclId],
    exports: &mut UnitExports,
) {
    let mut deferred_sigs: Vec<(DeclId, bool, SymId, Span)> = Vec::new();
    for &raw_id in top_decls {
        let mut id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ctx.arena.decl(id) {
            id = *decl;
        }
        let Some(decl) = ctx.arena.decl(id) else {
            continue;
        };
        let span = ctx.arena.decl_span(id).unwrap_or_else(Span::synthetic);
        match decl {
            Decl::Function { local, name, .. } => {
                register_top_value(ctx, id, *name, DefKind::Func, *local, span, true, exports);
            }
            Decl::Method {
                local,
                receiver,
                name,
                ..
            } => {
                let kind = DefKind::Method {
                    receiver: *receiver,
                };
                register_top_value(ctx, id, *name, kind, *local, span, true, exports);
            }
            Decl::Struct {
                local,
                name,
                fields,
                ..
            } => register_top_struct(ctx, id, *name, *local, span, fields, exports),
            Decl::TypeAlias { local, name, .. } | Decl::Interface { local, name, .. } => {
                register_top_type_alias(ctx, id, *name, *local, span, exports);
            }
            Decl::Law { local, name, .. }
            | Decl::Proof {
                local,
                name: Some(name),
                ..
            } => register_top_spec(ctx, id, *name, *local, span, exports),
            Decl::Bind { local, targets, .. } => {
                for &target in targets {
                    if let BindTarget::Name(sym) = target {
                        let k = DefKind::Value;
                        register_top_value(ctx, id, sym, k, *local, span, false, exports);
                    }
                }
            }
            Decl::IndexedDef { local, name, .. } => {
                register_top_value(ctx, id, *name, DefKind::Value, *local, span, false, exports);
            }
            Decl::Signature { local, name, .. } => deferred_sigs.push((id, *local, *name, span)),
            Decl::Import { .. }
            | Decl::Push { .. }
            | Decl::Proof { name: None, .. }
            | Decl::Annotated { .. }
            | Decl::UnitAnnot(_)
            | Decl::Expr(_)
            | Decl::Error => {}
        }
    }

    // Bind standalone signatures only when no matching value/function was declared in this unit.
    for (id, local, name, span) in deferred_sigs {
        if !ctx.env.is_bound_in_current_scope(name) {
            register_top_value(ctx, id, name, DefKind::Value, local, span, false, exports);
        }
    }
}

fn register_top_struct(
    ctx: &mut WalkCtx<'_>,
    id: DeclId,
    name: SymId,
    local: bool,
    span: Span,
    fields: &[StructField],
    exports: &mut UnitExports,
) {
    let vis = vis_of(local);
    match ctx.env.define_type(name, DefKind::Struct, vis, span, true) {
        Ok(struct_def) => {
            ctx.record_decl_def(id, struct_def);
            if local {
                exports.add_local_type(name);
                ctx.record_must_read(struct_def, name);
            } else {
                exports.add_public_type(name, struct_def);
            }
            register_struct_fields(ctx, struct_def, fields);
        }
        Err(err) => ctx.errors.push(err),
    }
}

fn register_top_spec(
    ctx: &mut WalkCtx<'_>,
    decl_id: DeclId,
    name: SymId,
    local: bool,
    span: Span,
    exports: &mut UnitExports,
) {
    let vis = vis_of(local);
    match ctx
        .env
        .define_value(name, DefKind::Value, vis, span, true, false)
    {
        Ok(def_id) => {
            ctx.record_decl_def(decl_id, def_id);
            if local {
                exports.add_local_value(name);
            } else {
                exports.add_public_value(name, def_id);
            }
        }
        Err(err) => ctx.errors.push(err),
    }
}

fn register_top_type_alias(
    ctx: &mut WalkCtx<'_>,
    id: DeclId,
    name: SymId,
    local: bool,
    span: Span,
    exports: &mut UnitExports,
) {
    let vis = vis_of(local);
    match ctx.env.define_type(name, DefKind::Type, vis, span, true) {
        Ok(def_id) => {
            ctx.record_decl_def(id, def_id);
            if local {
                exports.add_local_type(name);
                ctx.record_must_read(def_id, name);
            } else {
                exports.add_public_type(name, def_id);
            }
        }
        Err(err) => ctx.errors.push(err),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "registers a top-level value/func/method def and updates export tables atomically"
)]
fn register_top_value(
    ctx: &mut WalkCtx<'_>,
    decl_id: DeclId,
    name: SymId,
    kind: DefKind,
    local: bool,
    span: Span,
    overloadable: bool,
    exports: &mut UnitExports,
) {
    let vis = vis_of(local);
    match ctx
        .env
        .define_value(name, kind, vis, span, true, overloadable)
    {
        Ok(def_id) => {
            ctx.record_decl_def(decl_id, def_id);
            if local {
                exports.add_local_value(name);
                ctx.record_must_read(def_id, name);
            } else if matches!(kind, DefKind::Method { .. }) {
                exports.add_public_method(name, def_id);
            } else if overloadable {
                exports.add_public_func(name, def_id);
            } else {
                exports.add_public_value(name, def_id);
            }
        }
        Err(err) => ctx.errors.push(err),
    }
}

fn register_struct_fields(ctx: &mut WalkCtx<'_>, owner: DefId, fields: &[StructField]) {
    let scope = ctx.env.current_scope();
    let unit = ctx.env.current_unit();
    for field in fields {
        if let StructField::Typed {
            local, name, span, ..
        } = field
        {
            let _ = ctx.env.alloc_def(DefInfo {
                name: *name,
                kind: DefKind::Field { owner },
                visibility: vis_of(*local),
                unit,
                scope,
                span: *span,
                is_top: false,
            });
        }
    }
}

/// Pass 1b (Tier 3): binds top-level unit qualifiers and selective imports into
/// the unit's import tier (below Tier-2 unit declarations and above Tier-4 prelude).
pub(crate) fn bind_unit_imports(ctx: &mut WalkCtx<'_>, imports: &[ImportSpec]) {
    for spec in imports {
        bind_single_import(ctx, spec);
    }
}

/// Binds a single [`ImportSpec`] into the currently active lexical scope.
pub(crate) fn bind_single_import(ctx: &mut WalkCtx<'_>, spec: &ImportSpec) {
    let Some(target_id) = ctx.units.lookup_path(&spec.path) else {
        ctx.errors.push(ResolveError::UnknownUnit {
            path: spec.path.clone(),
            span: spec.span,
        });
        return;
    };
    match &spec.target {
        ImportTarget::Unit { .. } => {
            if let Some(alias) = spec.qualifier()
                && let Err(err) = ctx.env.define_unit_alias(alias, target_id, spec.span)
            {
                ctx.errors.push(err);
            }
            if let Some(info) = ctx.units.unit(target_id) {
                for (name, methods) in info.exports.all_public_methods() {
                    for &def_id in methods {
                        ctx.env.register_method(name, def_id);
                    }
                }
            }
        }
        ImportTarget::Selective(items) => {
            for item in items {
                bind_selective_item(ctx, target_id, *item);
            }
        }
    }
}

fn bind_selective_item(ctx: &mut WalkCtx<'_>, target_id: UnitId, item: ImportItem) {
    let Some(target) = ctx.units.unit(target_id) else {
        return;
    };
    let val_lookup = target.exports.lookup_public_value(item.original);
    let ty_lookup = target.exports.lookup_public_type(item.original);

    let mut bound_any = false;
    if let PublicLookup::Found(defs) = val_lookup {
        bound_any = true;
        for &orig_def in defs {
            let overloadable = target.exports.is_exported_overloadable(orig_def);
            let is_method = target.exports.is_exported_method(orig_def);
            if let Err(err) =
                ctx.env
                    .bind_selective_value(item.local_name, orig_def, item.span, overloadable)
            {
                ctx.errors.push(err);
            } else if is_method {
                ctx.env.register_method(item.local_name, orig_def);
            }
        }
    }
    if let PublicLookup::Found(ty_def) = ty_lookup {
        bound_any = true;
        ctx.env.bind_selective_type(item.local_name, ty_def);
    }

    if bound_any {
        return;
    }
    if matches!(val_lookup, PublicLookup::Private) || matches!(ty_lookup, PublicLookup::Private) {
        ctx.errors.push(ResolveError::PrivateItem {
            name: item.original,
            unit: target.name,
            span: item.span,
        });
        return;
    }
    let query = ctx.interner.resolve_or_empty(item.original);
    let suggestions = target
        .exports
        .suggest_public(ctx.interner, query, MAX_TYPO_SUGGESTIONS);
    ctx.errors.push(ResolveError::UnknownImportItem {
        unit: target.name,
        item: item.original,
        span: item.span,
        suggestions,
    });
}

const fn vis_of(local: bool) -> Visibility {
    if local {
        Visibility::Local
    } else {
        Visibility::Public
    }
}

/// Converts a [`Decl::Import`] payload into an [`ImportSpec`].
pub(crate) fn import_decl_to_spec(
    path: &[SymId],
    kind: &ImportKind,
    pin: Option<SymId>,
    span: Span,
) -> ImportSpec {
    let target = match kind {
        ImportKind::Unit { alias } => ImportTarget::Unit { alias: *alias },
        ImportKind::Selective { names } => ImportTarget::Selective(
            names
                .iter()
                .map(|&sym| ImportItem {
                    original: sym,
                    local_name: sym,
                    span,
                })
                .collect(),
        ),
    };
    ImportSpec {
        path: path.to_vec(),
        target,
        pin,
        span,
    }
}

/// Extracts all top-level [`ImportSpec`] declarations from a parsed AST module,
/// properly unwrapping `@annot` wrappers without losing import visibility.
#[must_use]
pub fn extract_imports_from_ast(arena: &AstArena, top_decls: &[DeclId]) -> Vec<ImportSpec> {
    let mut specs = Vec::new();
    for &decl_id in top_decls {
        let mut cur = decl_id;
        while let Some(Decl::Annotated { decl, .. }) = arena.decl(cur) {
            cur = *decl;
        }
        if let Some(Decl::Import { path, kind, pin }) = arena.decl(cur) {
            let span = arena.decl_span(cur).unwrap_or_else(Span::synthetic);
            specs.push(import_decl_to_spec(path, kind, *pin, span));
        }
    }
    specs
}

pub use crate::imports_walk::extract_all_imports_from_ast;

/// Verifies that a unit import graph is strictly acyclic in `O((V + E) log V)`
/// using [`zed_ds::DiGraph`] and [`zed_ds::topo_sort`].
pub fn verify_acyclic_imports(edges: &BTreeMap<SymId, Vec<SymId>>) -> Result<(), ResolveError> {
    let mut sym_to_node: BTreeMap<SymId, NodeId> = BTreeMap::new();
    let mut node_to_sym: Vec<SymId> = Vec::new();
    let mut intern_node = |sym: SymId| -> NodeId {
        if let Some(&id) = sym_to_node.get(&sym) {
            return id;
        }
        let id = NodeId(u32::try_from(node_to_sym.len()).unwrap_or(u32::MAX));
        sym_to_node.insert(sym, id);
        node_to_sym.push(sym);
        id
    };

    for (&src, targets) in edges {
        let _ = intern_node(src);
        for &dst in targets {
            let _ = intern_node(dst);
        }
    }

    let mut builder = DiGraphBuilder::with_nodes(node_to_sym.len());
    for (&src, targets) in edges {
        if let Some(&u) = sym_to_node.get(&src) {
            for &dst in targets {
                if let Some(&v) = sym_to_node.get(&dst) {
                    builder.add_edge(u, v);
                }
            }
        }
    }

    let graph = builder.build();
    match topo_sort(&graph) {
        Ok(_) => Ok(()),
        Err(cycle) => {
            let sym = cycle
                .first()
                .and_then(|n| node_to_sym.get(n.index()).copied())
                .unwrap_or(SymId(0));
            Err(ResolveError::ImportCycle(sym))
        }
    }
}
