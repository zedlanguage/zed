//! Unit-level `@erased` ghost-field & predicate audit (`R6-03/proof-replay`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, Decl, DeclId, Expr, Param, StructField, Type, TypeId,
};

use super::layout::build_erased_layout_plan;
use super::model::{ErasedFieldSpec, ErasedLayoutPlan, ErasedRefusal, SpecContext};
use super::purity::collect_impure_callables;
use super::walk::{
    ErasedIndex, RecvKind, WalkState, body_spec_context, resolve_index_kinds, resolve_type_kind,
    sym_str, walk_annots, walk_expr, walk_expr_with_target, walk_param_defaults,
    walk_top_indexed_def, walk_top_push,
};

/// Result of running [`check_unit_erased`] on a parsed Zed module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErasedUnitReport {
    /// Post-erasure runtime layout plans for every `struct` declared in the unit.
    pub layouts: Vec<ErasedLayoutPlan>,
    /// Collected `@erased` struct fields (including `@erased local ...`).
    pub erased_fields: Vec<ErasedFieldSpec>,
    /// Top-level `@erased` ghost functions, methods, and bindings.
    pub erased_decls: Vec<(SymId, Span)>,
    /// Number of `@erased` reads verified inside specification contexts.
    pub spec_reads_verified: usize,
    /// Structured fail-closed refusals (`E_ERASED_*`).
    pub refusals: Vec<ErasedRefusal>,
    field_lookup: FastHashSet<(SymId, SymId)>,
}

impl ErasedUnitReport {
    /// Returns `true` iff zero `@erased` violations were detected.
    #[must_use]
    pub fn is_ok(&self) -> bool {
        self.refusals.is_empty()
    }

    /// Renders all refusals as structured [`DiagDoc`] values with verified repairs.
    #[must_use]
    pub fn diagnostics(&self) -> Vec<DiagDoc> {
        self.refusals.iter().map(ErasedRefusal::to_diag).collect()
    }

    /// Checks in `O(1)` time with zero allocation whether `(struct_name, field_name)`
    /// is marked `@erased`.
    #[must_use]
    pub fn is_field_erased(&self, struct_name: SymId, field_name: SymId) -> bool {
        self.field_lookup.contains(&(struct_name, field_name))
    }

    /// Finds the [`ErasedLayoutPlan`] for `struct_name`, if declared in this unit.
    #[must_use]
    pub fn layout_for(&self, struct_name: SymId) -> Option<&ErasedLayoutPlan> {
        self.layouts.iter().find(|p| p.struct_name == struct_name)
    }
}

/// Runs the strictly iterative `O(V + E)` `@erased` ghost-field, specification-only
/// read discipline, purity, and zero-byte layout audit over `top_decls`.
#[must_use]
pub fn check_unit_erased(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> ErasedUnitReport {
    let mut index = ErasedIndex::default();
    let mut layouts = Vec::new();
    let mut erased_fields = Vec::new();
    let mut erased_decls = Vec::new();
    let mut refusals = Vec::new();

    collect_unit_index(
        ast,
        top_decls,
        interner,
        &mut index,
        &mut layouts,
        &mut erased_fields,
        &mut erased_decls,
        &mut refusals,
    );

    let mut spec_reads_verified = 0usize;
    for &decl_id in top_decls {
        audit_top_decl(
            ast,
            interner,
            &index,
            decl_id,
            &mut spec_reads_verified,
            &mut refusals,
        );
    }

    ErasedUnitReport {
        layouts,
        erased_fields,
        erased_decls,
        spec_reads_verified,
        refusals,
        field_lookup: index.erased_fields,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single pass-1 unit indexer populates struct layouts, erased sets, and return maps together"
)]
fn collect_unit_index(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    index: &mut ErasedIndex,
    layouts: &mut Vec<ErasedLayoutPlan>,
    erased_fields: &mut Vec<ErasedFieldSpec>,
    erased_decls: &mut Vec<(SymId, Span)>,
    refusals: &mut Vec<ErasedRefusal>,
) {
    let mut pending_struct_fields: Vec<(SymId, SymId, TypeId)> = Vec::new();
    let mut pending_fn_rets: Vec<(SymId, Option<TypeId>)> = Vec::new();
    let mut pending_method_rets: Vec<(SymId, SymId, Option<TypeId>)> = Vec::new();

    for &decl_id in top_decls {
        let (annots, inner_id) = peel_annots(ast, decl_id);
        let inner_span = ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
        match ast.decl(inner_id) {
            Some(Decl::Struct { name, fields, .. }) => {
                index.struct_names.insert(*name);
                collect_struct_erased(
                    ast,
                    interner,
                    *name,
                    fields,
                    &annots,
                    index,
                    &mut pending_struct_fields,
                    layouts,
                    erased_fields,
                    refusals,
                );
            }
            Some(Decl::Function { name, ret_ty, .. }) => {
                pending_fn_rets.push((*name, *ret_ty));
                if has_erased_annot(&annots, interner) {
                    index.erased_items.insert(*name);
                    erased_decls.push((*name, inner_span));
                }
            }
            Some(Decl::Method {
                receiver,
                name,
                ret_ty,
                ..
            }) => {
                pending_method_rets.push((*receiver, *name, *ret_ty));
                if has_erased_annot(&annots, interner) {
                    index.erased_items.insert(*name);
                    erased_decls.push((*name, inner_span));
                }
            }
            Some(Decl::Bind { targets, .. }) if has_erased_annot(&annots, interner) => {
                for target in targets {
                    if let BindTarget::Name(sym) = target {
                        index.erased_items.insert(*sym);
                        erased_decls.push((*sym, inner_span));
                    }
                }
            }
            _ => {}
        }
    }

    resolve_index_kinds(
        ast,
        index,
        &pending_struct_fields,
        &pending_fn_rets,
        &pending_method_rets,
    );
    index.impure_callables = collect_impure_callables(ast, top_decls, interner);
}

#[expect(
    clippy::too_many_arguments,
    reason = "single pass-1 struct collector updates index, layout plans, specs, and refusals together"
)]
fn collect_struct_erased(
    ast: &AstArena,
    interner: &Interner,
    struct_name: SymId,
    fields: &[StructField],
    annots: &[Annot],
    index: &mut ErasedIndex,
    pending_struct_fields: &mut Vec<(SymId, SymId, TypeId)>,
    layouts: &mut Vec<ErasedLayoutPlan>,
    erased_specs: &mut Vec<ErasedFieldSpec>,
    refusals: &mut Vec<ErasedRefusal>,
) {
    let mut declared_fields: FastHashSet<SymId> = FastHashSet::default();
    for f in fields {
        if let StructField::Typed { name, .. } = f {
            declared_fields.insert(*name);
        }
    }
    let erased_set = parse_struct_erased_fields(
        ast,
        interner,
        struct_name,
        annots,
        &declared_fields,
        refusals,
    );

    let mut typed_inputs: Vec<(SymId, bool, bool, u64)> = Vec::new();
    for f in fields {
        let StructField::Typed {
            local,
            name,
            ty,
            span,
            ..
        } = f
        else {
            continue;
        };
        pending_struct_fields.push((struct_name, *name, *ty));
        let is_erased = erased_set.contains(name);
        if is_erased {
            index.erased_fields.insert((struct_name, *name));
            index
                .erased_field_any_owner
                .entry(*name)
                .or_insert(struct_name);
            erased_specs.push(ErasedFieldSpec {
                struct_name,
                field_name: *name,
                is_local: *local,
                ty_name: render_type_brief(ast, *ty, interner),
                span: *span,
            });
        }
        let runtime_size = estimate_runtime_type_bytes(ast, *ty, interner);
        typed_inputs.push((*name, is_erased, *local, runtime_size));
    }

    layouts.push(build_erased_layout_plan(
        struct_name,
        &typed_inputs,
        interner,
    ));
}

fn parse_struct_erased_fields(
    ast: &AstArena,
    interner: &Interner,
    struct_name: SymId,
    annots: &[Annot],
    declared_fields: &FastHashSet<SymId>,
    refusals: &mut Vec<ErasedRefusal>,
) -> FastHashSet<SymId> {
    let mut erased_set: FastHashSet<SymId> = FastHashSet::default();
    for annot in annots {
        if sym_str(interner, annot.name) != "erased" {
            continue;
        }
        if annot.args.is_empty() && !annot.has_parens {
            erased_set.extend(declared_fields.iter().copied());
            continue;
        }
        if annot.args.is_empty() {
            refusals.push(ErasedRefusal::InvalidAnnot {
                span: annot.span,
                detail: "`@erased(...)` requires one or more struct field names".to_owned(),
            });
            continue;
        }
        for arg in &annot.args {
            let field_sym = arg.value.and_then(|eid| match ast.expr(eid) {
                Some(Expr::Name(s)) => Some(*s),
                _ => None,
            });
            let Some(fsym) = field_sym else {
                refusals.push(ErasedRefusal::InvalidAnnot {
                    span: arg.span,
                    detail: "`@erased(...)` arguments must be struct field identifiers".to_owned(),
                });
                continue;
            };
            if !declared_fields.contains(&fsym) {
                refusals.push(ErasedRefusal::InvalidAnnot {
                    span: arg.span,
                    detail: format!(
                        "`@erased` references unknown field `{}` on struct `{}`",
                        sym_str(interner, fsym),
                        sym_str(interner, struct_name)
                    ),
                });
                continue;
            }
            erased_set.insert(fsym);
        }
    }
    erased_set
}

fn resolve_struct_ty(ast: &AstArena, index: &ErasedIndex, ty: Option<TypeId>) -> Option<SymId> {
    match ty.and_then(|t| resolve_type_kind(ast, index, t)) {
        Some(RecvKind::Struct(s)) => Some(s),
        _ => None,
    }
}

fn audit_struct_defaults(state: &mut WalkState<'_>, struct_name: SymId, fields: &[StructField]) {
    for f in fields {
        if let StructField::Typed {
            name: fname,
            default: Some(def_expr),
            ..
        } = f
        {
            let fctx = if state.index.erased_fields.contains(&(struct_name, *fname)) {
                SpecContext::ErasedExpr
            } else {
                SpecContext::Runtime
            };
            walk_expr(state, *def_expr, fctx);
        }
    }
}

fn audit_top_decl(
    ast: &AstArena,
    interner: &Interner,
    index: &ErasedIndex,
    decl_id: DeclId,
    spec_reads_verified: &mut usize,
    refusals: &mut Vec<ErasedRefusal>,
) {
    let (annots, inner_id) = peel_annots(ast, decl_id);
    let body_ctx = body_spec_context(&annots, interner).unwrap_or(SpecContext::Runtime);
    let mut state = WalkState {
        ast,
        interner,
        index,
        var_structs: FastHashMap::default(),
        scope_undo: Vec::new(),
        scope_marks: Vec::new(),
        this_struct: None,
        spec_reads_verified: *spec_reads_verified,
        refusals,
    };

    if let Some(Decl::Method { receiver, .. }) = ast.decl(inner_id)
        && index.struct_names.contains(receiver)
    {
        state.this_struct = Some(*receiver);
    }
    match ast.decl(inner_id) {
        Some(Decl::Struct { name, fields, .. }) => {
            state.this_struct = Some(*name);
            walk_annots(&mut state, &annots, SpecContext::Runtime);
            audit_struct_defaults(&mut state, *name, fields);
        }
        Some(
            Decl::Function {
                params,
                ret_ty,
                body,
                ..
            }
            | Decl::Method {
                params,
                ret_ty,
                body,
                ..
            },
        ) => {
            walk_param_defaults(&mut state, params, body_ctx);
            bind_param_structs(ast, index, params, &mut state.var_structs);
            walk_annots(&mut state, &annots, SpecContext::Runtime);
            let tgt = resolve_struct_ty(ast, index, *ret_ty);
            walk_expr_with_target(&mut state, *body, body_ctx, tgt);
        }
        Some(Decl::Bind { ty, value, .. }) => {
            walk_annots(&mut state, &annots, SpecContext::Runtime);
            let tgt = resolve_struct_ty(ast, index, *ty);
            walk_expr_with_target(&mut state, *value, body_ctx, tgt);
        }
        Some(Decl::Expr(expr)) => {
            walk_annots(&mut state, &annots, SpecContext::Runtime);
            walk_expr(&mut state, *expr, SpecContext::Runtime);
        }
        Some(Decl::Push { target, value }) => {
            walk_annots(&mut state, &annots, SpecContext::Runtime);
            let span = ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
            walk_top_push(&mut state, target, *value, span, body_ctx);
        }
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => {
            walk_annots(&mut state, &annots, SpecContext::Runtime);
            walk_top_indexed_def(&mut state, keys, *value, boundaries, body_ctx);
        }
        _ => {}
    }
    *spec_reads_verified = state.spec_reads_verified;
}

fn bind_param_structs(
    ast: &AstArena,
    index: &ErasedIndex,
    params: &[Param],
    var_structs: &mut FastHashMap<SymId, Option<RecvKind>>,
) {
    for p in params {
        let kind = p.ty.and_then(|t| resolve_type_kind(ast, index, t));
        var_structs.insert(p.name, kind);
    }
}

fn peel_annots(ast: &AstArena, mut decl_id: DeclId) -> (Vec<Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(decl_id) {
        annots.extend(a.iter().cloned());
        decl_id = *decl;
    }
    (annots, decl_id)
}

fn has_erased_annot(annots: &[Annot], interner: &Interner) -> bool {
    annots.iter().any(|a| sym_str(interner, a.name) == "erased")
}

fn estimate_runtime_type_bytes(ast: &AstArena, ty_id: TypeId, interner: &Interner) -> u64 {
    match ast.ty(ty_id) {
        Some(Type::Name(path)) => match path.last().map(|&s| sym_str(interner, s)) {
            Some("bool" | "u8" | "i8") => 1,
            Some("u16" | "i16" | "f16" | "bf16") => 2,
            Some("u32" | "i32" | "f32") => 4,
            Some("int" | "u64" | "i64" | "f64") => 8,
            _ => 8,
        },
        Some(Type::Array(_) | Type::Tuple(_) | Type::Record(_)) => 16,
        _ => 8,
    }
}

fn render_type_brief(ast: &AstArena, mut ty_id: TypeId, interner: &Interner) -> String {
    let mut array_depth = 0usize;
    while let Some(Type::Array(elem)) = ast.ty(ty_id) {
        array_depth += 1;
        ty_id = *elem;
    }
    let base = match ast.ty(ty_id) {
        Some(Type::Name(path)) => path
            .last()
            .map_or("_", |&s| sym_str(interner, s))
            .to_owned(),
        Some(Type::Tuple(elems)) => format!("tuple({})", elems.len()),
        _ => "type".to_owned(),
    };
    if array_depth == 0 {
        return base;
    }
    let mut out = String::with_capacity(base.len() + array_depth * 2);
    for _ in 0..array_depth {
        out.push('[');
    }
    out.push_str(&base);
    for _ in 0..array_depth {
        out.push(']');
    }
    out
}
