//! Structural `struct` declaration lowering, transitive `import` expansion,
//! diamond-import equivalence checking, and field-default validation
//! (`R2-01` `with-update`).
//!
//! All traversals are strictly iterative (`Vec` worklists, zero native
//! recursion).

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Decl, DeclId, ExprId};
use zed_types::{TypeId, format_type, is_equiv};

use crate::diag::E_DUPLICATE_FIELD;
use crate::env::TypeEnv;
use crate::failure::{CheckExpectation, check_subtype_with_repairs};
use crate::infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
pub(crate) use crate::struct_import::{
    RawStructField, StructLowerPlan, collect_raw_fields, collect_raw_struct_fields,
    merge_field_spans,
};
use crate::ty_lower::{lower_builtin_type_name, lower_struct_by_def};

/// Metadata for a single lowered field inside a [`StructInfo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructFieldInfo {
    /// Interned field name.
    pub name: SymId,
    /// Lowered semantic field type.
    pub ty: TypeId,
    /// Optional default value expression from the `struct` declaration.
    pub default: Option<ExprId>,
    /// Source span of the field declaration.
    pub span: Span,
    /// Additional merged imported/overridden field binder spans (`R6-R8-U1`).
    pub alias_spans: Vec<Span>,
    /// Optional source span of the field's type annotation.
    pub ty_span: Option<Span>,
}

/// Lowered structural `struct` declaration metadata stored on [`crate::TypedUnit`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructInfo {
    /// Definition handle of the `struct`.
    pub def_id: DefId,
    /// Interned struct name.
    pub name: SymId,
    /// Expanded fields in declaration order (imported fields first, then own fields).
    pub fields: Vec<StructFieldInfo>,
    /// `O(1)` lookup from field name to its index in [`Self::fields`].
    pub field_index: FastHashMap<SymId, usize>,
    /// Canonical open structural record type `{ f1: T1, ... }`.
    pub record_ty: TypeId,
    /// Source span of the `struct` declaration.
    pub span: Span,
}

/// Grouped prefix tree for `base with { path = expr, ... }` updates.
///
/// Shared between type checking and ZIR/kernel elaboration so nested updates
/// sharing a prefix (e.g., `c.x = 0, c.y = 1`) project and rebuild `c` once.
#[derive(Clone, Debug)]
pub(crate) enum WithNode {
    /// Terminal field replacement referencing `updates[val_idx]`.
    Leaf { val_idx: usize, span: Span },
    /// Grouped nested field updates under a shared prefix field.
    Branch {
        children: Vec<(SymId, WithNode)>,
        span: Span,
    },
}

/// Registers a top-level `Decl::Struct` handle and name index during Pass 1a.
pub fn register_struct_decl(env: &mut TypeEnv, inputs: &CheckInputs<'_>, mut decl_id: DeclId) {
    while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(decl_id) {
        decl_id = *decl;
    }
    let is_top = |def_id: DefId| {
        inputs
            .resolved
            .def(def_id)
            .is_some_and(|info| info.scope == inputs.resolved.root_scope)
    };
    match inputs.ast.decl(decl_id) {
        Some(Decl::Struct { name, .. }) => {
            crate::contracts::members::register(env, inputs, decl_id);
            if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
                env.struct_ast_decls.insert(def_id, decl_id);
                if is_top(def_id) {
                    env.struct_by_name.insert(*name, def_id);
                }
            }
        }
        Some(Decl::TypeAlias { name, ty, .. }) => {
            if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
                env.type_aliases.insert(def_id, *ty);
                if is_top(def_id) {
                    env.type_alias_by_name.insert(*name, def_id);
                }
            }
        }
        _ => {}
    }
}

/// Lowers every registered top-level `struct` and `type` declaration in
/// dependency-first Tarjan SCC order (including recursive `Mu` groups and
/// field-wise struct splitting) so method headers, function signatures, and
/// constructors see canonical semantic types.
pub fn lower_all_structs(env: &mut TypeEnv, inputs: &CheckInputs<'_>, top_decls: &[DeclId]) {
    crate::user_grammar_wire::register_unit_grammars(env, inputs, top_decls);
    crate::rec::lower_all_type_sccs(env, inputs, top_decls);
    crate::infer_decl::spec_decls::lower_all_interfaces(env, inputs, top_decls);
}

/// Resolves a `Type.method(...)` receiver name against lowered `struct`s,
/// `type` aliases, and built-in primitive types.
pub fn resolve_named_receiver_ty(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    receiver: SymId,
) -> TypeId {
    if let Some(&struct_def) = env.struct_by_name.get(&receiver)
        && let Some(ty) = lower_struct_by_def(
            env,
            inputs.ast,
            inputs.resolved,
            inputs.interner,
            struct_def,
        )
    {
        return ty;
    }
    if let Some(&alias_def) = env.type_alias_by_name.get(&receiver)
        && let Some(&cached) = env.lowered_aliases.get(&alias_def)
    {
        return cached;
    }
    inputs
        .interner
        .resolve(receiver)
        .and_then(|s| lower_builtin_type_name(&mut env.arena, s))
        .unwrap_or(env.arena.any)
}

/// Finalizes a lowered `struct`, checking duplicate fields and diamond-import
/// equivalence, interning its canonical open record type, and storing [`StructInfo`].
pub(crate) fn finish_struct_lowering(
    env: &mut TypeEnv,
    interner: &Interner,
    plan: StructLowerPlan,
    field_tys: Vec<TypeId>,
) -> TypeId {
    finish_struct_with_ty(env, interner, plan, field_tys, None)
}

/// Finalizes a lowered recursive `struct` whose canonical type is already a
/// closed contractive `TypeNode::Mu` produced by `TypeArena::mu_group`.
pub(crate) fn finish_recursive_struct_lowering(
    env: &mut TypeEnv,
    interner: &Interner,
    plan: StructLowerPlan,
    field_tys: Vec<TypeId>,
    mu_record_ty: TypeId,
) -> TypeId {
    finish_struct_with_ty(env, interner, plan, field_tys, Some(mu_record_ty))
}

fn finish_struct_with_ty(
    env: &mut TypeEnv,
    interner: &Interner,
    plan: StructLowerPlan,
    field_tys: Vec<TypeId>,
    override_record_ty: Option<TypeId>,
) -> TypeId {
    let sname = interner.resolve(plan.name).unwrap_or("?");
    let mut fields: Vec<StructFieldInfo> = Vec::with_capacity(plan.raw_fields.len());
    let mut seen: FastHashMap<SymId, (usize, bool)> = FastHashMap::default();

    for (raw, fty) in plan.raw_fields.into_iter().zip(field_tys) {
        if let Some((idx, prev_imported)) = seen.get_mut(&raw.name) {
            let was_imported = *prev_imported;
            let from_import = raw.from_import;
            let fname = raw.name;
            let ast_ty = raw.ast_ty;
            if !from_import {
                *prev_imported = false;
            }
            if handle_duplicate_struct_field(
                env,
                interner,
                sname,
                &mut fields[*idx],
                was_imported,
                raw,
                fty,
            ) && !from_import
            {
                crate::where_refine::record_struct_field_refinement(
                    env,
                    plan.def_id,
                    fname,
                    ast_ty,
                );
                crate::arrow_names::sites::record_struct_field_shape(
                    env,
                    plan.def_id,
                    fname,
                    ast_ty,
                );
            }
            continue;
        }
        let idx = fields.len();
        seen.insert(raw.name, (idx, raw.from_import));
        crate::where_refine::record_struct_field_refinement(env, plan.def_id, raw.name, raw.ast_ty);
        crate::arrow_names::sites::record_struct_field_shape(
            env,
            plan.def_id,
            raw.name,
            raw.ast_ty,
        );
        fields.push(StructFieldInfo {
            name: raw.name,
            ty: fty,
            default: raw.default,
            span: raw.span,
            alias_spans: raw.alias_spans,
            ty_span: raw.ty_span,
        });
    }

    let field_index: FastHashMap<SymId, usize> = fields
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name, i))
        .collect();
    let record_ty = override_record_ty.unwrap_or_else(|| {
        let pairs: Vec<(SymId, TypeId)> = fields.iter().map(|f| (f.name, f.ty)).collect();
        env.arena.record(pairs)
    });
    env.struct_defs.insert(
        plan.def_id,
        StructInfo {
            def_id: plan.def_id,
            name: plan.name,
            fields,
            field_index,
            record_ty,
            span: plan.span,
        },
    );
    env.lowered_aliases.insert(plan.def_id, record_ty);
    env.set_def_type(plan.def_id, record_ty);
    record_ty
}

fn handle_duplicate_struct_field(
    env: &mut TypeEnv,
    interner: &Interner,
    sname: &str,
    existing: &mut StructFieldInfo,
    prev_imported: bool,
    raw: RawStructField,
    fty: TypeId,
) -> bool {
    let fname = interner.resolve(raw.name).unwrap_or("?");
    if prev_imported || raw.from_import {
        if is_equiv(&env.arena, existing.ty, fty).unwrap_or(false) {
            merge_field_spans(
                &mut existing.span,
                &mut existing.ty_span,
                &mut existing.alias_spans,
                &raw,
            );
            if (!raw.from_import && raw.default.is_some()) || existing.default.is_none() {
                existing.default = raw.default;
            }
            return true;
        } else {
            let prev_s = format_type(&env.arena, interner, existing.ty);
            let cur_s = format_type(&env.arena, interner, fty);
            env.push_diag(DiagDoc::error(
                E_DUPLICATE_FIELD,
                raw.span,
                format!("conflicting field `{fname}` in struct `{sname}`: `{prev_s}` vs `{cur_s}`"),
            ));
        }
    } else {
        env.push_diag(DiagDoc::error(
            E_DUPLICATE_FIELD,
            raw.span,
            format!("duplicate field `{fname}` in struct `{sname}`"),
        ));
    }
    false
}

/// Checks default value expressions on a lowered `Decl::Struct` in declaration
/// order, exposing earlier sibling fields in scope when bound by the resolver.
pub fn check_struct_defaults(env: &mut TypeEnv, inputs: &CheckInputs<'_>, decl_id: DeclId) {
    let Some(def_id) = inputs.resolved.decl_def(decl_id) else {
        return;
    };
    let Some(info) = env.struct_defs.get(&def_id).cloned() else {
        return;
    };
    let mark = env.begin_tx();
    for field in &info.fields {
        if let Some(def_expr) = field.default {
            let fsh = env
                .arrow_shapes
                .struct_field_shapes
                .get(&(def_id, field.name))
                .cloned();
            if let Some(ref sh) = fsh {
                env.arrow_shapes
                    .set_expected_expr_shape(def_expr, sh.clone());
            }
            let dty = check_expr_iter(
                env,
                inputs,
                def_expr,
                CheckMode::Check(field.ty),
                FnContext::default(),
            );
            let dspan = inputs.ast.expr_span(def_expr).unwrap_or(field.span);
            let exp = CheckExpectation {
                expected: field.ty,
                expr_id: Some(def_expr),
                span: dspan,
                annot_span: field.ty_span,
                context: "struct field default type mismatch",
                is_return: false,
            };
            let _ = check_subtype_with_repairs(env, inputs.interner, inputs.source, dty, exp);
            if let Some(ref sh) = fsh {
                crate::arrow_names::sites::check_expr_arrow_compat(
                    env,
                    inputs,
                    def_expr,
                    sh,
                    dspan,
                    field.ty_span,
                );
            }
            crate::where_refine::check_struct_field_default_refinement(
                env,
                inputs,
                (def_id, field.name, field.ty_span),
                (def_expr, dty, dspan),
            );
        }
        let field_sh = env
            .arrow_shapes
            .struct_field_shapes
            .get(&(def_id, field.name))
            .cloned();
        for sp in field
            .alias_spans
            .iter()
            .copied()
            .chain(std::iter::once(field.span))
        {
            if let Some(fdef) = env.binder_def(field.name, sp) {
                env.set_def_type(fdef, field.ty);
                env.bind_scope_sym(field.name, fdef);
                if let Some(ref sh) = field_sh {
                    env.arrow_shapes.def_shapes.insert(fdef, sh.clone());
                }
            }
        }
    }
    crate::infer_decl::spec_decls::check_struct_laws(env, inputs, decl_id);
    env.rollback_branch_narrowings(mark);
}
