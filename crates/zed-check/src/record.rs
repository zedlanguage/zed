//! Structural `struct` declaration lowering, transitive `import` expansion,
//! diamond-import equivalence checking, and field-default validation
//! (`R2-01` `with-update`).
//!
//! All traversals are strictly iterative (`Vec` worklists, zero native
//! recursion).

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, ExprId, StructField, TypeId as AstTypeId};
use zed_types::{TypeId, format_type, is_equiv};

use crate::diag::{E_DUPLICATE_FIELD, E_UNKNOWN_TYPE};
use crate::env::TypeEnv;
use crate::failure::{CheckExpectation, check_subtype_with_repairs};
use crate::infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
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

/// Unlowered field collected during iterative `struct` `import` expansion.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RawStructField {
    pub(crate) name: SymId,
    pub(crate) ast_ty: AstTypeId,
    pub(crate) default: Option<ExprId>,
    pub(crate) span: Span,
    pub(crate) ty_span: Option<Span>,
    pub(crate) from_import: bool,
}

/// Plan queued onto `ty_lower::LowerCtx` to finish lowering a `struct` without recursion.
#[derive(Clone, Debug)]
pub(crate) struct StructLowerPlan {
    pub(crate) def_id: DefId,
    pub(crate) name: SymId,
    pub(crate) span: Span,
    pub(crate) raw_fields: Vec<RawStructField>,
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
    match inputs.ast.decl(decl_id) {
        Some(Decl::Struct { name, .. }) => {
            if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
                env.struct_ast_decls.insert(def_id, decl_id);
                env.struct_by_name.insert(*name, def_id);
            }
        }
        Some(Decl::TypeAlias { name, ty, .. }) => {
            if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
                env.type_aliases.insert(def_id, *ty);
                env.type_alias_by_name.insert(*name, def_id);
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

/// Iteratively expands `StructField::Import` chains for `root_def` bottom-up
/// per imported struct so intermediate default overrides propagate transitively
/// (`Base -> Mid(override) -> Sub`), reporting cyclic or unknown imports.
pub(crate) fn collect_raw_struct_fields(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    root_def: DefId,
) -> Option<StructLowerPlan> {
    let root_decl = *env.struct_ast_decls.get(&root_def)?;
    let root_span = ast.decl_span(root_decl).unwrap_or_else(Span::synthetic);
    let root_name = match ast.decl(root_decl) {
        Some(Decl::Struct { name, .. }) => *name,
        _ => return None,
    };

    let mut active: FastHashSet<DefId> = FastHashSet::default();
    let mut resolved: FastHashMap<DefId, Vec<RawStructField>> = FastHashMap::default();
    let mut stack: Vec<(DefId, bool)> = vec![(root_def, false)];
    let mut raw_fields = Vec::new();

    while let Some((def_id, ready)) = stack.pop() {
        if def_id != root_def && resolved.contains_key(&def_id) {
            continue;
        }
        if !ready {
            if !active.insert(def_id) {
                continue;
            }
            stack.push((def_id, true));
            push_import_deps(env, ast, interner, def_id, &active, &resolved, &mut stack);
            continue;
        }
        active.remove(&def_id);
        let merged =
            collect_single_struct_raw_fields(env, ast, def_id, &resolved, def_id != root_def);
        if def_id == root_def {
            raw_fields = merged;
        } else {
            resolved.insert(def_id, merged);
        }
    }

    Some(StructLowerPlan {
        def_id: root_def,
        name: root_name,
        span: root_span,
        raw_fields,
    })
}

fn push_import_deps(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    def_id: DefId,
    active: &FastHashSet<DefId>,
    resolved: &FastHashMap<DefId, Vec<RawStructField>>,
    stack: &mut Vec<(DefId, bool)>,
) {
    let Some(&decl_id) = env.struct_ast_decls.get(&def_id) else {
        return;
    };
    let Some(Decl::Struct { fields, .. }) = ast.decl(decl_id) else {
        return;
    };
    for field in fields.iter().rev() {
        let StructField::Import {
            path, span: ispan, ..
        } = field
        else {
            continue;
        };
        let target = (path.len() == 1)
            .then(|| path[0])
            .and_then(|sym| env.struct_by_name.get(&sym).copied());
        if let Some(base_def) = target {
            if active.contains(&base_def) {
                env.push_diag(DiagDoc::error(
                    E_UNKNOWN_TYPE,
                    *ispan,
                    "cyclic `struct` import chain",
                ));
            } else if !resolved.contains_key(&base_def) {
                stack.push((base_def, false));
            }
        } else {
            let display = path
                .iter()
                .map(|&s| interner.resolve(s).unwrap_or("?"))
                .collect::<Vec<_>>()
                .join(".");
            env.push_diag(DiagDoc::error(
                E_UNKNOWN_TYPE,
                *ispan,
                format!("unknown imported struct `{display}`"),
            ));
        }
    }
}

fn collect_single_struct_raw_fields(
    env: &TypeEnv,
    ast: &AstArena,
    def_id: DefId,
    resolved: &FastHashMap<DefId, Vec<RawStructField>>,
    dedup: bool,
) -> Vec<RawStructField> {
    let mut seen: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut out: Vec<RawStructField> = Vec::new();
    let Some(&decl_id) = env.struct_ast_decls.get(&def_id) else {
        return out;
    };
    let Some(Decl::Struct { fields, .. }) = ast.decl(decl_id) else {
        return out;
    };
    for field in fields {
        match field {
            StructField::Typed {
                name,
                ty,
                default,
                span,
                ..
            } => push_or_merge_raw(
                &mut seen,
                &mut out,
                RawStructField {
                    name: *name,
                    ast_ty: *ty,
                    default: *default,
                    span: *span,
                    ty_span: ast.type_span(*ty),
                    from_import: false,
                },
                dedup,
            ),
            StructField::Import { path, .. } => {
                let target = (path.len() == 1)
                    .then(|| path[0])
                    .and_then(|sym| env.struct_by_name.get(&sym).copied());
                if let Some(base_def) = target
                    && let Some(imp_fields) = resolved.get(&base_def)
                {
                    for &ff in imp_fields {
                        let mut imported = ff;
                        imported.from_import = true;
                        push_or_merge_raw(&mut seen, &mut out, imported, dedup);
                    }
                }
            }
        }
    }
    out
}

fn push_or_merge_raw(
    seen: &mut FastHashMap<SymId, usize>,
    out: &mut Vec<RawStructField>,
    ff: RawStructField,
    dedup: bool,
) {
    if !dedup {
        out.push(ff);
        return;
    }
    if let Some(&idx) = seen.get(&ff.name) {
        let existing = &mut out[idx];
        if !ff.from_import {
            existing.from_import = false;
            existing.ast_ty = ff.ast_ty;
            existing.span = ff.span;
            existing.ty_span = ff.ty_span;
        }
        if ff.default.is_some() && (!ff.from_import || existing.default.is_none()) {
            existing.default = ff.default;
        }
    } else {
        seen.insert(ff.name, out.len());
        out.push(ff);
    }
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
            if !raw.from_import {
                *prev_imported = false;
            }
            handle_duplicate_struct_field(
                env,
                interner,
                sname,
                &mut fields[*idx],
                was_imported,
                raw,
                fty,
            );
            continue;
        }
        let idx = fields.len();
        seen.insert(raw.name, (idx, raw.from_import));
        crate::where_refine::record_struct_field_refinement(env, plan.def_id, raw.name, raw.ast_ty);
        fields.push(StructFieldInfo {
            name: raw.name,
            ty: fty,
            default: raw.default,
            span: raw.span,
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
) {
    let fname = interner.resolve(raw.name).unwrap_or("?");
    if prev_imported || raw.from_import {
        if is_equiv(&env.arena, existing.ty, fty).unwrap_or(false) {
            if (!raw.from_import && raw.default.is_some()) || existing.default.is_none() {
                existing.default = raw.default;
            }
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
            crate::where_refine::check_struct_field_default_refinement(
                env,
                inputs,
                (def_id, field.name, field.ty_span),
                (def_expr, dty, dspan),
            );
        }
        if let Some(fdef) = env.binder_def(field.name, field.span) {
            env.set_def_type(fdef, field.ty);
            env.bind_scope_sym(field.name, fdef);
        }
    }
    crate::infer_decl::spec_decls::check_struct_laws(env, inputs, decl_id);
    env.rollback_branch_narrowings(mark);
}
