//! Default-local / dot-exposed (`R9-04`) block binding typing: records
//! record-destructuring shapes (`{ a, b: x } = r;`, `.{ a, b } = r;`,
//! `{ .a, b } = r;`) and binds each target to its projected field type,
//! falling back to plain / tuple binding typing otherwise.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{BindDestructShape, BindTarget, DeclId, ExprId, StmtId};
use zed_types::{TypeId, record_field_type, without_atoms};

use crate::diag::E_UNKNOWN_FIELD;
use crate::env::TypeEnv;
use crate::failure::{CheckExpectation, check_subtype_with_repairs};
use crate::infer::CheckInputs;

/// Pre-binding hook for `Stmt::Bind`: records `sim = loop { ... }` loop names
/// and, for record destructuring, the projected field name of every target.
pub(crate) fn note_bind_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    sid: StmtId,
    targets: &[BindTarget],
    value: ExprId,
    span: Span,
) {
    crate::gen_check::note_bound_loop(env, inputs, targets, value, span);
    if let Some(meta) = inputs.ast.stmt_dot_meta(sid)
        && let BindDestructShape::Record { fields, .. } = &meta.destruct
    {
        let names: Vec<SymId> = fields.iter().map(|f| f.field).collect();
        env.blocks.record_destructs.insert(span, names);
    }
}

/// Pre-binding hook for block-level `Decl::Bind` (e.g. `@checked { a, b } = r;`).
pub(crate) fn note_decl_bind(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    dspan: Span,
) {
    if let Some(meta) = inputs.ast.decl_dot_meta(decl_id)
        && let BindDestructShape::Record { fields, .. } = &meta.destruct
    {
        let names: Vec<SymId> = fields.iter().map(|f| f.field).collect();
        env.blocks.record_destructs.insert(dspan, names);
    }
}

/// Finishes a checked block binding: applies an optional annotation, then
/// binds record-destructuring targets by field or plain/tuple targets by position.
pub(crate) fn finish_bind_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    ann_ty: Option<(TypeId, Span)>,
    val_expr: ExprId,
    stmt_span: Span,
    vals: &mut Vec<TypeId>,
) {
    let mut val_ty = vals.pop().unwrap_or(env.arena.never);
    let bind_ex = env.bind_refined.remove(&stmt_span);
    if let Some((exp, ann_span)) = ann_ty {
        let vspan = inputs.ast.expr_span(val_expr).unwrap_or(stmt_span);
        let ctx = CheckExpectation {
            expected: exp,
            expr_id: Some(val_expr),
            span: vspan,
            annot_span: Some(ann_span),
            context: "binding type mismatch",
            is_return: false,
        };
        let _ = check_subtype_with_repairs(env, inputs.interner, inputs.source, val_ty, ctx);
        if let Some(ref ex) = bind_ex {
            crate::where_refine::check_extra_refinement(
                env,
                inputs,
                ex,
                val_expr,
                val_ty,
                vspan,
                Some(ann_span),
            );
        }
        val_ty = exp;
    }
    if let Some(fields) = env.blocks.record_destructs.remove(&stmt_span) {
        bind_record_targets(env, inputs, targets, &fields, val_ty, stmt_span);
        env.blocks.record_destructs.insert(stmt_span, fields);
        return;
    }
    let ve = Some(val_expr);
    crate::infer_ctrl::wild::bind_targets_inner(env, inputs, targets, val_ty, ve, stmt_span, true);
    if let [BindTarget::Name(sym)] = targets
        && let Some(def_id) = env.binder_def(*sym, stmt_span)
        && let Some(ex) = bind_ex
            .or_else(|| crate::where_refine::resolve_expr_extra_refinement(env, inputs, val_expr))
    {
        env.def_refined.insert(def_id, ex);
    }
}

fn bind_record_targets(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    fields: &[SymId],
    ty: TypeId,
    span: Span,
) {
    let pure = without_atoms(&mut env.arena, ty);
    for (target, &field) in targets.iter().zip(fields) {
        let Some(fty) = record_field_type(&mut env.arena, pure, field) else {
            let fname = inputs.interner.resolve(field).unwrap_or("?");
            env.push_diag(DiagDoc::error(
                E_UNKNOWN_FIELD,
                span,
                format!(
                    "record destructuring reads field `{fname}`, which is not guaranteed present"
                ),
            ));
            continue;
        };
        if let BindTarget::Name(sym) = *target
            && let Some(def_id) = env.binder_def(sym, span)
        {
            env.set_def_type(def_id, fty);
            env.bind_scope_sym(sym, def_id);
        }
    }
}
