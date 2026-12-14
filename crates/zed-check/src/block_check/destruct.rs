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
    if let Some(zed_syntax::ast::Stmt::Bind { ty: Some(tid), .. }) = inputs.ast.stmt(sid) {
        if let Some(ex) = env.refined_metas.get(tid).cloned() {
            env.bind_refined.insert(span, ex);
        }
        crate::arrow_names::sites::record_bind_shape(env, *tid, span, value);
    }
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
    crate::codec::surface::bind(env, inputs, targets, val_expr, stmt_span);
    let bind_ex = env.bind_refined.remove(&stmt_span);
    let ann_shape = env.arrow_shapes.bind_shapes.remove(&stmt_span);
    crate::typed_holes::finish_bind_hole_if_any(env, inputs, stmt_span, val_ty);
    let vspan_esc = inputs.ast.expr_span(val_expr).unwrap_or(stmt_span);
    crate::where_refine::check_refined_fn_value_escape(
        env,
        inputs,
        val_expr,
        vspan_esc,
        ann_ty.map(|(_, s)| s),
    );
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
        bind_record_targets(env, inputs, targets, &fields, val_ty, val_expr, stmt_span);
        env.blocks.record_destructs.insert(stmt_span, fields);
        return;
    }
    let ve = Some(val_expr);
    crate::infer_ctrl::wild::bind_targets_inner(env, inputs, targets, val_ty, ve, stmt_span, true);
    crate::arrow_names::sites::finish_bind_arrow_shape(
        env,
        inputs,
        targets,
        ann_shape,
        val_expr,
        stmt_span,
        ann_ty.map(|(_, s)| s),
    );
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
    val_expr: ExprId,
    span: Span,
) {
    let pure = without_atoms(&mut env.arena, ty);
    let rhs_shape = crate::arrow_names::sites::resolve_expr_shape(env, inputs, val_expr);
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
            if let Some(fsh) = rhs_shape.record_field(field)
                && !fsh.is_none()
            {
                env.arrow_shapes.def_shapes.insert(def_id, fsh.clone());
            }
        }
    }
}

/// Finishes a `return` statement inside a callable body, checking subtype,
/// refinement, and [`crate::arrow_names::ArrowNameShape`] compatibility.
pub(crate) fn finish_return_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut [crate::infer::CallableFrame],
    expr_id: Option<ExprId>,
    count: usize,
    span: Span,
    vals: &mut Vec<TypeId>,
) {
    let found = match count {
        0 => env.arena.unit,
        1 => vals.pop().unwrap_or(env.arena.never),
        n => {
            let start = vals.len().saturating_sub(n);
            let items: Vec<TypeId> = vals.drain(start..).collect();
            env.arena.tuple(items)
        }
    };
    let fn_ctx = callables
        .last()
        .map_or_else(crate::infer::FnContext::default, |frame| frame.ctx);
    if !env.unreachable
        && let Some(frame) = callables.last_mut()
    {
        frame.return_tys.push(found);
    }
    if let Some(exp) = fn_ctx.ret_ty {
        let ctx = CheckExpectation {
            expected: exp,
            expr_id,
            span,
            annot_span: fn_ctx.ret_span,
            context: "return type mismatch",
            is_return: true,
        };
        let _ = check_subtype_with_repairs(env, inputs.interner, inputs.source, found, ctx);
        if count == 1
            && let (Some(eid), Some(ret_span)) = (expr_id, fn_ctx.ret_span)
        {
            let fn_def = callables.last().and_then(|frame| frame.fn_def);
            let vspan = inputs.ast.expr_span(eid).unwrap_or(span);
            crate::where_refine::check_fn_ret_refinement(
                env, inputs, fn_def, eid, found, vspan, ret_span,
            );
            crate::arrow_names::sites::check_fn_ret_arrow_compat(
                env,
                inputs,
                fn_def,
                eid,
                vspan,
                Some(ret_span),
            );
        }
    }
}
