//! Strictly iterative `O(|AST|)` discovery of nested `Decl::Struct` and
//! `Decl::TypeAlias` declarations inside function/method/block bodies for
//! `@erased` layout, field-index, and purity checking.

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, Stmt, StmtId,
    StructField,
};

use crate::effects::push_non_block_children;

use super::model::SpecContext;
use super::walk::{
    CallableOrigin, RecvKind, WalkState, WalkTask, audit_struct_defaults, body_spec_context,
    nested_decl_origin, push_annot_tasks, push_indexed_def_tasks, push_push_stmt_tasks,
    push_scoped_params, resolve_type_kind, step_bind_targets,
};

/// Collects every nested `Stmt::Decl(did)` inside `top_decls` whose peeled
/// declaration is `Decl::Struct` or `Decl::TypeAlias` in deterministic source order.
pub(super) fn collect_nested_struct_and_type_decls(
    ast: &AstArena,
    top_decls: &[DeclId],
) -> Vec<DeclId> {
    let mut decl_work: Vec<(DeclId, bool)> = top_decls.iter().rev().map(|&d| (d, true)).collect();
    let mut expr_work: Vec<ExprId> = Vec::new();
    let mut kids: Vec<ExprId> = Vec::new();
    let mut extra: Vec<DeclId> = Vec::new();

    while !decl_work.is_empty() || !expr_work.is_empty() {
        while let Some((raw_did, is_top)) = decl_work.pop() {
            let mut inner = raw_did;
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(inner) {
                inner = *decl;
            }
            let Some(decl) = ast.decl(inner) else {
                continue;
            };
            if !is_top && matches!(decl, Decl::Struct { .. } | Decl::TypeAlias { .. }) {
                extra.push(raw_did);
            }
            push_decl_exprs(decl, &mut expr_work);
        }
        while let Some(eid) = expr_work.pop() {
            let Some(expr) = ast.expr(eid) else {
                continue;
            };
            match expr {
                Expr::Block { stmts, tail } => {
                    if let Some(t) = tail {
                        expr_work.push(*t);
                    }
                    for &sid in stmts.iter().rev() {
                        push_stmt_work(ast, sid, &mut decl_work, &mut expr_work);
                    }
                }
                Expr::Lambda { params, body } => {
                    expr_work.push(*body);
                    for p in params.iter().rev() {
                        if let Some(d) = p.default {
                            expr_work.push(d);
                        }
                    }
                }
                _ => {
                    kids.clear();
                    push_non_block_children(expr, &mut kids);
                    expr_work.extend(kids.iter().rev().copied());
                }
            }
        }
    }
    extra
}

fn push_decl_exprs(decl: &Decl, out: &mut Vec<ExprId>) {
    match decl {
        Decl::Function { params, body, .. } | Decl::Method { params, body, .. } => {
            out.push(*body);
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    out.push(d);
                }
            }
        }
        Decl::Bind { value, .. } | Decl::Expr(value) => out.push(*value),
        Decl::Push { target, value } => {
            out.push(*value);
            out.extend(target.keys.iter().rev().copied());
        }
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => push_indexed_exprs(keys, *value, boundaries, out),
        Decl::Struct { fields, .. } => {
            for f in fields.iter().rev() {
                if let StructField::Typed {
                    default: Some(d), ..
                } = f
                {
                    out.push(*d);
                }
            }
        }
        _ => {}
    }
}

fn push_stmt_work(
    ast: &AstArena,
    sid: StmtId,
    decl_work: &mut Vec<(DeclId, bool)>,
    expr_work: &mut Vec<ExprId>,
) {
    let Some(stmt) = ast.stmt(sid) else {
        return;
    };
    match stmt {
        Stmt::Decl(did) => decl_work.push((*did, false)),
        Stmt::Expr(e) | Stmt::Bind { value: e, .. } | Stmt::While(e) | Stmt::Until(e) => {
            expr_work.push(*e);
        }
        Stmt::Initial { target, value, .. } => {
            expr_work.push(*value);
            if let InitTarget::Indexed { keys, .. } | InitTarget::FrameBoundary { keys, .. } =
                target
            {
                push_index_keys(keys, expr_work);
            }
        }
        Stmt::Return(vs) => expr_work.extend(vs.iter().rev().copied()),
        Stmt::Push { target, value } => {
            expr_work.push(*value);
            expr_work.extend(target.keys.iter().rev().copied());
        }
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => push_indexed_exprs(keys, *value, boundaries, expr_work),
        Stmt::Break | Stmt::Error => {}
    }
}

fn push_indexed_exprs(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    out: &mut Vec<ExprId>,
) {
    for b in boundaries.iter().rev() {
        out.push(b.value);
        push_index_keys(&b.keys, out);
    }
    out.push(value);
    push_index_keys(keys, out);
}

fn push_index_keys(keys: &[IndexKey], out: &mut Vec<ExprId>) {
    for k in keys.iter().rev() {
        match *k {
            IndexKey::Bound { iter, .. } => out.push(iter),
            IndexKey::Expr { expr, .. } => out.push(expr),
        }
    }
}

pub(super) fn step_nested_decl(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    id: DeclId,
    ctx: SpecContext,
) {
    let Some(decl) = state.ast.decl(id) else {
        return;
    };
    let span = state.ast.decl_span(id).unwrap_or_else(Span::synthetic);
    match decl {
        Decl::Annotated { annots, decl } => {
            let inner = body_spec_context(annots, state.interner).unwrap_or(ctx);
            push_annot_tasks(stack, annots, state.interner, ctx);
            stack.push(WalkTask::Decl(*decl, inner));
        }
        Decl::Bind {
            targets, ty, value, ..
        } => {
            step_bind_targets(
                state,
                stack,
                targets,
                *ty,
                *value,
                ctx,
                ctx.allows_erased_read(),
            );
        }
        Decl::Expr(value) => stack.push(WalkTask::Expr(*value, ctx)),
        Decl::Push { target, value } => {
            push_push_stmt_tasks(state, stack, target, *value, span, ctx);
        }
        Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        } => {
            stack.push(WalkTask::BindLocal(
                *name,
                None,
                ctx.allows_erased_read(),
                CallableOrigin::KnownPure,
            ));
            push_indexed_def_tasks(stack, keys, *value, boundaries, ctx);
        }
        Decl::Struct { name, fields, .. } => {
            let prev = state.this_struct;
            state.this_struct = Some(*name);
            audit_struct_defaults(state, *name, fields);
            state.this_struct = prev;
        }
        Decl::Function { .. } | Decl::Method { .. } => {
            step_nested_callable(state, stack, id, decl, ctx);
        }
        _ => {}
    }
}

fn step_nested_callable(
    state: &WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    id: DeclId,
    decl: &Decl,
    ctx: SpecContext,
) {
    let (Decl::Function {
        name,
        params,
        ret_ty,
        body,
        ..
    }
    | Decl::Method {
        name,
        params,
        ret_ty,
        body,
        ..
    }) = decl
    else {
        return;
    };
    let origin = nested_decl_origin(state, id);
    let ret_s = match ret_ty.and_then(|t| resolve_type_kind(state.ast, state.index, t)) {
        Some(RecvKind::Struct(s)) => Some(s),
        _ => None,
    };
    push_scoped_params(state, stack, params, *body, ctx, ret_s);
    stack.push(WalkTask::BindLocal(
        *name,
        None,
        ctx.allows_erased_read(),
        origin,
    ));
}
