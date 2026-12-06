//! Single-step worklist transitions for expressions, statements, patterns, and
//! nested declarations inside the `@erased` AST checker.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, FieldUpdate, Pat, PatId, Stmt, StmtId,
    StringPart,
};

use super::model::{ErasedRefusal, SpecContext};
use super::walk::{
    WalkState, WalkTask, body_spec_context, check_field_read, check_item_read,
    infer_receiver_struct, is_impure_io_name, push_annot_tasks, push_scoped_params,
    step_bind_targets, step_record_fields, sym_str,
};

pub(super) fn step_expr(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    id: ExprId,
    ctx: SpecContext,
) {
    let Some(expr) = state.ast.expr(id) else {
        return;
    };
    let span = state.ast.expr_span(id).unwrap_or_else(Span::synthetic);
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Float(_)
        | Expr::String(_)
        | Expr::Bool(_)
        | Expr::This
        | Expr::Atom(_)
        | Expr::OpFunc(_)
        | Expr::Error => {}
        Expr::StringInterp { parts, .. } => {
            for part in parts {
                if let StringPart::Hole(hole) = part {
                    stack.push(WalkTask::Expr(*hole, ctx));
                }
            }
        }
        Expr::Name(sym) => check_item_read(state, *sym, span, ctx),
        Expr::Unary { operand, .. } => stack.push(WalkTask::Expr(*operand, ctx)),
        Expr::Binary { lhs, rhs, .. } => {
            stack.push(WalkTask::Expr(*rhs, ctx));
            stack.push(WalkTask::Expr(*lhs, ctx));
        }
        Expr::InfixCall { op, lhs, rhs } => {
            check_item_read(state, *op, span, ctx);
            if ctx.requires_pure_expr() && is_impure_io_name(state.interner, *op) {
                state.refusals.push(ErasedRefusal::ImpureExpr {
                    span,
                    construct: format!("infix call `~{}~`", sym_str(state.interner, *op)),
                });
            }
            stack.push(WalkTask::Expr(*rhs, ctx));
            stack.push(WalkTask::Expr(*lhs, ctx));
        }
        Expr::Is { expr, .. } => stack.push(WalkTask::Expr(*expr, ctx)),
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                stack.push(WalkTask::Expr(*e, ctx));
            }
            stack.push(WalkTask::Expr(*start, ctx));
        }
        Expr::Call { callee, args } => step_call(state, stack, *callee, args, span, ctx),
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => step_method_call(state, stack, *receiver, *method, args, span, ctx, false),
        Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => step_method_call(state, stack, *receiver, *method, args, span, ctx, true),
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            let recv_struct = infer_receiver_struct(state, *receiver);
            check_field_read(state, recv_struct, *field, span, ctx);
            stack.push(WalkTask::Expr(*receiver, ctx));
        }
        Expr::ReadFacet { receiver, .. } => stack.push(WalkTask::Expr(*receiver, ctx)),
        Expr::Index { receiver, index } => {
            stack.push(WalkTask::Expr(*index, ctx));
            stack.push(WalkTask::Expr(*receiver, ctx));
        }
        _ => step_expr_compound(state, stack, expr, ctx),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single method/mut-method walker keeps pure-check and argument dispatch unified"
)]
fn step_method_call(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    receiver: ExprId,
    method: SymId,
    args: &[CallArg],
    span: Span,
    ctx: SpecContext,
    is_mut: bool,
) {
    if is_mut {
        if ctx.requires_pure_expr() {
            state.refusals.push(ErasedRefusal::ImpureExpr {
                span,
                construct: format!("mutating call `*.{}`", sym_str(state.interner, method)),
            });
        }
    } else {
        check_item_read(state, method, span, ctx);
        if ctx.requires_pure_expr() && is_impure_io_name(state.interner, method) {
            state.refusals.push(ErasedRefusal::ImpureExpr {
                span,
                construct: format!("method `{}`", sym_str(state.interner, method)),
            });
        }
    }
    for arg in args {
        push_call_arg(state, stack, arg, ctx);
    }
    stack.push(WalkTask::Expr(receiver, ctx));
}

fn step_expr_compound(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    expr: &Expr,
    ctx: SpecContext,
) {
    match expr {
        Expr::Tuple(items)
        | Expr::Array(items)
        | Expr::ParBool {
            operands: items, ..
        } => {
            for &item in items {
                stack.push(WalkTask::Expr(item, ctx));
            }
        }
        Expr::Record(fields) => step_record_fields(state, stack, fields, ctx, None),
        Expr::Display(DisplayExpr::Set(items)) => {
            for &e in items {
                stack.push(WalkTask::Expr(e, ctx));
            }
        }
        Expr::Display(DisplayExpr::Map(pairs)) => {
            for &(k, v) in pairs {
                stack.push(WalkTask::Expr(v, ctx));
                stack.push(WalkTask::Expr(k, ctx));
            }
        }
        Expr::Block { stmts, tail } => {
            stack.push(WalkTask::PopScope(state.scope_undo.len()));
            if let Some(t) = tail {
                stack.push(WalkTask::Expr(*t, ctx));
            }
            for &s in stmts.iter().rev() {
                stack.push(WalkTask::Stmt(s, ctx));
            }
        }
        Expr::Lambda { params, body } => push_scoped_params(state, stack, params, *body, ctx),
        Expr::With { base, updates } => step_with_expr(state, stack, *base, updates, ctx),
        Expr::WithFacet { base, args, .. } => {
            for arg in args {
                push_call_arg(state, stack, arg, ctx);
            }
            stack.push(WalkTask::Expr(*base, ctx));
        }
        _ => step_expr_control(state, stack, expr, ctx),
    }
}

fn step_expr_control(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    expr: &Expr,
    ctx: SpecContext,
) {
    match expr {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(el) = else_branch {
                stack.push(WalkTask::Expr(*el, ctx));
            }
            stack.push(WalkTask::Expr(*then_branch, ctx));
            stack.push(WalkTask::Expr(*cond, ctx));
        }
        Expr::Else { expr, arms } => {
            for arm in arms {
                stack.push(WalkTask::Expr(arm.body, ctx));
                if let Some(pat) = arm.pat {
                    stack.push(WalkTask::Pat(pat, ctx, None));
                }
            }
            stack.push(WalkTask::Expr(*expr, ctx));
        }
        Expr::Match { scrutinee, arms } => {
            let scrut_struct = infer_receiver_struct(state, *scrutinee);
            for arm in arms {
                stack.push(WalkTask::Expr(arm.body, ctx));
                if let Some(g) = arm.guard {
                    stack.push(WalkTask::Expr(g, ctx));
                }
                stack.push(WalkTask::Pat(arm.pat, ctx, scrut_struct));
            }
            stack.push(WalkTask::Expr(*scrutinee, ctx));
        }
        Expr::For { gens, guard, body } => {
            stack.push(WalkTask::Expr(*body, ctx));
            if let Some(g) = guard {
                stack.push(WalkTask::Expr(*g, ctx));
            }
            for g in gens {
                stack.push(WalkTask::Expr(g.iter, ctx));
            }
        }
        Expr::Loop { body, .. } => stack.push(WalkTask::Expr(*body, ctx)),
        Expr::Annotated { annots, expr } => {
            let inner_ctx = body_spec_context(annots, state.interner).unwrap_or(ctx);
            push_annot_tasks(stack, annots, state.interner, ctx);
            stack.push(WalkTask::Expr(*expr, inner_ctx));
        }
        _ => {}
    }
}

fn step_with_expr(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    base: ExprId,
    updates: &[FieldUpdate],
    ctx: SpecContext,
) {
    let base_struct = infer_receiver_struct(state, base);
    for upd in updates {
        let is_erased_upd =
            upd.path.len() == 1 && state.index.is_erased_record_field(base_struct, upd.path[0]);
        let uctx = if is_erased_upd {
            SpecContext::ErasedExpr
        } else {
            ctx
        };
        stack.push(WalkTask::Expr(upd.value, uctx));
    }
    stack.push(WalkTask::Expr(base, ctx));
}

fn step_call(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    callee: ExprId,
    args: &[CallArg],
    span: Span,
    ctx: SpecContext,
) {
    let ctor_struct = match state.ast.expr(callee) {
        Some(Expr::Name(sym)) => {
            if ctx.requires_pure_expr() && is_impure_io_name(state.interner, *sym) {
                state.refusals.push(ErasedRefusal::ImpureExpr {
                    span,
                    construct: format!("call `{}`", sym_str(state.interner, *sym)),
                });
            }
            state.index.struct_names.contains(sym).then_some(*sym)
        }
        _ => None,
    };
    for arg in args {
        let arg_ctx = match (ctor_struct, arg.label) {
            (Some(s), Some(field)) if state.index.erased_fields.contains(&(s, field)) => {
                SpecContext::ErasedExpr
            }
            _ => ctx,
        };
        push_call_arg(state, stack, arg, arg_ctx);
    }
    stack.push(WalkTask::Expr(callee, ctx));
}

fn push_call_arg(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    arg: &CallArg,
    ctx: SpecContext,
) {
    if let Some(v) = arg.value {
        stack.push(WalkTask::Expr(v, ctx));
    } else if let Some(label) = arg.label {
        check_item_read(state, label, arg.span, ctx);
    }
}

pub(super) fn step_stmt(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    id: StmtId,
    ctx: SpecContext,
) {
    let Some(stmt) = state.ast.stmt(id) else {
        return;
    };
    let span = state.ast.stmt_span(id).unwrap_or_else(Span::synthetic);
    match stmt {
        Stmt::Bind {
            targets, ty, value, ..
        } => step_bind_targets(state, stack, targets, *ty, *value, ctx),
        Stmt::Initial { value, .. }
        | Stmt::While(value)
        | Stmt::Until(value)
        | Stmt::Expr(value) => {
            stack.push(WalkTask::Expr(*value, ctx));
        }
        Stmt::IndexedDef {
            value, boundaries, ..
        } => {
            for b in boundaries {
                stack.push(WalkTask::Expr(b.value, ctx));
            }
            stack.push(WalkTask::Expr(*value, ctx));
        }
        Stmt::Return(vals) => {
            for &v in vals {
                stack.push(WalkTask::Expr(v, ctx));
            }
        }
        Stmt::Push { value, .. } => {
            if ctx.requires_pure_expr() {
                state.refusals.push(ErasedRefusal::ImpureExpr {
                    span,
                    construct: "port push `<-`".to_owned(),
                });
            }
            stack.push(WalkTask::Expr(*value, ctx));
        }
        Stmt::Decl(decl_id) => stack.push(WalkTask::Decl(*decl_id, ctx)),
        Stmt::Break | Stmt::Error => {}
    }
}

pub(super) fn step_pat(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    id: PatId,
    ctx: SpecContext,
    scrut_struct: Option<SymId>,
) {
    let Some(pat) = state.ast.pat(id) else {
        return;
    };
    match pat {
        Pat::Ctor { path, fields } => {
            let ctor = path.last().copied().or(scrut_struct);
            for f in fields {
                check_field_read(state, ctor, f.name, f.span, ctx);
                if let Some(sub) = f.pat {
                    stack.push(WalkTask::Pat(sub, ctx, None));
                }
            }
        }
        Pat::Record(fields) => {
            for f in fields {
                check_field_read(state, scrut_struct, f.name, f.span, ctx);
                if let Some(sub) = f.pat {
                    stack.push(WalkTask::Pat(sub, ctx, None));
                }
            }
        }
        Pat::Tuple(items) | Pat::Or(items) => {
            for &p in items {
                stack.push(WalkTask::Pat(p, ctx, None));
            }
        }
        Pat::List { items, .. } => {
            for &p in items {
                stack.push(WalkTask::Pat(p, ctx, None));
            }
        }
        Pat::Atom {
            fields, positional, ..
        } => {
            for f in fields {
                if let Some(sub) = f.pat {
                    stack.push(WalkTask::Pat(sub, ctx, None));
                }
            }
            for &p in positional {
                stack.push(WalkTask::Pat(p, ctx, None));
            }
        }
        _ => {}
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
    match decl {
        Decl::Annotated { annots, decl } => {
            let inner = body_spec_context(annots, state.interner).unwrap_or(ctx);
            push_annot_tasks(stack, annots, state.interner, ctx);
            stack.push(WalkTask::Decl(*decl, inner));
        }
        Decl::Bind {
            targets, ty, value, ..
        } => step_bind_targets(state, stack, targets, *ty, *value, ctx),
        Decl::Expr(value) => stack.push(WalkTask::Expr(*value, ctx)),
        Decl::Function { params, body, .. } => {
            push_scoped_params(state, stack, params, *body, ctx);
        }
        _ => {}
    }
}
