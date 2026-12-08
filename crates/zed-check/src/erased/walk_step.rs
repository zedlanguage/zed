//! Single-step worklist transitions for expressions, statements, patterns, and
//! nested declarations inside the `@erased` AST checker.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, DisplayExpr, Expr, ExprId, FieldUpdate, IndexKey,
    InitTarget, Stmt, StmtId, StringPart, StructField,
};

use super::model::{ErasedRefusal, SpecContext};
pub(super) use super::nested_decls::step_nested_decl;
use super::walk::{
    CallableOrigin, RecvKind, WalkState, WalkTask, body_spec_context, check_empty_struct_default,
    check_field_read, check_impure_name_use, expr_callable_origin, infer_receiver_kind,
    infer_receiver_struct, push_annot_tasks, push_call_arg, push_expr_with_target, push_index_keys,
    push_indexed_def_tasks, push_push_stmt_tasks, push_scoped_params, resolve_type_kind,
    step_bind_targets, step_call, step_method_call, step_record_fields,
};

pub(super) fn step_expr(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    id: ExprId,
    ctx: SpecContext,
    target: Option<DeclId>,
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
        Expr::Name(sym) => {
            check_item_read(state, *sym, span, ctx);
            check_impure_name_use(state, *sym, span, ctx);
        }
        Expr::Unary { operand, .. } => stack.push(WalkTask::Expr(*operand, ctx)),
        Expr::Binary { lhs, rhs, .. } => {
            stack.push(WalkTask::Expr(*rhs, ctx));
            stack.push(WalkTask::Expr(*lhs, ctx));
        }
        Expr::InfixCall { op, lhs, rhs } => {
            step_infix_call(state, stack, *op, *lhs, *rhs, span, ctx)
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
            let recv_kind = infer_receiver_kind(state, *receiver);
            check_field_read(state, recv_kind, *field, span, ctx);
            stack.push(WalkTask::Expr(*receiver, ctx));
        }
        Expr::ReadFacet { receiver, .. } => stack.push(WalkTask::Expr(*receiver, ctx)),
        Expr::Index { receiver, index } => {
            stack.push(WalkTask::Expr(*index, ctx));
            stack.push(WalkTask::Expr(*receiver, ctx));
        }
        _ => step_expr_compound(state, stack, id, expr, span, ctx, target),
    }
}

fn step_infix_call(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    op: zed_intern::SymId,
    lhs: ExprId,
    rhs: ExprId,
    span: Span,
    ctx: SpecContext,
) {
    check_item_read(state, op, span, ctx);
    if ctx.requires_pure_expr() && state.callable_origin_of_name(op) != CallableOrigin::KnownPure {
        state.refusals.push(ErasedRefusal::ImpureExpr {
            span,
            construct: format!("infix call `~{}~`", sym_str(state.interner, op)),
        });
    }
    if ctx.requires_pure_expr() {
        for &side in &[lhs, rhs] {
            if expr_callable_origin(state, side) == CallableOrigin::UnknownFn {
                let sp = state.ast.expr_span(side).unwrap_or(span);
                state.refusals.push(ErasedRefusal::ImpureExpr {
                    span: sp,
                    construct: "function-valued argument with unknown effect".to_owned(),
                });
            }
        }
    }
    stack.push(WalkTask::Expr(rhs, ctx));
    stack.push(WalkTask::Expr(lhs, ctx));
}

fn step_expr_compound(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    id: ExprId,
    expr: &Expr,
    span: Span,
    ctx: SpecContext,
    target: Option<DeclId>,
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
        Expr::Record(fields) => {
            step_record_fields(state, stack, fields, span, ctx, target);
        }
        Expr::Display(DisplayExpr::Empty) => {
            check_empty_struct_default(state, span, ctx, target);
        }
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
            if stmts.is_empty() && tail.is_none() {
                check_empty_struct_default(state, span, ctx, target);
                return;
            }
            stack.push(WalkTask::PopScope);
            if let Some(t) = tail {
                push_expr_with_target(stack, *t, ctx, target);
            }
            for &s in stmts.iter().rev() {
                stack.push(WalkTask::Stmt(s, ctx));
            }
            stack.push(WalkTask::EnterBlockScope(id));
        }
        Expr::Lambda { params, body } => {
            push_scoped_params(state, stack, params, *body, ctx, None, true);
        }
        Expr::With { base, updates } => step_with_expr(state, stack, *base, updates, ctx),
        Expr::WithFacet { base, args, .. } => {
            for arg in args {
                push_call_arg(state, stack, arg, ctx, false);
            }
            stack.push(WalkTask::Expr(*base, ctx));
        }
        _ => step_expr_control(state, stack, expr, ctx, target),
    }
}

fn step_expr_control(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    expr: &Expr,
    ctx: SpecContext,
    target: Option<DeclId>,
) {
    match expr {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(el) = else_branch {
                push_expr_with_target(stack, *el, ctx, target);
            }
            push_expr_with_target(stack, *then_branch, ctx, target);
            stack.push(WalkTask::Expr(*cond, ctx));
        }
        Expr::Else { expr, arms } => {
            let base_origin = expr_callable_origin(state, *expr);
            for arm in arms.iter().rev() {
                stack.push(WalkTask::PopScope);
                push_expr_with_target(stack, arm.body, ctx, target);
                if let Some(pat) = arm.pat {
                    stack.push(WalkTask::Pat(pat, ctx, None, base_origin));
                }
                stack.push(WalkTask::EnterScope);
            }
            push_expr_with_target(stack, *expr, ctx, target);
        }
        Expr::Match { scrutinee, arms } => {
            let scrut_kind = infer_receiver_kind(state, *scrutinee);
            let scrut_origin = expr_callable_origin(state, *scrutinee);
            for arm in arms.iter().rev() {
                stack.push(WalkTask::PopScope);
                push_expr_with_target(stack, arm.body, ctx, target);
                if let Some(g) = arm.guard {
                    stack.push(WalkTask::Expr(g, ctx));
                }
                stack.push(WalkTask::Pat(arm.pat, ctx, scrut_kind, scrut_origin));
                stack.push(WalkTask::EnterScope);
            }
            stack.push(WalkTask::Expr(*scrutinee, ctx));
        }
        Expr::For { gens, guard, body } => step_for_expr(stack, gens, *guard, *body, ctx),
        Expr::Loop { step_var, body } => {
            stack.push(WalkTask::PopScope);
            stack.push(WalkTask::Expr(*body, ctx));
            if let Some(sv) = step_var {
                stack.push(WalkTask::BindLocal(
                    *sv,
                    None,
                    false,
                    CallableOrigin::KnownPure,
                ));
            }
            stack.push(WalkTask::EnterScope);
        }
        Expr::Annotated { annots, expr } => {
            // NEVER upgrade `SpecContext::Runtime` inside a value-producing
            // expression annotation (`1 + (@erased s.ghost)` must fail closed).
            let inner_ctx = if ctx.allows_erased_read() {
                body_spec_context(annots, state.interner).unwrap_or(ctx)
            } else {
                ctx
            };
            push_annot_tasks(stack, annots, state.interner, ctx);
            push_expr_with_target(stack, *expr, inner_ctx, target);
        }
        _ => {}
    }
}

fn step_for_expr(
    stack: &mut Vec<WalkTask>,
    gens: &[zed_syntax::ast::ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    ctx: SpecContext,
) {
    stack.push(WalkTask::PopScope);
    stack.push(WalkTask::Expr(body, ctx));
    if let Some(g) = guard {
        stack.push(WalkTask::Expr(g, ctx));
    }
    for g in gens.iter().rev() {
        for b in &g.binders {
            if let BindTarget::Name(sym) = b {
                stack.push(WalkTask::BindForElem(*sym, g.iter));
            }
        }
        stack.push(WalkTask::Expr(g.iter, ctx));
    }
    stack.push(WalkTask::EnterScope);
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
        } => step_bind_targets(state, stack, targets, *ty, *value, ctx, false),
        Stmt::Initial { target, value, .. } => step_initial_stmt(state, stack, target, *value, ctx),
        Stmt::Expr(value) => {
            if let Some(Expr::Annotated { annots, expr }) = state.ast.expr(*value)
                && !ctx.allows_erased_read()
                && let Some(sc) = body_spec_context(annots, state.interner)
            {
                push_annot_tasks(stack, annots, state.interner, ctx);
                stack.push(WalkTask::Expr(*expr, sc));
            } else {
                stack.push(WalkTask::Expr(*value, ctx));
            }
        }
        Stmt::While(value) | Stmt::Until(value) | Stmt::Emit { value, .. } => {
            stack.push(WalkTask::Expr(*value, ctx));
        }
        Stmt::IndexedDef {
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
        Stmt::Return(vals) => {
            if ctx.allows_erased_read() && !state.fn_ctx.allows_erased_read() {
                state.refusals.push(ErasedRefusal::ImpureExpr {
                    span,
                    construct: "early `return` from `@erased` subexpression in runtime function"
                        .to_owned(),
                });
            }
            let ret_ctx = state.fn_ctx;
            let ret_struct = (vals.len() == 1).then_some(state.fn_ret_struct).flatten();
            for &v in vals {
                push_expr_with_target(stack, v, ret_ctx, ret_struct);
            }
        }
        Stmt::Push { target, value } => {
            push_push_stmt_tasks(state, stack, target, *value, span, ctx);
        }
        Stmt::Decl(decl_id) => stack.push(WalkTask::Decl(*decl_id, ctx)),
        Stmt::Break | Stmt::Error => {}
    }
}

fn step_initial_stmt(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    target: &InitTarget,
    value: ExprId,
    ctx: SpecContext,
) {
    let rhs_origin = expr_callable_origin(state, value);
    let mut init_struct = None;
    match target {
        InitTarget::Typed { name, ty } => {
            let k = resolve_type_kind(state.ast, &state.struct_scope, *ty);
            if let Some(RecvKind::Struct(s)) = k {
                init_struct = Some(s);
            }
            let init_origin = if rhs_origin == CallableOrigin::UnknownParam
                && super::walk::type_contains_arrow(
                    state.ast,
                    state.index,
                    Some(&state.struct_scope),
                    *ty,
                ) {
                CallableOrigin::UnknownFn
            } else {
                rhs_origin
            };
            stack.push(WalkTask::BindLocal(*name, k, false, init_origin));
        }
        InitTarget::Names(names) => {
            let inferred = (names.len() == 1)
                .then(|| infer_receiver_kind(state, value))
                .flatten();
            for &n in names {
                stack.push(WalkTask::BindLocal(n, inferred, false, rhs_origin));
            }
        }
        InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
            push_index_keys(stack, keys, ctx);
        }
    }
    push_expr_with_target(stack, value, ctx, init_struct);
}

pub(super) fn check_item_read(state: &mut WalkState<'_>, sym: SymId, span: Span, ctx: SpecContext) {
    let (is_erased, owner) = if state.local_erased_items.contains(&sym) {
        (true, "local")
    } else if state.var_structs.contains_key(&sym) {
        (false, "")
    } else if state.index.erased_items.contains(&sym) {
        (true, "unit")
    } else {
        (false, "")
    };
    if !is_erased {
        return;
    }
    if ctx.allows_erased_read() {
        state.spec_reads_verified += 1;
        return;
    }
    state.refusals.push(ErasedRefusal::RuntimeRead {
        span,
        owner: owner.to_owned(),
        field: sym_str(state.interner, sym).to_owned(),
        is_field: false,
    });
}

pub(super) fn sym_str(interner: &Interner, sym: SymId) -> &str {
    interner.resolve(sym).unwrap_or("_")
}

pub(super) fn push_nested_decl_exprs(ast: &AstArena, mut cur: DeclId, out: &mut Vec<ExprId>) {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
        cur = *decl;
    }
    match ast.decl(cur) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            out.push(*body);
            out.extend(params.iter().filter_map(|p| p.default));
        }
        Some(Decl::Struct { fields, .. }) => {
            for f in fields {
                if let StructField::Typed {
                    default: Some(d), ..
                } = f
                {
                    out.push(*d);
                }
            }
        }
        Some(Decl::Bind { value, .. } | Decl::Expr(value)) => out.push(*value),
        Some(Decl::Push { target, value }) => {
            out.push(*value);
            out.extend(target.keys.iter().copied());
        }
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => {
            out.push(*value);
            for k in keys {
                match *k {
                    IndexKey::Bound { iter, .. } => out.push(iter),
                    IndexKey::Expr { expr, .. } => out.push(expr),
                }
            }
            for b in boundaries {
                out.push(b.value);
                for k in &b.keys {
                    match *k {
                        IndexKey::Bound { iter, .. } => out.push(iter),
                        IndexKey::Expr { expr, .. } => out.push(expr),
                    }
                }
            }
        }
        _ => {}
    }
}
