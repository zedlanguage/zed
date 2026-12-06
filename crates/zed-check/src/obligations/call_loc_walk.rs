//! Exhaustive iterative compound-expression, loop/comprehension, statement,
//! and nested-declaration walkers for [`super::call_loc`].

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, Decl, DeclId, DisplayExpr, Expr, IndexKey, InitTarget, Pat, PatId, Stmt, StmtId,
    StringPart,
};

use super::call_loc::{Task, UseRole, WalkCtx, push_annot_tasks, push_arg, seed_param_defaults};
use super::call_loc_hash::effect::classify_local_rhs_callable;
use super::call_loc_hash::{
    expr_is_tainted, has_annot, is_diag_push_target, is_primed_loop_push, peel_annots,
};

pub(super) fn step_expr_compound(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    expr: &Expr,
    role: UseRole,
) {
    let val_role = role.into_value_role();
    match expr {
        Expr::Block { stmts, tail } => {
            stack.push(Task::PopScope);
            if let Some(t) = tail {
                stack.push(Task::Expr(*t, role));
            }
            for &s in stmts.iter().rev() {
                stack.push(Task::Stmt(s, role));
            }
            stack.push(Task::EnterScope);
        }
        Expr::Lambda { params, body } => {
            let prev_nested = ctx.in_nested_callable;
            stack.push(Task::SetNestedCallable(prev_nested));
            stack.push(Task::PopScope);
            stack.push(Task::Expr(*body, UseRole::ReturnValue));
            seed_param_defaults(ctx, stack, params);
            stack.push(Task::EnterScope);
            stack.push(Task::SetNestedCallable(true));
        }
        Expr::Tuple(items)
        | Expr::Array(items)
        | Expr::ParBool {
            operands: items, ..
        } => {
            for &e in items {
                stack.push(Task::Expr(e, val_role));
            }
        }
        Expr::Record(fields) => {
            for f in fields {
                if let Some(v) = f.value {
                    stack.push(Task::Expr(v, val_role));
                } else if ctx.is_call_location_sym(f.name)
                    || (ctx.env.is_leaking_diag_fn(f.name) && !val_role.allows_diagnostic_sink())
                {
                    ctx.record_observation(f.span, val_role);
                }
            }
        }
        Expr::Display(DisplayExpr::Set(items)) => {
            for &e in items {
                stack.push(Task::Expr(e, val_role));
            }
        }
        Expr::Display(DisplayExpr::Map(pairs)) => {
            for &(k, v) in pairs {
                stack.push(Task::Expr(v, val_role));
                stack.push(Task::Expr(k, UseRole::PureValue));
            }
        }
        Expr::StringInterp { parts, .. } => {
            for part in parts {
                if let StringPart::Hole(h) = part {
                    stack.push(Task::Expr(*h, val_role));
                }
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(el) = else_branch {
                stack.push(Task::Expr(*el, role));
            }
            stack.push(Task::Expr(*then_branch, role));
            stack.push(Task::Expr(*cond, UseRole::PureValue));
        }
        _ => step_expr_ctrl(ctx, stack, expr, role),
    }
}

fn step_expr_ctrl(ctx: &mut WalkCtx<'_>, stack: &mut Vec<Task>, expr: &Expr, role: UseRole) {
    let val_role = role.into_value_role();
    match expr {
        Expr::Annotated {
            annots,
            expr: inner,
        } => {
            push_annot_tasks(stack, annots, ctx.interner);
            // `@log` grants `DiagnosticSink` ONLY in discarded statement position
            // or inside an existing diagnostic sink, never in value position.
            let enter_diag =
                has_annot(annots, ctx.interner, "log") && role.allows_diagnostic_sink();
            let inner_role = if enter_diag {
                UseRole::DiagnosticSink
            } else {
                role
            };
            let set_region = enter_diag && !ctx.in_diag_region;
            if set_region {
                stack.push(Task::SetDiagRegion(false));
            }
            stack.push(Task::Expr(*inner, inner_role));
            if set_region {
                stack.push(Task::SetDiagRegion(true));
            }
        }
        Expr::Unary { operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        }
        | Expr::Is { expr: operand, .. } => stack.push(Task::Expr(*operand, val_role)),
        Expr::Index { receiver, index } => {
            stack.push(Task::Expr(*index, UseRole::PureValue));
            stack.push(Task::Expr(*receiver, val_role));
        }
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                stack.push(Task::Expr(*e, UseRole::PureValue));
            }
            stack.push(Task::Expr(*start, UseRole::PureValue));
        }
        Expr::Else { expr: inner, arms } => {
            for arm in arms.iter().rev() {
                stack.push(Task::PopScope);
                stack.push(Task::Expr(arm.body, role));
                if let Some(pat) = arm.pat {
                    stack.push(Task::UntaintPat(pat));
                }
                stack.push(Task::EnterScope);
            }
            stack.push(Task::Expr(*inner, role));
        }
        Expr::With { base, updates } => {
            for u in updates {
                stack.push(Task::Expr(u.value, UseRole::PureValue));
            }
            stack.push(Task::Expr(*base, val_role));
        }
        Expr::WithFacet { base, args, .. } => {
            for a in args {
                push_arg(ctx, stack, a, UseRole::PureValue);
            }
            stack.push(Task::Expr(*base, val_role));
        }
        _ => step_expr_scoped(ctx, stack, expr, role),
    }
}

fn step_expr_scoped(ctx: &WalkCtx<'_>, stack: &mut Vec<Task>, expr: &Expr, role: UseRole) {
    match expr {
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                stack.push(Task::PopScope);
                stack.push(Task::Expr(arm.body, role));
                if let Some(g) = arm.guard {
                    stack.push(Task::Expr(g, UseRole::PureValue));
                }
                stack.push(Task::UntaintPat(arm.pat));
                stack.push(Task::EnterScope);
            }
            stack.push(Task::Expr(*scrutinee, UseRole::PureValue));
        }
        Expr::Loop { step_var, body } => {
            let prev_d = ctx.diag_loop_depth;
            let next_d = if ctx.in_diag_region {
                prev_d + 1
            } else {
                prev_d
            };
            stack.push(Task::SetDiagLoopDepth(prev_d));
            stack.push(Task::PopScope);
            stack.push(Task::Expr(*body, role));
            if let Some(sv) = step_var {
                stack.push(Task::BindLocal(*sv, false, false, false));
            }
            stack.push(Task::EnterScope);
            stack.push(Task::SetDiagLoopDepth(next_d));
        }
        Expr::For { gens, guard, body } => {
            stack.push(Task::PopScope);
            stack.push(Task::Expr(*body, role));
            if let Some(g) = guard {
                stack.push(Task::Expr(*g, UseRole::PureValue));
            }
            for g in gens.iter().rev() {
                for b in &g.binders {
                    if let BindTarget::Name(sym) = b {
                        stack.push(Task::BindLocal(*sym, false, false, true));
                    }
                }
                stack.push(Task::Expr(g.iter, UseRole::PureValue));
            }
            stack.push(Task::EnterScope);
        }
        _ => {}
    }
}

pub(super) fn step_stmt(ctx: &mut WalkCtx<'_>, stack: &mut Vec<Task>, id: StmtId, role: UseRole) {
    let Some(stmt) = ctx.ast.stmt(id) else {
        return;
    };
    let span = ctx.ast.stmt_span(id).unwrap_or_else(Span::synthetic);
    match stmt {
        Stmt::Bind { targets, value, .. } => bind_targets_and_rhs(ctx, stack, targets, *value),
        Stmt::Initial { target, value, .. } => {
            let rhs_tainted = expr_is_tainted(ctx.ast, *value, ctx.interner, &ctx.env.tainted);
            let (is_impure, is_unk) =
                classify_local_rhs_callable(ctx.ast, ctx.interner, &ctx.env, *value);
            match target {
                InitTarget::Typed { name, .. } => {
                    stack.push(Task::BindLocal(*name, rhs_tainted, is_impure, is_unk));
                }
                InitTarget::Names(names) => {
                    for &n in names {
                        stack.push(Task::BindLocal(n, rhs_tainted, is_impure, is_unk));
                    }
                }
                InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
                    push_index_keys(stack, keys);
                }
            }
            stack.push(Task::Expr(*value, UseRole::PureValue));
        }
        Stmt::Return(vals) => {
            if ctx.in_diag_region && !ctx.in_nested_callable {
                ctx.record_diag_effect(span, "early `return` inside `@diagnostic` / `@log` region");
            }
            for &v in vals {
                stack.push(Task::Expr(v, UseRole::ReturnValue));
            }
        }
        Stmt::Expr(v) => {
            let stmt_role = if role == UseRole::DiagnosticSink {
                UseRole::DiagnosticSink
            } else {
                UseRole::Statement
            };
            stack.push(Task::Expr(*v, stmt_role));
        }
        Stmt::While(v) | Stmt::Until(v) => {
            stack.push(Task::Expr(*v, UseRole::PureValue));
        }
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            for b in boundaries {
                stack.push(Task::Expr(b.value, UseRole::PureValue));
                push_index_keys(stack, &b.keys);
            }
            stack.push(Task::Expr(*value, UseRole::PureValue));
            push_index_keys(stack, keys);
        }
        Stmt::Push { target, value } => step_push_stmt(ctx, stack, target, *value, span, role),
        Stmt::Decl(did) => stack.push(Task::Decl(*did, role)),
        Stmt::Break => {
            if ctx.in_diag_region && !ctx.in_nested_callable && ctx.diag_loop_depth == 0 {
                ctx.record_diag_effect(span, "`break` escaping `@diagnostic` / `@log` region");
            }
        }
        Stmt::Error => {}
    }
}

fn step_push_stmt(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    target: &zed_syntax::ast::PushTarget,
    value: zed_syntax::ast::ExprId,
    span: Span,
    role: UseRole,
) {
    let is_primed = is_primed_loop_push(target, ctx.interner);
    let is_diag_port = is_diag_push_target(target, &ctx.env, ctx.interner);
    if ctx.in_diag_region && !is_primed && !is_diag_port {
        ctx.record_diag_effect(
            span,
            "non-diagnostic external port write inside `@diagnostic` region",
        );
    }
    let push_role = if is_diag_port {
        UseRole::DiagnosticSink
    } else if is_primed {
        role.into_value_role()
    } else {
        UseRole::PureValue
    };
    for &k in &target.keys {
        stack.push(Task::Expr(k, UseRole::PureValue));
    }
    stack.push(Task::Expr(value, push_role));
}

pub(super) fn step_nested_decl(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    id: DeclId,
    role: UseRole,
) {
    let (annots, inner_id) = peel_annots(ctx.ast, id);
    let span = ctx.ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
    push_annot_tasks(stack, &annots, ctx.interner);
    match ctx.ast.decl(inner_id) {
        Some(Decl::Bind { targets, value, .. }) => {
            bind_targets_and_rhs(ctx, stack, targets, *value);
        }
        Some(Decl::Expr(value)) => {
            let is_diag_decl = has_annot(&annots, ctx.interner, "log")
                || has_annot(&annots, ctx.interner, "diagnostic");
            let expr_role = if is_diag_decl || role == UseRole::DiagnosticSink {
                UseRole::DiagnosticSink
            } else {
                UseRole::Statement
            };
            let set_region = is_diag_decl && !ctx.in_diag_region;
            if set_region {
                stack.push(Task::SetDiagRegion(false));
            }
            stack.push(Task::Expr(*value, expr_role));
            if set_region {
                stack.push(Task::SetDiagRegion(true));
            }
        }
        Some(Decl::Push { target, value }) => {
            let is_primed = is_primed_loop_push(target, ctx.interner);
            let is_diag_port = is_diag_push_target(target, &ctx.env, ctx.interner);
            if ctx.in_diag_region && !is_primed && !is_diag_port {
                ctx.record_diag_effect(
                    span,
                    "non-diagnostic external port write inside `@diagnostic` region",
                );
            }
            for &k in &target.keys {
                stack.push(Task::Expr(k, UseRole::PureValue));
            }
            let val_role = if is_diag_port {
                UseRole::DiagnosticSink
            } else {
                UseRole::PureValue
            };
            stack.push(Task::Expr(*value, val_role));
        }
        Some(
            Decl::Function {
                name, params, body, ..
            }
            | Decl::Method {
                name, params, body, ..
            },
        ) => step_nested_fn_decl(ctx, stack, &annots, inner_id, *name, params, *body),
        _ => {}
    }
}

fn step_nested_fn_decl(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    annots: &[zed_syntax::ast::Annot],
    inner_id: DeclId,
    name: zed_intern::SymId,
    params: &[zed_syntax::ast::Param],
    body: zed_syntax::ast::ExprId,
) {
    let prev_diag = ctx.in_diagnostic_fn;
    let prev_memo = ctx.in_memoized;
    let prev_region = ctx.in_diag_region;
    let prev_nested = ctx.in_nested_callable;
    let prev_loop_d = ctx.diag_loop_depth;
    let is_diag_sink =
        has_annot(annots, ctx.interner, "diagnostic") || has_annot(annots, ctx.interner, "log");
    let next_diag = is_diag_sink || has_annot(annots, ctx.interner, "law");
    let next_memo = prev_memo || has_annot(annots, ctx.interner, "memoized");
    let (leaks_loc, is_impure) = ctx
        .env
        .eval_nested_fn_flags(ctx.interner, inner_id, next_diag);
    ctx.env
        .set_local_diag(name, is_diag_sink, leaks_loc, is_impure);
    ctx.in_diagnostic_fn = next_diag;
    ctx.in_memoized = next_memo;
    ctx.in_diag_region = is_diag_sink;
    ctx.in_nested_callable = true;
    ctx.diag_loop_depth = 0;
    let r = if next_diag {
        UseRole::DiagnosticSink
    } else {
        UseRole::ReturnValue
    };
    stack.push(Task::RestoreFlags(
        prev_diag,
        prev_memo,
        prev_region,
        prev_nested,
        prev_loop_d,
    ));
    stack.push(Task::PopScope);
    stack.push(Task::Expr(body, r));
    seed_param_defaults(ctx, stack, params);
    stack.push(Task::EnterScope);
}

fn bind_targets_and_rhs(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    targets: &[BindTarget],
    value: zed_syntax::ast::ExprId,
) {
    let rhs_tainted = expr_is_tainted(ctx.ast, value, ctx.interner, &ctx.env.tainted);
    let (is_impure, is_unk) = classify_local_rhs_callable(ctx.ast, ctx.interner, &ctx.env, value);
    let is_direct_alias = matches!(ctx.ast.expr(value), Some(Expr::Name(_))) && rhs_tainted;
    for t in targets {
        if let BindTarget::Name(sym) = t {
            stack.push(Task::BindLocal(*sym, rhs_tainted, is_impure, is_unk));
        }
    }
    if ctx.in_memoized && rhs_tainted {
        let sp = ctx.ast.expr_span(value).unwrap_or_else(Span::synthetic);
        ctx.record_observation(sp, UseRole::PureValue);
    } else if !is_direct_alias {
        stack.push(Task::Expr(value, UseRole::PureValue));
    }
}

pub(super) fn untaint_pattern(ctx: &mut WalkCtx<'_>, root: PatId) {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ctx.ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym)
            | Pat::Is {
                binder: Some(sym), ..
            } => ctx.env.set_local_var(*sym, false, false, true),
            Pat::Tuple(ps) | Pat::Or(ps) => stack.extend(ps.iter().copied()),
            Pat::Atom {
                fields, positional, ..
            } => {
                stack.extend(positional.iter().copied());
                for f in fields {
                    match f.pat {
                        Some(p) => stack.push(p),
                        None => ctx.env.set_local_var(f.name, false, false, true),
                    }
                }
            }
            Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                for f in fields {
                    match f.pat {
                        Some(p) => stack.push(p),
                        None => ctx.env.set_local_var(f.name, false, false, true),
                    }
                }
            }
            Pat::List { items, rest } => {
                stack.extend(items.iter().copied());
                if let Some(r) = rest {
                    ctx.env.set_local_var(*r, false, false, true);
                }
            }
            _ => {}
        }
    }
}

fn push_index_keys(stack: &mut Vec<Task>, keys: &[IndexKey]) {
    for k in keys {
        match k {
            IndexKey::Bound { iter, .. } => stack.push(Task::Expr(*iter, UseRole::PureValue)),
            IndexKey::Expr { expr, .. } => stack.push(Task::Expr(*expr, UseRole::PureValue)),
        }
    }
}
