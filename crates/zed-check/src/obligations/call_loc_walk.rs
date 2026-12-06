//! Exhaustive iterative compound-expression, loop/comprehension, statement,
//! and nested-declaration walkers for [`super::call_loc`].

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, Decl, DeclId, DisplayExpr, Expr, IndexKey, InitTarget, Stmt, StmtId, StringPart,
};

use super::call_loc::{Task, UseRole, WalkCtx, push_annot_tasks, push_arg, seed_param_defaults};
use super::call_loc_hash::{expr_is_tainted, has_annot, peel_annots};

pub(super) fn step_expr_compound(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    expr: &Expr,
    role: UseRole,
) {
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
            stack.push(Task::PopScope);
            stack.push(Task::Expr(*body, UseRole::ReturnValue));
            seed_param_defaults(ctx, stack, params);
            stack.push(Task::EnterScope);
        }
        Expr::Tuple(items)
        | Expr::Array(items)
        | Expr::ParBool {
            operands: items, ..
        } => {
            for &e in items {
                stack.push(Task::Expr(e, role));
            }
        }
        Expr::Record(fields) => {
            for f in fields {
                if let Some(v) = f.value {
                    stack.push(Task::Expr(v, role));
                } else if ctx.is_call_location_sym(f.name) {
                    ctx.record_observation(f.span, role);
                }
            }
        }
        Expr::Display(DisplayExpr::Set(items)) => {
            for &e in items {
                stack.push(Task::Expr(e, role));
            }
        }
        Expr::Display(DisplayExpr::Map(pairs)) => {
            for &(k, v) in pairs {
                stack.push(Task::Expr(v, role));
                stack.push(Task::Expr(k, UseRole::PureValue));
            }
        }
        Expr::StringInterp { parts, .. } => {
            for part in parts {
                if let StringPart::Hole(h) = part {
                    stack.push(Task::Expr(*h, role));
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
    match expr {
        Expr::Annotated {
            annots,
            expr: inner,
        } => {
            push_annot_tasks(stack, annots, ctx.interner);
            let inner_role = if has_annot(annots, ctx.interner, "log") {
                UseRole::DiagnosticSink
            } else {
                role
            };
            stack.push(Task::Expr(*inner, inner_role));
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
        | Expr::Is { expr: operand, .. } => stack.push(Task::Expr(*operand, role)),
        Expr::Index { receiver, index } => {
            stack.push(Task::Expr(*index, UseRole::PureValue));
            stack.push(Task::Expr(*receiver, role));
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
            stack.push(Task::Expr(*base, role));
        }
        Expr::WithFacet { base, args, .. } => {
            for a in args {
                push_arg(ctx, stack, a, UseRole::PureValue);
            }
            stack.push(Task::Expr(*base, role));
        }
        _ => step_expr_scoped(stack, expr, role),
    }
}

fn step_expr_scoped(stack: &mut Vec<Task>, expr: &Expr, role: UseRole) {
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
            stack.push(Task::PopScope);
            stack.push(Task::Expr(*body, role));
            if let Some(sv) = step_var {
                stack.push(Task::BindTaint(*sv, false));
            }
            stack.push(Task::EnterScope);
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
                        stack.push(Task::BindTaint(*sym, false));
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
    match stmt {
        Stmt::Bind { targets, value, .. } => bind_targets_and_rhs(ctx, stack, targets, *value),
        Stmt::Initial { target, value, .. } => {
            let rhs_tainted = expr_is_tainted(ctx.ast, *value, ctx.interner, &ctx.tainted);
            match target {
                InitTarget::Typed { name, .. } => stack.push(Task::BindTaint(*name, rhs_tainted)),
                InitTarget::Names(names) => {
                    for &n in names {
                        stack.push(Task::BindTaint(n, rhs_tainted));
                    }
                }
                InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
                    push_index_keys(stack, keys);
                }
            }
            stack.push(Task::Expr(*value, UseRole::PureValue));
        }
        Stmt::Return(vals) => {
            for &v in vals {
                stack.push(Task::Expr(v, UseRole::ReturnValue));
            }
        }
        Stmt::Expr(v) | Stmt::While(v) | Stmt::Until(v) => {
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
        Stmt::Push { target, value } => {
            let push_role = if target
                .path
                .iter()
                .any(|&s| ctx.is_effective_diagnostic_sink(s))
            {
                UseRole::DiagnosticSink
            } else {
                role
            };
            for &k in &target.keys {
                stack.push(Task::Expr(k, UseRole::PureValue));
            }
            stack.push(Task::Expr(*value, push_role));
        }
        Stmt::Decl(did) => stack.push(Task::Decl(*did)),
        Stmt::Break | Stmt::Error => {}
    }
}

pub(super) fn step_nested_decl(ctx: &mut WalkCtx<'_>, stack: &mut Vec<Task>, id: DeclId) {
    let (annots, inner_id) = peel_annots(ctx.ast, id);
    push_annot_tasks(stack, &annots, ctx.interner);
    match ctx.ast.decl(inner_id) {
        Some(Decl::Bind { targets, value, .. }) => {
            bind_targets_and_rhs(ctx, stack, targets, *value);
        }
        Some(Decl::Push { target, value }) => {
            for &k in &target.keys {
                stack.push(Task::Expr(k, UseRole::PureValue));
            }
            stack.push(Task::Expr(*value, UseRole::PureValue));
        }
        Some(
            Decl::Function {
                name, params, body, ..
            }
            | Decl::Method {
                name, params, body, ..
            },
        ) => {
            let prev_diag = ctx.in_diagnostic_fn;
            let prev_memo = ctx.in_memoized;
            let is_diag_sink = has_annot(&annots, ctx.interner, "diagnostic")
                || has_annot(&annots, ctx.interner, "log");
            let next_diag = is_diag_sink || has_annot(&annots, ctx.interner, "law");
            let next_memo = prev_memo || has_annot(&annots, ctx.interner, "memoized");
            ctx.set_local_diag(*name, is_diag_sink);
            ctx.in_diagnostic_fn = next_diag;
            ctx.in_memoized = next_memo;
            let r = if next_diag {
                UseRole::DiagnosticSink
            } else {
                UseRole::ReturnValue
            };
            stack.push(Task::RestoreFlags(prev_diag, prev_memo));
            stack.push(Task::PopScope);
            stack.push(Task::Expr(*body, r));
            seed_param_defaults(ctx, stack, params);
            stack.push(Task::EnterScope);
        }
        _ => {}
    }
}

fn bind_targets_and_rhs(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    targets: &[BindTarget],
    value: zed_syntax::ast::ExprId,
) {
    let rhs_tainted = expr_is_tainted(ctx.ast, value, ctx.interner, &ctx.tainted);
    let is_direct_alias = matches!(ctx.ast.expr(value), Some(Expr::Name(_))) && rhs_tainted;
    for t in targets {
        if let BindTarget::Name(sym) = t {
            stack.push(Task::BindTaint(*sym, rhs_tainted));
        }
    }
    if ctx.in_memoized && rhs_tainted {
        let sp = ctx.ast.expr_span(value).unwrap_or_else(Span::synthetic);
        ctx.record_observation(sp, UseRole::PureValue);
    } else if !is_direct_alias {
        stack.push(Task::Expr(value, UseRole::PureValue));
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
