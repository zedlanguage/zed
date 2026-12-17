//! Iterative AST traversal helpers for external-effect collection, call-graph
//! construction, and post-order expression annotation.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_syntax::ast::{
    AstArena, Decl, DeclId, DisplayExpr, Expr, ExprId, Stmt, StmtId, StringPart,
};

use super::dead_branch::DeadBranchTable;
use super::direct::is_primed_loop_push;

pub(super) fn walk_live_body_exprs(
    ast: &AstArena,
    dead: &DeadBranchTable,
    root: ExprId,
    mut on_expr: impl FnMut(ExprId),
) {
    walk_live_body_items(ast, dead, root, &mut on_expr, |_| {}, |_| {});
}

pub(super) fn walk_live_body_items(
    ast: &AstArena,
    dead: &DeadBranchTable,
    root: ExprId,
    mut on_expr: impl FnMut(ExprId),
    mut on_stmt: impl FnMut(StmtId),
    mut on_dead_root: impl FnMut(ExprId),
) {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        if dead.is_branch_dead(eid) {
            on_dead_root(eid);
            continue;
        }
        on_expr(eid);
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if matches!(expr, Expr::Lambda { .. }) {
            continue;
        }
        if let Expr::Block { stmts, tail } = expr {
            if let Some(t) = tail {
                stack.push(*t);
            }
            for &sid in stmts {
                on_stmt(sid);
                push_stmt_body_exprs(ast, sid, &mut stack);
            }
            continue;
        }
        push_non_block_children(expr, &mut stack);
    }
}

pub(super) fn walk_all_body_items(
    ast: &AstArena,
    root: ExprId,
    mut on_expr: impl FnMut(ExprId),
    mut on_stmt: impl FnMut(StmtId),
) {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        on_expr(eid);
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if matches!(expr, Expr::Lambda { .. }) {
            continue;
        }
        if let Expr::Block { stmts, tail } = expr {
            if let Some(t) = tail {
                stack.push(*t);
            }
            for &sid in stmts {
                on_stmt(sid);
                push_stmt_body_exprs(ast, sid, &mut stack);
            }
            continue;
        }
        push_non_block_children(expr, &mut stack);
    }
}

pub(super) fn stmt_is_non_primed_push(ast: &AstArena, sid: StmtId, interner: &Interner) -> bool {
    match ast.stmt(sid) {
        Some(
            Stmt::Push { target, .. }
            | Stmt::Emit {
                target: Some(target),
                ..
            },
        ) => !is_primed_loop_push(target, interner),
        Some(Stmt::Emit { target: None, .. }) => true,
        Some(&Stmt::Decl(mut did)) => {
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
                did = *decl;
            }
            matches!(
                ast.decl(did),
                Some(Decl::Push { target, .. }) if !is_primed_loop_push(target, interner)
            )
        }
        _ => false,
    }
}

pub(crate) fn push_stmt_body_exprs(ast: &AstArena, sid: StmtId, stack: &mut Vec<ExprId>) {
    let Some(stmt) = ast.stmt(sid) else {
        return;
    };
    match stmt {
        Stmt::Bind { value, .. }
        | Stmt::Initial { value, .. }
        | Stmt::While(value)
        | Stmt::Until(value)
        | Stmt::Expr(value)
        | Stmt::Emit {
            target: None,
            value,
        }
        | Stmt::IndexedDef { value, .. } => stack.push(*value),
        Stmt::Push { target, value }
        | Stmt::Emit {
            target: Some(target),
            value,
        } => {
            stack.push(*value);
            stack.extend(target.keys.iter().copied());
        }
        Stmt::Return(vs) => stack.extend(vs.iter().copied()),
        &Stmt::Decl(mut did) => {
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
                did = *decl;
            }
            match ast.decl(did) {
                Some(
                    Decl::Bind { value, .. } | Decl::Expr(value) | Decl::IndexedDef { value, .. },
                ) => stack.push(*value),
                Some(Decl::Push { target, value }) => {
                    stack.push(*value);
                    stack.extend(target.keys.iter().copied());
                }
                _ => {}
            }
        }
        Stmt::Break | Stmt::Error => {}
    }
}

pub(super) fn push_decl_roots_for_annotation(
    ast: &AstArena,
    mut did: DeclId,
    out: &mut Vec<ExprId>,
) {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
        did = *decl;
    }
    match ast.decl(did) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            for p in params {
                if let Some(d) = p.default {
                    out.push(d);
                }
            }
            out.push(*body);
        }
        Some(Decl::Bind { value, .. } | Decl::Expr(value) | Decl::IndexedDef { value, .. }) => {
            out.push(*value);
        }
        Some(Decl::Push { target, value }) => {
            out.push(*value);
            out.extend(target.keys.iter().copied());
        }
        _ => {}
    }
}

pub(super) fn push_all_expr_children_for_annotation(
    ast: &AstArena,
    eid: ExprId,
    stack: &mut Vec<(ExprId, bool)>,
    kids: &mut Vec<ExprId>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Lambda { params, body } => {
            for p in params {
                if let Some(d) = p.default {
                    stack.push((d, false));
                }
            }
            stack.push((*body, false));
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                stack.push((*t, false));
            }
            for &sid in stmts {
                kids.clear();
                if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
                    push_decl_roots_for_annotation(ast, *did, kids);
                } else {
                    push_stmt_body_exprs(ast, sid, kids);
                }
                for &k in kids.iter() {
                    stack.push((k, false));
                }
            }
        }
        _ => {
            kids.clear();
            push_non_block_children(expr, kids);
            for &k in kids.iter() {
                stack.push((k, false));
            }
        }
    }
}

pub(crate) fn push_non_block_children(expr: &Expr, out: &mut Vec<ExprId>) {
    match expr {
        Expr::Unary { operand, .. }
        | Expr::Annotated { expr: operand, .. }
        | Expr::Is { expr: operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        }
        | Expr::Loop { body: operand, .. } => out.push(*operand),
        Expr::Binary { lhs, rhs, .. }
        | Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            out.push(*lhs);
            out.push(*rhs);
        }
        Expr::Range { start, end, .. } => {
            out.push(*start);
            if let Some(e) = end {
                out.push(*e);
            }
        }
        Expr::Tuple(xs) | Expr::Array(xs) | Expr::ParBool { operands: xs, .. } => {
            out.extend(xs.iter().copied());
        }
        Expr::Record(fs) => {
            for f in fs {
                if let Some(v) = f.value {
                    out.push(v);
                }
            }
        }
        Expr::Display(DisplayExpr::Set(xs)) => out.extend(xs.iter().copied()),
        Expr::Display(DisplayExpr::Map(es) | DisplayExpr::BiMap(es)) => {
            for &(k, v) in es {
                out.push(k);
                out.push(v);
            }
        }
        Expr::StringInterp { parts, .. } => {
            for p in parts {
                if let StringPart::Hole(h) = p {
                    out.push(*h);
                }
            }
        }
        _ => push_control_and_call_children(expr, out),
    }
}

fn push_control_and_call_children(expr: &Expr, out: &mut Vec<ExprId>) {
    match expr {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            out.push(*cond);
            out.push(*then_branch);
            if let Some(eb) = else_branch {
                out.push(*eb);
            }
        }
        Expr::Else { expr: base, arms } => {
            out.push(*base);
            for arm in arms {
                out.push(arm.body);
            }
        }
        Expr::Match { scrutinee, arms } => {
            out.push(*scrutinee);
            for arm in arms {
                if let Some(g) = arm.guard {
                    out.push(g);
                }
                out.push(arm.body);
            }
        }
        Expr::Call { callee, args } => {
            out.push(*callee);
            for a in args {
                if let Some(v) = a.value {
                    out.push(v);
                }
            }
        }
        Expr::MethodCall { receiver, args, .. }
        | Expr::MutMethodCall { receiver, args, .. }
        | Expr::WithFacet {
            base: receiver,
            args,
            ..
        } => {
            out.push(*receiver);
            for a in args {
                if let Some(v) = a.value {
                    out.push(v);
                }
            }
        }
        Expr::Without { base, args, .. } => {
            out.push(*base);
            if let Some(call_args) = args {
                for a in call_args {
                    if let Some(v) = a.value {
                        out.push(v);
                    }
                }
            }
        }
        Expr::With { base, updates } => {
            out.push(*base);
            for u in updates {
                out.push(u.value);
            }
        }
        Expr::For { gens, guard, body } => {
            for g in gens {
                out.push(g.iter);
            }
            if let Some(gd) = guard {
                out.push(*gd);
            }
            out.push(*body);
        }
        Expr::Remap(r) => r.for_each_child_expr(|c| out.push(c)),
        _ => {}
    }
}
