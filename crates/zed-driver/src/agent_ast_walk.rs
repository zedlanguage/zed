//! Iterative, zero-recursion AST traversal helpers shared by `agent_query` and `agent_edit`.

use zed_syntax::ast::{AstArena, CallArg, Decl, DeclId, Expr, ExprId, Stmt, StmtId, StructField};

use crate::agent_handles::unwrap_annotated;

/// Worklist item for iterative traversal of [`AstArena`] nodes.
pub(crate) enum WalkItem {
    Decl(DeclId),
    Stmt(StmtId),
    Expr(ExprId),
}

/// Collects every [`ExprId`] reachable from `root` using an explicit heap stack.
pub(crate) fn collect_decl_exprs_iter(arena: &AstArena, root: DeclId, out: &mut Vec<ExprId>) {
    let mut stack = vec![WalkItem::Decl(root)];
    while let Some(item) = stack.pop() {
        match item {
            WalkItem::Decl(did) => push_decl_children(arena, did, &mut stack),
            WalkItem::Stmt(sid) => push_stmt_children(arena, sid, &mut stack),
            WalkItem::Expr(eid) => {
                out.push(eid);
                push_expr_children(arena, eid, &mut stack);
            }
        }
    }
}

pub(crate) fn push_decl_children(arena: &AstArena, did: DeclId, stack: &mut Vec<WalkItem>) {
    let inner = unwrap_annotated(arena, did);
    match arena.decl(inner) {
        Some(
            Decl::Function {
                params,
                body,
                tests,
                ..
            }
            | Decl::Method {
                params,
                body,
                tests,
                ..
            },
        ) => {
            for p in params {
                if let Some(def) = p.default {
                    stack.push(WalkItem::Expr(def));
                }
            }
            stack.push(WalkItem::Expr(*body));
            for t in tests {
                stack.push(WalkItem::Expr(t.input));
                stack.push(WalkItem::Expr(t.expected));
            }
        }
        Some(Decl::Bind { value, .. } | Decl::Push { value, .. } | Decl::Expr(value)) => {
            stack.push(WalkItem::Expr(*value));
        }
        Some(Decl::Struct { fields, .. }) => {
            for f in fields {
                if let StructField::Typed {
                    default: Some(def), ..
                } = f
                {
                    stack.push(WalkItem::Expr(*def));
                }
            }
        }
        _ => {}
    }
}

pub(crate) fn push_stmt_children(arena: &AstArena, sid: StmtId, stack: &mut Vec<WalkItem>) {
    match arena.stmt(sid) {
        Some(Stmt::Bind { value, .. } | Stmt::Push { value, .. } | Stmt::Expr(value)) => {
            stack.push(WalkItem::Expr(*value));
        }
        Some(Stmt::Return(vals)) => {
            for &v in vals {
                stack.push(WalkItem::Expr(v));
            }
        }
        Some(Stmt::Decl(did)) => stack.push(WalkItem::Decl(*did)),
        Some(Stmt::Error) | None => {}
    }
}

pub(crate) fn push_expr_children(arena: &AstArena, eid: ExprId, stack: &mut Vec<WalkItem>) {
    let Some(expr) = arena.expr(eid) else {
        return;
    };
    match expr {
        Expr::Unary { operand, .. } => stack.push(WalkItem::Expr(*operand)),
        Expr::Is { expr: inner, .. } => stack.push(WalkItem::Expr(*inner)),
        Expr::Binary { lhs, rhs, .. } | Expr::InfixCall { lhs, rhs, .. } => {
            stack.push(WalkItem::Expr(*lhs));
            stack.push(WalkItem::Expr(*rhs));
        }
        Expr::Range { start, end, .. } => {
            stack.push(WalkItem::Expr(*start));
            stack.extend(end.map(WalkItem::Expr));
        }
        Expr::Call { callee, args } => {
            stack.push(WalkItem::Expr(*callee));
            push_call_args(args, stack);
        }
        Expr::MethodCall { receiver, args, .. } => {
            stack.push(WalkItem::Expr(*receiver));
            push_call_args(args, stack);
        }
        Expr::Field { receiver, .. }
        | Expr::SafeField { receiver, .. }
        | Expr::ReadFacet { receiver, .. } => {
            stack.push(WalkItem::Expr(*receiver));
        }
        Expr::Index { receiver, index } => {
            stack.push(WalkItem::Expr(*receiver));
            stack.push(WalkItem::Expr(*index));
        }
        Expr::Tuple(items) | Expr::Array(items) => {
            stack.extend(items.iter().copied().map(WalkItem::Expr));
        }
        Expr::Display(d) => match d {
            zed_syntax::ast::DisplayExpr::Empty => {}
            zed_syntax::ast::DisplayExpr::Set(items) => {
                stack.extend(items.iter().copied().map(WalkItem::Expr));
            }
            zed_syntax::ast::DisplayExpr::Map(entries) => {
                for &(k, v) in entries {
                    stack.push(WalkItem::Expr(k));
                    stack.push(WalkItem::Expr(v));
                }
            }
        },
        Expr::Record(fields) => {
            stack.extend(fields.iter().filter_map(|f| f.value).map(WalkItem::Expr));
        }
        _ => push_ctrl_expr_children(expr, stack),
    }
}

fn push_call_args(args: &[CallArg], stack: &mut Vec<WalkItem>) {
    stack.extend(args.iter().filter_map(|a| a.value).map(WalkItem::Expr));
}

fn push_ctrl_expr_children(expr: &Expr, stack: &mut Vec<WalkItem>) {
    match expr {
        Expr::Block { stmts, tail } => {
            stack.extend(stmts.iter().copied().map(WalkItem::Stmt));
            stack.extend(tail.map(WalkItem::Expr));
        }
        Expr::Lambda { params, body } => {
            stack.extend(params.iter().filter_map(|p| p.default).map(WalkItem::Expr));
            stack.push(WalkItem::Expr(*body));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.push(WalkItem::Expr(*cond));
            stack.push(WalkItem::Expr(*then_branch));
            stack.extend(else_branch.map(WalkItem::Expr));
        }
        Expr::Else { expr: inner, arms } => {
            stack.push(WalkItem::Expr(*inner));
            stack.extend(arms.iter().map(|arm| WalkItem::Expr(arm.body)));
        }
        Expr::Match { scrutinee, arms } => {
            stack.push(WalkItem::Expr(*scrutinee));
            for arm in arms {
                stack.extend(arm.guard.map(WalkItem::Expr));
                stack.push(WalkItem::Expr(arm.body));
            }
        }
        Expr::With { base, updates } => {
            stack.push(WalkItem::Expr(*base));
            stack.extend(updates.iter().map(|u| WalkItem::Expr(u.value)));
        }
        Expr::For { gens, guard, body } => {
            stack.extend(gens.iter().map(|g| WalkItem::Expr(g.iter)));
            stack.extend(guard.map(WalkItem::Expr));
            stack.push(WalkItem::Expr(*body));
        }
        _ => {}
    }
}
