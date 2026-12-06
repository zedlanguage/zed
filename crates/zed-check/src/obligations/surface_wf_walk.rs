//! Exhaustive iterative AST child traversal helpers for [`super::surface_wf`].

#![forbid(unsafe_code)]

use zed_syntax::ast::{
    AstArena, Decl, DeclId, DisplayExpr, Expr, ExprId, IndexKey, InitTarget, Stmt, StmtId,
    StringPart,
};

use super::surface_wf::{WfFrame, with_id};

pub(super) fn push_wf_children(
    ast: &AstArena,
    expr: &Expr,
    frame: &WfFrame,
    stack: &mut Vec<WfFrame>,
) {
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
        | Expr::Loop { body: operand, .. } => stack.push(with_id(frame, *operand)),
        Expr::Index { receiver, index } => {
            stack.push(with_id(frame, *index));
            stack.push(with_id(frame, *receiver));
        }
        Expr::InfixCall { lhs, rhs, .. } => {
            stack.push(with_id(frame, *rhs));
            stack.push(with_id(frame, *lhs));
        }
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                stack.push(with_id(frame, *e));
            }
            stack.push(with_id(frame, *start));
        }
        Expr::Call { callee, args } => {
            for a in args {
                if let Some(v) = a.value {
                    stack.push(with_id(frame, v));
                }
            }
            stack.push(with_id(frame, *callee));
        }
        Expr::WithFacet { base, args, .. } => {
            for a in args {
                if let Some(v) = a.value {
                    stack.push(with_id(frame, v));
                }
            }
            stack.push(with_id(frame, *base));
        }
        Expr::With { base, updates } => {
            for u in updates {
                stack.push(with_id(frame, u.value));
            }
            stack.push(with_id(frame, *base));
        }
        _ => push_wf_children_more(ast, expr, frame, stack),
    }
}

fn push_wf_children_more(ast: &AstArena, expr: &Expr, frame: &WfFrame, stack: &mut Vec<WfFrame>) {
    match expr {
        Expr::Record(fields) => {
            for f in fields {
                if let Some(v) = f.value {
                    stack.push(with_id(frame, v));
                }
            }
        }
        Expr::Display(DisplayExpr::Set(es)) => {
            for &e in es {
                stack.push(with_id(frame, e));
            }
        }
        Expr::Display(DisplayExpr::Map(pairs)) => {
            for &(k, v) in pairs {
                stack.push(with_id(frame, v));
                stack.push(with_id(frame, k));
            }
        }
        Expr::StringInterp { parts, .. } => {
            for p in parts {
                if let StringPart::Hole(e) = p {
                    stack.push(with_id(frame, *e));
                }
            }
        }
        Expr::Lambda { params, body } => {
            stack.push(with_id(frame, *body));
            for p in params {
                if let Some(d) = p.default {
                    stack.push(with_id(frame, d));
                }
            }
        }
        Expr::For { gens, guard, body } => {
            stack.push(with_id(frame, *body));
            if let Some(g) = guard {
                stack.push(with_id(frame, *g));
            }
            for g in gens {
                stack.push(with_id(frame, g.iter));
            }
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                stack.push(with_id(frame, *t));
            }
            for &sid in stmts.iter().rev() {
                push_wf_stmt(ast, sid, frame, stack);
            }
        }
        Expr::ParBool { operands, .. } | Expr::Tuple(operands) | Expr::Array(operands) => {
            for &o in operands {
                stack.push(with_id(frame, o));
            }
        }
        _ => {}
    }
}

fn push_wf_stmt(ast: &AstArena, sid: StmtId, frame: &WfFrame, stack: &mut Vec<WfFrame>) {
    match ast.stmt(sid) {
        Some(Stmt::Expr(e) | Stmt::Bind { value: e, .. } | Stmt::While(e) | Stmt::Until(e)) => {
            stack.push(with_id(frame, *e));
        }
        Some(Stmt::Initial { target, value, .. }) => {
            stack.push(with_id(frame, *value));
            if let InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } =
                target
            {
                push_wf_keys(keys, frame, stack);
            }
        }
        Some(Stmt::Return(es)) => {
            for &e in es {
                stack.push(with_id(frame, e));
            }
        }
        Some(Stmt::Push { target, value }) => {
            stack.push(with_id(frame, *value));
            for &k in &target.keys {
                stack.push(with_id(frame, k));
            }
        }
        Some(Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => {
            stack.push(with_id(frame, *value));
            push_wf_keys(keys, frame, stack);
            for b in boundaries {
                stack.push(with_id(frame, b.value));
                push_wf_keys(&b.keys, frame, stack);
            }
        }
        Some(Stmt::Decl(did)) => push_wf_decl(ast, *did, frame, stack),
        _ => {}
    }
}

fn push_wf_keys(keys: &[IndexKey], frame: &WfFrame, stack: &mut Vec<WfFrame>) {
    for k in keys {
        let e: ExprId = match k {
            IndexKey::Bound { iter, .. } => *iter,
            IndexKey::Expr { expr, .. } => *expr,
        };
        stack.push(with_id(frame, e));
    }
}

fn push_wf_decl(ast: &AstArena, mut did: DeclId, frame: &WfFrame, stack: &mut Vec<WfFrame>) {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
        did = *decl;
    }
    match ast.decl(did) {
        Some(Decl::Bind { value, .. } | Decl::Push { value, .. }) => {
            stack.push(with_id(frame, *value));
        }
        Some(Decl::Function { body, .. } | Decl::Method { body, .. }) => {
            stack.push(with_id(frame, *body));
        }
        Some(Decl::IndexedDef { value, .. }) => stack.push(with_id(frame, *value)),
        _ => {}
    }
}
