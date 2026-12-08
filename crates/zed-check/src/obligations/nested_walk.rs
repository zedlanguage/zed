//! Iterative nested-declaration/subexpression traversal and targeted `@assume`
//! waiver matching for surface obligations (`design/04-06 §1–§3`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, Stmt, StmtId,
    StructField,
};

use crate::effects::push_non_block_children;

/// Collects all expression roots directly owned by peeled declaration `inner_id`
/// (including parameter defaults, struct field defaults, bindings, pushes, and
/// indexed definitions + boundaries).
pub(super) fn push_decl_expr_roots(ast: &AstArena, inner_id: DeclId, out: &mut Vec<ExprId>) {
    match ast.decl(inner_id) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            for p in params {
                if let Some(d) = p.default {
                    out.push(d);
                }
            }
            out.push(*body);
        }
        Some(Decl::Bind { value, .. } | Decl::Expr(value)) => out.push(*value),
        Some(Decl::Push { target, value }) => {
            out.extend(target.keys.iter().copied());
            out.push(*value);
        }
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => {
            push_indexed_exprs(keys, *value, boundaries, out);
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
        _ => {}
    }
}

/// Pushes all child expressions of `expr` onto `expr_stack` and records any
/// nested `Stmt::Decl` encountered inside blocks onto `found_decls` in source order.
pub(super) fn push_expr_children(
    ast: &AstArena,
    expr: &Expr,
    expr_stack: &mut Vec<ExprId>,
    found_decls: &mut Vec<DeclId>,
) {
    match expr {
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                expr_stack.push(*t);
            }
            for &sid in stmts {
                if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
                    found_decls.push(*did);
                }
            }
            for &sid in stmts.iter().rev() {
                push_stmt_exprs(ast, sid, expr_stack);
            }
        }
        Expr::Lambda { params, body } => {
            expr_stack.push(*body);
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    expr_stack.push(d);
                }
            }
        }
        _ => {
            let start = expr_stack.len();
            push_non_block_children(expr, expr_stack);
            expr_stack[start..].reverse();
        }
    }
}

fn push_stmt_exprs(ast: &AstArena, sid: StmtId, out: &mut Vec<ExprId>) {
    let Some(stmt) = ast.stmt(sid) else {
        return;
    };
    match stmt {
        Stmt::Expr(e)
        | Stmt::Bind { value: e, .. }
        | Stmt::While(e)
        | Stmt::Until(e)
        | Stmt::Emit {
            target: None,
            value: e,
        } => {
            out.push(*e);
        }
        Stmt::Initial { target, value, .. } => {
            out.push(*value);
            if let InitTarget::Indexed { keys, .. } | InitTarget::FrameBoundary { keys, .. } =
                target
            {
                push_index_keys_rev(keys, out);
            }
        }
        Stmt::Return(vs) => out.extend(vs.iter().rev().copied()),
        Stmt::Push { target, value }
        | Stmt::Emit {
            target: Some(target),
            value,
        } => {
            out.push(*value);
            out.extend(target.keys.iter().rev().copied());
        }
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            let start = out.len();
            push_indexed_exprs(keys, *value, boundaries, out);
            out[start..].reverse();
        }
        Stmt::Decl(_) | Stmt::Break | Stmt::Error => {}
    }
}

fn push_indexed_exprs(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    out: &mut Vec<ExprId>,
) {
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => out.push(iter),
            IndexKey::Expr { expr, .. } => out.push(expr),
        }
    }
    out.push(value);
    for b in boundaries {
        for k in &b.keys {
            match *k {
                IndexKey::Bound { iter, .. } => out.push(iter),
                IndexKey::Expr { expr, .. } => out.push(expr),
            }
        }
        out.push(b.value);
    }
}

fn push_index_keys_rev(keys: &[IndexKey], out: &mut Vec<ExprId>) {
    for k in keys.iter().rev() {
        match *k {
            IndexKey::Bound { iter, .. } => out.push(iter),
            IndexKey::Expr { expr, .. } => out.push(expr),
        }
    }
}

/// Returns the span of the first `@assume` annotation in `annots` that covers
/// obligation kind `claim` (`"law"`, `"ensure"`, `"invariant"`, `"exhaustive"`,
/// `"associative"`, `"commutative"`, `"idempotent"`).
///
/// Claim-free waivers (`@assume`, `@assume("...")`, `@assume(reason: "...")`)
/// cover every claim on the annotated item; targeted waivers (`@assume(@X)`,
/// `@assume(#X)`, `@assume(X)`) cover ONLY explicitly named claims.
pub(super) fn waiver_for(
    ast: &AstArena,
    interner: &Interner,
    annots: &[Annot],
    claim: &str,
) -> Option<Span> {
    for annot in annots {
        if interner.resolve(annot.name) != Some("assume") {
            continue;
        }
        let mut has_target = false;
        let mut matched = false;
        for arg in &annot.args {
            if arg.label.and_then(|s| interner.resolve(s)) == Some("reason") {
                continue;
            }
            let Some(eid) = arg.value else {
                continue;
            };
            match ast.expr(eid) {
                Some(Expr::String(_)) => {}
                Some(Expr::Atom(sym) | Expr::Name(sym)) => {
                    has_target = true;
                    if interner.resolve(*sym) == Some(claim) {
                        matched = true;
                    }
                }
                Some(Expr::Annotated { annots: inner, .. }) => {
                    has_target = true;
                    if inner
                        .iter()
                        .any(|ia| interner.resolve(ia.name) == Some(claim))
                    {
                        matched = true;
                    }
                }
                _ => {
                    has_target = true;
                }
            }
        }
        if !has_target || matched {
            return Some(annot.span);
        }
    }
    None
}
