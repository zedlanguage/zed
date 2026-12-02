//! Iterative AST expression/statement preorder walker used by [`crate::cone`]
//! for pending-barrier scanning and settled-fact seeding.

use zed_resolve::{Resolution, ResolvedUnit};
use zed_syntax::ast::{
    AstArena, Decl, DisplayExpr, Expr, ExprId, IndexKey, InitTarget, Stmt, StmtId,
};

pub(crate) fn walk_expr_preorder(
    ast: &AstArena,
    root: ExprId,
    mut visit: impl FnMut(ExprId) -> bool,
) {
    let mut s = vec![root];
    while let Some(eid) = s.pop() {
        if visit(eid) {
            push_children_rev(ast, eid, &mut s);
        }
    }
}

fn push_children_rev(ast: &AstArena, eid: ExprId, s: &mut Vec<ExprId>) {
    use Expr as E;
    let Some(expr) = ast.expr(eid) else { return };
    match expr {
        E::Unary { operand: e, .. }
        | E::Is { expr: e, .. }
        | E::Field { receiver: e, .. }
        | E::SafeField { receiver: e, .. }
        | E::ReadFacet { receiver: e, .. } => s.push(*e),
        E::Binary { lhs: a, rhs: b, .. }
        | E::InfixCall { lhs: a, rhs: b, .. }
        | E::Index {
            receiver: a,
            index: b,
        } => s.extend([*b, *a]),
        E::Range { start, end, .. } => s.extend(end.iter().copied().chain([*start])),
        E::Tuple(xs) | E::Array(xs) | E::Display(DisplayExpr::Set(xs)) => {
            s.extend(xs.iter().rev().copied());
        }
        E::Display(DisplayExpr::Map(ps)) => {
            for &(k, v) in ps.iter().rev() {
                s.push(v);
                s.push(k);
            }
        }
        E::Record(fs) => s.extend(fs.iter().rev().filter_map(|f| f.value)),
        E::Call { callee: c, args }
        | E::MethodCall {
            receiver: c, args, ..
        }
        | E::MutMethodCall {
            receiver: c, args, ..
        }
        | E::WithFacet { base: c, args, .. } => {
            s.extend(args.iter().rev().filter_map(|a| a.value).chain([*c]));
        }
        E::Lambda { params, body } => {
            s.push(*body);
            s.extend(params.iter().rev().filter_map(|p| p.default));
        }
        E::If {
            cond: c,
            then_branch: t,
            else_branch: e,
        } => {
            s.extend(e.iter().chain([t, c]).copied());
        }
        E::Else { expr, arms } => s.extend(arms.iter().rev().map(|a| a.body).chain([*expr])),
        E::Match { scrutinee, arms } => {
            for a in arms.iter().rev() {
                s.push(a.body);
                s.extend(a.guard);
            }
            s.push(*scrutinee);
        }
        E::With { base, updates } => s.extend(updates.iter().rev().map(|u| u.value).chain([*base])),
        E::For { gens, guard, body } => {
            s.extend([*body].into_iter().chain(*guard));
            s.extend(gens.iter().rev().map(|g| g.iter));
        }
        E::Loop { body, .. } => s.push(*body),
        E::Block { stmts, tail } => push_block_rev(ast, stmts, *tail, s),
        _ => {}
    }
}

fn push_keys_rev(keys: &[IndexKey], s: &mut Vec<ExprId>) {
    for k in keys.iter().rev() {
        match *k {
            IndexKey::Bound { iter, .. } => s.push(iter),
            IndexKey::Expr { expr, .. } => s.push(expr),
        }
    }
}

fn push_block_rev(ast: &AstArena, stmts: &[StmtId], tail: Option<ExprId>, s: &mut Vec<ExprId>) {
    s.extend(tail);
    for &sid in stmts.iter().rev() {
        let Some(st) = ast.stmt(sid) else { continue };
        match st {
            Stmt::Bind { value: e, .. } | Stmt::While(e) | Stmt::Until(e) | Stmt::Expr(e) => {
                s.push(*e);
            }
            Stmt::Push { target, value } => {
                s.push(*value);
                s.extend(target.keys.iter().rev().copied());
            }
            Stmt::Initial { target, value, .. } => {
                s.push(*value);
                if let InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } =
                    target
                {
                    push_keys_rev(keys, s);
                }
            }
            Stmt::IndexedDef {
                keys,
                value,
                boundaries,
                ..
            } => {
                for b in boundaries.iter().rev() {
                    s.push(b.value);
                    push_keys_rev(&b.keys, s);
                }
                s.push(*value);
                push_keys_rev(keys, s);
            }
            Stmt::Return(es) => s.extend(es.iter().rev().copied()),
            Stmt::Decl(did) => {
                let mut id = *did;
                while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
                    id = *decl;
                }
                let Some(d) = ast.decl(id) else { continue };
                match d {
                    Decl::Function { params, body, .. } | Decl::Method { params, body, .. } => {
                        s.push(*body);
                        s.extend(params.iter().rev().filter_map(|p| p.default));
                    }
                    Decl::Bind { value: e, .. } | Decl::Expr(e) => s.push(*e),
                    Decl::Push { target, value } => {
                        s.push(*value);
                        s.extend(target.keys.iter().rev().copied());
                    }
                    Decl::IndexedDef {
                        keys,
                        value,
                        boundaries,
                        ..
                    } => {
                        for b in boundaries.iter().rev() {
                            s.push(b.value);
                            push_keys_rev(&b.keys, s);
                        }
                        s.push(*value);
                        push_keys_rev(keys, s);
                    }
                    _ => {}
                }
            }
            Stmt::Break | Stmt::Error => {}
        }
    }
}

pub(crate) fn visit_expr_resolutions<'a>(
    ast: &AstArena,
    resolved: &'a ResolvedUnit,
    eid: ExprId,
    mut f: impl FnMut(&'a Resolution),
) {
    if let Some(r) = resolved.expr_resolution(eid) {
        f(r);
    }
    match ast.expr(eid) {
        Some(Expr::Call { args, .. } | Expr::MethodCall { args, .. }) => {
            for (idx, a) in args.iter().enumerate() {
                if a.value.is_none()
                    && let Some(r) = resolved.call_arg_pun_resolution(eid, idx)
                {
                    f(r);
                }
            }
        }
        Some(Expr::Record(fields)) => {
            for (idx, rf) in fields.iter().enumerate() {
                if rf.value.is_none()
                    && let Some(r) = resolved.record_field_pun_resolution(eid, idx)
                {
                    f(r);
                }
            }
        }
        _ => {}
    }
}
