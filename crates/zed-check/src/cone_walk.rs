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
        | E::Annotated { expr: e, .. }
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
        E::Tuple(xs)
        | E::Array(xs)
        | E::ParBool { operands: xs, .. }
        | E::Display(DisplayExpr::Set(xs)) => {
            s.extend(xs.iter().rev().copied());
        }
        E::StringInterp { parts, .. } => {
            s.extend(parts.iter().rev().filter_map(|p| match *p {
                zed_syntax::ast::StringPart::Hole(h) => Some(h),
                zed_syntax::ast::StringPart::Literal(_) => None,
            }));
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
        E::Without { base, args, .. } => {
            let xs = args.as_deref().unwrap_or(&[]);
            s.extend(xs.iter().rev().filter_map(|a| a.value).chain([*base]));
        }
        E::Remap(r) => r.for_each_child_expr_rev(|c| s.push(c)),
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
            Stmt::Emit { target, value } => {
                s.push(*value);
                if let Some(t) = target {
                    s.extend(t.keys.iter().rev().copied());
                }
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

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_span::{FileId, Span};
    use zed_syntax::ast::DeclId;
    use zed_syntax::parser::parse_module;

    #[test]
    fn walks_loop_indexed_push_decl_and_interp_preorder() {
        let src = "\
dp[k in 0..<4] = k with dp[0] = 0;
out[0] <- 9;
type Alias = int;
@checked
f(n: int) -> int = {
    w = loop t {
        initial x = 0;
        initial w::frames[t - 1].x = 1;
        tbl[k in 0..<n] = k with tbl[0] = 0;
        hist'[t] <- x;
        msg = \"v=${x}\";
        if t == 1 { break; };
        until t >= n;
    };
    0
};
";
        let mut interner = Interner::new();
        let mut parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let s0 = parsed
            .arena
            .alloc_stmt(Stmt::Decl(parsed.top_decls[0]), Span::synthetic());
        let s1 = parsed
            .arena
            .alloc_stmt(Stmt::Decl(parsed.top_decls[1]), Span::synthetic());
        let s2 = parsed
            .arena
            .alloc_stmt(Stmt::Decl(parsed.top_decls[2]), Span::synthetic());
        let s3 = parsed
            .arena
            .alloc_stmt(Stmt::Decl(parsed.top_decls[3]), Span::synthetic());
        let s_missing_decl = parsed
            .arena
            .alloc_stmt(Stmt::Decl(DeclId(99_999)), Span::synthetic());
        let root = parsed.arena.alloc_expr(
            Expr::Block {
                stmts: vec![s0, s1, s2, s3, s_missing_decl, StmtId(99_999)],
                tail: Some(ExprId(99_999)),
            },
            Span::synthetic(),
        );
        let mut interp_id = None;
        let mut hole_id = None;
        for raw in 0..parsed.arena.expr_count() as u32 {
            let eid = ExprId(raw);
            if let Some(Expr::StringInterp { parts, .. }) = parsed.arena.expr(eid) {
                interp_id = Some(eid);
                hole_id = parts.iter().find_map(|p| match *p {
                    zed_syntax::ast::StringPart::Hole(h) => Some(h),
                    zed_syntax::ast::StringPart::Literal(_) => None,
                });
            }
        }
        assert!(interp_id.is_some());
        assert!(hole_id.is_some());
        let mut visited = Vec::new();
        walk_expr_preorder(&parsed.arena, root, |eid| {
            visited.push(eid);
            true
        });
        assert!(visited.len() > 10);
        if let (Some(iid), Some(hid)) = (interp_id, hole_id) {
            assert!(visited.contains(&iid));
            assert!(visited.contains(&hid));
        }
    }
}
