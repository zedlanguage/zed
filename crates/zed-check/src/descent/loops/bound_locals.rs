//! Iterative `O(V + E)` collector of all non-primed local bindings inside an
//! [`Expr::Loop`] body so step-locals, `step_var`, nested binders, and pattern
//! variables can never be misclassified as loop-invariant symbols (`design/05-02 §4.2`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, Stmt, StmtId,
    primed_base_name,
};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};
use crate::ports_consume::collect_pat_binders;

/// Collects every non-primed symbol bound anywhere inside `loop_eid` (stopping
/// at nested `loop`, lambda, function, and method boundaries).
pub(super) fn collect_loop_bound_locals(
    ast: &AstArena,
    interner: &Interner,
    loop_eid: ExprId,
) -> FastHashSet<SymId> {
    let mut out = FastHashSet::default();
    let Some(Expr::Loop { step_var, body }) = ast.expr(loop_eid) else {
        return out;
    };
    if let Some(t) = step_var {
        out.insert(*t);
    }
    let (mut expr_stack, mut stmt_stack, mut decl_stack) =
        (vec![*body], Vec::<StmtId>::new(), Vec::<DeclId>::new());
    let mut pat_syms = Vec::new();
    while !expr_stack.is_empty() || !stmt_stack.is_empty() || !decl_stack.is_empty() {
        while let Some(mut did) = decl_stack.pop() {
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
                did = *decl;
            }
            record_decl_bound_locals(ast, interner, did, &mut out, &mut expr_stack);
        }
        while let Some(sid) = stmt_stack.pop() {
            record_stmt_bound_locals(
                ast,
                interner,
                sid,
                &mut out,
                &mut expr_stack,
                &mut decl_stack,
            );
        }
        if let Some(eid) = expr_stack.pop() {
            record_expr_bound_locals(
                ast,
                eid,
                &mut out,
                &mut pat_syms,
                &mut expr_stack,
                &mut stmt_stack,
            );
        }
    }
    out
}

fn record_unprimed_targets(
    interner: &Interner,
    targets: &[BindTarget],
    out: &mut FastHashSet<SymId>,
) {
    for t in targets {
        if let BindTarget::Name(s) = t
            && primed_base_name(interner, *s).is_none()
        {
            out.insert(*s);
        }
    }
}

fn push_index_key_exprs(keys: &[IndexKey], out: &mut FastHashSet<SymId>, exprs: &mut Vec<ExprId>) {
    for k in keys {
        match *k {
            IndexKey::Bound {
                name: var, iter, ..
            } => {
                out.insert(var);
                exprs.push(iter);
            }
            IndexKey::Expr { expr, .. } => exprs.push(expr),
        }
    }
}

fn record_decl_bound_locals(
    ast: &AstArena,
    interner: &Interner,
    did: DeclId,
    out: &mut FastHashSet<SymId>,
    expr_stack: &mut Vec<ExprId>,
) {
    match ast.decl(did) {
        Some(Decl::Bind { targets, value, .. }) => {
            record_unprimed_targets(interner, targets, out);
            expr_stack.push(*value);
        }
        Some(Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => {
            if primed_base_name(interner, *name).is_none() {
                out.insert(*name);
            }
            push_index_key_exprs(keys, out, expr_stack);
            expr_stack.push(*value);
            for b in boundaries {
                push_index_key_exprs(&b.keys, out, expr_stack);
                expr_stack.push(b.value);
            }
        }
        Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
            out.insert(*name);
        }
        Some(Decl::Expr(e)) => expr_stack.push(*e),
        Some(Decl::Push { target, value }) => {
            expr_stack.push(*value);
            expr_stack.extend(target.keys.iter().copied());
        }
        _ => {}
    }
}

fn record_stmt_bound_locals(
    ast: &AstArena,
    interner: &Interner,
    sid: StmtId,
    out: &mut FastHashSet<SymId>,
    expr_stack: &mut Vec<ExprId>,
    decl_stack: &mut Vec<DeclId>,
) {
    match ast.stmt(sid) {
        Some(Stmt::Bind { targets, .. }) => record_unprimed_targets(interner, targets, out),
        Some(Stmt::IndexedDef {
            name,
            keys,
            boundaries,
            ..
        }) => {
            if primed_base_name(interner, *name).is_none() {
                out.insert(*name);
            }
            push_index_key_exprs(keys, out, expr_stack);
            for b in boundaries {
                push_index_key_exprs(&b.keys, out, expr_stack);
                expr_stack.push(b.value);
            }
        }
        Some(Stmt::Initial {
            target: InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. },
            ..
        }) => push_index_key_exprs(keys, out, expr_stack),
        Some(Stmt::Decl(did)) => {
            decl_stack.push(*did);
            return;
        }
        _ => {}
    }
    push_stmt_body_exprs(ast, sid, expr_stack);
}

fn record_expr_bound_locals(
    ast: &AstArena,
    eid: ExprId,
    out: &mut FastHashSet<SymId>,
    pat_syms: &mut Vec<SymId>,
    expr_stack: &mut Vec<ExprId>,
    stmt_stack: &mut Vec<StmtId>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Loop { .. } | Expr::Lambda { .. } => return,
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                expr_stack.push(*t);
            }
            stmt_stack.extend(stmts.iter().copied());
            return;
        }
        Expr::Match { arms, .. } => {
            for arm in arms {
                pat_syms.clear();
                collect_pat_binders(ast, arm.pat, pat_syms);
                out.extend(pat_syms.iter().copied());
            }
        }
        Expr::Else { arms, .. } => {
            for arm in arms {
                if let Some(pat) = arm.pat {
                    pat_syms.clear();
                    collect_pat_binders(ast, pat, pat_syms);
                    out.extend(pat_syms.iter().copied());
                }
            }
        }
        Expr::For { gens, .. } => {
            for g in gens {
                for b in &g.binders {
                    if let BindTarget::Name(s) = b {
                        out.insert(*s);
                    }
                }
            }
        }
        Expr::Remap(r) => {
            for kb in &r.key_binders {
                if let Some(s) = kb.name {
                    out.insert(s);
                }
            }
            if let Some(s) = r.val_binder.name {
                out.insert(s);
            }
        }
        _ => {}
    }
    push_non_block_children(expr, expr_stack);
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::{FileId, Span};
    use zed_syntax::ast::{Decl, PushTarget, Stmt};
    use zed_syntax::parse_module;

    #[test]
    fn collect_loop_bound_locals_non_loop_and_decl_forms() {
        let mut interner = Interner::new();
        let parsed = parse_module(
            FileId(0),
            r#"
f(xs: [int], n: int) -> int = loop t {
    initial i = n;
    until i <= 0;
    lb = i;
    mapped = for v in xs { v + 1 };
    remapped = xs as rk -> rv into rk -> rv + 1;
    fb = xs[0] else #notFound -> 0;
    i' = i - 1;
};
"#,
            &mut interner,
        );
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        // Walk the parsed loop containing for/remap/else/Stmt::IndexedDef
        let mut arena = parsed.arena;
        for &did in &parsed.top_decls {
            if let Some(Decl::Function { body, .. }) = arena.decl(did) {
                let b = collect_loop_bound_locals(&arena, &interner, *body);
                assert!(!b.is_empty());
            }
        }
        // Non-loop expr returns empty set
        let lit = arena.alloc_expr(Expr::Bool(true), Span::synthetic());
        assert!(collect_loop_bound_locals(&arena, &interner, lit).is_empty());

        // Exercise Decl::Bind, Decl::IndexedDef, Decl::Expr, Decl::Push inside a loop
        let x_sym = interner.intern("decl_x");
        let arr_sym = interner.intern("decl_arr");
        let d_bind = arena.alloc_decl(
            Decl::Bind {
                targets: vec![BindTarget::Name(x_sym)],
                value: lit,
                ty: None,
                local: false,
            },
            Span::synthetic(),
        );
        let d_idx = arena.alloc_decl(
            Decl::IndexedDef {
                name: arr_sym,
                keys: vec![],
                value: lit,
                boundaries: vec![],
                local: false,
            },
            Span::synthetic(),
        );
        let d_expr = arena.alloc_decl(Decl::Expr(lit), Span::synthetic());
        let d_push = arena.alloc_decl(
            Decl::Push {
                target: PushTarget {
                    port: None,
                    path: vec![x_sym],
                    keys: vec![lit],
                },
                value: lit,
            },
            Span::synthetic(),
        );
        let for_sym = interner.intern("for_v");
        let e_for = arena.alloc_expr(
            Expr::For {
                gens: vec![zed_syntax::ast::ForGen {
                    binders: vec![BindTarget::Name(for_sym)],
                    iter: lit,
                    span: Span::synthetic(),
                }],
                guard: None,
                body: lit,
            },
            Span::synthetic(),
        );
        let p_primed = interner.intern("p'");
        let d_idx_p = arena.alloc_decl(
            Decl::IndexedDef {
                name: p_primed,
                keys: vec![],
                value: lit,
                boundaries: vec![],
                local: false,
            },
            Span::synthetic(),
        );
        let s_idx_p = arena.alloc_stmt(
            Stmt::IndexedDef {
                name: p_primed,
                keys: vec![],
                value: lit,
                boundaries: vec![],
            },
            Span::synthetic(),
        );
        let d_other = arena.alloc_decl(Decl::Error, Span::synthetic());
        let stmts = vec![
            arena.alloc_stmt(Stmt::Decl(d_bind), Span::synthetic()),
            arena.alloc_stmt(Stmt::Decl(d_idx), Span::synthetic()),
            arena.alloc_stmt(Stmt::Decl(d_expr), Span::synthetic()),
            arena.alloc_stmt(Stmt::Decl(d_push), Span::synthetic()),
            arena.alloc_stmt(Stmt::Decl(d_idx_p), Span::synthetic()),
            s_idx_p,
            arena.alloc_stmt(Stmt::Decl(d_other), Span::synthetic()),
            arena.alloc_stmt(Stmt::Expr(e_for), Span::synthetic()),
            arena.alloc_stmt(Stmt::Expr(ExprId(99999)), Span::synthetic()),
        ];
        let body = arena.alloc_expr(Expr::Block { stmts, tail: None }, Span::synthetic());
        let lp = arena.alloc_expr(
            Expr::Loop {
                step_var: None,
                body,
            },
            Span::synthetic(),
        );
        let bound = collect_loop_bound_locals(&arena, &interner, lp);
        assert!(bound.contains(&x_sym));
        assert!(bound.contains(&arr_sym));
    }
}
