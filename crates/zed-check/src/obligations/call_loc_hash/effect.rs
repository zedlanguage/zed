//! Strictly iterative epoch-memoized `O(V + E)` subtree effect query used to
//! prevent erasing effectful statements or diagnostic-call arguments from the
//! semantic AST digest (`design/04-06 §1.1(6)`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, Stmt, StmtId};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};

use super::super::call_loc_hash_ast::peel_annots;
use super::env::{ScopedDiagEnv, is_diag_push_target, is_primed_loop_push};

enum EffFrame {
    Eval(ExprId),
    Finish(ExprId, bool, usize),
}

/// Returns `true` iff evaluating `root` may execute a non-diagnostic external
/// port write, mutating method call, or effectful helper call (including inside
/// blocks, control flow, or diagnostic call arguments).
pub(in super::super) fn expr_has_non_diag_effect(
    ast: &AstArena,
    interner: &Interner,
    env: &ScopedDiagEnv<'_>,
    cache: &mut FastHashMap<ExprId, (u64, bool)>,
    root: ExprId,
) -> bool {
    let epoch = env.diag_epoch();
    if let Some(&(ep, cached)) = cache.get(&root)
        && ep == epoch
    {
        return cached;
    }
    let mut frames = vec![EffFrame::Eval(root)];
    let mut vals: Vec<bool> = Vec::new();
    let mut kids: Vec<ExprId> = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            EffFrame::Eval(eid) => {
                kids.clear();
                let direct = step_eff_expr(ast, interner, env, eid, &mut kids);
                if direct || kids.is_empty() {
                    cache.insert(eid, (epoch, direct));
                    vals.push(direct);
                } else {
                    frames.push(EffFrame::Finish(eid, false, kids.len()));
                    for &k in kids.iter().rev() {
                        frames.push(EffFrame::Eval(k));
                    }
                }
            }
            EffFrame::Finish(eid, mut acc, n) => {
                let start = vals.len().saturating_sub(n);
                for v in vals.drain(start..) {
                    acc |= v;
                }
                cache.insert(eid, (epoch, acc));
                vals.push(acc);
            }
        }
    }
    vals.pop().unwrap_or(false)
}

fn step_eff_expr(
    ast: &AstArena,
    interner: &Interner,
    env: &ScopedDiagEnv<'_>,
    eid: ExprId,
    kids: &mut Vec<ExprId>,
) -> bool {
    let Some(expr) = ast.expr(eid) else {
        return false;
    };
    match expr {
        Expr::MutMethodCall { .. } => return true,
        Expr::Lambda { .. } => return false,
        Expr::Call { callee, .. } => {
            if let Some(Expr::Name(s)) = ast.expr(*callee)
                && env.is_effectful_fn(*s)
            {
                return true;
            }
        }
        Expr::MethodCall { method, .. } if env.is_effectful_fn(*method) => return true,
        Expr::InfixCall { op, .. } if env.is_effectful_fn(*op) => return true,
        Expr::Block { stmts, tail } => {
            for &sid in stmts {
                if step_eff_stmt(ast, interner, env, sid, kids) {
                    return true;
                }
            }
            if let Some(t) = tail {
                kids.push(*t);
            }
            return false;
        }
        _ => {}
    }
    push_non_block_children(expr, kids);
    false
}

fn step_eff_stmt(
    ast: &AstArena,
    interner: &Interner,
    env: &ScopedDiagEnv<'_>,
    sid: StmtId,
    kids: &mut Vec<ExprId>,
) -> bool {
    match ast.stmt(sid) {
        Some(Stmt::Push { target, value }) => {
            if !is_primed_loop_push(target, interner) && !is_diag_push_target(target, env, interner)
            {
                return true;
            }
            kids.extend(target.keys.iter().copied());
            kids.push(*value);
            false
        }
        Some(Stmt::Decl(did)) => {
            let (_, inner) = peel_annots(ast, *did);
            match ast.decl(inner) {
                Some(Decl::Push { target, value }) => {
                    if !is_primed_loop_push(target, interner)
                        && !is_diag_push_target(target, env, interner)
                    {
                        return true;
                    }
                    kids.extend(target.keys.iter().copied());
                    kids.push(*value);
                }
                Some(Decl::Function { .. } | Decl::Method { .. }) => {}
                Some(Decl::Bind { value, .. } | Decl::Expr(value)) => kids.push(*value),
                _ => {}
            }
            false
        }
        _ => {
            push_stmt_body_exprs(ast, sid, kids);
            false
        }
    }
}
