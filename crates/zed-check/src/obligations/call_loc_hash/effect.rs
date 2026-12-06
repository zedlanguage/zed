//! Strictly iterative epoch-memoized `O(V + E)` subtree effect query used to
//! prevent erasing effectful statements or diagnostic-call arguments from the
//! semantic AST digest (`design/04-06 §1.1(6)`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_syntax::ast::{AstArena, CallArg, Decl, Expr, ExprId, Stmt, StmtId};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};

use super::super::call_loc_hash_ast::peel_annots;
use super::env::{
    ScopedDiagEnv, is_diag_push_target, is_hof_combinator_name, is_primed_loop_push, sym_str,
};

enum EffFrame {
    Eval {
        eid: ExprId,
        check_control: bool,
        in_loop: bool,
    },
    Finish {
        eid: ExprId,
        check_control: bool,
        in_loop: bool,
        n: usize,
    },
}

/// Returns `true` iff evaluating `root` may execute a non-diagnostic external
/// port write, mutating method call, effectful/unknown call, or escaping
/// control flow (`return`/`break`) inside blocks or diagnostic call arguments.
pub(in super::super) fn expr_has_non_diag_effect(
    ast: &AstArena,
    interner: &Interner,
    env: &ScopedDiagEnv<'_>,
    cache: &mut FastHashMap<ExprId, (u64, bool)>,
    root: ExprId,
) -> bool {
    eval_non_diag_effect(ast, interner, env, Some(cache), root, true)
}

/// Classifies the callable-effect flags `(is_impure, is_unknown_callee)` of a
/// local variable initializer `value` (`local h = ...`) for `ScopedDiagEnv`.
pub(in super::super) fn classify_local_rhs_callable(
    ast: &AstArena,
    interner: &Interner,
    env: &ScopedDiagEnv<'_>,
    value: ExprId,
) -> (bool, bool) {
    match ast.expr(value) {
        Some(Expr::Name(s)) => {
            if env.is_effectful_fn(interner, *s) {
                (true, false)
            } else if env.is_effectful_callee(interner, *s, false) {
                (false, true)
            } else {
                (false, false)
            }
        }
        Some(Expr::Lambda { body, .. }) => {
            let imp = eval_non_diag_effect(ast, interner, env, None, *body, false);
            (imp, false)
        }
        Some(
            Expr::Int(_)
            | Expr::Rat(_)
            | Expr::Float(_)
            | Expr::String(_)
            | Expr::Bool(_)
            | Expr::Atom(_)
            | Expr::Range { .. }
            | Expr::StringInterp { .. }
            | Expr::Is { .. }
            | Expr::Unary { .. }
            | Expr::Binary { .. },
        ) => (false, false),
        _ => (false, true),
    }
}

fn lookup_eff_cache(
    cache: Option<&FastHashMap<ExprId, (u64, bool)>>,
    eid: ExprId,
    epoch: u64,
    eligible: bool,
) -> Option<bool> {
    if eligible
        && let Some(c) = cache
        && let Some(&(ep, cached)) = c.get(&eid)
        && ep == epoch
    {
        return Some(cached);
    }
    None
}

fn store_eff_cache(
    cache: Option<&mut FastHashMap<ExprId, (u64, bool)>>,
    eid: ExprId,
    epoch: u64,
    eligible: bool,
    val: bool,
) {
    if eligible && let Some(c) = cache {
        c.insert(eid, (epoch, val));
    }
}

fn eval_non_diag_effect(
    ast: &AstArena,
    interner: &Interner,
    env: &ScopedDiagEnv<'_>,
    mut cache: Option<&mut FastHashMap<ExprId, (u64, bool)>>,
    root: ExprId,
    root_check_control: bool,
) -> bool {
    let epoch = env.diag_epoch();
    if let Some(hit) = lookup_eff_cache(cache.as_deref(), root, epoch, root_check_control) {
        return hit;
    }
    let mut frames = vec![EffFrame::Eval {
        eid: root,
        check_control: root_check_control,
        in_loop: false,
    }];
    let mut vals: Vec<bool> = Vec::new();
    let mut kids: Vec<(ExprId, bool, bool)> = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            EffFrame::Eval {
                eid,
                check_control,
                in_loop,
            } => {
                let elig = check_control && !in_loop;
                kids.clear();
                let direct =
                    step_eff_expr(ast, interner, env, eid, check_control, in_loop, &mut kids);
                if direct || kids.is_empty() {
                    store_eff_cache(cache.as_deref_mut(), eid, epoch, elig, direct);
                    vals.push(direct);
                } else {
                    frames.push(EffFrame::Finish {
                        eid,
                        check_control,
                        in_loop,
                        n: kids.len(),
                    });
                    for &(k, k_ctrl, k_loop) in kids.iter().rev() {
                        frames.push(EffFrame::Eval {
                            eid: k,
                            check_control: k_ctrl,
                            in_loop: k_loop,
                        });
                    }
                }
            }
            EffFrame::Finish {
                eid,
                check_control,
                in_loop,
                n,
            } => {
                let start = vals.len().saturating_sub(n);
                let acc = vals.drain(start..).fold(false, |a, b| a | b);
                store_eff_cache(
                    cache.as_deref_mut(),
                    eid,
                    epoch,
                    check_control && !in_loop,
                    acc,
                );
                vals.push(acc);
            }
        }
    }
    vals.pop().unwrap_or(false)
}

/// Checks whether any argument to a HOF call passes an effectful or unknown
/// callable (including effectful lambdas) for the `call_loc` walker.
pub(in super::super) fn hof_args_have_effectful_callback(
    ast: &AstArena,
    interner: &Interner,
    env: &ScopedDiagEnv<'_>,
    args: &[CallArg],
) -> bool {
    for arg in args {
        if let Some(v) = arg.value {
            match ast.expr(v) {
                Some(Expr::Name(s)) if env.is_effectful_callee(interner, *s, false) => return true,
                Some(Expr::Lambda { body, .. })
                    if eval_non_diag_effect(ast, interner, env, None, *body, false) =>
                {
                    return true;
                }
                _ => {}
            }
        } else if let Some(lbl) = arg.label
            && env.is_effectful_callee(interner, lbl, false)
        {
            return true;
        }
    }
    false
}

fn check_hof_args_iter(
    ast: &AstArena,
    interner: &Interner,
    env: &ScopedDiagEnv<'_>,
    args: &[CallArg],
    kids: &mut Vec<(ExprId, bool, bool)>,
) -> bool {
    for arg in args {
        if let Some(v) = arg.value {
            match ast.expr(v) {
                Some(Expr::Name(s)) if env.is_effectful_callee(interner, *s, true) => return true,
                Some(Expr::Lambda { body, .. }) => kids.push((*body, false, false)),
                _ => {}
            }
        } else if let Some(lbl) = arg.label
            && env.is_effectful_callee(interner, lbl, true)
        {
            return true;
        }
    }
    false
}

fn step_eff_expr(
    ast: &AstArena,
    interner: &Interner,
    env: &ScopedDiagEnv<'_>,
    eid: ExprId,
    check_control: bool,
    in_loop: bool,
    kids: &mut Vec<(ExprId, bool, bool)>,
) -> bool {
    let Some(expr) = ast.expr(eid) else {
        return false;
    };
    match expr {
        Expr::MutMethodCall { .. } => return true,
        Expr::Lambda { .. } => return false,
        Expr::Loop { body, .. } => {
            kids.push((*body, check_control, true));
            return false;
        }
        Expr::Call { callee, args } => match ast.expr(*callee) {
            Some(Expr::Name(s)) => {
                if env.is_effectful_callee(interner, *s, true) {
                    return true;
                }
                if is_hof_combinator_name(sym_str(interner, *s))
                    && check_hof_args_iter(ast, interner, env, args, kids)
                {
                    return true;
                }
            }
            Some(Expr::Lambda { body, .. }) => {
                kids.push((*body, false, false));
            }
            _ => return true,
        },
        Expr::MethodCall { method, args, .. } => {
            if env.is_effectful_callee(interner, *method, true) {
                return true;
            }
            if is_hof_combinator_name(sym_str(interner, *method))
                && check_hof_args_iter(ast, interner, env, args, kids)
            {
                return true;
            }
        }
        Expr::InfixCall { op, .. } if env.is_effectful_callee(interner, *op, true) => return true,
        Expr::Block { stmts, tail } => {
            let mut raw = Vec::new();
            for &sid in stmts {
                if step_eff_stmt(ast, interner, env, sid, check_control, in_loop, &mut raw) {
                    return true;
                }
            }
            for e in raw {
                kids.push((e, check_control, in_loop));
            }
            if let Some(t) = tail {
                kids.push((*t, check_control, in_loop));
            }
            return false;
        }
        _ => {}
    }
    let mut raw = Vec::new();
    push_non_block_children(expr, &mut raw);
    for e in raw {
        kids.push((e, check_control, in_loop));
    }
    false
}

fn step_eff_stmt(
    ast: &AstArena,
    interner: &Interner,
    env: &ScopedDiagEnv<'_>,
    sid: StmtId,
    check_control: bool,
    in_loop: bool,
    kids: &mut Vec<ExprId>,
) -> bool {
    match ast.stmt(sid) {
        Some(Stmt::Return(_)) if check_control => true,
        Some(Stmt::Break) if check_control && !in_loop => true,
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
