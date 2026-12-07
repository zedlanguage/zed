//! Strictly iterative epoch-memoized `O(V + E)` subtree effect query used to
//! prevent erasing effectful statements or diagnostic-call arguments from the
//! semantic AST digest (`design/04-06 §1.1(6)`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId, PatId, StmtId};

use crate::effects::push_non_block_children;

use super::super::call_loc_walk::is_hof_cb_arg_pos;
use super::effect_scope::{bind_pat_unknown, push_scoped_expr_frames, step_scoped_stmt};
use super::env::{ScopedDiagEnv, is_hof_combinator_name, is_pure_non_callable_expr, sym_str};

pub(super) enum EffFrame {
    Eval {
        eid: ExprId,
        check_control: bool,
        in_loop: bool,
    },
    Finish {
        eid: ExprId,
        start_epoch: u64,
        check_control: bool,
        in_loop: bool,
        n: usize,
    },
    OrValues(usize),
    EnterScope,
    PopScope,
    EvalStmt {
        sid: StmtId,
        check_control: bool,
        in_loop: bool,
    },
    BindLocalFlags(SymId, bool, bool),
    BindPat(PatId),
}

/// Returns `true` iff evaluating `root` may execute a non-diagnostic external
/// port write, mutating method call, effectful/unknown call, or escaping
/// control flow (`return`/`break`) inside blocks or diagnostic call arguments.
pub(in super::super) fn expr_has_non_diag_effect(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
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
    env: &mut ScopedDiagEnv<'_>,
    mut value: ExprId,
) -> (bool, bool) {
    loop {
        match ast.expr(value) {
            Some(Expr::Annotated { expr, .. } | Expr::WithFacet { base: expr, .. }) => {
                value = *expr;
            }
            Some(Expr::Block {
                stmts,
                tail: Some(t),
            }) if stmts.is_empty() => value = *t,
            Some(Expr::Name(s)) => {
                return if env.is_effectful_fn(interner, *s) {
                    (true, false)
                } else if env.is_effectful_callee(interner, *s, false) {
                    (false, true)
                } else {
                    (false, false)
                };
            }
            Some(Expr::Lambda { params, body }) => {
                return (
                    eval_lambda_body_effect(ast, interner, env, params, *body),
                    false,
                );
            }
            Some(e) if is_pure_non_callable_expr(e) => return (false, false),
            _ => return (false, true),
        }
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

fn drain_or(vals: &mut Vec<bool>, n: usize) -> bool {
    let start = vals.len().saturating_sub(n);
    vals.drain(start..).fold(false, |a, b| a | b)
}

fn eval_non_diag_effect(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    mut cache: Option<&mut FastHashMap<ExprId, (u64, bool)>>,
    root: ExprId,
    root_check_control: bool,
) -> bool {
    let root_epoch = env.diag_epoch();
    if let Some(hit) = lookup_eff_cache(cache.as_deref(), root, root_epoch, root_check_control) {
        return hit;
    }
    let saved_depth = env.scope_depth();
    let mut frames = vec![EffFrame::Eval {
        eid: root,
        check_control: root_check_control,
        in_loop: false,
    }];
    let mut vals: Vec<bool> = Vec::new();
    let mut kids: Vec<(ExprId, bool, bool)> = Vec::new();
    while let Some(frame) = frames.pop() {
        step_eff_loop(
            ast,
            interner,
            env,
            cache.as_deref_mut(),
            frame,
            &mut frames,
            &mut vals,
            &mut kids,
        );
    }
    env.pop_scopes_to(saved_depth);
    vals.pop().unwrap_or(false)
}

#[expect(
    clippy::too_many_arguments,
    reason = "single effect-machine dispatch step updates scoped env, cache, and frame/value stacks"
)]
fn step_eff_loop(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    cache: Option<&mut FastHashMap<ExprId, (u64, bool)>>,
    frame: EffFrame,
    frames: &mut Vec<EffFrame>,
    vals: &mut Vec<bool>,
    kids: &mut Vec<(ExprId, bool, bool)>,
) {
    match frame {
        EffFrame::EnterScope => env.push_scope(),
        EffFrame::PopScope => env.pop_scope(),
        EffFrame::BindLocalFlags(sym, imp, unk) => env.set_local_var(sym, false, imp, unk),
        EffFrame::BindPat(pid) => bind_pat_unknown(ast, pid, env),
        EffFrame::EvalStmt {
            sid,
            check_control,
            in_loop,
        } => {
            step_scoped_stmt(
                ast,
                interner,
                env,
                sid,
                check_control,
                in_loop,
                frames,
                vals,
            );
        }
        EffFrame::OrValues(n) => {
            let acc = drain_or(vals, n);
            vals.push(acc);
        }
        EffFrame::Eval {
            eid,
            check_control,
            in_loop,
        } => step_eval_frame(
            ast,
            interner,
            env,
            cache,
            eid,
            check_control,
            in_loop,
            frames,
            vals,
            kids,
        ),
        EffFrame::Finish {
            eid,
            start_epoch,
            check_control,
            in_loop,
            n,
        } => {
            let acc = drain_or(vals, n);
            store_eff_cache(cache, eid, start_epoch, check_control && !in_loop, acc);
            vals.push(acc);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single evaluation step checks cache, dispatches scoped forms, or pushes child expression frames"
)]
fn step_eval_frame(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    cache: Option<&mut FastHashMap<ExprId, (u64, bool)>>,
    eid: ExprId,
    check_control: bool,
    in_loop: bool,
    frames: &mut Vec<EffFrame>,
    vals: &mut Vec<bool>,
    kids: &mut Vec<(ExprId, bool, bool)>,
) {
    let cur_epoch = env.diag_epoch();
    let elig = check_control && !in_loop;
    if let Some(hit) = lookup_eff_cache(cache.as_deref(), eid, cur_epoch, elig) {
        vals.push(hit);
        return;
    }
    let Some(expr) = ast.expr(eid) else {
        vals.push(false);
        return;
    };
    if push_scoped_expr_frames(
        ast,
        interner,
        env,
        eid,
        expr,
        cur_epoch,
        check_control,
        in_loop,
        frames,
    ) {
        return;
    }
    kids.clear();
    let direct = step_eff_expr(ast, interner, env, expr, check_control, in_loop, kids);
    if direct || kids.is_empty() {
        store_eff_cache(cache, eid, cur_epoch, elig, direct);
        vals.push(direct);
    } else {
        frames.push(EffFrame::Finish {
            eid,
            start_epoch: cur_epoch,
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

/// Checks whether any argument to a HOF call passes an effectful or unknown
/// callable (including lambdas, conditional/match/block callbacks, and
/// callback-position field/index/call expressions) for the `call_loc` walker.
pub(in super::super) fn hof_args_have_effectful_callback(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    hof_name: &str,
    args: &[CallArg],
) -> bool {
    check_hof_args_common(ast, interner, env, hof_name, args, false, None)
}

fn check_hof_args_common(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    hof_name: &str,
    args: &[CallArg],
    include_diag: bool,
    mut kids: Option<&mut Vec<(ExprId, bool, bool)>>,
) -> bool {
    let last_idx = args.len().saturating_sub(1);
    for (i, arg) in args.iter().enumerate() {
        if let Some(v) = arg.value {
            let is_cb = is_hof_cb_arg_pos(interner, hof_name, arg, i, last_idx);
            if hof_callback_expr_effectful(
                ast,
                interner,
                env,
                v,
                include_diag,
                is_cb,
                kids.as_deref_mut(),
            ) {
                return true;
            }
        } else if let Some(lbl) = arg.label
            && env.is_effectful_callee(interner, lbl, include_diag)
        {
            return true;
        }
    }
    false
}

fn hof_callback_expr_effectful(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    root: ExprId,
    strict: bool,
    is_cb_pos: bool,
    mut kids: Option<&mut Vec<(ExprId, bool, bool)>>,
) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        match ast.expr(eid) {
            Some(Expr::Name(s)) if env.is_effectful_callee(interner, *s, strict) => return true,
            Some(Expr::Name(_)) => {}
            Some(Expr::Lambda { params, body }) => {
                if let Some(k) = kids.as_deref_mut() {
                    if params.is_empty() {
                        k.push((*body, false, false));
                    } else if eval_lambda_body_effect(ast, interner, env, params, *body) {
                        return true;
                    }
                } else if eval_lambda_body_effect(ast, interner, env, params, *body) {
                    return true;
                }
            }
            Some(Expr::If {
                then_branch,
                else_branch,
                ..
            }) => {
                stack.push(*then_branch);
                if let Some(el) = else_branch {
                    stack.push(*el);
                }
            }
            Some(Expr::Match { arms, .. }) => {
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            Some(Expr::Else { expr, arms }) => {
                stack.push(*expr);
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            Some(Expr::Block { stmts, tail }) => {
                if !stmts.is_empty() {
                    return true;
                }
                if let Some(t) = tail {
                    stack.push(*t);
                }
            }
            Some(Expr::Annotated { expr, .. } | Expr::WithFacet { base: expr, .. }) => {
                stack.push(*expr);
            }
            Some(e)
                if is_pure_non_callable_expr(e)
                    || matches!(
                        e,
                        Expr::Array(_) | Expr::Tuple(_) | Expr::Record(_) | Expr::Display(_)
                    ) => {}
            _ if is_cb_pos => return true,
            _ => {}
        }
    }
    false
}

fn eval_lambda_body_effect(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    params: &[zed_syntax::ast::Param],
    body: ExprId,
) -> bool {
    let saved = env.scope_depth();
    env.push_scope();
    for p in params {
        env.set_local_var(p.name, false, false, true);
    }
    let res = eval_non_diag_effect(ast, interner, env, None, body, false);
    env.pop_scopes_to(saved);
    res
}

fn step_eff_expr(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    expr: &Expr,
    check_control: bool,
    in_loop: bool,
    kids: &mut Vec<(ExprId, bool, bool)>,
) -> bool {
    match expr {
        Expr::MutMethodCall { .. } => return true,
        Expr::Lambda { .. } => return false,
        Expr::Annotated {
            annots,
            expr: inner,
        } => {
            for a in annots {
                for arg in &a.args {
                    if let Some(v) = arg.value {
                        kids.push((v, check_control, in_loop));
                    }
                }
            }
            kids.push((*inner, check_control, in_loop));
            return false;
        }
        Expr::Call { callee, args } => match ast.expr(*callee) {
            Some(Expr::Name(s)) => {
                if env.is_effectful_call(interner, *s, args, true) {
                    return true;
                }
                let cname = sym_str(interner, *s);
                if is_hof_combinator_name(cname)
                    && check_hof_args_common(ast, interner, env, cname, args, true, Some(kids))
                {
                    return true;
                }
            }
            _ => return true,
        },
        Expr::MethodCall { method, args, .. } => {
            if env.is_effectful_callee(interner, *method, true) {
                return true;
            }
            let mname = sym_str(interner, *method);
            if is_hof_combinator_name(mname)
                && check_hof_args_common(ast, interner, env, mname, args, true, Some(kids))
            {
                return true;
            }
        }
        Expr::InfixCall { op, .. } if env.is_effectful_callee(interner, *op, true) => return true,
        _ => {}
    }
    let mut raw = Vec::new();
    push_non_block_children(expr, &mut raw);
    for e in raw {
        kids.push((e, check_control, in_loop));
    }
    false
}
