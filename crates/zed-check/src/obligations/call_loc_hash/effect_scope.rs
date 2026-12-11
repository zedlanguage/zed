//! Lexically scoped block, statement, IIFE-lambda, pattern, and comprehension
//! effect frames for [`super::effect::eval_non_diag_effect`] (`design/04-06 §1.1(6)`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Expr, ExprId, InitTarget, Param, Pat, PatId, Stmt, StmtId,
};

use super::effect::{EffFrame, classify_local_rhs_callable};
use super::env::{ScopedDiagEnv, is_diag_push_target, is_primed_loop_push};
use super::nested::{collect_indexed_exprs, step_scoped_decl_stmt};

#[expect(
    clippy::too_many_arguments,
    reason = "scoped expression dispatcher checks scoped forms and pushes finish/scope frames"
)]
pub(super) fn push_scoped_expr_frames(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    eid: ExprId,
    expr: &Expr,
    start_epoch: u64,
    check_control: bool,
    in_loop: bool,
    frames: &mut Vec<EffFrame>,
) -> bool {
    match expr {
        Expr::Block { stmts, tail } => {
            push_finish(
                frames,
                eid,
                start_epoch,
                check_control,
                in_loop,
                stmts.len() + usize::from(tail.is_some()),
            );
            frames.push(EffFrame::PopScope);
            if let Some(t) = tail {
                push_eval(frames, *t, check_control, in_loop);
            }
            for &sid in stmts.iter().rev() {
                frames.push(EffFrame::EvalStmt {
                    sid,
                    check_control,
                    in_loop,
                });
            }
            frames.push(EffFrame::EnterScope);
        }
        Expr::Match { .. } | Expr::Else { .. } => {
            push_match_or_else_frames(eid, expr, start_epoch, check_control, in_loop, frames);
        }
        Expr::For { gens, guard, body } => {
            push_for_frames(
                eid,
                gens,
                *guard,
                *body,
                start_epoch,
                check_control,
                in_loop,
                frames,
            );
        }
        Expr::Loop { step_var, body } => {
            push_finish(frames, eid, start_epoch, check_control, in_loop, 1);
            frames.push(EffFrame::PopScope);
            push_eval(frames, *body, check_control, true);
            if let Some(sv) = step_var {
                frames.push(EffFrame::BindLocalFlags(*sv, false, false));
            }
            frames.push(EffFrame::EnterScope);
        }
        Expr::Call { callee, args } => {
            let Some(Expr::Lambda { params, body }) = ast.expr(*callee) else {
                return false;
            };
            push_iife_frames(
                ast,
                interner,
                env,
                eid,
                params,
                *body,
                args,
                start_epoch,
                check_control,
                in_loop,
                frames,
            );
        }
        _ => return false,
    }
    true
}

fn push_match_or_else_frames(
    eid: ExprId,
    expr: &Expr,
    start_epoch: u64,
    check_control: bool,
    in_loop: bool,
    frames: &mut Vec<EffFrame>,
) {
    match expr {
        Expr::Match { scrutinee, arms } => {
            let n = 1 + arms
                .iter()
                .map(|a| 1 + usize::from(a.guard.is_some()))
                .sum::<usize>();
            push_finish(frames, eid, start_epoch, check_control, in_loop, n);
            for arm in arms.iter().rev() {
                frames.push(EffFrame::PopScope);
                push_eval(frames, arm.body, check_control, in_loop);
                if let Some(g) = arm.guard {
                    push_eval(frames, g, check_control, in_loop);
                }
                frames.push(EffFrame::BindPat(arm.pat));
                frames.push(EffFrame::EnterScope);
            }
            push_eval(frames, *scrutinee, check_control, in_loop);
        }
        Expr::Else { expr: inner, arms } => {
            push_finish(
                frames,
                eid,
                start_epoch,
                check_control,
                in_loop,
                1 + arms.len(),
            );
            for arm in arms.iter().rev() {
                frames.push(EffFrame::PopScope);
                push_eval(frames, arm.body, check_control, in_loop);
                if let Some(p) = arm.pat {
                    frames.push(EffFrame::BindPat(p));
                }
                frames.push(EffFrame::EnterScope);
            }
            push_eval(frames, *inner, check_control, in_loop);
        }
        _ => {}
    }
}

fn push_eval(frames: &mut Vec<EffFrame>, eid: ExprId, check_control: bool, in_loop: bool) {
    frames.push(EffFrame::Eval {
        eid,
        check_control,
        in_loop,
    });
}

fn push_finish(
    frames: &mut Vec<EffFrame>,
    eid: ExprId,
    start_epoch: u64,
    check_control: bool,
    in_loop: bool,
    n: usize,
) {
    frames.push(EffFrame::Finish {
        eid,
        start_epoch,
        check_control,
        in_loop,
        n,
    });
}

#[expect(
    clippy::too_many_arguments,
    reason = "for-comprehension planner pushes generator binders and guard/body frames in lexical order"
)]
fn push_for_frames(
    eid: ExprId,
    gens: &[zed_syntax::ast::ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    start_epoch: u64,
    check_control: bool,
    in_loop: bool,
    frames: &mut Vec<EffFrame>,
) {
    let n = gens.len() + usize::from(guard.is_some()) + 1;
    push_finish(frames, eid, start_epoch, check_control, in_loop, n);
    frames.push(EffFrame::PopScope);
    push_eval(frames, body, check_control, in_loop);
    if let Some(g) = guard {
        push_eval(frames, g, check_control, in_loop);
    }
    for g in gens.iter().rev() {
        for b in &g.binders {
            if let BindTarget::Name(sym) = b {
                frames.push(EffFrame::BindLocalFlags(*sym, false, true));
            }
        }
        push_eval(frames, g.iter, check_control, in_loop);
    }
    frames.push(EffFrame::EnterScope);
}

#[expect(
    clippy::too_many_arguments,
    reason = "IIFE frame planner evaluates args in outer scope and binds matched lambda parameters in inner scope"
)]
fn push_iife_frames(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    call_eid: ExprId,
    params: &[Param],
    body: ExprId,
    args: &[CallArg],
    start_epoch: u64,
    check_control: bool,
    in_loop: bool,
    frames: &mut Vec<EffFrame>,
) {
    // Bind lambda-call arguments by A7 named-or-positional slot order and classify
    // omitted defaults sequentially after preceding parameters are bound (`R6-R7-U4`).
    let param_to_arg = crate::obligations::call_loc_nested::map_iife_param_to_arg(params, args);
    let arg_flags: Vec<(bool, bool)> = args
        .iter()
        .map(|arg| {
            if let Some(v) = arg.value {
                classify_local_rhs_callable(ast, interner, env, v)
            } else if let Some(lbl) = arg.label {
                classify_sym_flags(interner, env, lbl)
            } else {
                (false, true)
            }
        })
        .collect();
    let eval_args: Vec<ExprId> = args.iter().filter_map(|a| a.value).collect();
    let omitted_defaults = params
        .iter()
        .enumerate()
        .filter(|(idx, p)| param_to_arg[*idx].is_none() && p.default.is_some())
        .count();
    frames.push(EffFrame::Finish {
        eid: call_eid,
        start_epoch,
        check_control,
        in_loop,
        n: eval_args.len() + omitted_defaults + 1,
    });
    frames.push(EffFrame::PopScope);
    frames.push(EffFrame::Eval {
        eid: body,
        check_control: false,
        in_loop: false,
    });
    for (idx, p) in params.iter().enumerate().rev() {
        if let Some(ai) = param_to_arg[idx] {
            let (imp, unk) = arg_flags[ai];
            frames.push(EffFrame::BindLocalFlags(p.name, imp, unk));
        } else if let Some(def) = p.default {
            frames.push(EffFrame::BindLocalFromExpr(p.name, def));
            frames.push(EffFrame::Eval {
                eid: def,
                check_control,
                in_loop,
            });
        } else {
            frames.push(EffFrame::BindLocalFlags(p.name, false, true));
        }
    }
    frames.push(EffFrame::EnterScope);
    for k in eval_args.into_iter().rev() {
        frames.push(EffFrame::Eval {
            eid: k,
            check_control,
            in_loop,
        });
    }
}

fn classify_sym_flags(interner: &Interner, env: &ScopedDiagEnv<'_>, sym: SymId) -> (bool, bool) {
    if env.is_effectful_fn(interner, sym) {
        (true, false)
    } else if env.is_effectful_callee(interner, sym, false) {
        (false, true)
    } else {
        (false, false)
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "scoped statement dispatcher checks control flow, updates local env, and queues expr frames"
)]
pub(super) fn step_scoped_stmt(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    sid: StmtId,
    check_control: bool,
    in_loop: bool,
    frames: &mut Vec<EffFrame>,
    vals: &mut Vec<bool>,
) {
    match ast.stmt(sid) {
        Some(Stmt::Emit { .. }) => vals.push(true),
        Some(Stmt::Return(_)) if check_control => vals.push(true),
        Some(Stmt::Break) if check_control && !in_loop => vals.push(true),
        Some(Stmt::Return(es)) => push_stmt_expr_list(es, check_control, in_loop, frames, vals),
        Some(Stmt::Bind { targets, value, .. }) => {
            let (imp, unk) = classify_local_rhs_callable(ast, interner, env, *value);
            for t in targets {
                if let BindTarget::Name(sym) = t {
                    frames.push(EffFrame::BindLocalFlags(*sym, imp, unk));
                }
            }
            push_eval(frames, *value, check_control, in_loop);
        }
        Some(Stmt::Initial { target, value, .. }) => {
            step_initial_stmt(
                ast,
                interner,
                env,
                target,
                *value,
                check_control,
                in_loop,
                frames,
            );
        }
        Some(Stmt::Push { target, value }) => {
            if !is_primed_loop_push(target, interner) && !is_diag_push_target(target, env, interner)
            {
                vals.push(true);
                return;
            }
            let mut es = target.keys.clone();
            es.push(*value);
            push_stmt_expr_list(&es, check_control, in_loop, frames, vals);
        }
        Some(Stmt::Expr(e) | Stmt::While(e) | Stmt::Until(e)) => {
            push_eval(frames, *e, check_control, in_loop);
        }
        Some(Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => {
            frames.push(EffFrame::BindLocalFlags(*name, false, false));
            let mut es = Vec::new();
            collect_indexed_exprs(keys, *value, boundaries, &mut es);
            push_stmt_expr_list(&es, check_control, in_loop, frames, vals);
        }
        Some(Stmt::Decl(did)) => {
            step_scoped_decl_stmt(
                ast,
                interner,
                env,
                *did,
                check_control,
                in_loop,
                frames,
                vals,
            );
        }
        _ => vals.push(false),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "initial statement helper classifies rhs callable and queues init bindings"
)]
fn step_initial_stmt(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    target: &InitTarget,
    value: ExprId,
    check_control: bool,
    in_loop: bool,
    frames: &mut Vec<EffFrame>,
) {
    let (imp, unk) = classify_local_rhs_callable(ast, interner, env, value);
    match target {
        InitTarget::Typed { name, .. } => frames.push(EffFrame::BindLocalFlags(*name, imp, unk)),
        InitTarget::Names(ns) => {
            for &n in ns {
                frames.push(EffFrame::BindLocalFlags(n, imp, unk));
            }
        }
        InitTarget::FrameBoundary { .. } | InitTarget::Indexed { .. } => {}
    }
    push_eval(frames, value, check_control, in_loop);
}

pub(super) fn push_stmt_expr_list(
    es: &[ExprId],
    check_control: bool,
    in_loop: bool,
    frames: &mut Vec<EffFrame>,
    vals: &mut Vec<bool>,
) {
    match es {
        [] => vals.push(false),
        [one] => push_eval(frames, *one, check_control, in_loop),
        many => {
            frames.push(EffFrame::OrValues(many.len()));
            for &e in many.iter().rev() {
                push_eval(frames, e, check_control, in_loop);
            }
        }
    }
}

pub(in super::super) fn for_each_pat_binder(
    ast: &AstArena,
    root: PatId,
    mut on_sym: impl FnMut(SymId),
) {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ast.pat(pid) else { continue };
        match pat {
            Pat::Name(sym)
            | Pat::Is {
                binder: Some(sym), ..
            } => on_sym(*sym),
            Pat::Tuple(ps) | Pat::Or(ps) => stack.extend(ps.iter().copied()),
            Pat::Atom {
                fields, positional, ..
            } => {
                stack.extend(positional.iter().copied());
                push_pat_fields(fields, &mut stack, &mut on_sym);
            }
            Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                push_pat_fields(fields, &mut stack, &mut on_sym);
            }
            Pat::List { items, rest } => {
                stack.extend(items.iter().copied());
                if let Some(r) = rest {
                    on_sym(*r);
                }
            }
            _ => {}
        }
    }
}

fn push_pat_fields(
    fields: &[zed_syntax::ast::PatField],
    stack: &mut Vec<PatId>,
    on_sym: &mut impl FnMut(SymId),
) {
    for f in fields {
        match f.pat {
            Some(p) => stack.push(p),
            None => on_sym(f.name),
        }
    }
}

pub(super) fn bind_pat_unknown(ast: &AstArena, root: PatId, env: &mut ScopedDiagEnv<'_>) {
    for_each_pat_binder(ast, root, |sym| env.set_local_var(sym, false, false, true));
}

pub(super) const fn is_pure_non_callable_expr(expr: &Expr) -> bool {
    matches!(
        expr,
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
            | Expr::Binary { .. }
    )
}
