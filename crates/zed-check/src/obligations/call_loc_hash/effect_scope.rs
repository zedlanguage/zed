//! Lexically scoped block, statement, IIFE-lambda, pattern, and comprehension
//! effect frames for [`super::effect::eval_non_diag_effect`] (`design/04-06 §1.1(6)`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, InitTarget, Param, Pat, PatId, Stmt,
    StmtId,
};

use super::super::call_loc_hash_ast::{has_annot, peel_annots};
use super::effect::{EffFrame, classify_local_rhs_callable};
use super::env::{ScopedDiagEnv, is_diag_push_target, is_primed_loop_push};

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
    let mut param_binds = Vec::with_capacity(params.len());
    let mut eval_kids = Vec::new();
    for a in args {
        if let Some(v) = a.value {
            eval_kids.push(v);
        }
    }
    for (idx, p) in params.iter().enumerate() {
        if let Some(d) = p.default {
            eval_kids.push(d);
        }
        let matched = args
            .iter()
            .find(|a| a.label == Some(p.name))
            .or_else(|| args.get(idx).filter(|a| a.label.is_none()));
        let (is_imp, is_unk) = if let Some(arg) = matched {
            if let Some(v) = arg.value {
                classify_local_rhs_callable(ast, interner, env, v)
            } else if let Some(lbl) = arg.label {
                classify_sym_flags(interner, env, lbl)
            } else {
                (false, true)
            }
        } else if let Some(def) = p.default {
            classify_local_rhs_callable(ast, interner, env, def)
        } else {
            (false, true)
        };
        param_binds.push((p.name, is_imp, is_unk));
    }
    frames.push(EffFrame::Finish {
        eid: call_eid,
        start_epoch,
        check_control,
        in_loop,
        n: eval_kids.len() + 1,
    });
    frames.push(EffFrame::PopScope);
    frames.push(EffFrame::Eval {
        eid: body,
        check_control: false,
        in_loop: false,
    });
    for (sym, imp, unk) in param_binds.into_iter().rev() {
        frames.push(EffFrame::BindLocalFlags(sym, imp, unk));
    }
    frames.push(EffFrame::EnterScope);
    for k in eval_kids.into_iter().rev() {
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
            frames.push(EffFrame::Eval {
                eid: *value,
                check_control,
                in_loop,
            });
        }
        Some(Stmt::Initial { target, value, .. }) => {
            let (imp, unk) = classify_local_rhs_callable(ast, interner, env, *value);
            match target {
                InitTarget::Typed { name, .. } => {
                    frames.push(EffFrame::BindLocalFlags(*name, imp, unk));
                }
                InitTarget::Names(ns) => {
                    for &n in ns {
                        frames.push(EffFrame::BindLocalFlags(n, imp, unk));
                    }
                }
                InitTarget::FrameBoundary { .. } | InitTarget::Indexed { .. } => {}
            }
            frames.push(EffFrame::Eval {
                eid: *value,
                check_control,
                in_loop,
            });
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
            frames.push(EffFrame::Eval {
                eid: *e,
                check_control,
                in_loop,
            });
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
    reason = "nested declaration statement handler checks annotations, updates local env, and queues exprs"
)]
fn step_scoped_decl_stmt(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    did: DeclId,
    check_control: bool,
    in_loop: bool,
    frames: &mut Vec<EffFrame>,
    vals: &mut Vec<bool>,
) {
    let (annots, inner) = peel_annots(ast, did);
    let mut annot_exprs: Vec<ExprId> = annots
        .iter()
        .flat_map(|a| a.args.iter().filter_map(|arg| arg.value))
        .collect();
    match ast.decl(inner) {
        Some(Decl::Push { target, value }) => {
            if !is_primed_loop_push(target, interner) && !is_diag_push_target(target, env, interner)
            {
                vals.push(true);
                return;
            }
            annot_exprs.extend(target.keys.iter().copied());
            annot_exprs.push(*value);
            push_stmt_expr_list(&annot_exprs, check_control, in_loop, frames, vals);
        }
        Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
            let is_diag =
                has_annot(&annots, interner, "diagnostic") || has_annot(&annots, interner, "log");
            let (_, is_impure) = env.eval_nested_fn_flags(interner, inner, is_diag);
            env.set_local_diag(*name, is_diag, false, is_impure);
            push_stmt_expr_list(&annot_exprs, check_control, in_loop, frames, vals);
        }
        Some(Decl::Bind { targets, value, .. }) => {
            let (imp, unk) = classify_local_rhs_callable(ast, interner, env, *value);
            for t in targets {
                if let BindTarget::Name(sym) = t {
                    frames.push(EffFrame::BindLocalFlags(*sym, imp, unk));
                }
            }
            annot_exprs.push(*value);
            push_stmt_expr_list(&annot_exprs, check_control, in_loop, frames, vals);
        }
        Some(Decl::Expr(e)) => {
            annot_exprs.push(*e);
            push_stmt_expr_list(&annot_exprs, check_control, in_loop, frames, vals);
        }
        _ => push_stmt_expr_list(&annot_exprs, check_control, in_loop, frames, vals),
    }
}

fn push_stmt_expr_list(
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
