//! Iterative block, statement, binding, `return`, and `if`/branch-narrowing
//! steps for [`crate::infer::check_expr_iter`].

use zed_span::Span;
use zed_syntax::ast::{BindTarget, ExprId, Stmt, StmtId};
use zed_types::{TypeId, extract_atoms, is_subtype, project_tuple_elem, without_atoms};

use crate::diag::{E_TYPE_MISMATCH, MismatchDiag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::elab::block_plan::expr_always_returns;
use crate::env::TypeEnv;
use crate::failure::{CheckExpectation, check_subtype_with_repairs};
use crate::infer::{CallableFrame, CheckInputs, CheckMode, FnContext, Step, record};
use crate::infer_local_decl::exec_local_decl;
use crate::narrow::narrow_condition;
use crate::tx::TxMark;
use crate::ty_lower::lower_type;

pub(crate) fn step_block_and_if(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut [CallableFrame],
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::EnterBlock { .. }
        | Step::ExecStmt(_)
        | Step::FinishBindStmt { .. }
        | Step::FinishReturnStmt { .. }
        | Step::FinishBlock { .. } => step_block_stmt(env, inputs, callables, step, work, vals),
        _ => step_if(env, inputs, step, work, vals),
    }
}

fn step_block_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut [CallableFrame],
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::EnterBlock {
            id,
            stmts,
            tail,
            mode,
        } => {
            let mark = env.begin_tx();
            let diverges = stmts.iter().any(|&s| match inputs.ast.stmt(s) {
                Some(Stmt::Return(_) | Stmt::Break) => true,
                Some(Stmt::Expr(sub)) => expr_always_returns(inputs.ast, *sub),
                _ => false,
            });
            work.push(Step::FinishBlock {
                id,
                has_tail: tail.is_some(),
                diverges,
                mark,
            });
            if let Some(t) = tail {
                work.push(Step::EnterExpr { id: t, mode });
            }
            for &s in stmts.iter().rev() {
                work.push(Step::ExecStmt(s));
            }
        }
        Step::ExecStmt(sid) => exec_stmt(env, inputs, callables, sid, work),
        Step::FinishBindStmt {
            targets,
            ann_ty,
            val_expr,
            stmt_span,
        } => finish_bind_stmt(env, inputs, &targets, ann_ty, val_expr, stmt_span, vals),
        Step::FinishReturnStmt {
            expr_id,
            count,
            span,
        } => finish_return_stmt(env, inputs, callables, expr_id, count, span, vals),
        Step::FinishBlock {
            id,
            has_tail,
            diverges,
            mark,
        } => {
            let res = if has_tail {
                let tail_ty = vals.pop().unwrap_or(env.arena.unit);
                if diverges { env.arena.never } else { tail_ty }
            } else if diverges {
                env.arena.never
            } else {
                env.arena.unit
            };
            env.rollback_branch_narrowings(mark);
            record(env, id, res, vals);
        }
        _ => {}
    }
}

fn finish_return_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut [CallableFrame],
    expr_id: Option<ExprId>,
    count: usize,
    span: Span,
    vals: &mut Vec<TypeId>,
) {
    let found = match count {
        0 => env.arena.unit,
        1 => vals.pop().unwrap_or(env.arena.never),
        n => {
            let start = vals.len().saturating_sub(n);
            let items: Vec<TypeId> = vals.drain(start..).collect();
            env.arena.tuple(items)
        }
    };
    let fn_ctx = callables
        .last()
        .map_or_else(FnContext::default, |frame| frame.ctx);
    if !env.unreachable
        && let Some(frame) = callables.last_mut()
    {
        frame.return_tys.push(found);
    }
    if let Some(exp) = fn_ctx.ret_ty {
        let ctx = CheckExpectation {
            expected: exp,
            expr_id,
            span,
            annot_span: fn_ctx.ret_span,
            context: "return type mismatch",
            is_return: true,
        };
        let _ = check_subtype_with_repairs(env, inputs.interner, inputs.source, found, ctx);
    }
}

fn finish_bind_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    ann_ty: Option<(TypeId, Span)>,
    val_expr: ExprId,
    stmt_span: Span,
    vals: &mut Vec<TypeId>,
) {
    let mut val_ty = vals.pop().unwrap_or(env.arena.never);
    if let Some((exp, ann_span)) = ann_ty {
        let vspan = inputs.ast.expr_span(val_expr).unwrap_or(stmt_span);
        let ctx = CheckExpectation {
            expected: exp,
            expr_id: Some(val_expr),
            span: vspan,
            annot_span: Some(ann_span),
            context: "binding type mismatch",
            is_return: false,
        };
        let _ = check_subtype_with_repairs(env, inputs.interner, inputs.source, val_ty, ctx);
        val_ty = exp;
    }
    bind_targets_to_type(env, inputs, targets, val_ty, Some(val_expr), stmt_span);
}

fn step_if(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::EnterIf {
            id,
            cond,
            then_br,
            else_br,
            mode,
        } => {
            work.push(Step::AfterIfCond {
                id,
                cond,
                then_br,
                else_br,
                mode,
            });
            work.push(Step::EnterExpr {
                id: cond,
                mode: CheckMode::Synth,
            });
        }
        Step::AfterIfCond {
            id,
            cond,
            then_br,
            else_br,
            mode,
        } => finish_if_cond(
            env,
            inputs,
            IfCondState {
                id,
                cond,
                then_br,
                else_br,
                mode,
            },
            work,
            vals,
        ),
        Step::AfterIfThen {
            id,
            cond,
            else_br,
            mode,
            then_mark,
            then_unreachable,
        } => finish_if_then(
            env,
            inputs,
            IfThenState {
                id,
                cond,
                else_br,
                mode,
                then_mark,
                then_unreachable,
            },
            work,
            vals,
        ),
        Step::AfterIfElse {
            id,
            else_mark,
            else_unreachable,
        } => finish_if_else(env, id, else_mark, else_unreachable, vals),
        _ => {}
    }
}

fn finish_if_else(
    env: &mut TypeEnv,
    id: ExprId,
    else_mark: TxMark,
    else_unreachable: bool,
    vals: &mut Vec<TypeId>,
) {
    let raw_else = vals.pop().unwrap_or(env.arena.unit);
    let else_ty = if else_unreachable {
        env.arena.never
    } else {
        raw_else
    };
    env.rollback_branch_narrowings(else_mark);
    let then_ty = vals.pop().unwrap_or(env.arena.never);
    let cond_atoms = vals.pop().unwrap_or(env.arena.never);
    let res = env.arena.union([then_ty, else_ty, cond_atoms]);
    record(env, id, res, vals);
}

struct IfCondState {
    id: ExprId,
    cond: ExprId,
    then_br: ExprId,
    else_br: Option<ExprId>,
    mode: CheckMode,
}

fn finish_if_cond(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    st: IfCondState,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let cond_ty = vals.pop().unwrap_or(env.arena.never);
    let pure_cond = without_atoms(&mut env.arena, cond_ty);
    if !is_subtype(&env.arena, pure_cond, env.arena.bool_ty).unwrap_or(false) {
        let cspan = inputs
            .ast
            .expr_span(st.cond)
            .unwrap_or_else(Span::synthetic);
        let d = type_mismatch_diag(
            &env.arena,
            inputs.interner,
            MismatchDiag {
                code: E_TYPE_MISMATCH,
                span: cspan,
                expected: env.arena.bool_ty,
                found: pure_cond,
                context: "`if` condition must be `bool`",
                expected_span: None,
                repairs: Vec::new(),
            },
        );
        push_constrained_diag(env, inputs.interner, d);
    }
    let cond_atoms = extract_atoms(&mut env.arena, cond_ty);
    vals.push(cond_atoms);
    let then_mark = env.begin_tx();
    let prev_unreach = env.unreachable;
    narrow_condition(
        env,
        inputs.ast,
        inputs.resolved,
        inputs.interner,
        st.cond,
        true,
    );
    let then_unreachable = env.unreachable && !prev_unreach;
    work.push(Step::AfterIfThen {
        id: st.id,
        cond: st.cond,
        else_br: st.else_br,
        mode: st.mode,
        then_mark,
        then_unreachable,
    });
    work.push(Step::EnterExpr {
        id: st.then_br,
        mode: st.mode,
    });
}

struct IfThenState {
    id: ExprId,
    cond: ExprId,
    else_br: Option<ExprId>,
    mode: CheckMode,
    then_mark: TxMark,
    then_unreachable: bool,
}

fn finish_if_then(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    st: IfThenState,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let raw_then = vals.pop().unwrap_or(env.arena.never);
    let then_ty = if st.then_unreachable {
        env.arena.never
    } else {
        raw_then
    };
    env.rollback_branch_narrowings(st.then_mark);
    vals.push(then_ty);

    let else_mark = env.begin_tx();
    let prev_unreach = env.unreachable;
    narrow_condition(
        env,
        inputs.ast,
        inputs.resolved,
        inputs.interner,
        st.cond,
        false,
    );
    let else_unreachable = env.unreachable && !prev_unreach;
    work.push(Step::AfterIfElse {
        id: st.id,
        else_mark,
        else_unreachable,
    });
    if let Some(eb) = st.else_br {
        work.push(Step::EnterExpr {
            id: eb,
            mode: st.mode,
        });
    } else {
        vals.push(env.arena.unit);
    }
}

fn exec_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &[CallableFrame],
    sid: StmtId,
    work: &mut Vec<Step>,
) {
    let Some(stmt) = inputs.ast.stmt(sid) else {
        return;
    };
    let span = inputs.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    let cur_ret = callables.last().and_then(|frame| frame.ctx.ret_ty);
    match stmt {
        Stmt::Bind {
            targets, ty, value, ..
        } => {
            let ann = ty.map(|tid| {
                let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid);
                let sp = inputs.ast.type_span(tid).unwrap_or(span);
                (lowered, sp)
            });
            let mode = ann.map_or(CheckMode::Synth, |(t, _)| CheckMode::Check(t));
            crate::gen_check::note_bound_loop(env, inputs, targets, *value, span);
            work.push(Step::FinishBindStmt {
                targets: targets.clone(),
                ann_ty: ann,
                val_expr: *value,
                stmt_span: span,
            });
            work.push(Step::EnterExpr { id: *value, mode });
        }
        Stmt::Return(exprs) => match exprs.as_slice() {
            [] => work.push(Step::FinishReturnStmt {
                expr_id: None,
                count: 0,
                span,
            }),
            [only] => {
                let esp = inputs.ast.expr_span(*only).unwrap_or(span);
                let mode = cur_ret.map_or(CheckMode::Synth, CheckMode::Check);
                work.push(Step::FinishReturnStmt {
                    expr_id: Some(*only),
                    count: 1,
                    span: esp,
                });
                work.push(Step::EnterExpr { id: *only, mode });
            }
            many => {
                work.push(Step::FinishReturnStmt {
                    expr_id: None,
                    count: many.len(),
                    span,
                });
                crate::infer_step::push_synth_rev(many, work);
            }
        },
        Stmt::Expr(e) => {
            work.push(Step::PopDiscard);
            crate::infer_step::push_synth_rev(&[*e], work);
        }
        Stmt::Decl(decl_id) => {
            if !crate::gen_check::try_exec_local_gen_decl(env, inputs, *decl_id, span, work) {
                exec_local_decl(env, inputs, callables, *decl_id, span, work);
            }
        }
        Stmt::Error => {}
        _ => crate::gen_check::exec_gen_stmt(env, inputs, callables, sid, span, work),
    }
}

pub(crate) fn bind_targets_to_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    ty: TypeId,
    val_expr: Option<ExprId>,
    stmt_span: Span,
) {
    if targets.len() == 1 {
        if let BindTarget::Name(sym) = targets[0]
            && let Some(def_id) = env.binder_def(sym, stmt_span)
        {
            env.set_def_type(def_id, ty);
            env.bind_scope_sym(sym, def_id);
            if let Some(ve) = val_expr {
                env.orders.bind_def_from_expr(def_id, ve);
            }
        }
        return;
    }
    let arity = targets.len();
    let expected_tup = env.arena.tuple(vec![env.arena.any; arity]);
    let vspan = val_expr
        .and_then(|e| inputs.ast.expr_span(e))
        .unwrap_or(stmt_span);
    let _ = check_subtype_with_repairs(
        env,
        inputs.interner,
        inputs.source,
        ty,
        CheckExpectation {
            expected: expected_tup,
            expr_id: val_expr,
            span: vspan,
            annot_span: None,
            context: "tuple destructuring type mismatch",
            is_return: false,
        },
    );
    let pure = without_atoms(&mut env.arena, ty);
    for (i, target) in targets.iter().enumerate() {
        if let BindTarget::Name(sym) = *target
            && let Some(def_id) = env.binder_def(sym, stmt_span)
        {
            let sub = project_tuple_elem(&mut env.arena, pure, arity, i);
            env.set_def_type(def_id, sub);
            env.bind_scope_sym(sym, def_id);
        }
    }
}
