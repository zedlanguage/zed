//! Iterative checking for `::len`, `::frames`, `with bound(n)`, `*.` mutating
//! method calls, and generation-scoped block statements (`initial`, `while`,
//! `until`, `break;`, `IndexedDef`).

use zed_domains::{Bound, Interval};
use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId, Stmt, StmtId};
use zed_types::TypeId;

use crate::env::TypeEnv;
use crate::gen_check::indexed_check::enter_stmt_indexed_def;
use crate::gen_check::retention::{BoundFacetValidation, validate_bound_facet};
use crate::gen_check::state::GenFrame;
use crate::gen_check::{
    E_GEN_BREAK_INVALID, E_GEN_INITIAL_SCOPE, E_GEN_INVALID_BOUND_FACET, E_GEN_UNBOUNDED_FRAMES,
    emit_gen_error,
};
use crate::infer::{CallableFrame, CheckInputs, CheckMode, Step, record};

/// Enters `Expr::ReadFacet` (`sim::len`, `sim::frames`, etc.).
pub(crate) fn enter_read_facet(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    receiver: ExprId,
    facet: SymId,
    span: Span,
    work: &mut Vec<Step>,
) {
    let is_self_frames = inputs.interner.resolve(facet) == Some("frames")
        && matches!(inputs.ast.expr(receiver), Some(Expr::Name(sym)) if env
            .gen_plans
            .active_loops
            .iter()
            .any(|ctx| ctx.loop_name == Some(*sym)));

    let resume_at = work.len();
    env.gen_plans.frames.push(GenFrame::FinishReadFacet {
        resume_at,
        id,
        receiver,
        facet,
        skip_recv_pop: is_self_frames,
        span,
    });
    if is_self_frames {
        if let Some(rspan) = inputs.ast.expr_span(receiver) {
            env.resolved_builtin_spans.insert(rspan);
        }
    } else {
        work.push(Step::EnterExpr {
            id: receiver,
            mode: CheckMode::Synth,
        });
    }
}

/// Finishes `Expr::ReadFacet`: synthesizes `sim::len` and `sim::frames` and
/// enforces the demanded-history rule (`E_GEN_UNBOUNDED_FRAMES`).
#[expect(
    clippy::too_many_arguments,
    reason = "facet finisher checks receiver loop plan, demanded bound, and synthesizes morphism type"
)]
pub(crate) fn finish_read_facet(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    receiver: ExprId,
    facet: SymId,
    skip_recv_pop: bool,
    span: Span,
    vals: &mut Vec<TypeId>,
) {
    if !skip_recv_pop {
        let _ = vals.pop();
    }
    if skip_recv_pop {
        let frame_ty = match inputs.ast.expr(receiver) {
            Some(Expr::Name(sym)) => env
                .gen_plans
                .active_loops
                .iter()
                .rev()
                .find(|c| c.loop_name == Some(*sym))
                .map_or(env.arena.any_struct, |c| c.frame_ty),
            _ => env.arena.any_struct,
        };
        let ty = env.arena.morphism(env.arena.int_ty, frame_ty, false);
        record(env, id, ty, vals);
        return;
    }

    let facet_name = inputs.interner.resolve(facet).unwrap_or("");
    let loop_expr = resolve_loop_plan_expr(env, inputs, receiver);
    match facet_name {
        "len" => finish_len_facet(env, id, loop_expr, vals),
        "frames" => finish_frames_facet(env, id, loop_expr, span, vals),
        _ => record(env, id, env.arena.any, vals),
    }
}

fn finish_len_facet(
    env: &mut TypeEnv,
    id: ExprId,
    loop_expr: Option<ExprId>,
    vals: &mut Vec<TypeId>,
) {
    let ty = if let Some(lid) = loop_expr
        && let Some(plan) = env.gen_plans.loops.get(&lid)
    {
        if let Some(c) = plan.step_count.exact_const {
            env.arena.int_singleton(Int::from(c))
        } else if !plan.step_count.may_be_zero {
            env.arena.int_interval(Interval::at_least(Int::from(1i64)))
        } else {
            env.arena.int_interval(Interval::at_least(Int::zero()))
        }
    } else {
        env.arena.int_interval(Interval::at_least(Int::zero()))
    };
    record(env, id, ty, vals);
}

fn finish_frames_facet(
    env: &mut TypeEnv,
    id: ExprId,
    loop_expr: Option<ExprId>,
    span: Span,
    vals: &mut Vec<TypeId>,
) {
    let explicit_bound = env.gen_plans.bounded_frames_exprs.get(&id).copied();
    let ty = if let Some(lid) = loop_expr
        && let Some(plan) = env.gen_plans.loops.get_mut(&lid)
    {
        let need_err = !plan.step_count.has_upper_bound && explicit_bound.is_none();
        if let Some(n) = explicit_bound {
            plan.demanded_bound = Some(plan.demanded_bound.map_or(n, |p| p.max(n)));
            for gv in &mut plan.gen_vars {
                gv.retention = gv.retention.max_frames(n);
            }
        }
        let frame_ty = plan.frame_ty;
        let exact_const = plan.step_count.exact_const;
        if need_err {
            emit_gen_error(
                env,
                E_GEN_UNBOUNDED_FRAMES,
                span,
                "runtime `::frames` read on a loop with no proven upper step bound requires `with bound(n)`".to_owned(),
            );
        }
        let key_ty = frames_domain_type(env, exact_const, explicit_bound);
        env.arena.morphism(key_ty, frame_ty, false)
    } else {
        let key_ty = env.arena.int_interval(Interval::at_least(Int::zero()));
        env.arena.morphism(key_ty, env.arena.any_struct, false)
    };
    record(env, id, ty, vals);
}

fn frames_domain_type(
    env: &mut TypeEnv,
    exact_len: Option<u64>,
    explicit_bound: Option<u64>,
) -> TypeId {
    if let Some(n) = exact_len {
        let lo = explicit_bound.map_or(0u64, |b| n.saturating_sub(b));
        if n == 0 || lo >= n {
            return env.arena.never;
        }
        let hi = n.saturating_sub(1);
        return env.arena.int_interval(Interval::closed(
            Bound::Finite(Int::from(lo)),
            Bound::Finite(Int::from(hi)),
        ));
    }
    env.arena.int_interval(Interval::at_least(Int::zero()))
}

fn resolve_loop_plan_expr(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    receiver: ExprId,
) -> Option<ExprId> {
    if env.gen_plans.loops.contains_key(&receiver) {
        return Some(receiver);
    }
    if let Some(Resolution::Single(def_id)) = inputs.resolved.expr_resolution(receiver) {
        return env.gen_plans.loop_def_plans.get(def_id).copied();
    }
    None
}

/// Enters `Expr::WithFacet` (`sim::frames with bound(4)`).
#[expect(
    clippy::too_many_arguments,
    reason = "with-facet entry validates bound argument before checking base facet expression"
)]
pub(crate) fn enter_with_facet(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    base: ExprId,
    facet: SymId,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<Step>,
) {
    if inputs.interner.resolve(facet) == Some("bound") {
        match validate_bound_facet(inputs.ast, inputs.interner, args, span) {
            BoundFacetValidation::Valid(n) => {
                env.gen_plans.bounded_frames_exprs.insert(base, n);
            }
            BoundFacetValidation::Invalid {
                message,
                span: bad_span,
            } => {
                emit_gen_error(env, E_GEN_INVALID_BOUND_FACET, bad_span, message.to_owned());
                env.gen_plans.bounded_frames_exprs.insert(base, 0);
            }
        }
    }
    let resume_at = work.len();
    env.gen_plans.frames.push(GenFrame::FinishWithFacet {
        resume_at,
        id,
        args: args.to_vec(),
    });
    for a in args.iter().rev() {
        if let Some(v) = a.value {
            work.push(Step::EnterExpr {
                id: v,
                mode: CheckMode::Synth,
            });
        }
    }
    work.push(Step::EnterExpr {
        id: base,
        mode: CheckMode::Synth,
    });
}

/// Finishes `Expr::WithFacet`, forwarding the bounded `::frames` morphism type.
pub(crate) fn finish_with_facet(
    env: &mut TypeEnv,
    id: ExprId,
    args: &[CallArg],
    vals: &mut Vec<TypeId>,
) {
    let arg_count = args.iter().filter(|a| a.value.is_some()).count();
    let start = vals.len().saturating_sub(arg_count);
    let _ = vals.drain(start..);
    let base_ty = vals.pop().unwrap_or(env.arena.any);
    record(env, id, base_ty, vals);
}

/// Enters `Expr::MutMethodCall` (`pos*.bump(1)`, `grid[i]*.relax()`).
pub(crate) fn enter_mut_method_call(
    env: &mut TypeEnv,
    id: ExprId,
    receiver: ExprId,
    method: SymId,
    args: &[CallArg],
    work: &mut Vec<Step>,
) {
    let arg_count = args.iter().filter(|a| a.value.is_some()).count();
    let resume_at = work.len();
    env.gen_plans.frames.push(GenFrame::FinishMutMethodCall {
        resume_at,
        id,
        method,
        arg_count,
    });
    for a in args.iter().rev() {
        if let Some(v) = a.value {
            work.push(Step::EnterExpr {
                id: v,
                mode: CheckMode::Synth,
            });
        }
    }
    work.push(Step::EnterExpr {
        id: receiver,
        mode: CheckMode::Synth,
    });
}

/// Finishes `Expr::MutMethodCall`, preserving receiver/UFCS return type.
pub(crate) fn finish_mut_method_call(
    env: &mut TypeEnv,
    id: ExprId,
    method: SymId,
    arg_count: usize,
    vals: &mut Vec<TypeId>,
) {
    let start = vals.len().saturating_sub(arg_count);
    let _ = vals.drain(start..);
    let recv_ty = vals.pop().unwrap_or(env.arena.any);
    let ret_ty = env
        .ufcs_by_name
        .get(&method)
        .and_then(|cands| cands.first().copied())
        .and_then(|def_id| env.fn_sigs.get(&def_id).map(|sig| sig.ret_ty))
        .unwrap_or(recv_ty);
    record(env, id, ret_ty, vals);
}

/// Dispatches generation-related block statements inside `infer_ctrl::exec_stmt`.
pub(crate) fn exec_gen_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &[CallableFrame],
    sid: StmtId,
    span: Span,
    work: &mut Vec<Step>,
) {
    let Some(stmt) = inputs.ast.stmt(sid) else {
        return;
    };
    let active = env.gen_plans.active_loops.last();
    let active_in_callable = active.is_some_and(|ctx| ctx.callable_depth == callables.len());

    match stmt {
        Stmt::Initial { value, .. } => {
            if !active.is_some_and(|ctx| ctx.is_loop && ctx.callable_depth == callables.len()) {
                emit_gen_error(
                    env,
                    E_GEN_INITIAL_SCOPE,
                    span,
                    "`initial` is only valid directly inside a `loop` body".to_owned(),
                );
                push_synth_discard(*value, work);
            }
        }
        Stmt::While(cond) | Stmt::Until(cond) if !active_in_callable => {
            let kw = if matches!(stmt, Stmt::While(_)) {
                "while"
            } else {
                "until"
            };
            emit_gen_error(
                env,
                E_GEN_BREAK_INVALID,
                span,
                format!("`{kw}` guard is only valid directly inside a `loop` or `for` body"),
            );
            push_synth_discard(*cond, work);
        }
        Stmt::Break if !active_in_callable => emit_gen_error(
            env,
            E_GEN_BREAK_INVALID,
            span,
            "`break;` is only valid directly inside a `loop` or `for` (cannot cross a lambda or function boundary)".to_owned(),
        ),
        Stmt::Push { target, value } => {
            push_synth_discard(*value, work);
            for &k in target.keys.iter().rev() {
                push_synth_discard(k, work);
            }
        }
        Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
        } => enter_stmt_indexed_def(
            env, inputs, sid, *name, keys, *value, boundaries, span, work,
        ),
        _ => {}
    }
}

fn push_synth_discard(id: ExprId, work: &mut Vec<Step>) {
    work.push(Step::PopDiscard);
    work.push(Step::EnterExpr {
        id,
        mode: CheckMode::Synth,
    });
}
