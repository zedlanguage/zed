//! Iterative checking for `::len`, `::frames`, `with bound(n)`, `*.` mutating
//! method calls, and generation-scoped block statements (`initial`, `while`,
//! `until`, `break;`, `IndexedDef`).

use zed_domains::{Bound, Interval};
use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId, Stmt, StmtId};
use zed_types::{TypeId, extract_atoms, is_subtype, without_atoms};

use crate::calls::ResolvedCallArg;
use crate::coll_ops::CollectionOp;
use crate::elab::lower_mut_method::classify_mut_call_return;
use crate::env::TypeEnv;
use crate::gen_check::indexed_check::enter_stmt_indexed_def;
use crate::gen_check::retention::{BoundFacetValidation, validate_bound_facet};
use crate::gen_check::state::GenFrame;
use crate::gen_check::{
    E_GEN_BREAK_INVALID, E_GEN_INITIAL_SCOPE, E_GEN_INVALID_BOUND_FACET, E_GEN_UNBOUNDED_FRAMES,
    emit_gen_error,
};
use crate::infer::{CallableFrame, CheckInputs, CheckMode, Step, record};
use crate::member_res::record_selected_call_member;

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
    let recv_ty = if skip_recv_pop {
        env.arena.never
    } else {
        vals.pop().unwrap_or(env.arena.never)
    };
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

    let loop_expr = resolve_loop_plan_expr(env, inputs, receiver);
    match inputs.interner.resolve(facet).unwrap_or("") {
        "len" => finish_len_facet(env, inputs.interner, id, facet, loop_expr, recv_ty, vals),
        "frames" => finish_frames_facet(env, id, loop_expr, span, vals),
        "readsExternal" | "writesExternal" => record(env, id, env.arena.bool_ty, vals),
        _ => record(env, id, env.arena.any, vals),
    }
}

pub(crate) fn is_loop_facet_receiver(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    receiver: ExprId,
) -> bool {
    resolve_loop_plan_expr(env, inputs, receiver).is_some()
}

fn finish_len_facet(
    env: &mut TypeEnv,
    interner: &zed_intern::Interner,
    id: ExprId,
    facet: SymId,
    loop_expr: Option<ExprId>,
    recv_ty: TypeId,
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
    } else if let Some(ty) =
        crate::coll_corpus::try_check_corpus_read_facet(env, interner, id, recv_ty, Some(facet))
    {
        ty
    } else {
        let non_neg = env.arena.int_interval(Interval::at_least(Int::zero()));
        let atoms = extract_atoms(&mut env.arena, recv_ty);
        let pure = without_atoms(&mut env.arena, recv_ty);
        if pure != env.arena.never
            && is_subtype(&env.arena, pure, env.arena.str_ty).unwrap_or(false)
        {
            env.coll_ops.insert(id, CollectionOp::StrLen);
            if atoms == env.arena.never {
                non_neg
            } else {
                env.arena.union([non_neg, atoms])
            }
        } else {
            non_neg
        }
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
        let finite = plan.step_count.has_upper_bound || explicit_bound.is_some();
        if need_err {
            emit_gen_error(
                env,
                E_GEN_UNBOUNDED_FRAMES,
                span,
                "runtime `::frames` read on a loop with no proven upper step bound requires `with bound(n)`".to_owned(),
            );
        }
        if let Some(n) = exact_const {
            let dom = frames_exact_domain(env, n, explicit_bound);
            env.arena.bounded_morphism(dom, dom, frame_ty, true)
        } else {
            let perm = env.arena.int_interval(Interval::at_least(Int::zero()));
            env.arena
                .bounded_morphism(env.arena.never, perm, frame_ty, finite)
        }
    } else {
        let perm = env.arena.int_interval(Interval::at_least(Int::zero()));
        env.arena
            .bounded_morphism(env.arena.never, perm, env.arena.any_struct, false)
    };
    record(env, id, ty, vals);
}

fn frames_exact_domain(env: &mut TypeEnv, exact_len: u64, explicit_bound: Option<u64>) -> TypeId {
    let lo = explicit_bound.map_or(0u64, |b| exact_len.saturating_sub(b));
    if exact_len == 0 || lo >= exact_len {
        return env.arena.never;
    }
    let hi = exact_len.saturating_sub(1);
    env.arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(lo)),
        Bound::Finite(Int::from(hi)),
    ))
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

/// Finishes `Expr::MutMethodCall`, preserving receiver/UFCS or built-in collection return type.
pub(crate) fn finish_mut_method_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    method: SymId,
    arg_count: usize,
    vals: &mut Vec<TypeId>,
) {
    let start = vals.len().saturating_sub(arg_count);
    let arg_tys: Vec<TypeId> = vals.drain(start..).collect();
    let recv_ty = vals.pop().unwrap_or(env.arena.any);
    let chosen_def = env.ufcs_by_name.get(&method).and_then(|cands| {
        cands
            .iter()
            .copied()
            .find(|d| {
                env.fn_sigs
                    .get(d)
                    .and_then(|sig| sig.params.first())
                    .is_some_and(|p| p.ty == recv_ty)
            })
            .or_else(|| {
                cands.iter().copied().find(|d| {
                    env.fn_sigs
                        .get(d)
                        .and_then(|sig| sig.params.first())
                        .is_some_and(|p| is_subtype(&env.arena, recv_ty, p.ty).unwrap_or(false))
                })
            })
            .or_else(|| cands.first().copied())
    });
    if let Some(def_id) = chosen_def {
        env.set_selected_call(id, def_id);
        let ret_ty = if let Some(sig) = env.fn_sigs.get(&def_id).cloned() {
            let p0 = sig.params.first().map(|p| p.ty);
            let (_, val_ty, _) = classify_mut_call_return(&env.arena, recv_ty, p0, sig.ret_ty);
            record_selected_call_member(env, id, true, &sig, val_ty);
            val_ty
        } else {
            recv_ty
        };
        record(env, id, ret_ty, vals);
        return;
    }
    let span = inputs.ast.expr_span(id).unwrap_or_else(Span::synthetic);
    let mut all_args = Vec::with_capacity(arg_tys.len() + 1);
    all_args.push(ResolvedCallArg {
        label: None,
        ty: recv_ty,
        span,
    });
    for ty in arg_tys {
        all_args.push(ResolvedCallArg {
            label: None,
            ty,
            span,
        });
    }
    let saved_diags = env.diags.len();
    let coll_ty = crate::coll_methods::try_check_coll_method(
        env,
        inputs.ast,
        inputs.interner,
        id,
        method,
        &all_args,
        span,
    );
    let ret_ty = if let Some(ty) = coll_ty
        && env.diags.len() == saved_diags
    {
        ty
    } else {
        env.diags.truncate(saved_diags);
        recv_ty
    };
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
            if let Some((ack_sym, _)) = inputs.ast.stmt_ack_target(sid)
                && let Some(def_id) = env.binder_def(ack_sym, span)
            {
                env.set_def_type(def_id, env.arena.unit);
                env.bind_scope_sym(ack_sym, def_id);
            }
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
