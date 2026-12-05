//! Iterative zero-recursion `Expr::Loop` state machine orchestrating `initial`
//! validation, `while`/`until` guard typing, intra-step flow checks, must-assign,
//! `U_k` checkpoints, static boundaries, and plan synthesis (`design/03-04 §4.1–§4.4`).

use zed_domains::Interval;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{
    ExprId, InitTarget, LoopSyntaxSummary, Stmt, StmtId, analyze_loop_syntax, primed_base_name,
};
use zed_types::{TypeId, extract_atoms, is_subtype, without_atoms};

use crate::block_check::{LoopUniformInput, finish_loop_uniform};
use crate::env::TypeEnv;
use crate::gen_check::checkpoint::{
    MustAssignResult, analyze_must_assign, check_break_checkpoint_acyclicity,
    compute_break_checkpoints,
};
use crate::gen_check::flow::{LoopFlowAnalysis, analyze_loop_flow};
use crate::gen_check::loop_init::{
    InitBindTables, bind_initial_target_types, build_prelim_frame_ty, validate_loop_initials,
};
use crate::gen_check::loop_plan::{
    bind_initial_target_key_binders, check_loop_static_boundaries, collect_all_gen_var_types,
    first_update_spans, synthesize_loop_plan,
};
use crate::gen_check::state::{ActiveLoopCtx, GenFrame, LoopBodyState, LoopInitState};
use crate::gen_check::widen::{check_declared_gen_var_updates, widen_gen_carrier};
use crate::gen_check::{
    E_GEN_GUARD_NOT_BOOL, E_GEN_PRIMED_READ, E_GEN_SELF_LOOP_FIELD, E_GEN_UNPRIMED_LOOP_PUSH,
    E_GEN_UNUPDATED_RECURRENCE, GuardPlan, GuardPos, emit_gen_error, emit_gen_error_with_note,
    ensure_top_loop_bindings_indexed, presburger::synthesize_loop_step_count,
    retention::infer_retention_windows_typed,
};
use crate::infer::{CallableFrame, CheckInputs, CheckMode, Step, record};
use crate::ty_lower::lower_type;

/// Phase 1 of `Expr::Loop`: validates `initial` targets/scoping/collisions and
/// schedules all `initial` RHS expressions in the enclosing outer scope.
pub(crate) fn enter_loop_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    step_var: Option<SymId>,
    body: ExprId,
    span: Span,
    work: &mut Vec<Step>,
) {
    ensure_top_loop_bindings_indexed(env, inputs);
    env.blocks.loop_body_exprs.insert(body);
    let summary = analyze_loop_syntax(inputs.ast, inputs.interner, id);
    let loop_name = env.gen_plans.loop_bindings.get(&id).copied();

    let (init_stmts, boundaries_by_var, carry_forward_vars) =
        validate_loop_initials(env, inputs, &summary, step_var, loop_name, span);

    let init_scope_mark = env.begin_tx();
    for &sid in &init_stmts {
        if let Some(Stmt::Initial { target, .. }) = inputs.ast.stmt(sid) {
            bind_initial_target_key_binders(env, inputs, target);
        }
    }
    let resume_at = work.len();
    env.gen_plans.frames.push(GenFrame::AfterLoopInitials {
        resume_at,
        state: Box::new(LoopInitState {
            id,
            step_var,
            body,
            loop_name,
            span,
            summary,
            init_stmts: init_stmts.clone(),
            boundaries_by_var,
            carry_forward_vars,
            init_scope_mark,
        }),
    });

    for &sid in init_stmts.iter().rev() {
        if let Some(Stmt::Initial { target, value, .. }) = inputs.ast.stmt(sid) {
            let mode = match target {
                InitTarget::Typed { ty, .. } => {
                    let t = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
                    CheckMode::Check(t)
                }
                _ => CheckMode::Synth,
            };
            work.push(Step::EnterExpr { id: *value, mode });
        }
    }
}

/// Phase 2 of `Expr::Loop`: pops `initial` RHS types, opens loop scope, binds
/// `t : int[0..]` and initial generation-variable types, and schedules
/// `while` guards -> body -> `until` guards iteratively.
pub(crate) fn finish_loop_initials(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &[CallableFrame],
    state: LoopInitState,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let start = vals.len().saturating_sub(state.init_stmts.len());
    let init_tys: Vec<TypeId> = vals.drain(start..).collect();
    env.rollback_branch_narrowings(state.init_scope_mark);
    let loop_mark = env.begin_tx();
    let BoundInitials {
        init_var_tys,
        declared_var_tys,
        var_defs,
    } = bind_all_loop_initials(env, inputs, &state.init_stmts, &init_tys, state.span);

    if let Some(t) = state.step_var
        && let Some(def_id) = env.binder_def(t, state.span)
    {
        let non_neg = env.arena.int_interval(Interval::at_least(Int::zero()));
        env.set_def_type(def_id, non_neg);
        env.bind_scope_sym(t, def_id);
    }

    let mut cur_carriers: FastHashMap<SymId, TypeId> = FastHashMap::default();
    for &gv in &state.summary.gen_vars {
        let seed = init_var_tys.get(&gv).copied().unwrap_or(env.arena.never);
        cur_carriers.insert(gv, seed);
    }

    let prelim_frame = build_prelim_frame_ty(env, state.loop_name, &state.summary, &cur_carriers);
    env.gen_plans.active_loops.push(ActiveLoopCtx {
        is_loop: true,
        loop_name: state.loop_name,
        callable_depth: callables.len(),
        frame_ty: prelim_frame,
    });

    let trial_mark = env.begin_tx();
    let gen_log_mark = env.gen_plans.trial_log.len();
    let (while_stops, until_stops) =
        crate::gen_check::for_check::collect_stop_lists(&state.summary);
    let body = state.body;
    let resume_at = work.len();
    env.gen_plans.frames.push(GenFrame::AfterLoopBody {
        resume_at,
        state: Box::new(LoopBodyState {
            id: state.id,
            step_var: state.step_var,
            body,
            loop_name: state.loop_name,
            span: state.span,
            summary: state.summary,
            boundaries_by_var: state.boundaries_by_var,
            carry_forward_vars: state.carry_forward_vars,
            init_var_tys,
            declared_var_tys,
            var_defs,
            cur_carriers,
            while_stops: while_stops.clone(),
            until_stops: until_stops.clone(),
            loop_mark,
            trial_mark,
            gen_log_mark,
            round: 0,
        }),
    });
    crate::gen_check::for_check::schedule_loop_body_steps(&while_stops, body, &until_stops, work);
}

struct BoundInitials {
    init_var_tys: FastHashMap<SymId, TypeId>,
    declared_var_tys: FastHashMap<SymId, (TypeId, Option<Span>)>,
    var_defs: FastHashMap<SymId, Vec<DefId>>,
}

fn bind_all_loop_initials(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    init_stmts: &[StmtId],
    init_tys: &[TypeId],
    loop_span: Span,
) -> BoundInitials {
    let mut out = BoundInitials {
        init_var_tys: FastHashMap::default(),
        declared_var_tys: FastHashMap::default(),
        var_defs: FastHashMap::default(),
    };
    for (&sid, &rhs_ty) in init_stmts.iter().zip(init_tys) {
        let Some(Stmt::Initial { target, value, .. }) = inputs.ast.stmt(sid) else {
            continue;
        };
        let sspan = inputs.ast.stmt_span(sid).unwrap_or(loop_span);
        let mut tables = InitBindTables {
            init_var_tys: &mut out.init_var_tys,
            declared_var_tys: &mut out.declared_var_tys,
            var_defs: &mut out.var_defs,
        };
        bind_initial_target_types(env, inputs, target, rhs_ty, *value, sspan, &mut tables);
    }
    out
}

/// Phase 3 of `Expr::Loop`: iterates speculative `TrialTx` carrier widening to
/// full post-fixpoint convergence, then validates guards, flow violations,
/// must-assign, `U_k` checkpoints, static boundaries, Presburger `::len`,
/// retention windows, and final types.
pub(crate) fn finish_loop_body(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: LoopBodyState,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let until_start = vals.len().saturating_sub(state.until_stops.len());
    let until_tys: Vec<TypeId> = vals.drain(until_start..).collect();
    let body_ty = vals.pop();
    let while_start = vals.len().saturating_sub(state.while_stops.len());
    let while_tys: Vec<TypeId> = vals.drain(while_start..).collect();

    let updates = compute_widened_loop_carriers(env, inputs, &state);
    if !updates.is_empty() {
        retry_loop_body_with_widened_carriers(env, state, updates, work);
        return;
    }

    env.commit_tx(state.trial_mark);
    check_declared_gen_var_updates(env, inputs, &state);

    let (guards, guard_atoms) = check_loop_guards(
        env,
        &state.while_stops,
        &while_tys,
        &state.until_stops,
        &until_tys,
    );
    let mut plan = analyze_and_build_loop_plan(env, inputs, &state, &guards, guard_atoms);
    if env.config.enforce_uniform_blocks {
        let li = LoopUniformInput::new(state.id, state.body, state.span, &state.summary, body_ty);
        finish_loop_uniform(env, inputs, li, &mut plan);
    }
    let _ = env.gen_plans.active_loops.pop();
    env.rollback_branch_narrowings(state.loop_mark);

    let result_ty = plan.result_ty;
    env.gen_plans.loops.insert(state.id, plan);
    record(env, state.id, result_ty, vals);
}

fn compute_widened_loop_carriers(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &LoopBodyState,
) -> Vec<(SymId, TypeId)> {
    let next_tys = collect_all_gen_var_types(env, inputs, state);
    let max_precise = state.summary.gen_vars.len().saturating_mul(2);
    let never = env.arena.never;
    let mut updates = Vec::new();
    for &gv in &state.summary.gen_vars {
        if state.declared_var_tys.contains_key(&gv) {
            continue;
        }
        let raw_next = next_tys.get(&gv).copied().unwrap_or(env.arena.any);
        let cur = state.cur_carriers.get(&gv).copied().unwrap_or(never);
        if is_subtype(&env.arena, raw_next, cur).unwrap_or(false) {
            continue;
        }
        let init_ty = state.init_var_tys.get(&gv).copied().unwrap_or(never);
        let var_round = if cur == init_ty {
            0
        } else {
            1 + usize::from(state.round > max_precise)
        };
        let mut widened = widen_gen_carrier(&mut env.arena, cur, raw_next, var_round);
        if widened == cur || !is_subtype(&env.arena, raw_next, widened).unwrap_or(false) {
            widened = env.arena.any;
        }
        if widened != cur {
            updates.push((gv, widened));
        }
    }
    updates
}

fn retry_loop_body_with_widened_carriers(
    env: &mut TypeEnv,
    mut state: LoopBodyState,
    updates: Vec<(SymId, TypeId)>,
    work: &mut Vec<Step>,
) {
    env.rollback_tx(state.trial_mark);
    env.gen_plans.rollback_trial_log(state.gen_log_mark);
    for (gv, widened) in updates {
        state.cur_carriers.insert(gv, widened);
        if let Some(defs) = state.var_defs.get(&gv) {
            for &def_id in defs {
                env.set_def_type(def_id, widened);
                env.bind_scope_sym(gv, def_id);
            }
        }
    }
    let next_frame =
        build_prelim_frame_ty(env, state.loop_name, &state.summary, &state.cur_carriers);
    if let Some(ctx) = env.gen_plans.active_loops.last_mut() {
        ctx.frame_ty = next_frame;
    }
    state.trial_mark = env.begin_tx();
    state.gen_log_mark = env.gen_plans.trial_log.len();
    state.round += 1;

    let resume_at = work.len();
    crate::gen_check::for_check::schedule_loop_body_steps(
        &state.while_stops,
        state.body,
        &state.until_stops,
        work,
    );
    env.gen_plans.frames.push(GenFrame::AfterLoopBody {
        resume_at,
        state: Box::new(state),
    });
}

fn analyze_and_build_loop_plan(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &LoopBodyState,
    guards: &[GuardPlan],
    guard_atoms: TypeId,
) -> crate::gen_check::GenLoopPlan {
    let flow = analyze_loop_flow(
        inputs.ast,
        inputs.interner,
        &state.summary,
        state.body,
        state.loop_name,
        true,
    );
    emit_flow_diagnostics(env, inputs.interner, &flow);
    let checkpoints = compute_break_checkpoints(&flow.break_dag);
    check_break_checkpoint_acyclicity(env, &checkpoints, &flow.break_dag, state.span);
    let must_assign = analyze_must_assign(inputs.ast, inputs.interner, state.body);
    let step_count = synthesize_loop_step_count(
        inputs.ast,
        inputs.interner,
        &state.summary,
        state.step_var,
        state.body,
    );
    let carry_fallback_vars = check_must_assign_and_carry(
        env,
        inputs.interner,
        &state.summary,
        &must_assign,
        &state.carry_forward_vars,
        state.span,
    );
    check_loop_static_boundaries(
        env,
        inputs,
        state,
        &flow,
        &checkpoints,
        &step_count,
        &carry_fallback_vars,
    );
    let retention = infer_retention_windows_typed(
        env,
        inputs,
        &state.summary,
        &flow,
        state.step_var,
        state.loop_name,
        None,
    );
    synthesize_loop_plan(
        env,
        inputs,
        state,
        guards,
        guard_atoms,
        checkpoints,
        step_count,
        &carry_fallback_vars,
        &retention,
    )
}

pub(crate) fn check_loop_guards(
    env: &mut TypeEnv,
    while_stops: &[(StmtId, ExprId, Span)],
    while_tys: &[TypeId],
    until_stops: &[(StmtId, ExprId, Span)],
    until_tys: &[TypeId],
) -> (Vec<GuardPlan>, TypeId) {
    let mut guards = Vec::with_capacity(while_stops.len() + until_stops.len());
    let mut all_atoms = Vec::new();
    let w = (
        while_stops,
        while_tys,
        GuardPos::Before,
        "`while` guard must be `bool`",
    );
    let u = (
        until_stops,
        until_tys,
        GuardPos::After,
        "`until` guard must be `bool`",
    );
    for (stops, tys, pos, msg) in [w, u] {
        for (&(stmt, cond, span), &ty) in stops.iter().zip(tys) {
            let atoms = validate_guard_bool(env, ty, span, msg);
            if atoms != env.arena.never {
                all_atoms.push(atoms);
            }
            let bubbled_atoms = atoms;
            guards.push(GuardPlan {
                pos,
                stmt,
                cond,
                bubbled_atoms,
            });
        }
    }
    (guards, env.arena.union(all_atoms))
}

pub(crate) fn validate_guard_bool(env: &mut TypeEnv, ty: TypeId, span: Span, msg: &str) -> TypeId {
    let pure = without_atoms(&mut env.arena, ty);
    if !is_subtype(&env.arena, pure, env.arena.bool_ty).unwrap_or(false) {
        emit_gen_error(env, E_GEN_GUARD_NOT_BOOL, span, msg.to_owned());
    }
    extract_atoms(&mut env.arena, ty)
}

fn emit_flow_diagnostics(env: &mut TypeEnv, interner: &Interner, flow: &LoopFlowAnalysis) {
    let self_msg =
        "cannot read the enclosing loop's own binding inside its body; use `<loop>::frames[...]`";
    for &span in &flow.self_loop_reads {
        emit_gen_error(env, E_GEN_SELF_LOOP_FIELD, span, self_msg.to_owned());
    }
    for &(sym, span) in &flow.illegal_primed_reads {
        let name = interner.resolve(sym).unwrap_or("?");
        let msg = format!("primed variable `{name}` may only be read in `until` guards");
        emit_gen_error(env, E_GEN_PRIMED_READ, span, msg);
    }
    for &(sym, span) in &flow.unprimed_loop_pushes {
        let name = interner.resolve(sym).unwrap_or("?");
        let msg = format!("unprimed keyed push `{name}[...] <- ...` inside a `loop`");
        let note = format!("write `{name}'[...] <- ...` to target the new generation frame");
        emit_gen_error_with_note(env, E_GEN_UNPRIMED_LOOP_PUSH, span, msg, note);
    }
}

fn check_must_assign_and_carry(
    env: &mut TypeEnv,
    interner: &Interner,
    summary: &LoopSyntaxSummary,
    must_assign: &MustAssignResult,
    carry_forward_vars: &FastHashSet<SymId>,
    loop_span: Span,
) -> FastHashSet<SymId> {
    let mut fallback = FastHashSet::default();
    if must_assign.always_exits {
        return fallback;
    }
    let mut update_spans: Option<FastHashMap<SymId, Span>> = None;
    for &gv in &summary.gen_vars {
        if !must_assign.definitely_updated.contains(&gv) {
            if carry_forward_vars.contains(&gv) {
                fallback.insert(gv);
            } else {
                let name = interner.resolve(gv).unwrap_or("?");
                let spans = update_spans.get_or_insert_with(|| first_update_spans(summary));
                emit_unupdated_var_diag(env, name, spans.get(&gv).copied().unwrap_or(loop_span));
            }
        }
    }
    let mut seen_uninterned = FastHashSet::default();
    for upd in &summary.gen_updates {
        if upd.base_sym.is_none()
            && seen_uninterned.insert(upd.sym)
            && !must_assign.definitely_updated.contains(&upd.sym)
        {
            let name = primed_base_name(interner, upd.sym).unwrap_or("?");
            emit_unupdated_var_diag(env, name, upd.span);
        }
    }
    fallback
}

fn emit_unupdated_var_diag(env: &mut TypeEnv, name: &str, span: Span) {
    let msg = format!("generation variable `{name}` is not updated on all non-breaking paths");
    let note = format!(
        "add `with carryForward` on `initial {name} = ...;` or update `{name}'` on every path"
    );
    emit_gen_error_with_note(env, E_GEN_UNUPDATED_RECURRENCE, span, msg, note);
}
