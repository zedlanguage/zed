//! Static loop boundary coverage verification and final `GenLoopPlan` + record
//! type synthesis backing [`super::loop_check`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{Decl, Stmt, StmtId, primed_base_name};
use zed_types::TypeId;

use crate::env::TypeEnv;
use crate::gen_check::boundary::{BoundaryReadReason, SelfRead1D, check_1d_boundary_coverage};
use crate::gen_check::boundary_expr::{RelativeOffset, classify_relative_offset};
use crate::gen_check::checkpoint::BreakCheckpointPlan;
use crate::gen_check::flow::LoopFlowAnalysis;
use crate::gen_check::presburger::StepCountPlan;
use crate::gen_check::retention::RetentionWindow;
use crate::gen_check::state::LoopBodyState;
use crate::gen_check::{
    E_GEN_FORWARD_READ, E_GEN_MISSING_BOUNDARY, E_GEN_UNBOUNDED_LOOKBACK, GenLoopPlan, GenVarPlan,
    GuardPlan, StepLocalPlan, emit_gen_error,
};
use crate::infer::CheckInputs;

/// Verifies all explicit negative self-reads, lookbacks, and implicit distance-1
/// sentinels for a `loop` body in `O((R + B) log B)` time per variable.
pub(crate) fn check_loop_static_boundaries(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &LoopBodyState,
    flow: &LoopFlowAnalysis,
    step_count: &StepCountPlan,
    carry_fallback_vars: &FastHashSet<SymId>,
) {
    let mut reads_by_var: FastHashMap<SymId, Vec<SelfRead1D>> = FastHashMap::default();
    for &(sym, span) in &flow.bare_gen_reads {
        reads_by_var.entry(sym).or_default().push(SelfRead1D {
            lo: -1,
            hi: -1,
            span,
            reason: BoundaryReadReason::ExplicitRead,
        });
    }
    collect_lookback_reads(env, inputs, state, flow, &mut reads_by_var);
    collect_implicit_sentinel_reads(
        state,
        flow,
        step_count,
        carry_fallback_vars,
        &mut reads_by_var,
    );

    for &var in &state.summary.gen_vars {
        let Some(reads) = reads_by_var.get(&var) else {
            continue;
        };
        let bounds = state
            .boundaries_by_var
            .get(&var)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let cov = check_1d_boundary_coverage(bounds, reads);
        if let Some(first) = cov.uncovered.first() {
            let name = inputs.interner.resolve(var).unwrap_or("?");
            emit_gen_error(
                env,
                E_GEN_MISSING_BOUNDARY,
                first.read.span,
                format!(
                    "missing boundary for generation variable `{name}` at frame index `{}`",
                    first.witness
                ),
            );
        }
    }
    if step_count.may_be_zero {
        let mut seen = FastHashSet::default();
        for upd in &state.summary.gen_updates {
            if upd.base_sym.is_none()
                && !upd.local
                && !state.summary.is_local_hidden(upd.sym)
                && seen.insert(upd.sym)
            {
                let name = primed_base_name(inputs.interner, upd.sym).unwrap_or("?");
                emit_gen_error(
                    env,
                    E_GEN_MISSING_BOUNDARY,
                    upd.span,
                    format!(
                        "missing boundary for generation variable `{name}` at frame index `-1`"
                    ),
                );
            }
        }
    }
}

fn collect_lookback_reads(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &LoopBodyState,
    flow: &LoopFlowAnalysis,
    reads_by_var: &mut FastHashMap<SymId, Vec<SelfRead1D>>,
) {
    for lb in &state.summary.frame_lookbacks {
        if state.loop_name.is_some() && lb.loop_name != state.loop_name {
            continue;
        }
        let Some(idx_expr) = lb.index else { continue };
        match classify_relative_offset(inputs.ast, inputs.interner, idx_expr, state.step_var) {
            RelativeOffset::NegativeLookback(k) => {
                let targets: Vec<SymId> = match flow.lookback_fields.get(&lb.expr).copied() {
                    Some(f) => vec![f],
                    None => state.summary.gen_vars.clone(),
                };
                for var in targets {
                    reads_by_var.entry(var).or_default().push(SelfRead1D {
                        lo: -k,
                        hi: -1,
                        span: lb.span,
                        reason: BoundaryReadReason::ExplicitRead,
                    });
                }
            }
            RelativeOffset::ForwardRead(_) => emit_gen_error(
                env,
                E_GEN_FORWARD_READ,
                lb.span,
                "forward frame lookback beyond current step `t` is forbidden".to_owned(),
            ),
            RelativeOffset::UnboundedLookback => emit_gen_error(
                env,
                E_GEN_UNBOUNDED_LOOKBACK,
                lb.span,
                "unbounded data-dependent frame lookback requires a static constant offset"
                    .to_owned(),
            ),
            RelativeOffset::Constant(c) if c < 0 => {
                let targets: Vec<SymId> = match flow.lookback_fields.get(&lb.expr).copied() {
                    Some(f) => vec![f],
                    None => state.summary.gen_vars.clone(),
                };
                for var in targets {
                    reads_by_var.entry(var).or_default().push(SelfRead1D {
                        lo: c,
                        hi: c,
                        span: lb.span,
                        reason: BoundaryReadReason::ExplicitRead,
                    });
                }
            }
            RelativeOffset::ZeroOffset
            | RelativeOffset::Constant(_)
            | RelativeOffset::Unrelated => {}
        }
    }
}

fn collect_implicit_sentinel_reads(
    state: &LoopBodyState,
    flow: &LoopFlowAnalysis,
    step_count: &StepCountPlan,
    carry_fallback_vars: &FastHashSet<SymId>,
    reads_by_var: &mut FastHashMap<SymId, Vec<SelfRead1D>>,
) {
    for &var in &flow.while_guard_gen_reads {
        reads_by_var.entry(var).or_default().push(SelfRead1D {
            lo: -1,
            hi: -1,
            span: state.span,
            reason: BoundaryReadReason::WhileGuardSentinel,
        });
    }
    if step_count.may_be_zero {
        for &var in &state.summary.gen_vars {
            if !state.summary.is_local_hidden(var) {
                reads_by_var.entry(var).or_default().push(SelfRead1D {
                    lo: -1,
                    hi: -1,
                    span: state.span,
                    reason: BoundaryReadReason::ZeroStepWhileSentinel,
                });
            }
        }
    }
    for &var in carry_fallback_vars {
        reads_by_var.entry(var).or_default().push(SelfRead1D {
            lo: -1,
            hi: -1,
            span: state.span,
            reason: BoundaryReadReason::CarryForwardSentinel,
        });
    }
}

/// Synthesizes the complete [`GenLoopPlan`], `Frame` record type, and final
/// post-loop result type (including `#skippedByBreak`, `#outOfBounds`, and
/// bubbled guard failure atoms).
#[expect(
    clippy::too_many_arguments,
    reason = "loop plan synthesizer assembles generation vars, step-locals, checkpoints, step count, and record types"
)]
pub(crate) fn synthesize_loop_plan(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &LoopBodyState,
    guards: &[GuardPlan],
    guard_atoms: TypeId,
    checkpoints: BreakCheckpointPlan,
    step_count: StepCountPlan,
    carry_fallback_vars: &FastHashSet<SymId>,
    retention: &FastHashMap<SymId, RetentionWindow>,
) -> GenLoopPlan {
    let mut frame_fields: Vec<(SymId, TypeId)> = Vec::new();
    let mut result_fields: Vec<(SymId, TypeId)> = Vec::new();
    let gen_vars = build_gen_var_plans(
        env,
        inputs,
        state,
        carry_fallback_vars,
        retention,
        &mut frame_fields,
        &mut result_fields,
    );
    let step_locals = build_step_local_plans(
        env,
        inputs,
        state,
        &checkpoints,
        &step_count,
        &mut frame_fields,
        &mut result_fields,
    );

    let frame_ty = env.arena.record(frame_fields);
    let base_result = env.arena.record(result_fields);
    let result_ty = if guard_atoms != env.arena.never {
        env.arena.union([base_result, guard_atoms])
    } else {
        base_result
    };

    GenLoopPlan {
        expr: state.id,
        is_loop: true,
        step_var: state.step_var,
        loop_name: state.loop_name,
        gen_vars,
        step_locals,
        guards: guards.to_vec(),
        checkpoints,
        step_count,
        frame_ty,
        result_ty,
        demanded_bound: None,
        guard_atoms,
    }
}

fn build_gen_var_plans(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &LoopBodyState,
    carry_fallback_vars: &FastHashSet<SymId>,
    retention: &FastHashMap<SymId, RetentionWindow>,
    frame_fields: &mut Vec<(SymId, TypeId)>,
    result_fields: &mut Vec<(SymId, TypeId)>,
) -> Vec<GenVarPlan> {
    let mut out = Vec::with_capacity(state.summary.gen_vars.len());
    for &gv in &state.summary.gen_vars {
        let ty = collect_gen_var_type(env, inputs, state, gv);
        let local = state.summary.is_local_hidden(gv);
        out.push(GenVarPlan {
            name: gv,
            ty,
            local,
            carry_forward: state.carry_forward_vars.contains(&gv),
            uses_carry_forward_fallback: carry_fallback_vars.contains(&gv),
            retention: retention
                .get(&gv)
                .copied()
                .unwrap_or(RetentionWindow::InPlaceZero),
        });
        if !local {
            frame_fields.push((gv, ty));
            result_fields.push((gv, ty));
        }
    }
    out
}

fn build_step_local_plans(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &LoopBodyState,
    checkpoints: &BreakCheckpointPlan,
    step_count: &StepCountPlan,
    frame_fields: &mut Vec<(SymId, TypeId)>,
    result_fields: &mut Vec<(SymId, TypeId)>,
) -> Vec<StepLocalPlan> {
    let has_breaks = !checkpoints.break_levels.is_empty();
    let skipped_ty = env.gen_plans.skipped_by_break_ty;
    let counted = step_count.is_statically_counted();
    let mut out = Vec::with_capacity(state.summary.step_locals.len());

    for (idx, sl) in state.summary.step_locals.iter().enumerate() {
        let base_ty = lookup_step_local_type(env, inputs, sl.name, sl.stmt, sl.span);
        let in_u1 = !has_breaks || checkpoints.in_u1(idx);
        let frame_ty = if has_breaks && !in_u1 {
            env.arena.union([base_ty, skipped_ty])
        } else {
            base_ty
        };
        let result_ty = if step_count.may_be_zero {
            env.arena.union([frame_ty, env.out_of_bounds_ty])
        } else {
            frame_ty
        };
        let key_only = checkpoints
            .key_only_bindings
            .get(idx)
            .copied()
            .unwrap_or(false);
        out.push(StepLocalPlan {
            name: sl.name,
            base_ty,
            frame_ty,
            result_ty,
            local: sl.local,
            in_u1,
            key_only,
            parallel_fam_eligible: key_only && counted,
        });
        if !sl.local {
            frame_fields.push((sl.name, frame_ty));
            result_fields.push((sl.name, result_ty));
        }
    }
    out
}

fn collect_gen_var_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &LoopBodyState,
    gv: SymId,
) -> TypeId {
    let mut parts = Vec::new();
    if let Some(&init_ty) = state.init_var_tys.get(&gv) {
        parts.push(init_ty);
    }
    for upd in &state.summary.gen_updates {
        if upd.base_sym != Some(gv) {
            continue;
        }
        if let Some(sid) = upd.stmt
            && let Some(val_ty) = lookup_stmt_rhs_type(env, inputs, sid)
        {
            parts.push(val_ty);
        } else if let Some(eid) = upd.expr
            && let Some(&ety) = env.expr_types.get(eid.0)
        {
            parts.push(ety);
        }
    }
    if parts.is_empty() {
        env.arena.any
    } else {
        env.arena.union(parts)
    }
}

fn lookup_stmt_rhs_type(env: &TypeEnv, inputs: &CheckInputs<'_>, sid: StmtId) -> Option<TypeId> {
    match inputs.ast.stmt(sid)? {
        Stmt::Bind { value, .. } | Stmt::Push { value, .. } => env.expr_types.get(value.0).copied(),
        Stmt::Decl(did) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(cur) {
                cur = *decl;
            }
            match inputs.ast.decl(cur)? {
                Decl::Bind { value, .. } | Decl::Push { value, .. } => {
                    env.expr_types.get(value.0).copied()
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn lookup_step_local_type(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    name: SymId,
    stmt: StmtId,
    span: Span,
) -> TypeId {
    if let Some(def_id) = env.binder_def(name, span)
        && let Some(ty) = env.def_types.get(def_id).copied()
    {
        return ty;
    }
    lookup_stmt_rhs_type(env, inputs, stmt).unwrap_or(env.arena.any)
}
