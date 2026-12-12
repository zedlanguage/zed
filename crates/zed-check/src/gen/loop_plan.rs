//! Static loop boundary coverage verification and final `GenLoopPlan` + record
//! type synthesis backing [`super::loop_check`].

use zed_domains::Interval;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{ExprId, IndexKey, InitTarget, Stmt, primed_base_name};
use zed_types::{TypeArena, TypeId, is_subtype};

use crate::env::TypeEnv;
use crate::gen_check::boundary::{BoundaryReadReason, SelfRead1D, check_1d_boundary_coverage};
use crate::gen_check::boundary_expr::{
    E_GEN_SELF_CYCLE, E_GEN_UNVERSIONED_SELF_READ, RelativeOffset, classify_relative_offset_typed,
    extract_index_key_const_interval,
};
use crate::gen_check::checkpoint::BreakCheckpointPlan;
use crate::gen_check::flow::LoopFlowAnalysis;
use crate::gen_check::presburger::StepCountPlan;
use crate::gen_check::retention::RetentionWindow;
use crate::gen_check::state::LoopBodyState;
use crate::gen_check::widen::resolve_gen_update_type;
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
    checkpoints: &BreakCheckpointPlan,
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
    let local_hidden: FastHashSet<SymId> = state.summary.local_hidden.iter().copied().collect();
    let may_exit_step_zero = step_count.may_be_zero
        || (!checkpoints.break_levels.is_empty() && step_count.exact_const.is_none_or(|c| c <= 1));
    collect_lookback_reads(env, inputs, state, flow, &mut reads_by_var);
    collect_implicit_sentinel_reads(
        state,
        flow,
        &local_hidden,
        may_exit_step_zero,
        carry_fallback_vars,
        &mut reads_by_var,
    );

    let mut read_vars: Vec<SymId> = reads_by_var.keys().copied().collect();
    read_vars.sort_unstable_by_key(|s| s.0);
    for var in read_vars {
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
    if may_exit_step_zero {
        let mut seen = FastHashSet::default();
        for upd in &state.summary.gen_updates {
            if upd.base_sym.is_none()
                && !upd.local
                && !local_hidden.contains(&upd.sym)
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
    let mut seen_whole_ranges: FastHashSet<(i64, i64)> = FastHashSet::default();
    for lb in &state.summary.frame_lookbacks {
        if state.loop_name.is_some() && lb.loop_name != state.loop_name {
            continue;
        }
        let Some(idx_expr) = lb.index else {
            emit_gen_error(
                env,
                E_GEN_UNBOUNDED_LOOKBACK,
                lb.span,
                "intra-loop `::frames` access must directly index a static negative offset"
                    .to_owned(),
            );
            continue;
        };
        let res = match classify_relative_offset_typed(env, inputs, idx_expr, state.step_var) {
            RelativeOffset::NegativeLookback(k) => Ok((-k, -1)),
            RelativeOffset::BoundedDynamicLookback { upper } => Ok((-upper, -1)),
            RelativeOffset::Constant(c) if c < 0 => Ok((c, c)),
            RelativeOffset::ZeroOffset => Err((
                E_GEN_SELF_CYCLE,
                "same-step intra-loop frame read (`::frames[t]`) is forbidden",
            )),
            RelativeOffset::ForwardRead(_) | RelativeOffset::Constant(_) => Err((
                E_GEN_FORWARD_READ,
                "intra-loop frame lookback must target a strictly prior step (`< t`)",
            )),
            RelativeOffset::Unrelated => Err((
                E_GEN_UNVERSIONED_SELF_READ,
                "unversioned dynamic frame lookback requires a proved `t - k` (`k : int[1..=W]`) offset",
            )),
            RelativeOffset::UnboundedLookback => Err((
                E_GEN_UNBOUNDED_LOOKBACK,
                "unbounded data-dependent frame lookback requires `k : int[1..=W]`",
            )),
        };
        match res {
            Ok(range) => push_lookback_targets(
                state,
                flow,
                lb.expr,
                range,
                lb.span,
                reads_by_var,
                &mut seen_whole_ranges,
            ),
            Err((code, msg)) => emit_gen_error(env, code, lb.span, msg.to_owned()),
        }
    }
}

fn push_lookback_targets(
    state: &LoopBodyState,
    flow: &LoopFlowAnalysis,
    lb_expr: ExprId,
    range: (i64, i64),
    span: Span,
    reads_by_var: &mut FastHashMap<SymId, Vec<SelfRead1D>>,
    seen_whole_ranges: &mut FastHashSet<(i64, i64)>,
) {
    if let Some(&field) = flow.lookback_fields.get(&lb_expr) {
        reads_by_var.entry(field).or_default().push(SelfRead1D {
            lo: range.0,
            hi: range.1,
            span,
            reason: BoundaryReadReason::ExplicitRead,
        });
        return;
    }
    if !seen_whole_ranges.insert(range) {
        return;
    }
    for &var in &state.summary.gen_vars {
        reads_by_var.entry(var).or_default().push(SelfRead1D {
            lo: range.0,
            hi: range.1,
            span,
            reason: BoundaryReadReason::ExplicitRead,
        });
    }
    for sl in &state.summary.step_locals {
        if !sl.local {
            reads_by_var.entry(sl.name).or_default().push(SelfRead1D {
                lo: range.0,
                hi: range.1,
                span,
                reason: BoundaryReadReason::ExplicitRead,
            });
        }
    }
}

fn collect_implicit_sentinel_reads(
    state: &LoopBodyState,
    flow: &LoopFlowAnalysis,
    local_hidden: &FastHashSet<SymId>,
    may_exit_step_zero: bool,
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
    if may_exit_step_zero {
        for &var in &state.summary.gen_vars {
            if !local_hidden.contains(&var) {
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
        state,
        &checkpoints,
        &step_count,
        &mut frame_fields,
        &mut result_fields,
    );

    let frame_ty = env.arena.closed_record(frame_fields);
    let base_result = env.arena.closed_record(result_fields);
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
    let var_tys = collect_all_gen_var_types(env, inputs, state);
    let local_hidden: FastHashSet<SymId> = state.summary.local_hidden.iter().copied().collect();
    let dot_exp = crate::block_check::dot_assign_active(inputs.ast)
        .then(|| crate::gen_check::dot_loop::collect_loop_gen_exposure(inputs.ast, &state.summary));
    let mut out = Vec::with_capacity(state.summary.gen_vars.len());
    for &gv in &state.summary.gen_vars {
        let ty = var_tys.get(&gv).copied().unwrap_or(env.arena.any);
        let has_fb = state.summary.initials.iter().any(|ini| {
            matches!(inputs.ast.stmt(ini.stmt), Some(Stmt::Initial { target: InitTarget::FrameBoundary { field, .. }, .. }) if *field == gv)
        });
        let (expose_base, expose_primed) = match &dot_exp {
            Some(exp) => (
                exp.base_exposed.contains(gv) || has_fb,
                exp.primed_exposed.get(&gv).copied(),
            ),
            None => (!local_hidden.contains(&gv), None),
        };
        let local = !expose_base && expose_primed.is_none();
        out.push(GenVarPlan {
            name: gv,
            ty,
            local,
            expose_base,
            expose_primed,
            carry_forward: state.carry_forward_vars.contains(&gv),
            uses_carry_forward_fallback: carry_fallback_vars.contains(&gv),
            retention: retention
                .get(&gv)
                .copied()
                .unwrap_or(RetentionWindow::InPlaceZero),
        });
        if expose_base {
            frame_fields.push((gv, ty));
            result_fields.push((gv, ty));
        }
        if let Some(psym) = expose_primed {
            frame_fields.push((psym, ty));
            result_fields.push((psym, ty));
        }
    }
    out
}

fn build_step_local_plans(
    env: &mut TypeEnv,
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
        let base_ty = lookup_step_local_type(env, sl.name, sl.span);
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

/// Collects post-step semantic types for all generation variables in `O(G + U)` time.
pub(crate) fn collect_all_gen_var_types(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &LoopBodyState,
) -> FastHashMap<SymId, TypeId> {
    let mut out: FastHashMap<SymId, TypeId> =
        FastHashMap::with_capacity_and_hasher(state.summary.gen_vars.len(), Default::default());
    let mut parts_by_var: FastHashMap<SymId, Vec<TypeId>> = FastHashMap::default();
    for &gv in &state.summary.gen_vars {
        if let Some(&(decl_ty, _)) = state.declared_var_tys.get(&gv) {
            out.insert(gv, decl_ty);
        } else if let Some(&init_ty) = state.init_var_tys.get(&gv) {
            parts_by_var.insert(gv, vec![init_ty]);
        }
    }
    for upd in &state.summary.gen_updates {
        let Some(gv) = upd.base_sym else {
            continue;
        };
        if state.declared_var_tys.contains_key(&gv) {
            continue;
        }
        if let Some(uty) = resolve_gen_update_type(env, inputs, upd) {
            parts_by_var.entry(gv).or_default().push(uty);
        }
    }
    for &gv in &state.summary.gen_vars {
        if out.contains_key(&gv) {
            continue;
        }
        let ty = parts_by_var.get(&gv).map_or(env.arena.any, |parts| {
            fold_gen_var_parts(&mut env.arena, parts)
        });
        out.insert(gv, ty);
    }
    out
}

fn fold_gen_var_parts(arena: &mut TypeArena, parts: &[TypeId]) -> TypeId {
    let Some(&first) = parts.first() else {
        return arena.any;
    };
    let mut acc = first;
    for &p in &parts[1..] {
        if is_subtype(arena, p, acc).unwrap_or(false) {
            continue;
        }
        if is_subtype(arena, acc, p).unwrap_or(false) {
            acc = p;
            continue;
        }
        acc = arena.union([acc, p]);
    }
    acc
}

pub(crate) use crate::gen_check::dot_loop::first_update_spans;

fn lookup_step_local_type(env: &TypeEnv, name: SymId, span: Span) -> TypeId {
    env.binder_def(name, span)
        .and_then(|def_id| env.def_types.get(def_id).copied())
        .unwrap_or(env.arena.any)
}

pub(crate) fn bind_initial_target_key_binders(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    target: &InitTarget,
) {
    let (InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. }) = target else {
        return;
    };
    for &key in keys {
        if let IndexKey::Bound { name, span, .. } = key
            && let Some(def_id) = env.binder_def(name, span)
        {
            let k_ty = match extract_index_key_const_interval(inputs.ast, inputs.interner, key) {
                Some((lo, hi)) if lo <= hi => env.arena.int_interval(Interval::from_i64(lo, hi)),
                Some(_) => env.arena.never,
                None => env.arena.int_ty,
            };
            env.set_def_type(def_id, k_ty);
            env.bind_scope_sym(name, def_id);
        }
    }
}
