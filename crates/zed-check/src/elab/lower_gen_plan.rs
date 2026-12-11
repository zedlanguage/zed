//! Translation from checked `R4-01a/gen-check` [`GenLoopPlan`] descriptors into
//! validated, content-addressed `zed-zir` [`ThetaLoopPlan`] descriptors, plus
//! `O(V + E)` intra-level step-local topological ordering.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, ExprId};
use zed_zir::{
    FrameAccessKind, FramePlanError, FrameWindowPlan, ThetaCheckpointSlot, ThetaError,
    ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec,
    ThetaStepCountSpec, ThetaStepLocalSpec, ThetaStopKind, ThetaStopSpec, validate_theta_plan,
};

use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen_break::collect_expr_ident_syms;
use crate::elab::lower_gen_parse::ParsedLoopBody;
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::env::TypedUnit;
use crate::gen_check::{ClosedFormLen, GenLoopPlan, GuardPos, StepCountKind};

/// Translates a checked [`GenLoopPlan`] from `TypedUnit::gen_plans` into a
/// validated, α-invariant content-addressed [`ThetaLoopPlan`].
pub fn build_theta_plan_from_gen(
    ast: &AstArena,
    typed: &TypedUnit,
    plan: &GenLoopPlan,
    interner: &Interner,
) -> Result<ThetaLoopPlan, ThetaError> {
    let kind = classify_loop_kind(plan);
    let has_while = plan.guards.iter().any(|g| g.pos == GuardPos::Before);
    let has_until = plan.guards.iter().any(|g| g.pos == GuardPos::After);
    let step_count = translate_step_count(plan, has_while, has_until);
    let demanded_bound = plan
        .demanded_bound
        .map(|b| u32::try_from(b).unwrap_or(u32::MAX));

    let gen_vars = translate_gen_vars(typed, plan, demanded_bound);
    let (checkpoints, assigned_levels) = translate_checkpoints(plan);
    let has_breaks = !checkpoints.is_empty();
    let step_locals = translate_step_locals(typed, plan, &assigned_levels, has_breaks, interner);
    let stops = translate_stops(typed, plan);
    let key_only_split = translate_key_only_split(plan, &step_locals, &stops, step_count);
    let span = ast.expr_span(plan.expr).unwrap_or_else(Span::synthetic);

    let theta_plan = ThetaLoopPlan::new(
        kind,
        gen_vars,
        step_locals,
        stops,
        checkpoints,
        step_count,
        demanded_bound,
        key_only_split,
        plan.step_var.is_some(),
        plan.loop_name,
        span,
        interner,
    );
    validate_theta_plan(&theta_plan)?;
    Ok(theta_plan)
}

/// Extracts and validates canonical [`ThetaLoopPlan`]s for every checked `loop`
/// and `for` expression recorded in `typed.gen_plans`, sorted deterministically
/// by [`ExprId`].
pub fn extract_unit_theta_plans(
    ast: &AstArena,
    typed: &TypedUnit,
    interner: &Interner,
) -> Result<Vec<(ExprId, ThetaLoopPlan)>, ThetaError> {
    let mut keys: Vec<ExprId> = typed.gen_plans.loops.keys().copied().collect();
    keys.sort_by_key(|id| id.0);
    let mut out = Vec::with_capacity(keys.len());
    for eid in keys {
        if let Some(gp) = typed.gen_plans.loops.get(&eid) {
            out.push((eid, build_theta_plan_from_gen(ast, typed, gp, interner)?));
        }
    }
    Ok(out)
}

/// Synthesizes a validated [`FrameWindowPlan`] from a validated [`ThetaLoopPlan`],
/// returning `Ok(None)` when the loop carries zero generation variables.
pub fn build_frame_plan_from_theta(
    theta: &ThetaLoopPlan,
    interner: &Interner,
) -> Result<Option<FrameWindowPlan>, FramePlanError> {
    if theta.gen_vars.is_empty() {
        return Ok(None);
    }
    let mut sites = Vec::new();
    for gv in &theta.gen_vars {
        if gv.max_lookback >= 1 {
            sites.push((
                gv.slot,
                FrameAccessKind::RelativeLookback {
                    dist: gv.max_lookback,
                },
                0,
                theta.span,
            ));
        }
        if let Some(bound) = theta.demanded_bound
            && bound >= 1
            && !gv.local
            && gv.retention.covers_lookback(bound)
        {
            sites.push((
                gv.slot,
                FrameAccessKind::SliceLastK { k: bound },
                0,
                theta.span,
            ));
        }
    }
    FrameWindowPlan::from_theta_plan(theta, &sites, interner).map(Some)
}

/// Extracts and attaches validated [`ThetaLoopPlan`] and [`FrameWindowPlan`]
/// metadata for live lowered loop/for expression `eid` onto `ctx.builder`.
pub(crate) fn attach_loop_plans_to_builder(ctx: &mut ZirLowerer<'_>, eid: ExprId) {
    let Some(gp) = ctx.typed.gen_loop_plan(eid) else {
        return;
    };
    let Ok(theta) = build_theta_plan_from_gen(ctx.ast, ctx.typed, gp, ctx.interner) else {
        return;
    };
    if let Ok(Some(fp)) = build_frame_plan_from_theta(&theta, ctx.interner) {
        ctx.builder.attach_frame_plan(fp);
    }
    ctx.builder.attach_theta_plan(theta);
}

/// Topologically orders `slots` in `O(|slots| log |slots| + |AST_edges|)` time
/// so intra-level data dependencies (`y` referencing `x` declared later in the
/// same `U_k \ U_{k-1}` or post-checkpoint batch) evaluate before consumers,
/// breaking ties deterministically by ascending slot index.
pub(crate) fn topo_sort_step_local_slots(
    ast: &AstArena,
    step_local_idx: &FastHashMap<SymId, usize>,
    parsed: &ParsedLoopBody,
    slots: &mut Vec<usize>,
) {
    slots.sort_unstable();
    slots.dedup();
    let n = slots.len();
    if n <= 1 {
        return;
    }
    let pos_by_slot: FastHashMap<usize, usize> =
        slots.iter().enumerate().map(|(i, &s)| (s, i)).collect();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut indeg: Vec<u32> = vec![0; n];
    let mut syms = Vec::new();
    let mut seen = FastHashSet::default();
    for (idx, &slot) in slots.iter().enumerate() {
        let Some(stmt_pos) = parsed.step_local_by_slot.get(slot).copied().flatten() else {
            continue;
        };
        syms.clear();
        seen.clear();
        collect_expr_ident_syms(
            ast,
            &[parsed.step_local_stmts[stmt_pos].value],
            &mut syms,
            &mut seen,
        );
        for &sym in &syms {
            if let Some(&dep_slot) = step_local_idx.get(&sym)
                && let Some(&dep_idx) = pos_by_slot.get(&dep_slot)
                && dep_idx != idx
            {
                adj[dep_idx].push(idx);
                indeg[idx] += 1;
            }
        }
    }
    let mut ready: BinaryHeap<Reverse<usize>> = BinaryHeap::with_capacity(n);
    for (idx, &deg) in indeg.iter().enumerate() {
        if deg == 0 {
            ready.push(Reverse(idx));
        }
    }
    let mut ordered = Vec::with_capacity(n);
    let mut emitted = vec![false; n];
    while let Some(Reverse(u)) = ready.pop() {
        emitted[u] = true;
        ordered.push(slots[u]);
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                ready.push(Reverse(v));
            }
        }
    }
    if ordered.len() < n {
        for (idx, &slot) in slots.iter().enumerate() {
            if !emitted[idx] {
                ordered.push(slot);
            }
        }
    }
    *slots = ordered;
}

fn classify_loop_kind(plan: &GenLoopPlan) -> ThetaLoopKind {
    if plan.is_loop {
        ThetaLoopKind::GenLoop
    } else if !plan.guards.is_empty()
        || !plan.checkpoints.checkpoints.is_empty()
        || matches!(plan.step_count.kind, StepCountKind::RuntimeTested)
    {
        ThetaLoopKind::ForWithStops
    } else {
        ThetaLoopKind::ForParallelFam
    }
}

fn translate_step_count(
    plan: &GenLoopPlan,
    has_while: bool,
    has_until: bool,
) -> ThetaStepCountSpec {
    let min_steps = if has_until && !has_while {
        1
    } else if plan.step_count.may_be_zero {
        0
    } else {
        1
    };
    if let Some(c) = plan.step_count.exact_const {
        let eff = if has_until && !has_while && c == 0 {
            1
        } else {
            c
        };
        return ThetaStepCountSpec::ExactConst(eff);
    }
    match &plan.step_count.kind {
        StepCountKind::Presburger(ClosedFormLen::DomainLen(_)) => {
            ThetaStepCountSpec::DomainLen { min_steps }
        }
        StepCountKind::Presburger(_) => ThetaStepCountSpec::PresburgerSymbolic {
            min_steps,
            has_upper_bound: plan.step_count.has_upper_bound,
        },
        StepCountKind::RuntimeTested => ThetaStepCountSpec::RuntimeTested { min_steps },
    }
}

fn translate_gen_vars(
    typed: &TypedUnit,
    plan: &GenLoopPlan,
    demanded_bound: Option<u32>,
) -> Vec<ThetaGenVarSpec> {
    let demanded = demanded_bound.unwrap_or(0);
    plan.gen_vars
        .iter()
        .enumerate()
        .map(|(idx, gv)| {
            let ty = lower_type_to_edge_fact(&typed.arena, gv.ty).ty;
            let raw_frames = u32::try_from(gv.retention.frames()).unwrap_or(u32::MAX);
            let eff = if gv.local {
                raw_frames
            } else {
                raw_frames.max(demanded)
            };
            let retention = if eff == 0 {
                ThetaRetentionSpec::InPlaceZero
            } else if demanded_bound == Some(eff) {
                ThetaRetentionSpec::BoundedHistory(eff)
            } else {
                ThetaRetentionSpec::FixedRing(eff)
            };
            ThetaGenVarSpec {
                slot: u32::try_from(idx).unwrap_or(u32::MAX),
                ty,
                local: gv.local,
                carry_forward: gv.carry_forward,
                max_lookback: raw_frames.min(eff),
                retention,
                may_carry_skipped_sentinel: false,
                debug_name: Some(gv.name),
            }
        })
        .collect()
}

fn translate_checkpoints(plan: &GenLoopPlan) -> (Vec<ThetaCheckpointSlot>, Vec<Option<u32>>) {
    let sl_count = plan.step_locals.len();
    let mut assigned = vec![None; sl_count];
    let mut out = Vec::with_capacity(plan.checkpoints.checkpoints.len());
    for (idx, cp) in plan.checkpoints.checkpoints.iter().enumerate() {
        let level = u32::try_from(idx + 1).unwrap_or(u32::MAX);
        let mut new_step_locals = Vec::new();
        for &slot in &cp.new_bindings {
            let s_idx = slot as usize;
            if s_idx < sl_count && assigned[s_idx].is_none() {
                assigned[s_idx] = Some(level);
                new_step_locals.push(slot);
            }
        }
        let depends_on_levels = if level > 1 {
            vec![level - 1]
        } else {
            Vec::new()
        };
        out.push(ThetaCheckpointSlot {
            level,
            break_count: u32::try_from(cp.breaks.len().max(1)).unwrap_or(u32::MAX),
            new_step_locals,
            depends_on_levels,
            reads_primed: plan.checkpoints.primed_in_decision_closure,
        });
    }
    (out, assigned)
}

fn translate_step_locals(
    typed: &TypedUnit,
    plan: &GenLoopPlan,
    assigned_levels: &[Option<u32>],
    has_breaks: bool,
    interner: &Interner,
) -> Vec<ThetaStepLocalSpec> {
    let skipped_sym = interner.get("skippedByBreak");
    plan.step_locals
        .iter()
        .enumerate()
        .map(|(idx, sl)| {
            let ty = lower_type_to_edge_fact(&typed.arena, sl.base_ty).ty;
            let checkpoint_level = assigned_levels.get(idx).copied().flatten();
            let skippable = has_breaks && checkpoint_level != Some(1);
            ThetaStepLocalSpec {
                slot: u32::try_from(idx).unwrap_or(u32::MAX),
                ty,
                local: sl.local,
                checkpoint_level,
                skippable,
                skipped_sentinel_atom: skippable.then_some(skipped_sym).flatten(),
                key_only: sl.key_only,
                debug_name: Some(sl.name),
            }
        })
        .collect()
}

fn translate_stops(typed: &TypedUnit, plan: &GenLoopPlan) -> Vec<ThetaStopSpec> {
    let is_presburger = matches!(plan.step_count.kind, StepCountKind::Presburger(_));
    plan.guards
        .iter()
        .map(|g| ThetaStopSpec {
            kind: match g.pos {
                GuardPos::Before => ThetaStopKind::WhileBefore,
                GuardPos::After => ThetaStopKind::UntilAfter,
            },
            is_presburger,
            can_bubble_atom: g.bubbled_atoms != typed.arena.never,
            reads_primed: g.pos == GuardPos::After,
        })
        .collect()
}

fn translate_key_only_split(
    plan: &GenLoopPlan,
    step_locals: &[ThetaStepLocalSpec],
    stops: &[ThetaStopSpec],
    step_count: ThetaStepCountSpec,
) -> ThetaKeyOnlySplit {
    if step_count.has_runtime_stops()
        || !plan.checkpoints.checkpoints.is_empty()
        || stops.iter().any(|s| !s.is_presburger)
    {
        return ThetaKeyOnlySplit::default();
    }
    let slots: Vec<u32> = plan
        .step_locals
        .iter()
        .enumerate()
        .filter(|&(idx, sl)| {
            sl.parallel_fam_eligible && step_locals.get(idx).is_some_and(|t| t.key_only)
        })
        .map(|(idx, _)| u32::try_from(idx).unwrap_or(u32::MAX))
        .collect();
    ThetaKeyOnlySplit {
        enabled: !slots.is_empty(),
        key_only_slots: slots,
        cryptosafe_padded_bound: None,
    }
}
