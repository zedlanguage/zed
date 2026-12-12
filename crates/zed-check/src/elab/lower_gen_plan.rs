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
    EdgeFact, FrameAccessKind, FramePlanError, FrameWindowPlan, ThetaCheckpointSlot, ThetaError,
    ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec,
    ThetaStepCountSpec, ThetaStepLocalSpec, ThetaStopKind, ThetaStopSpec, ZirType,
    validate_theta_plan,
};

use crate::elab::lower_expr_step::{LowerStep, ZirLowerer};
use crate::elab::lower_gen::{GenFrameKind, GenLowerFrame, GenLowerState};
use crate::elab::lower_gen_body::LoopLowerState;
use crate::elab::lower_gen_break::collect_expr_ident_syms;
use crate::elab::lower_gen_parse::{ParsedLoopBody, PrimedUpdateKind};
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

/// Unified intra-step DAG node: either a top-level step-local slot (`0..S`) or
/// an index into `ParsedLoopBody::primed_updates`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum StepItem {
    Local(usize),
    Primed(usize),
}

/// Topologically orders intra-step `items` (step-locals and primed updates) in
/// `O(|items| log |items| + |AST_edges|)` time so every producer (`x` or `x'`)
/// evaluates before any consumer in the same checkpoint level or post-checkpoint
/// batch, breaking ties deterministically by ascending input position.
pub(crate) fn topo_sort_step_items(
    ast: &AstArena,
    step_local_idx: &FastHashMap<SymId, usize>,
    parsed: &ParsedLoopBody,
    items: &mut Vec<StepItem>,
) {
    let n = items.len();
    if n <= 1 {
        return;
    }
    let mut pos_by_local: FastHashMap<usize, usize> = FastHashMap::default();
    let mut pos_by_primed: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut pos_by_mut_call: FastHashMap<ExprId, usize> = FastHashMap::default();
    for (pos, &item) in items.iter().enumerate() {
        match item {
            StepItem::Local(s) => {
                pos_by_local.insert(s, pos);
            }
            StepItem::Primed(u) => {
                if let Some(upd) = parsed.primed_updates.get(u) {
                    if let Some(ps) = upd.primed_sym {
                        pos_by_primed.entry(ps).or_insert(pos);
                    }
                    if let PrimedUpdateKind::MutCall { call_eid } = upd.kind {
                        pos_by_mut_call.entry(call_eid).or_insert(pos);
                    }
                }
            }
        }
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut indeg: Vec<u32> = vec![0; n];
    let mut syms = Vec::new();
    let mut seen = FastHashSet::default();
    let mut edge_seen = FastHashSet::default();
    for (idx, &item) in items.iter().enumerate() {
        let root = match item {
            StepItem::Local(slot) => parsed
                .step_local_by_slot
                .get(slot)
                .copied()
                .flatten()
                .map(|p| parsed.step_local_stmts[p].value),
            StepItem::Primed(u) => parsed.primed_updates.get(u).map(|upd| match upd.kind {
                PrimedUpdateKind::Direct { expr, .. }
                | PrimedUpdateKind::CondTree(expr)
                | PrimedUpdateKind::MutCall { call_eid: expr }
                | PrimedUpdateKind::MutFor { for_eid: expr, .. } => expr,
            }),
        };
        let Some(expr) = root else {
            continue;
        };
        syms.clear();
        seen.clear();
        edge_seen.clear();
        if matches!(item, StepItem::Local(_))
            && let Some(&mut_pos) = pos_by_mut_call.get(&expr)
            && mut_pos != idx
            && edge_seen.insert(mut_pos)
        {
            adj[mut_pos].push(idx);
            indeg[idx] += 1;
        }
        collect_expr_ident_syms(ast, &[expr], &mut syms, &mut seen);
        for &sym in &syms {
            let dep_opt = step_local_idx
                .get(&sym)
                .and_then(|s| pos_by_local.get(s).copied())
                .or_else(|| pos_by_primed.get(&sym).copied());
            if let Some(dep_idx) = dep_opt
                && dep_idx != idx
                && edge_seen.insert(dep_idx)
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
        ordered.push(items[u]);
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                ready.push(Reverse(v));
            }
        }
    }
    if ordered.len() < n {
        for (idx, &item) in items.iter().enumerate() {
            if !emitted[idx] {
                ordered.push(item);
            }
        }
    }
    *items = ordered;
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
            reads_primed: false,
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

pub(crate) fn push_pre_while_step(
    ctx: &mut ZirLowerer<'_>,
    st: LoopLowerState,
    cond_expr: ExprId,
    work: &mut Vec<LowerStep>,
    gen_state: &mut GenLowerState,
) {
    let resume_at = work.len();
    gen_state.frames.push(GenLowerFrame {
        resume_at,
        kind: GenFrameKind::AfterLoopPreWhile(Box::new(st)),
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(cond_expr));
}

pub(crate) fn build_loop_carried_facts(
    gen_state_fact: &EdgeFact,
    locals_state_fact: &EdgeFact,
    frames_state_fact: &EdgeFact,
    hist_state_fact: &EdgeFact,
) -> ([EdgeFact; 8], [EdgeFact; 9]) {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let carried = [
        int_f.clone(),
        int_f,
        gen_state_fact.clone(),
        locals_state_fact.clone(),
        frames_state_fact.clone(),
        hist_state_fact.clone(),
        bool_f.clone(),
        EdgeFact::unknown(),
    ];
    let theta_res = [
        bool_f,
        carried[0].clone(),
        carried[1].clone(),
        carried[2].clone(),
        carried[3].clone(),
        carried[4].clone(),
        carried[5].clone(),
        carried[6].clone(),
        carried[7].clone(),
    ];
    (carried, theta_res)
}
