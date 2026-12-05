//! Linear-time SCC-topological and worklist loop-carrier fixpoint pre-convergence
//! backing [`super::loop_check`] (`R4-R3-U5b`).
//!
//! Eliminates `O(n^2)` full-body re-checks across `n`-carrier shift chains and
//! cyclic carrier rings by decomposing loop body statements and generation
//! variables into producer-first Tarjan SCCs (`zed_ds::tarjan_scc`), evaluating
//! acyclic chains in a single pass and cyclic SCCs via a bounded worklist
//! (`<= 3` widenings per carrier -> strict `O(|body|)` worst-case work).

#[path = "loop_fixpoint_deps.rs"]
mod deps;

use std::collections::VecDeque;

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Stmt, StmtId};
use zed_types::{TypeId, is_subtype};

use self::deps::{LoopDepGraph, build_loop_dep_graph};
use crate::env::TypeEnv;
use crate::gen_check::loop_init::build_prelim_frame_ty;
use crate::gen_check::loop_plan::collect_all_gen_var_types;
use crate::gen_check::state::{GenFrame, LoopBodyState};
use crate::gen_check::widen::{resolve_gen_update_type, widen_gen_carrier};
use crate::infer::{CallableFrame, CheckInputs, CheckMode, FnContext, Step, check_expr_iter};
use crate::infer_ctrl::bind_targets_to_type;
use crate::ty_lower::lower_type;

struct FixpointRun<'a> {
    state: &'a LoopBodyState,
    dep: &'a LoopDepGraph,
    fn_ctx: FnContext,
    carriers: FastHashMap<SymId, TypeId>,
    widen_rounds: Vec<u8>,
    frame_dirty: bool,
}

/// Pre-converges `state.cur_carriers` to a sound post-fixpoint in `O(|body|)`
/// time before the single committed full-body check pass.
pub(super) fn preconverge_loop_carriers(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &[CallableFrame],
    state: &mut LoopBodyState,
) {
    if state.summary.gen_vars.is_empty() || state.summary.gen_updates.is_empty() {
        return;
    }
    let Some(dep) = build_loop_dep_graph(inputs.ast, inputs.interner, state) else {
        return;
    };
    let graph = build_scc_digraph(&dep, state);
    let sccs = tarjan_scc(&graph);

    let pre_mark = env.begin_tx();
    let pre_gen_log = env.gen_plans.trial_log.len();
    let saved_frames = std::mem::take(&mut env.gen_plans.frames);
    let pushed_block = matches!(
        inputs.ast.expr(state.body),
        Some(zed_syntax::ast::Expr::Block { .. })
    );
    if pushed_block {
        env.gen_plans.block_stack.push(state.body);
    }
    let mut run = FixpointRun {
        state,
        dep: &dep,
        fn_ctx: callables.last().map_or_else(FnContext::default, |f| f.ctx),
        carriers: state.cur_carriers.clone(),
        widen_rounds: vec![0u8; state.summary.gen_vars.len()],
        frame_dirty: false,
    };

    for comp in &sccs.components {
        if comp.len() == 1 && !graph.successors(comp[0]).contains(&comp[0]) {
            run_singleton_scc(env, inputs, &mut run, comp[0].index());
        } else {
            run_cyclic_scc(env, inputs, &mut run, comp);
        }
    }

    if pushed_block {
        let _ = env.gen_plans.block_stack.pop();
    }
    env.gen_plans.frames = saved_frames;
    env.rollback_tx(pre_mark);
    env.gen_plans.rollback_trial_log(pre_gen_log);
    commit_preconverged_carriers(env, state, &run.carriers);
}

fn build_scc_digraph(dep: &LoopDepGraph, state: &LoopBodyState) -> zed_ds::DiGraph {
    let n_stmts = dep.stmts.len();
    let n_vars = state.summary.gen_vars.len();
    let mut builder = DiGraphBuilder::with_nodes(n_stmts + n_vars);
    for s_idx in 0..n_stmts {
        let s_node = DsNodeId(u32::try_from(s_idx).unwrap_or(u32::MAX));
        for &v_idx in &dep.stmt_reads_gen[s_idx] {
            let v_node = DsNodeId(u32::try_from(n_stmts + v_idx).unwrap_or(u32::MAX));
            builder.add_edge(s_node, v_node);
        }
        for &lsym in &dep.stmt_reads_local[s_idx] {
            if let Some(&def_s) = dep.local_def_stmt.get(&lsym)
                && def_s != s_idx
            {
                let d_node = DsNodeId(u32::try_from(def_s).unwrap_or(u32::MAX));
                builder.add_edge(s_node, d_node);
            }
        }
        for &v_idx in &dep.stmt_writes_gen[s_idx] {
            let gv = state.summary.gen_vars[v_idx];
            if !state.declared_var_tys.contains_key(&gv) {
                let v_node = DsNodeId(u32::try_from(n_stmts + v_idx).unwrap_or(u32::MAX));
                builder.add_edge(v_node, s_node);
            }
        }
    }
    builder.build()
}

fn commit_preconverged_carriers(
    env: &mut TypeEnv,
    state: &mut LoopBodyState,
    carriers: &FastHashMap<SymId, TypeId>,
) {
    let mut any_changed = false;
    for &gv in &state.summary.gen_vars {
        if let Some(&new_ty) = carriers.get(&gv)
            && state.cur_carriers.get(&gv).copied() != Some(new_ty)
        {
            any_changed = true;
            state.cur_carriers.insert(gv, new_ty);
            bind_carrier_defs(env, state, gv, new_ty);
        }
    }
    if any_changed {
        let next_frame =
            build_prelim_frame_ty(env, state.loop_name, &state.summary, &state.cur_carriers);
        if let Some(ctx) = env.gen_plans.active_loops.last_mut() {
            ctx.frame_ty = next_frame;
        }
    }
}

fn run_singleton_scc(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    run: &mut FixpointRun<'_>,
    node_idx: usize,
) {
    let n_stmts = run.dep.stmts.len();
    if node_idx < n_stmts {
        maybe_refresh_frame(env, run, run.dep.stmt_has_lookback[node_idx]);
        eval_single_body_stmt(env, inputs, run.fn_ctx, run.dep.stmts[node_idx]);
        return;
    }
    let v_idx = node_idx - n_stmts;
    let gv = run.state.summary.gen_vars[v_idx];
    if run.state.declared_var_tys.contains_key(&gv) {
        return;
    }
    let parts: Vec<TypeId> = run.dep.var_updates[v_idx]
        .iter()
        .filter_map(|&u| resolve_gen_update_type(env, inputs, &run.state.summary.gen_updates[u]))
        .collect();
    if parts.is_empty() {
        return;
    }
    let raw_next = env.arena.union(parts);
    if widen_one_carrier(env, run, v_idx, gv, raw_next, false) {
        if let Some(&ty) = run.carriers.get(&gv) {
            bind_carrier_defs(env, run.state, gv, ty);
        }
        run.frame_dirty = true;
    }
}

fn run_cyclic_scc(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    run: &mut FixpointRun<'_>,
    comp: &[DsNodeId],
) {
    let n_stmts = run.dep.stmts.len();
    let mut in_comp = vec![false; n_stmts];
    let mut comp_stmts = Vec::new();
    for &n in comp {
        let idx = n.index();
        if idx < n_stmts {
            in_comp[idx] = true;
            comp_stmts.push(idx);
        }
    }
    comp_stmts.sort_unstable();
    let mut in_q = vec![false; n_stmts];
    let mut eval_counts = vec![0u8; n_stmts];
    let mut queue: VecDeque<usize> = VecDeque::with_capacity(comp_stmts.len());
    for s_idx in comp_stmts {
        in_q[s_idx] = true;
        queue.push_back(s_idx);
    }

    while let Some(s_idx) = queue.pop_front() {
        in_q[s_idx] = false;
        let eval_no = eval_counts[s_idx];
        eval_counts[s_idx] = eval_no.saturating_add(1);
        step_cyclic_stmt(
            env,
            inputs,
            run,
            s_idx,
            eval_no,
            &in_comp,
            &eval_counts,
            &mut in_q,
            &mut queue,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "cyclic SCC step updates locals, widens written carriers, and enqueues affected consumers"
)]
fn step_cyclic_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    run: &mut FixpointRun<'_>,
    s_idx: usize,
    eval_no: u8,
    in_comp: &[bool],
    eval_counts: &[u8],
    in_q: &mut [bool],
    queue: &mut VecDeque<usize>,
) {
    let sid = run.dep.stmts[s_idx];
    let locals = &run.dep.stmt_defs_local[s_idx];
    let prev_locals = snapshot_local_types(env, inputs.ast, sid, locals);
    maybe_refresh_frame(env, run, run.dep.stmt_has_lookback[s_idx]);
    eval_single_body_stmt(env, inputs, run.fn_ctx, sid);

    if snapshot_local_types(env, inputs.ast, sid, locals) != prev_locals {
        for &c_s in &run.dep.consumers_of_stmt[s_idx] {
            if in_comp[c_s] && !in_q[c_s] && eval_counts[c_s] < 4 {
                in_q[c_s] = true;
                queue.push_back(c_s);
            }
        }
    }
    for &v_idx in &run.dep.stmt_writes_gen[s_idx] {
        let gv = run.state.summary.gen_vars[v_idx];
        if run.state.declared_var_tys.contains_key(&gv) {
            continue;
        }
        let parts: Vec<TypeId> = run.dep.stmt_updates[s_idx]
            .iter()
            .filter_map(|&u| {
                let upd = &run.state.summary.gen_updates[u];
                (upd.base_sym == Some(gv))
                    .then(|| resolve_gen_update_type(env, inputs, upd))
                    .flatten()
            })
            .collect();
        if parts.is_empty() {
            continue;
        }
        let raw_next = if eval_no >= 3 {
            env.arena.any
        } else {
            env.arena.union(parts)
        };
        if widen_one_carrier(env, run, v_idx, gv, raw_next, eval_no > 0) {
            if let Some(&ty) = run.carriers.get(&gv) {
                bind_carrier_defs(env, run.state, gv, ty);
            }
            run.frame_dirty = true;
            for &c_s in &run.dep.consumers_of_var[v_idx] {
                if in_comp[c_s] && !in_q[c_s] {
                    in_q[c_s] = true;
                    queue.push_back(c_s);
                }
            }
        }
    }
}

fn widen_one_carrier(
    env: &mut TypeEnv,
    run: &mut FixpointRun<'_>,
    v_idx: usize,
    gv: SymId,
    raw_next: TypeId,
    is_feedback: bool,
) -> bool {
    let cur = run.carriers.get(&gv).copied().unwrap_or(env.arena.never);
    if is_subtype(&env.arena, raw_next, cur).unwrap_or(false) {
        return false;
    }
    let init_ty = run
        .state
        .init_var_tys
        .get(&gv)
        .copied()
        .unwrap_or(env.arena.never);
    let round_arg = if cur == init_ty || !is_feedback {
        0
    } else {
        usize::from(run.widen_rounds[v_idx]).max(1)
    };
    let mut widened = widen_gen_carrier(&mut env.arena, cur, raw_next, round_arg);
    if widened == cur || !is_subtype(&env.arena, raw_next, widened).unwrap_or(false) {
        widened = env.arena.any;
    }
    if widened == cur {
        return false;
    }
    run.carriers.insert(gv, widened);
    if is_feedback || round_arg > 0 || cur == init_ty {
        run.widen_rounds[v_idx] = run.widen_rounds[v_idx].saturating_add(1);
    }
    true
}

fn maybe_refresh_frame(env: &mut TypeEnv, run: &mut FixpointRun<'_>, needs_frame: bool) {
    if needs_frame && run.frame_dirty {
        let next_frame =
            build_prelim_frame_ty(env, run.state.loop_name, &run.state.summary, &run.carriers);
        if let Some(ctx) = env.gen_plans.active_loops.last_mut() {
            ctx.frame_ty = next_frame;
        }
        run.frame_dirty = false;
    }
}

fn bind_carrier_defs(env: &mut TypeEnv, state: &LoopBodyState, gv: SymId, ty: TypeId) {
    if let Some(defs) = state.var_defs.get(&gv) {
        for &def_id in defs {
            env.set_def_type(def_id, ty);
            env.bind_scope_sym(gv, def_id);
        }
    }
}

fn snapshot_local_types(
    env: &TypeEnv,
    ast: &AstArena,
    sid: StmtId,
    locals: &[SymId],
) -> Vec<Option<TypeId>> {
    if locals.is_empty() {
        return Vec::new();
    }
    let span = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    locals
        .iter()
        .map(|&sym| {
            env.binder_def(sym, span)
                .and_then(|d| env.def_types.get(d).copied())
        })
        .collect()
}

fn eval_single_body_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    fn_ctx: FnContext,
    sid: StmtId,
) {
    let Some(stmt) = inputs.ast.stmt(sid) else {
        return;
    };
    let span = inputs.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    match stmt {
        Stmt::Bind {
            targets, ty, value, ..
        } => {
            let lowered =
                ty.map(|tid| lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid));
            let mode = lowered.map_or(CheckMode::Synth, CheckMode::Check);
            let val_ty = check_expr_iter(env, inputs, *value, mode, fn_ctx);
            bind_targets_to_type(
                env,
                inputs,
                targets,
                lowered.unwrap_or(val_ty),
                Some(*value),
                span,
            );
        }
        Stmt::Push { target, value } => {
            for &k in &target.keys {
                let _ = check_expr_iter(env, inputs, k, CheckMode::Synth, fn_ctx);
            }
            let _ = check_expr_iter(env, inputs, *value, CheckMode::Synth, fn_ctx);
        }
        Stmt::Expr(e) => {
            let _ = check_expr_iter(env, inputs, *e, CheckMode::Synth, fn_ctx);
        }
        _ => {}
    }
}

/// Fallback full-body widening check used after the committed body pass.
pub(super) fn compute_widened_loop_carriers(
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

/// Rolls back the speculative trial and reschedules one full-body pass with
/// widened carriers (fallback when pre-convergence was skipped or refined).
pub(super) fn retry_loop_body_with_widened_carriers(
    env: &mut TypeEnv,
    mut state: LoopBodyState,
    updates: Vec<(SymId, TypeId)>,
    work: &mut Vec<Step>,
) {
    env.rollback_tx(state.trial_mark);
    env.gen_plans.rollback_trial_log(state.gen_log_mark);
    for (gv, widened) in updates {
        state.cur_carriers.insert(gv, widened);
        bind_carrier_defs(env, &state, gv, widened);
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
