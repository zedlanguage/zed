//! Tail-recursive Z-combinator loop step, sequential `initial` evaluation,
//! and checkpoint barrier assembly (`1..=K`) for [`KernelLowerer`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId};
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};

use crate::elab::ElabError;
use crate::elab::block_elab::kloop::{
    KLoopMode, KStepLocalsSource, build_kloop_mode, build_kloop_value, eval_kloop_effects_and_bare,
};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_rec::wrap_z_combinator;
use crate::elab::lower_gen_parse::{ParsedLoopBody, parse_loop_body_ast};
use crate::elab::lower_gen_plan::{StepItem, topo_sort_step_items};
use crate::gen_check::GenLoopPlan;

use super::gen_loop::{kint, kprim, kvar};
use super::gen_loop_init::{append_kloop_step_frame, eval_kloop_initials, eval_kstep_items};
use super::gen_loop_step_ops::{
    LoopDefs, bind_kloop_vars, build_kbroken_exit_tuple, collect_loop_defs, emit_klazy_guards,
    eval_klevel_breaks, finish_kstep_guards, push_kactive_loop, wrap_klets,
};

type KLetBinds = Vec<(SymId, TermId)>;
type KLevelChunk = (KLetBinds, TermId, TermId);

pub(super) fn lower_kloop_tuple(
    ctx: &mut KernelLowerer<'_>,
    loop_eid: ExprId,
    span: Span,
) -> Result<TermId, ElabError> {
    let plan = ctx
        .typed
        .gen_loop_plan(loop_eid)
        .cloned()
        .ok_or(ElabError::UnsupportedExpr {
            kind: "missing GenLoopPlan on Expr::Loop",
            span,
        })?;
    let body = match ctx.ast.expr(loop_eid) {
        Some(Expr::Loop { body, .. }) => *body,
        _ => {
            return Err(ElabError::UnsupportedExpr {
                kind: "expected Expr::Loop",
                span,
            });
        }
    };
    let mut parsed = parse_loop_body_ast(ctx.ast, ctx.interner, &plan, body);
    let loop_span = ctx.ast.expr_span(loop_eid).unwrap_or(span);
    let gen_var_idx: FastHashMap<SymId, usize> = plan
        .gen_vars
        .iter()
        .enumerate()
        .map(|(i, g)| (g.name, i))
        .collect();
    let loop_defs = collect_loop_defs(ctx, &plan, &parsed, body, loop_span, &gen_var_idx);
    let skipped_atom = ctx.interner.get("skippedByBreak").unwrap_or(SymId(0));
    let oob_atom = ctx.interner.get("outOfBounds").unwrap_or(SymId(0));

    let mut let_wraps: Vec<(SymId, TermId)> = Vec::new();
    let kmode = build_kloop_mode(
        ctx,
        &plan,
        &mut parsed,
        &loop_defs,
        (loop_eid, body, loop_span, span),
        &mut let_wraps,
    )?;
    let (init_gv_syms, neg_map_syms) =
        eval_kloop_initials(ctx, &plan, &parsed, span, &mut let_wraps)?;
    let frames0_sym = ctx.fresh_sym();
    let empty_m = kprim(Prim::MapMake, Vec::new(), span, ctx);
    let_wraps.push((frames0_sym, empty_m));
    let t0_sym = ctx.fresh_sym();
    let z0 = kint(0, span, ctx);
    let_wraps.push((t0_sym, z0));

    let step_fn_sym = ctx.fresh_sym();
    let step_fn_term = build_kloop_step_fn(
        ctx,
        &plan,
        &parsed,
        kmode,
        &loop_defs,
        step_fn_sym,
        (&neg_map_syms, &gen_var_idx, skipped_atom, oob_atom),
        span,
    )?;
    let_wraps.push((step_fn_sym, step_fn_term));
    for (defs, &init_sym) in loop_defs.gen_vars.iter().zip(&init_gv_syms) {
        for &d in defs {
            ctx.record_def_trace_sym(d, init_sym);
        }
    }
    let core = build_kloop_entry_core(
        ctx,
        &plan,
        &parsed,
        kmode,
        &loop_defs,
        (step_fn_sym, t0_sym, frames0_sym, &init_gv_syms),
        (&neg_map_syms, &gen_var_idx, oob_atom),
        span,
    )?;
    Ok(wrap_klets(ctx, let_wraps, core, span))
}

#[expect(
    clippy::too_many_arguments,
    reason = "loop entry builder threads ctx, plan, parsed body, body mode, loop defs, entry syms, active info, and span"
)]
fn build_kloop_entry_core(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    kmode: KLoopMode,
    loop_defs: &LoopDefs,
    entry_syms: (SymId, SymId, SymId, &[SymId]),
    act_info: (&[Option<SymId>], &FastHashMap<SymId, usize>, SymId),
    span: Span,
) -> Result<TermId, ElabError> {
    let (step_fn_sym, t0_sym, frames0_sym, init_gv_syms) = entry_syms;
    let (neg_map_syms, gen_var_idx, oob_atom) = act_info;
    let mut call_args = vec![kint(0, span, ctx)];
    for &gs in init_gv_syms {
        call_args.push(kvar(gs, span, ctx));
    }
    call_args.push(kvar(frames0_sym, span, ctx));
    let callee = kvar(step_fn_sym, span, ctx);
    let enter_step = ctx.arena.alloc_spanned(
        Term::App {
            callee,
            args: call_args,
        },
        span,
    );
    if parsed.while_conds.is_empty() {
        return Ok(enter_step);
    }
    let pushed_act = push_kactive_loop(
        ctx,
        plan.loop_name,
        t0_sym,
        frames0_sym,
        neg_map_syms,
        gen_var_idx,
        oob_atom,
    );
    let mark = ctx.sym_undo.len();
    let rmark = ctx.gen_state.rebind_undo.len();
    bind_kloop_vars(ctx, plan, loop_defs, t0_sym, init_gv_syms);
    let zero_rec = build_kloop_value(
        ctx,
        plan,
        kmode,
        init_gv_syms,
        KStepLocalsSource::ZeroSteps,
        None,
        oob_atom,
        oob_atom,
        span,
    );
    let z_steps = kint(0, span, ctx);
    let f0_v = kvar(frames0_sym, span, ctx);
    let zero_tup = ctx
        .arena
        .alloc_spanned(Term::Tuple(vec![zero_rec, z_steps, f0_v]), span);
    let guarded = emit_klazy_guards(
        ctx,
        &parsed.while_conds,
        false,
        enter_step,
        zero_tup,
        z_steps,
        f0_v,
        span,
    )?;
    ctx.gen_state.rollback_rebinds(rmark);
    ctx.rollback_scope(mark);
    if pushed_act {
        let _ = ctx.gen_state.active_loops.pop();
    }
    Ok(guarded)
}

#[expect(
    clippy::too_many_arguments,
    reason = "loop step builder threads ctx, plan, parsed body, body mode, defs, step sym, active info, and span"
)]
fn build_kloop_step_fn(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    kmode: KLoopMode,
    loop_defs: &LoopDefs,
    step_fn_sym: SymId,
    act_info: (&[Option<SymId>], &FastHashMap<SymId, usize>, SymId, SymId),
    span: Span,
) -> Result<TermId, ElabError> {
    let (neg_map_syms, gen_var_idx, skipped_atom, oob_atom) = act_info;
    let t_sym = ctx.fresh_sym();
    let gv_syms: Vec<SymId> = plan.gen_vars.iter().map(|_| ctx.fresh_sym()).collect();
    let fr_sym = ctx.fresh_sym();
    let sl_syms: Vec<SymId> = plan.step_locals.iter().map(|_| ctx.fresh_sym()).collect();

    let pushed_act = push_kactive_loop(
        ctx,
        plan.loop_name,
        t_sym,
        fr_sym,
        neg_map_syms,
        gen_var_idx,
        oob_atom,
    );
    let mark = ctx.sym_undo.len();
    let rmark = ctx.gen_state.rebind_undo.len();
    bind_kloop_vars(ctx, plan, loop_defs, t_sym, &gv_syms);
    let mut next_gv_syms: Vec<SymId> = gv_syms.clone();
    let mut computed_primed = vec![false; plan.gen_vars.len()];
    super::gen_loop_step_ops::bind_kloop_primed_vars(ctx, loop_defs, &next_gv_syms);

    let level_chunks = collect_kcheckpoint_levels(
        ctx,
        plan,
        parsed,
        kmode,
        loop_defs,
        (t_sym, &gv_syms, fr_sym, &sl_syms),
        (&mut next_gv_syms, &mut computed_primed),
        (oob_atom, skipped_atom),
        span,
    )?;
    let cont_no_break = build_kpost_checkpoint_tail(
        ctx,
        plan,
        parsed,
        kmode,
        loop_defs,
        step_fn_sym,
        (t_sym, &gv_syms, fr_sym, &sl_syms),
        (&mut next_gv_syms, &mut computed_primed),
        (neg_map_syms, gen_var_idx, oob_atom, skipped_atom),
        span,
    )?;
    let mut body = cont_no_break;
    for (sl_binds, broke_cond, break_tup) in level_chunks.into_iter().rev() {
        let br = ctx.arena.alloc_spanned(
            Term::If {
                cond: broke_cond,
                then_br: break_tup,
                else_br: body,
            },
            span,
        );
        body = wrap_klets(ctx, sl_binds, br, span);
    }

    ctx.gen_state.rollback_rebinds(rmark);
    ctx.rollback_scope(mark);
    if pushed_act {
        let _ = ctx.gen_state.active_loops.pop();
    }
    super::gen_loop_inline::record_kloop_trace_syms(
        ctx,
        loop_defs,
        t_sym,
        &gv_syms,
        &sl_syms,
        &next_gv_syms,
        &computed_primed,
    );
    let mut params = Vec::with_capacity(gv_syms.len() + 2);
    params.push(t_sym);
    params.extend_from_slice(&gv_syms);
    params.push(fr_sym);
    let arity = params.len();
    let lam = ctx.arena.alloc_spanned(Term::Lambda { params, body }, span);
    Ok(wrap_z_combinator(ctx, step_fn_sym, lam, arity, span))
}

#[expect(
    clippy::too_many_arguments,
    reason = "checkpoint level collector threads ctx, plan, parsed, body mode, defs, state syms, primed state, atoms, and span"
)]
fn collect_kcheckpoint_levels(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    kmode: KLoopMode,
    loop_defs: &LoopDefs,
    state_syms: (SymId, &[SymId], SymId, &[SymId]),
    primed_state: (&mut [SymId], &mut [bool]),
    atoms: (SymId, SymId),
    span: Span,
) -> Result<Vec<KLevelChunk>, ElabError> {
    let (t_sym, gv_syms, fr_sym, sl_syms) = state_syms;
    let (next_gv_syms, computed_primed) = primed_state;
    let num_levels = plan.checkpoints.checkpoints.len();
    if num_levels == 0 {
        return Ok(Vec::new());
    }
    let sl_len = plan.step_locals.len();
    let step_local_idx: FastHashMap<SymId, usize> = plan
        .step_locals
        .iter()
        .enumerate()
        .map(|(i, s)| (s.name, i))
        .collect();
    let mut computed = vec![false; sl_len];
    let mut level_chunks: Vec<KLevelChunk> = Vec::with_capacity(num_levels);
    for k in 0..num_levels {
        let level = u32::try_from(k + 1).unwrap_or(1);
        let mut items = Vec::new();
        for &raw in &plan.checkpoints.checkpoints[k].new_bindings {
            let idx = raw as usize;
            if idx < sl_len {
                if !computed[idx] {
                    items.push(StepItem::Local(idx));
                }
            } else {
                let gv_idx = idx - sl_len;
                for (u_idx, upd) in parsed.primed_updates.iter().enumerate() {
                    if upd.gv_idx == gv_idx && !computed_primed.get(gv_idx).copied().unwrap_or(true)
                    {
                        items.push(StepItem::Primed(u_idx));
                    }
                }
            }
        }
        topo_sort_step_items(ctx.ast, &step_local_idx, parsed, &mut items);
        let mut sl_binds = Vec::with_capacity(items.len());
        eval_kstep_items(
            ctx,
            plan,
            parsed,
            loop_defs,
            &items,
            (sl_syms, &mut computed, next_gv_syms, computed_primed),
            &mut sl_binds,
            span,
        )?;
        let broke_cond = eval_klevel_breaks(ctx, parsed, k, level, span)?;
        let break_tup = build_kbroken_exit_tuple(
            ctx,
            plan,
            kmode,
            (t_sym, gv_syms, fr_sym, sl_syms),
            &computed,
            atoms,
            span,
        );
        level_chunks.push((sl_binds, broke_cond, break_tup));
    }
    Ok(level_chunks)
}

#[expect(
    clippy::too_many_arguments,
    reason = "evaluates post-checkpoint locals, primed updates, frame insertion, and end-of-step guards"
)]
fn build_kpost_checkpoint_tail(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    kmode: KLoopMode,
    loop_defs: &LoopDefs,
    step_fn_sym: SymId,
    state_syms: (SymId, &[SymId], SymId, &[SymId]),
    primed_state: (&mut [SymId], &mut [bool]),
    act_info: (&[Option<SymId>], &FastHashMap<SymId, usize>, SymId, SymId),
    span: Span,
) -> Result<TermId, ElabError> {
    let (t_sym, _gv_syms, fr_sym, sl_syms) = state_syms;
    let (next_gv_syms, computed_primed) = primed_state;
    let (neg_map_syms, gen_var_idx, oob_atom, skipped_atom) = act_info;
    let mark = ctx.sym_undo.len();
    let rmark = ctx.gen_state.rebind_undo.len();
    let mut let_binds = eval_kpost_locals_and_primed(
        ctx,
        plan,
        parsed,
        loop_defs,
        (sl_syms, next_gv_syms, computed_primed),
        span,
    )?;
    let bare_sym = eval_kloop_effects_and_bare(
        ctx,
        plan,
        parsed,
        kmode,
        loop_defs,
        next_gv_syms,
        &mut let_binds,
        span,
    )?;
    let (next_t_sym, next_fr_sym, done_rec) = append_kloop_step_frame(
        ctx,
        plan,
        kmode,
        (t_sym, fr_sym, next_gv_syms, sl_syms),
        bare_sym,
        (oob_atom, skipped_atom),
        &mut let_binds,
        span,
    );
    let after_until = finish_kstep_guards(
        ctx,
        plan,
        parsed,
        loop_defs,
        step_fn_sym,
        done_rec,
        (t_sym, next_t_sym, next_fr_sym, next_gv_syms),
        (neg_map_syms, gen_var_idx, oob_atom),
        span,
    )?;
    ctx.gen_state.rollback_rebinds(rmark);
    ctx.rollback_scope(mark);
    Ok(wrap_klets(ctx, let_binds, after_until, span))
}

fn eval_kpost_locals_and_primed(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    loop_defs: &LoopDefs,
    state: (&[SymId], &mut [SymId], &mut [bool]),
    span: Span,
) -> Result<KLetBinds, ElabError> {
    let (sl_syms, next_gv_syms, computed_primed) = state;
    let step_local_idx: FastHashMap<SymId, usize> = plan
        .step_locals
        .iter()
        .enumerate()
        .map(|(i, s)| (s.name, i))
        .collect();
    let mut pre_computed = vec![false; plan.step_locals.len()];
    for cp in &plan.checkpoints.checkpoints {
        for &idx in &cp.new_bindings {
            if let Some(flag) = pre_computed.get_mut(idx as usize) {
                *flag = true;
            }
        }
    }
    for (slot, &done) in pre_computed.iter().enumerate() {
        if done {
            ctx.bind_scope(plan.step_locals[slot].name, sl_syms[slot]);
            if let Some(sdef) = loop_defs.step_locals[slot] {
                ctx.gen_state.rebind_def(sdef, sl_syms[slot]);
            }
        }
    }
    let mut items: Vec<StepItem> = (0..plan.step_locals.len())
        .filter(|&s| !pre_computed[s])
        .map(StepItem::Local)
        .collect();
    for (u_idx, upd) in parsed.primed_updates.iter().enumerate() {
        if !computed_primed.get(upd.gv_idx).copied().unwrap_or(false) {
            items.push(StepItem::Primed(u_idx));
        }
    }
    topo_sort_step_items(ctx.ast, &step_local_idx, parsed, &mut items);
    let mut binds: Vec<(SymId, TermId)> = Vec::new();
    eval_kstep_items(
        ctx,
        plan,
        parsed,
        loop_defs,
        &items,
        (sl_syms, &mut pre_computed, next_gv_syms, computed_primed),
        &mut binds,
        span,
    )?;
    Ok(binds)
}
