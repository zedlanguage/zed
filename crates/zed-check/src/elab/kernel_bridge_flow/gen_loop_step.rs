//! Tail-recursive Z-combinator loop step, sequential `initial` evaluation,
//! and checkpoint barrier assembly (`1..=K`) for [`KernelLowerer`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId};
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_zir::EdgeFact;

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_rec::wrap_z_combinator;
use crate::elab::lower_gen_branch::TreeMode;
use crate::elab::lower_gen_branch::deps::TreeDepCache;
use crate::elab::lower_gen_parse::{ParsedLoopBody, PrimedUpdateKind, parse_loop_body_ast};
use crate::elab::lower_gen_plan::topo_sort_step_local_slots;
use crate::gen_check::GenLoopPlan;

use super::gen_loop::{kint, kprim, kvar};
use super::gen_loop_init::eval_kloop_initials;
use super::gen_loop_step_ops::{
    LoopDefs, bind_kloop_vars, build_kbroken_exit_tuple, build_kexported_record,
    build_kframe_record, collect_loop_defs, emit_klazy_guards, eval_klevel_breaks,
    eval_kstep_local_slot, finish_kstep_guards, push_kactive_loop, wrap_klets,
};
use super::gen_loop_tree::lower_ktree_expr;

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
    let parsed = parse_loop_body_ast(ctx.ast, ctx.interner, &plan, body);
    let gen_var_idx: FastHashMap<SymId, usize> = plan
        .gen_vars
        .iter()
        .enumerate()
        .map(|(i, g)| (g.name, i))
        .collect();
    let loop_span = ctx.ast.expr_span(loop_eid).unwrap_or(span);
    let loop_defs = collect_loop_defs(ctx, &plan, &parsed, body, loop_span, &gen_var_idx);
    let skipped_atom = ctx.interner.get("skippedByBreak").unwrap_or(SymId(0));
    let oob_atom = ctx.interner.get("outOfBounds").unwrap_or(SymId(0));

    let mut let_wraps: Vec<(SymId, TermId)> = Vec::new();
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
        &loop_defs,
        step_fn_sym,
        (&neg_map_syms, &gen_var_idx, skipped_atom, oob_atom),
        span,
    )?;
    let_wraps.push((step_fn_sym, step_fn_term));
    let core = build_kloop_entry_core(
        ctx,
        &plan,
        &parsed,
        &loop_defs,
        (step_fn_sym, t0_sym, frames0_sym, &init_gv_syms),
        (&neg_map_syms, &gen_var_idx, oob_atom),
        span,
    )?;
    Ok(wrap_klets(ctx, let_wraps, core, span))
}

fn build_kloop_entry_core(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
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
    let zero_rec = build_kexported_record(ctx, plan, init_gv_syms, span);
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

fn build_kloop_step_fn(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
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

    let level_chunks = collect_kcheckpoint_levels(
        ctx,
        plan,
        parsed,
        loop_defs,
        (t_sym, &gv_syms, fr_sym, &sl_syms),
        skipped_atom,
        span,
    )?;
    let cont_no_break = build_kpost_checkpoint_tail(
        ctx,
        plan,
        parsed,
        loop_defs,
        step_fn_sym,
        (t_sym, &gv_syms, fr_sym, &sl_syms),
        (neg_map_syms, gen_var_idx, oob_atom),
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
    let mut params = Vec::with_capacity(gv_syms.len() + 2);
    params.push(t_sym);
    params.extend_from_slice(&gv_syms);
    params.push(fr_sym);
    let arity = params.len();
    let lam = ctx.arena.alloc_spanned(Term::Lambda { params, body }, span);
    Ok(wrap_z_combinator(ctx, step_fn_sym, lam, arity, span))
}

fn collect_kcheckpoint_levels(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    loop_defs: &LoopDefs,
    state_syms: (SymId, &[SymId], SymId, &[SymId]),
    skipped_atom: SymId,
    span: Span,
) -> Result<Vec<KLevelChunk>, ElabError> {
    let (t_sym, gv_syms, fr_sym, sl_syms) = state_syms;
    let num_levels = plan.checkpoints.checkpoints.len();
    if num_levels == 0 {
        return Ok(Vec::new());
    }
    let step_local_idx: FastHashMap<SymId, usize> = plan
        .step_locals
        .iter()
        .enumerate()
        .map(|(i, s)| (s.name, i))
        .collect();
    let mut computed = vec![false; plan.step_locals.len()];
    let mut level_chunks: Vec<KLevelChunk> = Vec::with_capacity(num_levels);
    for k in 0..num_levels {
        let level = u32::try_from(k + 1).unwrap_or(1);
        let mut ordered: Vec<usize> = plan.checkpoints.checkpoints[k]
            .new_bindings
            .iter()
            .map(|&idx| idx as usize)
            .filter(|&slot| !computed.get(slot).copied().unwrap_or(true))
            .collect();
        topo_sort_step_local_slots(ctx.ast, &step_local_idx, parsed, &mut ordered);
        let mut sl_binds = Vec::with_capacity(ordered.len());
        for slot in ordered {
            computed[slot] = true;
            let vterm = eval_kstep_local_slot(ctx, parsed, slot, span)?;
            ctx.bind_scope(plan.step_locals[slot].name, sl_syms[slot]);
            if let Some(sdef) = loop_defs.step_locals[slot] {
                ctx.gen_state.rebind_def(sdef, sl_syms[slot]);
            }
            sl_binds.push((sl_syms[slot], vterm));
        }
        let broke_cond = eval_klevel_breaks(ctx, parsed, k, level, span)?;
        let break_tup = build_kbroken_exit_tuple(
            ctx,
            plan,
            (t_sym, gv_syms, fr_sym, sl_syms),
            &computed,
            skipped_atom,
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
    loop_defs: &LoopDefs,
    step_fn_sym: SymId,
    state_syms: (SymId, &[SymId], SymId, &[SymId]),
    act_info: (&[Option<SymId>], &FastHashMap<SymId, usize>, SymId),
    span: Span,
) -> Result<TermId, ElabError> {
    let (t_sym, gv_syms, fr_sym, sl_syms) = state_syms;
    let mark = ctx.sym_undo.len();
    let rmark = ctx.gen_state.rebind_undo.len();
    let binds =
        eval_kpost_locals_and_primed(ctx, plan, parsed, loop_defs, (gv_syms, sl_syms), span)?;
    let next_gv_syms = binds.1;
    let mut let_binds = binds.0;

    let next_t_sym = ctx.fresh_sym();
    let t_plus_1 = kprim(
        Prim::Add,
        vec![kvar(t_sym, span, ctx), kint(1, span, ctx)],
        span,
        ctx,
    );
    let_binds.push((next_t_sym, t_plus_1));

    let all_computed = vec![true; plan.step_locals.len()];
    let frame_rec = build_kframe_record(
        ctx,
        plan,
        &next_gv_syms,
        sl_syms,
        &all_computed,
        SymId(0),
        span,
    );
    let next_fr_sym = ctx.fresh_sym();
    let fr_ins = kprim(
        Prim::MapSet,
        vec![kvar(fr_sym, span, ctx), kvar(t_sym, span, ctx), frame_rec],
        span,
        ctx,
    );
    let_binds.push((next_fr_sym, fr_ins));

    let after_until = finish_kstep_guards(
        ctx,
        plan,
        parsed,
        loop_defs,
        step_fn_sym,
        (t_sym, next_t_sym, next_fr_sym, &next_gv_syms),
        act_info,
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
    syms: (&[SymId], &[SymId]),
    span: Span,
) -> Result<(KLetBinds, Vec<SymId>), ElabError> {
    let (gv_syms, sl_syms) = syms;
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
    let mut post_ordered: Vec<usize> = (0..plan.step_locals.len())
        .filter(|&s| !pre_computed[s])
        .collect();
    topo_sort_step_local_slots(ctx.ast, &step_local_idx, parsed, &mut post_ordered);
    let mut binds: Vec<(SymId, TermId)> = Vec::new();
    for slot in post_ordered {
        let vt = eval_kstep_local_slot(ctx, parsed, slot, span)?;
        ctx.bind_scope(plan.step_locals[slot].name, sl_syms[slot]);
        if let Some(sdef) = loop_defs.step_locals[slot] {
            ctx.gen_state.rebind_def(sdef, sl_syms[slot]);
        }
        binds.push((sl_syms[slot], vt));
    }
    let mut next_gv_syms: Vec<SymId> = gv_syms.to_vec();
    for upd in &parsed.primed_updates {
        let carry = kvar(next_gv_syms[upd.gv_idx], span, ctx);
        let uterm = match upd.kind {
            PrimedUpdateKind::Direct(rhs) => ctx.lower_expr_iter(rhs)?,
            PrimedUpdateKind::CondTree(root) => {
                let mode = TreeMode::Primed {
                    primed_sym: upd.primed_sym,
                    fact: Box::new(EdgeFact::unknown()),
                };
                let mut primed_cache = TreeDepCache::default();
                lower_ktree_expr(
                    ctx,
                    root,
                    &mode,
                    carry,
                    &parsed.break_stmt_levels,
                    &mut primed_cache,
                    upd.span,
                )?
            }
        };
        let ns = ctx.fresh_sym();
        binds.push((ns, uterm));
        next_gv_syms[upd.gv_idx] = ns;
    }
    Ok((binds, next_gv_syms))
}
