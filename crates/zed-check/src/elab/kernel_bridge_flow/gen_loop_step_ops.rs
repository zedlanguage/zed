//! Guard chains, checkpoint break disjunctions, `DefId` rebind indices, and
//! frame/record constructors backing [`super::gen_loop_step`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{MatchArm as KMatchArm, Pattern as KPattern, Prim, Term, TermId, Value};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId, InitTarget, Stmt};

use crate::elab::ElabError;
use crate::elab::block_elab::kloop::{
    KLoopMode, KStepLocalsSource, build_kloop_value, call_kexit_bare,
};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::lower_gen_branch::TreeMode;
use crate::elab::lower_gen_branch::deps::TreeDepCache;
use crate::elab::lower_gen_parse::{BreakEntry, ParsedLoopBody};
use crate::gen_check::GenLoopPlan;

use super::gen_loop::{KActiveLoop, kint, klet, kprim, kvar};
use super::gen_loop_tree::lower_ktree_expr;

pub(crate) struct LoopDefs {
    pub(crate) step_var: Option<DefId>,
    pub(crate) gen_vars: Vec<Vec<DefId>>,
    pub(crate) primed_gen_vars: Vec<Option<(SymId, DefId)>>,
    pub(crate) step_locals: Vec<Option<DefId>>,
}

pub(super) fn collect_loop_defs(
    ctx: &KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    body: ExprId,
    loop_span: Span,
    gen_var_idx: &FastHashMap<SymId, usize>,
) -> LoopDefs {
    let step_var = plan
        .step_var
        .and_then(|sv| ctx.binder_defs.get(&(sv, loop_span)).copied());
    let mut gen_vars: Vec<Vec<DefId>> = vec![Vec::new(); plan.gen_vars.len()];
    if let Some(Expr::Block { stmts, .. }) = ctx.ast.expr(body) {
        for &sid in stmts {
            let Some(Stmt::Initial { target, .. }) = ctx.ast.stmt(sid) else {
                continue;
            };
            let sspan = ctx.ast.stmt_span(sid).unwrap_or(loop_span);
            let mut push_gv = |sym: SymId| {
                if let Some(&idx) = gen_var_idx.get(&sym)
                    && let Some(&d) = ctx.binder_defs.get(&(sym, sspan))
                    && !gen_vars[idx].contains(&d)
                {
                    gen_vars[idx].push(d);
                }
            };
            match target {
                InitTarget::Typed { name, .. }
                | InitTarget::FrameBoundary { field: name, .. }
                | InitTarget::Indexed { name, .. } => push_gv(*name),
                InitTarget::Names(ns) => {
                    for &nm in ns {
                        push_gv(nm);
                    }
                }
            }
        }
    }
    let mut step_locals = vec![None; plan.step_locals.len()];
    for (slot, sl) in plan.step_locals.iter().enumerate() {
        if let Some(Some(stmt_idx)) = parsed.step_local_by_slot.get(slot)
            && let Some(sl_stmt) = parsed.step_local_stmts.get(*stmt_idx)
        {
            step_locals[slot] = ctx.binder_defs.get(&(sl.name, sl_stmt.span)).copied();
        }
    }
    let mut primed_gen_vars = vec![None; plan.gen_vars.len()];
    for (idx, gv) in plan.gen_vars.iter().enumerate() {
        if let Some(base) = ctx.interner.resolve(gv.name)
            && let Some(psym) = ctx.interner.get(&format!("{base}'"))
            && let Some(&pdef) = ctx.binder_defs.get(&(psym, loop_span))
        {
            primed_gen_vars[idx] = Some((psym, pdef));
        }
    }
    LoopDefs {
        step_var,
        gen_vars,
        primed_gen_vars,
        step_locals,
    }
}

pub(super) fn eval_kstep_local_slot(
    ctx: &mut KernelLowerer<'_>,
    parsed: &ParsedLoopBody,
    slot: usize,
    span: Span,
) -> Result<TermId, ElabError> {
    if let Some(Some(stmt_idx)) = parsed.step_local_by_slot.get(slot)
        && let Some(sl_stmt) = parsed.step_local_stmts.get(*stmt_idx)
    {
        let raw = ctx.lower_expr_iter(sl_stmt.value)?;
        return Ok(crate::elab::block_elab::destruct::project_kernel_loop_val(
            ctx,
            raw,
            sl_stmt.proj,
            sl_stmt.span,
        ));
    }
    Ok(ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span))
}

pub(super) fn eval_klevel_breaks(
    ctx: &mut KernelLowerer<'_>,
    parsed: &ParsedLoopBody,
    k: usize,
    level: u32,
    span: Span,
) -> Result<TermId, ElabError> {
    let entries = parsed.breaks_by_level.get(k).map_or(&[][..], Vec::as_slice);
    let mut terms = Vec::with_capacity(entries.len());
    let mut level_cache = TreeDepCache::default();
    for entry in entries {
        match *entry {
            BreakEntry::Bare => {
                terms.push(ctx.arena.alloc_spanned(Term::Lit(Value::Bool(true)), span));
            }
            BreakEntry::Expr(beid) => {
                let mode = TreeMode::Break {
                    target_level: Some(level),
                };
                let f_term = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(false)), span);
                let bt = lower_ktree_expr(
                    ctx,
                    beid,
                    &mode,
                    f_term,
                    &parsed.break_stmt_levels,
                    &mut level_cache,
                    span,
                )?;
                terms.push(bt);
            }
        }
    }
    let Some((&first, rest)) = terms.split_first() else {
        return Ok(ctx.arena.alloc_spanned(Term::Lit(Value::Bool(false)), span));
    };
    let mut acc = first;
    for &t in rest {
        let t_lit = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(true)), span);
        acc = ctx.arena.alloc_spanned(
            Term::If {
                cond: acc,
                then_br: t_lit,
                else_br: t,
            },
            span,
        );
    }
    Ok(acc)
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits lazy left-to-right while/until guard chain with immediate bare-atom failure exit"
)]
pub(super) fn emit_klazy_guards(
    ctx: &mut KernelLowerer<'_>,
    conds: &[ExprId],
    is_until: bool,
    cont_term: TermId,
    stop_tup: TermId,
    steps_term: TermId,
    frames_term: TermId,
    span: Span,
) -> Result<TermId, ElabError> {
    let mut cur = cont_term;
    for &ceid in conds.iter().rev() {
        let gterm = ctx.lower_expr_iter(ceid)?;
        let gs = ctx.fresh_sym();
        let gv_err = kvar(gs, span, ctx);
        let err_tup = ctx
            .arena
            .alloc_spanned(Term::Tuple(vec![gv_err, steps_term, frames_term]), span);
        let gv_cond = kvar(gs, span, ctx);
        let bool_br = if is_until {
            ctx.arena.alloc_spanned(
                Term::If {
                    cond: gv_cond,
                    then_br: stop_tup,
                    else_br: cur,
                },
                span,
            )
        } else {
            ctx.arena.alloc_spanned(
                Term::If {
                    cond: gv_cond,
                    then_br: cur,
                    else_br: stop_tup,
                },
                span,
            )
        };
        let gv_sc = kvar(gs, span, ctx);
        let matched = ctx.arena.alloc_spanned(
            Term::Match {
                scrutinee: gv_sc,
                arms: vec![
                    KMatchArm {
                        pattern: KPattern::AnyAtom(None),
                        body: err_tup,
                    },
                    KMatchArm {
                        pattern: KPattern::Wildcard,
                        body: bool_br,
                    },
                ],
            },
            span,
        );
        cur = klet(gs, gterm, matched, span, ctx);
    }
    Ok(cur)
}

pub(super) fn build_kbroken_exit_tuple(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    kmode: KLoopMode,
    state_syms: (SymId, &[SymId], SymId, &[SymId]),
    computed: &[bool],
    atoms: (SymId, SymId),
    span: Span,
) -> TermId {
    let (t_sym, gv_syms, fr_sym, sl_syms) = state_syms;
    let (oob_atom, skipped_atom) = atoms;
    let steps = kprim(
        Prim::Add,
        vec![kvar(t_sym, span, ctx), kint(1, span, ctx)],
        span,
        ctx,
    );
    let src = KStepLocalsSource::Partial { sl_syms, computed };
    let brk_bare = kmode
        .exit_bare_fn
        .map(|fn_sym| (ctx.fresh_sym(), call_kexit_bare(ctx, fn_sym, gv_syms, span)));
    let brk_bare_sym = brk_bare.map(|(s, _)| s);
    let broken_frame = build_kloop_value(
        ctx,
        plan,
        kmode,
        gv_syms,
        src,
        brk_bare_sym,
        oob_atom,
        skipped_atom,
        span,
    );
    let frames1 = kprim(
        Prim::MapSet,
        vec![
            kvar(fr_sym, span, ctx),
            kvar(t_sym, span, ctx),
            broken_frame,
        ],
        span,
        ctx,
    );
    let rec = build_kloop_value(
        ctx,
        plan,
        kmode,
        gv_syms,
        src,
        brk_bare_sym,
        oob_atom,
        skipped_atom,
        span,
    );
    let tup = ctx
        .arena
        .alloc_spanned(Term::Tuple(vec![rec, steps, frames1]), span);
    if let Some((bs, bval)) = brk_bare {
        klet(bs, bval, tup, span, ctx)
    } else {
        tup
    }
}

pub(crate) fn bind_kloop_primed_vars(
    ctx: &mut KernelLowerer<'_>,
    loop_defs: &LoopDefs,
    gv_syms: &[SymId],
) {
    for (i, opt) in loop_defs.primed_gen_vars.iter().enumerate() {
        if let Some((psym, pdef)) = *opt
            && let Some(&val_sym) = gv_syms.get(i)
        {
            ctx.bind_scope(psym, val_sym);
            ctx.gen_state.rebind_def(pdef, val_sym);
        }
    }
}

pub(crate) fn bind_kloop_gen_vars(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    loop_defs: &LoopDefs,
    gv_syms: &[SymId],
) {
    for (i, gv) in plan.gen_vars.iter().enumerate() {
        ctx.bind_scope(gv.name, gv_syms[i]);
        for &d in &loop_defs.gen_vars[i] {
            ctx.gen_state.rebind_def(d, gv_syms[i]);
        }
    }
}

pub(super) fn bind_kloop_vars(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    loop_defs: &LoopDefs,
    t_sym: SymId,
    gv_syms: &[SymId],
) {
    if let Some(sv) = plan.step_var {
        ctx.bind_scope(sv, t_sym);
    }
    if let Some(sv_def) = loop_defs.step_var {
        ctx.gen_state.rebind_def(sv_def, t_sym);
    }
    bind_kloop_gen_vars(ctx, plan, loop_defs, gv_syms);
}

pub(super) fn push_kactive_loop(
    ctx: &mut KernelLowerer<'_>,
    loop_name: Option<SymId>,
    cur_t_sym: SymId,
    frames_sym: SymId,
    neg_map_syms: &[Option<SymId>],
    gen_var_idx: &FastHashMap<SymId, usize>,
    oob_atom: SymId,
) -> bool {
    let Some(name) = loop_name else {
        return false;
    };
    ctx.gen_state.active_loops.push(KActiveLoop {
        loop_name: name,
        cur_t_sym,
        frames_sym,
        neg_map_syms: neg_map_syms.to_vec(),
        gen_var_idx: gen_var_idx.clone(),
        oob_atom,
    });
    true
}

pub(super) fn wrap_klets(
    ctx: &mut KernelLowerer<'_>,
    binds: Vec<(SymId, TermId)>,
    mut body: TermId,
    span: Span,
) -> TermId {
    for (s, vt) in binds.into_iter().rev() {
        body = klet(s, vt, body, span, ctx);
    }
    body
}

#[expect(
    clippy::too_many_arguments,
    reason = "chains end-of-step until guards and next-step while guards around the tail call"
)]
pub(super) fn finish_kstep_guards(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    loop_defs: &LoopDefs,
    step_fn_sym: SymId,
    done_rec: TermId,
    next_state: (SymId, SymId, SymId, &[SymId]),
    act_info: (&[Option<SymId>], &FastHashMap<SymId, usize>, SymId),
    span: Span,
) -> Result<TermId, ElabError> {
    let (t_sym, next_t_sym, next_fr_sym, next_gv_syms) = next_state;
    let mut rec_args = vec![kvar(next_t_sym, span, ctx)];
    for &ngs in next_gv_syms {
        rec_args.push(kvar(ngs, span, ctx));
    }
    rec_args.push(kvar(next_fr_sym, span, ctx));
    let callee = kvar(step_fn_sym, span, ctx);
    let next_call = ctx.arena.alloc_spanned(
        Term::App {
            callee,
            args: rec_args,
        },
        span,
    );
    let nt_v = kvar(next_t_sym, span, ctx);
    let nf_v = kvar(next_fr_sym, span, ctx);
    let done_tup = ctx
        .arena
        .alloc_spanned(Term::Tuple(vec![done_rec, nt_v, nf_v]), span);
    let after_next_while = emit_knext_while_step(
        ctx,
        plan,
        parsed,
        loop_defs,
        (next_t_sym, next_fr_sym, next_gv_syms),
        act_info,
        (next_call, done_tup, nt_v, nf_v),
        span,
    )?;
    if parsed.until_conds.is_empty() {
        return Ok(after_next_while);
    }
    let umark = ctx.sym_undo.len();
    let urmark = ctx.gen_state.rebind_undo.len();
    bind_kloop_primed_vars(ctx, loop_defs, next_gv_syms);
    for upd in &parsed.primed_updates {
        if let Some(&ngs) = next_gv_syms.get(upd.gv_idx) {
            ctx.bind_scope(upd.primed_sym, ngs);
            if let Some(&pdef) = ctx.binder_defs.get(&(upd.primed_sym, upd.span)) {
                ctx.gen_state.rebind_def(pdef, ngs);
            }
        }
    }
    let _ = t_sym;
    let ug = emit_klazy_guards(
        ctx,
        &parsed.until_conds,
        true,
        after_next_while,
        done_tup,
        nt_v,
        nf_v,
        span,
    )?;
    ctx.gen_state.rollback_rebinds(urmark);
    ctx.rollback_scope(umark);
    Ok(ug)
}

#[expect(
    clippy::too_many_arguments,
    reason = "evaluates next-step pre-while guards with next_t_sym and next_fr_sym in scope"
)]
fn emit_knext_while_step(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    loop_defs: &LoopDefs,
    next_syms: (SymId, SymId, &[SymId]),
    act_info: (&[Option<SymId>], &FastHashMap<SymId, usize>, SymId),
    terms: (TermId, TermId, TermId, TermId),
    span: Span,
) -> Result<TermId, ElabError> {
    let (next_call, done_tup, nt_v, nf_v) = terms;
    if parsed.while_conds.is_empty() {
        return Ok(next_call);
    }
    let (next_t_sym, next_fr_sym, next_gv_syms) = next_syms;
    let (neg_map_syms, gen_var_idx, oob_atom) = act_info;
    let wmark = ctx.sym_undo.len();
    let wrmark = ctx.gen_state.rebind_undo.len();
    let pushed_next = push_kactive_loop(
        ctx,
        plan.loop_name,
        next_t_sym,
        next_fr_sym,
        neg_map_syms,
        gen_var_idx,
        oob_atom,
    );
    bind_kloop_vars(ctx, plan, loop_defs, next_t_sym, next_gv_syms);
    let wg = emit_klazy_guards(
        ctx,
        &parsed.while_conds,
        false,
        next_call,
        done_tup,
        nt_v,
        nf_v,
        span,
    )?;
    ctx.gen_state.rollback_rebinds(wrmark);
    ctx.rollback_scope(wmark);
    if pushed_next {
        let _ = ctx.gen_state.active_loops.pop();
    }
    Ok(wg)
}
