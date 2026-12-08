//! On-demand per-level and post-checkpoint variable materialization helpers
//! backing [`crate::elab::lower_gen_finish`].

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_syntax::ast::ExprId;

use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen_body::LoopLowerState;
use crate::elab::lower_gen_break::collect_expr_ident_syms;
use crate::elab::lower_gen_loop_ops::emit_array_get;
use crate::elab::lower_gen_parse::{BreakEntry, PrimedUpdateKind, bind_loop_scope_vars};

pub(crate) fn materialize_level_refs(
    ctx: &mut ZirLowerer<'_>,
    st: &LoopLowerState,
    level_slots: &[usize],
    cp_idx: usize,
) {
    if let Some(t_sym) = st.plan.step_var
        && let Some(&def_id) = ctx.binder_defs.get(&(t_sym, st.span))
    {
        ctx.bind_local(def_id, Some(t_sym), st.cur_t);
    }
    let mut roots: Vec<ExprId> = Vec::with_capacity(level_slots.len() + 2);
    for &slot in level_slots {
        if let Some(pos) = st.parsed.step_local_by_slot.get(slot).copied().flatten() {
            roots.push(st.parsed.step_local_stmts[pos].value);
        }
    }
    if let Some(entries) = st.parsed.breaks_by_level.get(cp_idx) {
        for &entry in entries {
            if let BreakEntry::Expr(e) = entry {
                roots.push(e);
            }
        }
    }
    let mut syms = Vec::new();
    let mut seen = FastHashSet::default();
    collect_expr_ident_syms(ctx.ast, &roots, &mut syms, &mut seen);
    for sym in syms {
        if let Some(&gv_idx) = st.gen_var_idx.get(&sym)
            && let Some(span) = st.parsed.init_span_by_gv.get(gv_idx).copied().flatten()
            && let Some(&def_id) = ctx.binder_defs.get(&(sym, span))
        {
            let v = emit_array_get(
                ctx,
                st.cur_reg,
                st.cur_gen_state,
                gv_idx,
                &st.gen_facts[gv_idx],
                st.span,
            );
            ctx.bind_local(def_id, Some(sym), v);
        } else {
            load_computed_local_sym(ctx, st, sym);
        }
    }
}

fn load_computed_local_sym(ctx: &mut ZirLowerer<'_>, st: &LoopLowerState, sym: zed_intern::SymId) {
    if let Some(&slot) = st.step_local_idx.get(&sym)
        && st.computed_locals.get(slot).copied().unwrap_or(false)
        && let Some(pos) = st.parsed.step_local_by_slot.get(slot).copied().flatten()
    {
        let stmt = &st.parsed.step_local_stmts[pos];
        if let Some(&def_id) = ctx.binder_defs.get(&(stmt.name, stmt.span)) {
            let v = emit_array_get(
                ctx,
                st.cur_reg,
                st.cur_locals_buf,
                slot,
                &st.local_facts[slot],
                st.span,
            );
            ctx.bind_local(def_id, Some(stmt.name), v);
        }
    }
}

pub(crate) fn materialize_post_checkpoint(ctx: &mut ZirLowerer<'_>, st: &mut LoopLowerState) {
    let mut old_gen = Vec::with_capacity(st.gen_facts.len());
    for (idx, fact) in st.gen_facts.iter().enumerate() {
        old_gen.push(emit_array_get(
            ctx,
            st.cur_reg,
            st.cur_gen_state,
            idx,
            fact,
            st.span,
        ));
    }
    bind_loop_scope_vars(ctx, st, st.cur_t, &old_gen);
    st.old_gen_vals = old_gen;

    let mut roots: Vec<ExprId> = Vec::new();
    for stmt in &st.parsed.step_local_stmts {
        if st
            .plan
            .checkpoints
            .binding_min_level
            .get(stmt.slot)
            .copied()
            .flatten()
            .is_none()
        {
            roots.push(stmt.value);
        }
    }
    for upd in &st.parsed.primed_updates {
        match upd.kind {
            PrimedUpdateKind::Direct { expr: e, .. } | PrimedUpdateKind::CondTree(e) => {
                roots.push(e)
            }
        }
    }
    roots.extend(st.parsed.until_conds.iter().copied());
    roots.extend(st.parsed.while_conds.iter().copied());
    if let Some(bare) = st.parsed.bare_expr {
        roots.push(bare);
    }
    roots.extend(st.parsed.effect_exprs.iter().copied());

    let mut syms = Vec::new();
    let mut seen = FastHashSet::default();
    collect_expr_ident_syms(ctx.ast, &roots, &mut syms, &mut seen);
    for sym in syms {
        load_computed_local_sym(ctx, st, sym);
    }
}
