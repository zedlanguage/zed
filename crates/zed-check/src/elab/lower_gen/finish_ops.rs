//! On-demand per-level and post-checkpoint variable materialization,
//! Form 1/3 bare-expression site classification, and post-`Theta` bare-value
//! lowering helpers backing [`crate::elab::lower_gen_finish`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, Expr, ExprId, Stmt, primed_base_name};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::cone_walk::walk_expr_preorder;
use crate::elab::block_elab::LoopBodyMode;
use crate::elab::block_elab::kloop::BareSiteCtx;
use crate::elab::lower_expr_step::{LowerStep, ScopeMark, ZirLowerer, pop_val};
use crate::elab::lower_gen::loop_guards::maybe_append_broken_post_theta_frame;
use crate::elab::lower_gen::{GenFrameKind, GenLowerFrame, GenLowerState};
use crate::elab::lower_gen_body::LoopLowerState;
use crate::elab::lower_gen_break::collect_expr_ident_syms;
use crate::elab::lower_gen_loop_ops::emit_array_get;
use crate::elab::lower_gen_parse::{
    BreakEntry, ParsedLoopBody, PrimedUpdateKind, bind_loop_scope_vars,
};
use crate::elab::unwrap_annotated;
use crate::env::TypedUnit;
use crate::gen_check::GenLoopPlan;

/// Evaluation site for a Form 1 / Form 3 loop's trailing bare expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BareEvalSite {
    /// Bare expression reads only `initial` generation variables and outer
    /// scope (pure, no `step_var`, no `step_locals`, no primed names, no
    /// self-lookback, no in-step mutation/push/break/return). Evaluated once
    /// post-`Theta` on the final committed generation state.
    PostTheta,
    /// Bare expression reads `step_var`, a `step_local`, primed state,
    /// self-lookback, or carries an in-step effect/control form. Evaluated per
    /// completed step after primed updates commit so generation variables read
    /// their committed post-step values.
    PerStepPostCommit,
}

/// Continuation frame for evaluating a pure [`BareEvalSite::PostTheta`] Form-3
/// bare expression once after `Theta` (and any zero-step `outer_gamma`) exits.
pub(crate) struct PostThetaBareFrame {
    pub(crate) parent: RegionId,
    pub(crate) eval_reg: RegionId,
    pub(crate) guard_fail_atom: ValueId,
    pub(crate) guard_gamma: Option<(ValueId, RegionId, RegionId)>,
    pub(crate) steps: ValueId,
    pub(crate) frames_map: ValueId,
    pub(crate) broke: ValueId,
    pub(crate) track_frames: bool,
    pub(crate) has_barriers: bool,
    pub(crate) frame_bound: Option<u64>,
    pub(crate) frames_state_fact: EdgeFact,
    pub(crate) bare_fact: EdgeFact,
    pub(crate) out_fact: EdgeFact,
    pub(crate) pre_val_len: usize,
    pub(crate) scope_mark: ScopeMark,
    pub(crate) span: Span,
}

/// Classifies whether a Form 1/3 loop's `bare_eid` can evaluate once
/// post-`Theta` on the final committed generation state or must evaluate per
/// completed step after primed updates commit.
#[expect(
    clippy::too_many_arguments,
    reason = "bare-site classifier inspects ast, resolution, effects, binder defs, loop plan, parsed body, loop span, and bare expr"
)]
#[must_use]
pub(crate) fn classify_bare_eval_site(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    binder_defs: &FastHashMap<(SymId, Span), DefId>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    loop_span: Span,
    bare_eid: ExprId,
) -> BareEvalSite {
    let eff = typed.effects.expr_effects(bare_eid);
    if eff.writes_external || eff.reads_external {
        return BareEvalSite::PerStepPostCommit;
    }
    let ctx = BareSiteCtx::new(
        ast,
        resolved,
        interner,
        binder_defs,
        plan,
        parsed,
        loop_span,
    );
    let mut work: Vec<(ExprId, u32, u32)> = vec![(bare_eid, 0, 0)];
    let mut fn_roots: FastHashSet<ExprId> = FastHashSet::default();
    let mut uses_step = false;
    while !uses_step && let Some((sub_root, loop_d, fn_d)) = work.pop() {
        walk_expr_preorder(ast, sub_root, |eid| {
            if uses_step {
                return false;
            }
            if eid != sub_root && fn_roots.remove(&eid) {
                work.push((eid, loop_d, fn_d + 1));
                return false;
            }
            if ctx.node_taints(eid, loop_d)
                || block_taints_and_record_fns(ast, interner, eid, loop_d, fn_d, &mut fn_roots)
            {
                uses_step = true;
                return false;
            }
            defer_nested_scope(ast, eid, loop_d, fn_d, &mut work)
        });
    }
    if uses_step {
        BareEvalSite::PerStepPostCommit
    } else {
        BareEvalSite::PostTheta
    }
}

fn block_taints_and_record_fns(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    loop_d: u32,
    fn_d: u32,
    fn_roots: &mut FastHashSet<ExprId>,
) -> bool {
    let Some(Expr::Block { stmts, .. }) = ast.expr(eid) else {
        return false;
    };
    let has_primed = |ts: &[BindTarget]| {
        ts.iter()
            .any(|t| matches!(t, BindTarget::Name(s) if primed_base_name(interner, *s).is_some()))
    };
    for &sid in stmts {
        match ast.stmt(sid) {
            Some(Stmt::Break | Stmt::Push { .. } | Stmt::Emit { .. }) if loop_d == 0 => {
                return true;
            }
            Some(Stmt::Return(_)) if fn_d == 0 => return true,
            Some(Stmt::Bind { targets, .. }) if loop_d == 0 && has_primed(targets) => return true,
            Some(Stmt::Decl(did)) => match ast.decl(unwrap_annotated(ast, *did)) {
                Some(Decl::Push { .. }) if loop_d == 0 => return true,
                Some(Decl::Bind { targets, .. }) if loop_d == 0 && has_primed(targets) => {
                    return true;
                }
                Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
                    fn_roots.insert(*body);
                    for p in params {
                        if let Some(d) = p.default {
                            fn_roots.insert(d);
                        }
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
    false
}

fn defer_nested_scope(
    ast: &AstArena,
    eid: ExprId,
    loop_d: u32,
    fn_d: u32,
    work: &mut Vec<(ExprId, u32, u32)>,
) -> bool {
    match ast.expr(eid) {
        Some(Expr::Loop { body, .. }) => {
            work.push((*body, loop_d + 1, fn_d));
            false
        }
        Some(Expr::For { gens, guard, body }) => {
            work.push((*body, loop_d + 1, fn_d));
            if let Some(g) = *guard {
                work.push((g, loop_d + 1, fn_d));
            }
            for g in gens.iter().rev() {
                work.push((g.iter, loop_d, fn_d));
            }
            false
        }
        Some(Expr::Lambda { params, body }) => {
            work.push((*body, loop_d, fn_d + 1));
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    work.push((d, loop_d, fn_d + 1));
                }
            }
            false
        }
        _ => true,
    }
}

/// Binds only `plan.gen_vars` in `ctx`'s scope (leaving `step_var`,
/// `step_locals`, and primed names untouched).
pub(crate) fn bind_loop_gen_vars_only(
    ctx: &mut ZirLowerer<'_>,
    st: &LoopLowerState,
    gen_vals: &[ValueId],
) {
    for (idx, gv) in st.plan.gen_vars.iter().enumerate() {
        if let Some(span) = st.parsed.init_span_by_gv.get(idx).copied().flatten()
            && let Some(&def_id) = ctx.binder_defs.get(&(gv.name, span))
        {
            ctx.bind_local(def_id, Some(gv.name), gen_vals[idx]);
        }
    }
}

/// Schedules strictly iterative post-`Theta` evaluation of a pure Form-3 bare
/// expression on the final committed `gen_buf` (`final_6[1]`).
pub(crate) fn schedule_post_theta_bare_expr(
    ctx: &mut ZirLowerer<'_>,
    st: LoopLowerState,
    final_6: [ValueId; 6],
    bare_eid: ExprId,
    work: &mut Vec<LowerStep>,
    gen_state: &mut GenLowerState,
) {
    let (eval_reg, guard_gamma) = if st.any_guard_fallible {
        let is_err = ctx.emit_prim(
            st.parent,
            PrimOp::IsAnyAtom,
            &[final_6[5]],
            EdgeFact::typed(ZirType::Bool),
            st.span,
        );
        let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (br_err, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        (br_ok, Some((is_err, br_ok, br_err)))
    } else {
        (st.parent, None)
    };
    ctx.cur_region = eval_reg;
    let scope_mark = ctx.mark_scope();
    let pre_val_len = ctx.builder.module().values.len();
    let mut final_gen_vals = Vec::with_capacity(st.gen_facts.len());
    for (idx, fact) in st.gen_facts.iter().enumerate() {
        final_gen_vals.push(emit_array_get(
            ctx, eval_reg, final_6[1], idx, fact, st.span,
        ));
    }
    bind_loop_gen_vars_only(ctx, &st, &final_gen_vals);
    let frame = PostThetaBareFrame {
        parent: st.parent,
        eval_reg,
        guard_fail_atom: final_6[5],
        guard_gamma,
        steps: final_6[0],
        frames_map: final_6[3],
        broke: final_6[4],
        track_frames: st.track_frames,
        has_barriers: st.has_barriers,
        frame_bound: st.frame_bound,
        frames_state_fact: st.frames_state_fact,
        bare_fact: st.bare_fact,
        out_fact: st.out_fact,
        pre_val_len,
        scope_mark,
        span: st.span,
    };
    let resume_at = work.len();
    gen_state.frames.push(GenLowerFrame {
        resume_at,
        kind: GenFrameKind::FinishPostThetaBareExpr(Box::new(frame)),
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(bare_eid));
}

/// Finalizes a post-`Theta` Form-3 bare expression, appending any broken-step
/// frame record, closing any fallible guard `Gamma`, and recording facet slots.
pub(crate) fn finish_post_theta_bare_expr(
    ctx: &mut ZirLowerer<'_>,
    frame: PostThetaBareFrame,
    vals: &mut Vec<ValueId>,
    facet_slots: &mut FastHashMap<ValueId, (ValueId, Option<ValueId>)>,
) {
    let bare_val = pop_val(vals);
    ctx.rollback_scope(frame.scope_mark);
    let frames_ok = maybe_append_broken_post_theta_frame(ctx, &frame, bare_val);
    if let Some((is_err, br_ok, br_err)) = frame.guard_gamma {
        ctx.cur_region = frame.parent;
        if frame.track_frames {
            ctx.set_region_results(br_ok, &[bare_val, frames_ok]);
            ctx.set_region_results(br_err, &[frame.guard_fail_atom, frame.frames_map]);
            let facts = [frame.out_fact, frame.frames_state_fact];
            let res = ctx.builder.emit_gamma(
                frame.parent,
                is_err,
                &[],
                &[br_ok, br_err],
                &facts,
                frame.span,
            );
            let outs = ctx.try_zir(res, (zed_zir::NodeId(0), Vec::new())).1;
            let out_val = outs.first().copied().unwrap_or(bare_val);
            let out_frames = outs.get(1).copied().unwrap_or(frames_ok);
            facet_slots.insert(out_val, (frame.steps, Some(out_frames)));
            vals.push(out_val);
        } else {
            ctx.set_region_results(br_ok, &[bare_val]);
            ctx.set_region_results(br_err, &[frame.guard_fail_atom]);
            let out_val = ctx.emit_gamma(
                frame.parent,
                is_err,
                &[],
                &[br_ok, br_err],
                &frame.out_fact,
                frame.span,
            );
            facet_slots.insert(out_val, (frame.steps, None));
            vals.push(out_val);
        }
    } else {
        ctx.cur_region = frame.parent;
        let out_val = if (bare_val.0 as usize) >= frame.pre_val_len
            && !facet_slots.contains_key(&bare_val)
        {
            bare_val
        } else {
            materialize_fresh_facet_val(ctx, frame.parent, bare_val, &frame.out_fact, frame.span)
        };
        facet_slots.insert(
            out_val,
            (frame.steps, frame.track_frames.then_some(frames_ok)),
        );
        vals.push(out_val);
    }
}

fn materialize_fresh_facet_val(
    ctx: &mut ZirLowerer<'_>,
    parent: RegionId,
    val: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let pred = ctx.emit_const(
        parent,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let spec = [ParamSpec::new(fact.clone())];
    let (br_f, pf) = ctx.create_region(RegionKind::GammaBranch, &spec);
    ctx.set_region_results(br_f, &[pf[0]]);
    let (br_t, pt) = ctx.create_region(RegionKind::GammaBranch, &spec);
    ctx.set_region_results(br_t, &[pt[0]]);
    ctx.emit_gamma(parent, pred, &[val], &[br_f, br_t], fact, span)
}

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
    if let LoopBodyMode::BareExpr {
        expr: bare,
        site: BareEvalSite::PerStepPostCommit,
    } = st.body_mode
    {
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
