//! Sequential `initial` evaluation and negative-boundary `Map` synthesis for
//! [`super::gen_loop_step`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_kernel::{Prim, Term, TermId, Value};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, Expr, ExprId, Stmt, primed_base_name};
use zed_zir::EdgeFact;

use crate::cone_walk::walk_expr_preorder;
use crate::elab::ElabError;
use crate::elab::block_elab::destruct::{LoopBindProj, project_kernel_loop_val};
use crate::elab::block_elab::kloop::{
    BareSiteCtx, KLoopMode, KStepLocalsSource, build_kloop_value,
};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::lower_gen::finish_ops::BareEvalSite;
use crate::elab::lower_gen_branch::TreeMode;
use crate::elab::lower_gen_branch::deps::TreeDepCache;
use crate::elab::lower_gen_parse::{
    InitTargetKind, ParsedLoopBody, PrimedUpdateKind, StepLocalKind,
};
use crate::elab::lower_gen_plan::StepItem;
use crate::elab::lower_local_decl::eval_kernel_loop_indexed_def;
use crate::elab::lower_mut_method::gen_wire::PrimedTreeTarget;
use crate::elab::lower_mut_method::kernel::eval_kmut_primed_update;
use crate::elab::unwrap_annotated;
use crate::env::TypedUnit;
use crate::gen_check::GenLoopPlan;

use super::gen_loop::{kint, klet, kprim, ktuple_get, kvar};
use super::gen_loop_step_ops::LoopDefs;
use super::gen_loop_tree::lower_ktree_expr;

pub(super) fn eval_kloop_initials(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    span: Span,
    let_wraps: &mut Vec<(SymId, TermId)>,
) -> Result<(Vec<SymId>, Vec<Option<SymId>>), ElabError> {
    let mut unkeyed: FastHashMap<SymId, SymId> = FastHashMap::default();
    let mut neg_inits: FastHashMap<(usize, i64), SymId> = FastHashMap::default();
    for spec in &parsed.init_specs {
        let mark = ctx.sym_undo.len();
        let rmark = ctx.gen_state.rebind_undo.len();
        let mut bound_let: Option<(SymId, TermId)> = None;
        if let Some((bsym, bspan, neg_step)) = spec.bound_var {
            let synth = ctx.fresh_sym();
            ctx.bind_scope(bsym, synth);
            if let Some(&bdef) = ctx.binder_defs.get(&(bsym, bspan)) {
                ctx.gen_state.rebind_def(bdef, synth);
            }
            bound_let = Some((synth, kint(neg_step, span, ctx)));
        }
        let mut vterm = ctx.lower_expr_iter(spec.value)?;
        ctx.gen_state.rollback_rebinds(rmark);
        ctx.rollback_scope(mark);
        if let Some((bs, bt)) = bound_let {
            vterm = klet(bs, bt, vterm, span, ctx);
        }
        let vs = ctx.fresh_sym();
        let_wraps.push((vs, vterm));
        record_kinit_target(
            ctx,
            &spec.kind,
            vs,
            span,
            let_wraps,
            &mut unkeyed,
            &mut neg_inits,
        );
    }
    let init_gv_syms = finalize_kinit_gv_syms(plan, span, &unkeyed, &neg_inits)?;
    let neg_map_syms = build_kneg_maps(ctx, parsed, &init_gv_syms, &neg_inits, span, let_wraps);
    Ok((init_gv_syms, neg_map_syms))
}

fn record_kinit_target(
    ctx: &mut KernelLowerer<'_>,
    kind: &InitTargetKind,
    vs: SymId,
    span: Span,
    let_wraps: &mut Vec<(SymId, TermId)>,
    unkeyed: &mut FastHashMap<SymId, SymId>,
    neg_inits: &mut FastHashMap<(usize, i64), SymId>,
) {
    match kind {
        InitTargetKind::UnkeyedNames(names) if names.len() == 1 => {
            unkeyed.insert(names[0], vs);
        }
        InitTargetKind::UnkeyedNames(names) => {
            for (i, &nm) in names.iter().enumerate() {
                let es = ctx.fresh_sym();
                let proj = ktuple_get(kvar(vs, span, ctx), i, span, ctx);
                let_wraps.push((es, proj));
                unkeyed.insert(nm, es);
            }
        }
        InitTargetKind::NegPoint { gv_idx, neg_step } => {
            neg_inits.insert((*gv_idx, *neg_step), vs);
        }
    }
}

fn finalize_kinit_gv_syms(
    plan: &GenLoopPlan,
    span: Span,
    unkeyed: &FastHashMap<SymId, SymId>,
    neg_inits: &FastHashMap<(usize, i64), SymId>,
) -> Result<Vec<SymId>, ElabError> {
    let mut init_gv_syms = Vec::with_capacity(plan.gen_vars.len());
    for (idx, gv) in plan.gen_vars.iter().enumerate() {
        let found = unkeyed
            .get(&gv.name)
            .copied()
            .or_else(|| neg_inits.get(&(idx, -1)).copied());
        let Some(s) = found else {
            return Err(ElabError::UnsupportedExpr {
                kind: "uninitialized generation variable",
                span,
            });
        };
        init_gv_syms.push(s);
    }
    Ok(init_gv_syms)
}

fn build_kneg_maps(
    ctx: &mut KernelLowerer<'_>,
    parsed: &ParsedLoopBody,
    init_gv_syms: &[SymId],
    neg_inits: &FastHashMap<(usize, i64), SymId>,
    span: Span,
    let_wraps: &mut Vec<(SymId, TermId)>,
) -> Vec<Option<SymId>> {
    let mut neg_map_syms = vec![None; init_gv_syms.len()];
    for (gv_idx, &nd) in parsed.neg_depths.iter().enumerate() {
        if nd > 0 {
            let mut m = kprim(Prim::MapMake, Vec::new(), span, ctx);
            let lo = -i64::from(nd);
            for g in lo..=-1 {
                let vs = neg_inits
                    .get(&(gv_idx, g))
                    .copied()
                    .unwrap_or(init_gv_syms[gv_idx]);
                let args = vec![m, kint(g, span, ctx), kvar(vs, span, ctx)];
                m = kprim(Prim::MapSet, args, span, ctx);
            }
            let ms = ctx.fresh_sym();
            let_wraps.push((ms, m));
            neg_map_syms[gv_idx] = Some(ms);
        }
    }
    neg_map_syms
}

#[expect(
    clippy::too_many_arguments,
    reason = "evaluates topo-sorted step-locals and primed updates in lockstep for Kernel lowering"
)]
pub(super) fn eval_kstep_items(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    loop_defs: &LoopDefs,
    items: &[StepItem],
    state: (&[SymId], &mut [bool], &mut [SymId], &mut [bool]),
    binds: &mut Vec<(SymId, TermId)>,
    span: Span,
) -> Result<(), ElabError> {
    let (sl_syms, computed_sl, next_gv_syms, computed_primed) = state;
    let mut shared_rhs: FastHashMap<ExprId, SymId> = FastHashMap::default();
    for &item in items {
        match item {
            StepItem::Local(slot) => {
                computed_sl[slot] = true;
                let vt = eval_kstep_local_cached(ctx, parsed, slot, &mut shared_rhs, binds, span)?;
                ctx.bind_scope(plan.step_locals[slot].name, sl_syms[slot]);
                if let Some(sdef) = loop_defs.step_locals[slot] {
                    ctx.gen_state.rebind_def(sdef, sl_syms[slot]);
                }
                binds.push((sl_syms[slot], vt));
            }
            StepItem::Primed(u_idx) => {
                if let Some(upd) = parsed.primed_updates.get(u_idx) {
                    eval_kprimed_item(
                        ctx,
                        (parsed, loop_defs, upd),
                        (next_gv_syms, computed_primed),
                        (&mut shared_rhs, binds),
                        span,
                    )?;
                }
            }
        }
    }
    Ok(())
}

fn eval_kprimed_item(
    ctx: &mut KernelLowerer<'_>,
    meta: (
        &ParsedLoopBody,
        &LoopDefs,
        &crate::elab::lower_gen_parse::PrimedUpdateStmt,
    ),
    state: (&mut [SymId], &mut [bool]),
    cache: (&mut FastHashMap<ExprId, SymId>, &mut Vec<(SymId, TermId)>),
    span: Span,
) -> Result<(), ElabError> {
    let (parsed, loop_defs, upd) = meta;
    let (next_gv_syms, computed_primed) = state;
    let (shared_rhs, binds) = cache;
    let carry = kvar(next_gv_syms[upd.gv_idx], span, ctx);
    let uterm = match upd.kind {
        PrimedUpdateKind::Direct { expr: rhs, proj } => {
            let raw = eval_shared_krhs(ctx, rhs, proj, shared_rhs, binds, upd.span)?;
            project_kernel_loop_val(ctx, raw, proj, upd.span)
        }
        PrimedUpdateKind::CondTree(root) => {
            let mode = TreeMode::Primed {
                targets: vec![PrimedTreeTarget {
                    base_sym: upd.base_sym,
                    primed_sym: upd.primed_sym,
                    fact: EdgeFact::unknown(),
                }],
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
        PrimedUpdateKind::MutCall { .. } | PrimedUpdateKind::MutFor { .. } => {
            let init_gv = next_gv_syms[upd.gv_idx];
            eval_kmut_primed_update(ctx, upd, loop_defs, init_gv, shared_rhs, binds)?
                .unwrap_or(carry)
        }
    };
    let ns = ctx.fresh_sym();
    binds.push((ns, uterm));
    next_gv_syms[upd.gv_idx] = ns;
    if let Some(flag) = computed_primed.get_mut(upd.gv_idx) {
        *flag = true;
    }
    if let Some(ps) = upd.primed_sym {
        ctx.bind_scope(ps, ns);
        if let Some(&pdef) = ctx.binder_defs.get(&(ps, upd.span)) {
            ctx.gen_state.rebind_def(pdef, ns);
        }
    }
    if let Some(Some((_, pdef))) = loop_defs.primed_gen_vars.get(upd.gv_idx) {
        ctx.gen_state.rebind_def(*pdef, ns);
    }
    Ok(())
}

fn eval_kstep_local_cached(
    ctx: &mut KernelLowerer<'_>,
    parsed: &ParsedLoopBody,
    slot: usize,
    shared_rhs: &mut FastHashMap<ExprId, SymId>,
    binds: &mut Vec<(SymId, TermId)>,
    span: Span,
) -> Result<TermId, ElabError> {
    if let Some(Some(stmt_idx)) = parsed.step_local_by_slot.get(slot)
        && let Some(sl) = parsed.step_local_stmts.get(*stmt_idx)
    {
        return match sl.kind {
            StepLocalKind::Bind { value, proj } => {
                let raw = eval_shared_krhs(ctx, value, proj, shared_rhs, binds, sl.span)?;
                Ok(project_kernel_loop_val(ctx, raw, proj, sl.span))
            }
            StepLocalKind::Indexed { decl_id, stmt_id } => {
                eval_kernel_loop_indexed_def(ctx, decl_id, stmt_id, sl.name, sl.span)
            }
        };
    }
    Ok(ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span))
}

fn eval_shared_krhs(
    ctx: &mut KernelLowerer<'_>,
    rhs: ExprId,
    proj: LoopBindProj,
    shared_rhs: &mut FastHashMap<ExprId, SymId>,
    binds: &mut Vec<(SymId, TermId)>,
    span: Span,
) -> Result<TermId, ElabError> {
    if let Some(&sym) = shared_rhs.get(&rhs) {
        return Ok(kvar(sym, span, ctx));
    }
    if matches!(proj, LoopBindProj::Whole) {
        return ctx.lower_expr_iter(rhs);
    }
    let raw = ctx.lower_expr_iter(rhs)?;
    let sym = ctx.fresh_sym();
    binds.push((sym, raw));
    shared_rhs.insert(rhs, sym);
    Ok(kvar(sym, span, ctx))
}

/// Increments `t_sym`, appends the current step's frame record into `fr_sym`,
/// and returns `(next_t_sym, next_fr_sym, done_rec)`.
#[expect(
    clippy::too_many_arguments,
    reason = "step frame binder threads ctx, plan, kmode, step/state syms, bare sym, atoms, binds, and span"
)]
pub(super) fn append_kloop_step_frame(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    kmode: KLoopMode,
    step_syms: (SymId, SymId, &[SymId], &[SymId]),
    bare_sym: Option<SymId>,
    atoms: (SymId, SymId),
    let_binds: &mut Vec<(SymId, TermId)>,
    span: Span,
) -> (SymId, SymId, TermId) {
    let (t_sym, fr_sym, next_gv_syms, sl_syms) = step_syms;
    let (oob_atom, skipped_atom) = atoms;
    let next_t_sym = ctx.fresh_sym();
    let t_plus_1 = kprim(
        Prim::Add,
        vec![kvar(t_sym, span, ctx), kint(1, span, ctx)],
        span,
        ctx,
    );
    let_binds.push((next_t_sym, t_plus_1));
    let src = KStepLocalsSource::AllComputed(sl_syms);
    let mk_val = |c: &mut KernelLowerer<'_>| {
        build_kloop_value(
            c,
            plan,
            kmode,
            next_gv_syms,
            src,
            bare_sym,
            oob_atom,
            skipped_atom,
            span,
        )
    };
    let frame_rec = mk_val(ctx);
    let next_fr_sym = ctx.fresh_sym();
    let fr_ins = kprim(
        Prim::MapSet,
        vec![kvar(fr_sym, span, ctx), kvar(t_sym, span, ctx), frame_rec],
        span,
        ctx,
    );
    let_binds.push((next_fr_sym, fr_ins));
    let done_rec = mk_val(ctx);
    (next_t_sym, next_fr_sym, done_rec)
}

/// Classifies whether a Form 1/3 loop's `bare_eid` evaluates once post-`Theta`
/// (`PostTheta`), per-step with state-only zero/break fallback (`PerStepStateOnly`),
/// or per-step with step-local/step-var semantics (`PerStepInStep`).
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
        return BareEvalSite::PerStepInStep;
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
    let mut uses_unprimed_gen = false;
    while !uses_step && let Some((sub_root, loop_d, fn_d)) = work.pop() {
        walk_expr_preorder(ast, sub_root, |eid| {
            if uses_step {
                return false;
            }
            if eid != sub_root && fn_roots.remove(&eid) {
                work.push((eid, loop_d, fn_d + 1));
                return false;
            }
            let (st, ug) = ctx.node_taints_split(eid, loop_d);
            uses_unprimed_gen |= ug;
            if st || block_taints_and_record_fns(ast, interner, eid, loop_d, fn_d, &mut fn_roots) {
                uses_step = true;
                return false;
            }
            defer_nested_scope(ast, eid, loop_d, fn_d, &mut work)
        });
    }
    if uses_step {
        BareEvalSite::PerStepInStep
    } else if uses_unprimed_gen {
        BareEvalSite::PerStepStateOnly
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
        Some(Expr::Loop { body, .. }) => work.push((*body, loop_d + 1, fn_d)),
        Some(Expr::For { gens, guard, body }) => {
            work.push((*body, loop_d + 1, fn_d));
            if let Some(g) = *guard {
                work.push((g, loop_d + 1, fn_d));
            }
            work.extend(gens.iter().rev().map(|g| (g.iter, loop_d, fn_d)));
        }
        Some(Expr::Lambda { params, body }) => {
            work.push((*body, loop_d, fn_d + 1));
            work.extend(
                params
                    .iter()
                    .rev()
                    .filter_map(|p| p.default.map(|d| (d, loop_d, fn_d + 1))),
            );
        }
        _ => return true,
    }
    false
}
