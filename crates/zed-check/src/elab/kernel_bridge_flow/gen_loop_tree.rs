//! Dependency-pruned conditional/block/match tree lowering for [`KernelLowerer`]
//! checkpoint `break` evaluation and conditional primed updates (`p' = ...`),
//! sharing [`TreeDepCache`] with `ZirLowerer` so inactive prefix bindings before
//! `break;` are skipped rather than eagerly evaluated.

use zed_hash::FastHashMap;
use zed_kernel::{MatchArm as KMatchArm, Pattern as KPattern, Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Decl, Expr, ExprId, MatchArm, Pat, PatId, Stmt, StmtId};

use crate::elab::block_elab::destruct::{
    loop_bind_proj, project_kernel_loop_val, stmt_bind_parts, stmt_expr_part, wrap_ktree_bound,
};
use crate::elab::kernel_bridge::{KFuncInfo, KernelLowerer, def_sym};
use crate::elab::lower_gen_branch::TreeMode;
use crate::elab::lower_gen_branch::deps::TreeDepCache;
use crate::elab::{ElabError, unwrap_annotated};
use crate::lit::parse_int_lexeme;

use super::gen_loop::{klet, kvar};

pub(crate) fn lower_ktree_expr(
    ctx: &mut KernelLowerer<'_>,
    mut eid: ExprId,
    mode: &TreeMode,
    entry_val: TermId,
    break_levels: &FastHashMap<StmtId, u32>,
    dep_cache: &mut TreeDepCache,
    span: Span,
) -> Result<TermId, ElabError> {
    while let Some(Expr::Annotated { expr, .. }) = ctx.ast.expr(eid) {
        eid = *expr;
    }
    if !dep_cache.is_active(ctx.ast, ctx.interner, mode, break_levels, eid) {
        return Ok(entry_val);
    }
    let espan = ctx.ast.expr_span(eid).unwrap_or(span);
    match ctx.ast.expr(eid).cloned() {
        Some(Expr::Block { stmts, tail }) => lower_ktree_block(
            ctx,
            eid,
            &stmts,
            tail,
            mode,
            entry_val,
            break_levels,
            dep_cache,
            espan,
        ),
        Some(Expr::If {
            cond,
            then_branch,
            else_branch,
        }) => {
            let cond_t = ctx.lower_expr_iter(cond)?;
            let then_t = lower_ktree_expr(
                ctx,
                then_branch,
                mode,
                entry_val,
                break_levels,
                dep_cache,
                espan,
            )?;
            let else_t = match else_branch {
                Some(eb) => {
                    lower_ktree_expr(ctx, eb, mode, entry_val, break_levels, dep_cache, espan)?
                }
                None => entry_val,
            };
            Ok(ctx.arena.alloc_spanned(
                Term::If {
                    cond: cond_t,
                    then_br: then_t,
                    else_br: else_t,
                },
                espan,
            ))
        }
        Some(Expr::Match { scrutinee, arms }) => lower_ktree_match(
            ctx,
            scrutinee,
            &arms,
            mode,
            entry_val,
            break_levels,
            dep_cache,
            espan,
        ),
        _ => Ok(entry_val),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "block tree lowering threads dependency plan, entry value, break level map, and memo cache"
)]
fn lower_ktree_block(
    ctx: &mut KernelLowerer<'_>,
    block_eid: ExprId,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    mode: &TreeMode,
    entry_val: TermId,
    break_levels: &FastHashMap<StmtId, u32>,
    dep_cache: &mut TreeDepCache,
    span: Span,
) -> Result<TermId, ElabError> {
    let bplan = dep_cache.block_plan(ctx.ast, ctx.interner, mode, break_levels, block_eid);
    let mark = ctx.sym_undo.len();
    let cur_sym = ctx.fresh_sym();
    let mut ops: Vec<BlockOp> = Vec::new();
    let mut terminated = false;
    for (idx, &sid) in stmts.iter().enumerate() {
        if !bplan.needed_stmt.get(idx).copied().unwrap_or(false) {
            continue;
        }
        let has_suffix = bplan.suffix_active.get(idx).copied().unwrap_or(false);
        let bneed = bplan.bind_needed.get(idx).copied().unwrap_or(false);
        let ract = bplan.rhs_active.get(idx).copied().unwrap_or(false);
        if step_ktree_block_stmt(
            ctx,
            sid,
            (has_suffix, bneed, ract),
            mode,
            cur_sym,
            break_levels,
            dep_cache,
            span,
            &mut ops,
        )? {
            terminated = true;
            break;
        }
    }
    let mut body = if !terminated
        && bplan.tail_active
        && let Some(teid) = tail
    {
        let cur_v = kvar(cur_sym, span, ctx);
        lower_ktree_expr(ctx, teid, mode, cur_v, break_levels, dep_cache, span)?
    } else {
        kvar(cur_sym, span, ctx)
    };
    body = fold_ktree_block_ops(ctx, cur_sym, ops, body);
    ctx.rollback_scope(mark);
    Ok(klet(cur_sym, entry_val, body, span, ctx))
}

#[expect(
    clippy::too_many_arguments,
    reason = "single block-statement lowering dispatches break, primed update, local bind, and nested expression"
)]
fn step_ktree_block_stmt(
    ctx: &mut KernelLowerer<'_>,
    sid: StmtId,
    flags: (bool, bool, bool),
    mode: &TreeMode,
    cur_sym: zed_intern::SymId,
    break_levels: &FastHashMap<StmtId, u32>,
    dep_cache: &mut TreeDepCache,
    span: Span,
    ops: &mut Vec<BlockOp>,
) -> Result<bool, ElabError> {
    let sspan = ctx.ast.stmt_span(sid).unwrap_or(span);
    if matches!(ctx.ast.stmt(sid), Some(Stmt::Break)) {
        let t_lit = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(true)), sspan);
        ops.push(BlockOp::UpdateCur(t_lit, sspan));
        return Ok(true);
    }
    if let Some(parts) = stmt_bind_parts(ctx.ast, sid) {
        step_ktree_bind_stmt(
            ctx,
            parts,
            flags,
            mode,
            cur_sym,
            break_levels,
            dep_cache,
            ops,
        )?;
        return Ok(false);
    }
    if let Some(sub_eid) = stmt_expr_part(ctx.ast, sid) {
        let cur_v = kvar(cur_sym, sspan, ctx);
        let sub_t = lower_ktree_expr(ctx, sub_eid, mode, cur_v, break_levels, dep_cache, sspan)?;
        if matches!(mode, TreeMode::Break { .. }) && flags.0 {
            ops.push(BlockOp::ShortCircuitBreak(sub_t, sspan));
        } else {
            ops.push(BlockOp::UpdateCur(sub_t, sspan));
        }
        return Ok(false);
    }
    if let Some(Stmt::Decl(raw_did)) = ctx.ast.stmt(sid) {
        let did = unwrap_annotated(ctx.ast, *raw_did);
        if let (
            Some(Decl::Function {
                name, params, body, ..
            }),
            Some(def_id),
        ) = (ctx.ast.decl(did).cloned(), ctx.resolved.decl_def(did))
        {
            let (pmark, kparams) = enter_klocal_fn_scope(ctx, def_id, name, params, body, sspan);
            let bterm = ctx.lower_expr_iter(body)?;
            ops.push(finish_klocal_fn(
                ctx, def_id, name, pmark, kparams, bterm, sspan,
            ));
        }
    }
    Ok(false)
}

type KBindParts<'a> = (
    &'a [BindTarget],
    ExprId,
    Option<&'a zed_syntax::ast::DotBindMeta>,
    Span,
);

#[expect(
    clippy::too_many_arguments,
    reason = "handles primed loop update, local target binding, and nested RHS lowering"
)]
fn step_ktree_bind_stmt(
    ctx: &mut KernelLowerer<'_>,
    parts: KBindParts<'_>,
    (has_active_suffix, bind_needed, rhs_active): (bool, bool, bool),
    mode: &TreeMode,
    cur_sym: zed_intern::SymId,
    break_levels: &FastHashMap<StmtId, u32>,
    dep_cache: &mut TreeDepCache,
    ops: &mut Vec<BlockOp>,
) -> Result<(), ElabError> {
    let (targets, value, meta, bspan) = parts;
    let targets_vec = targets.to_vec();
    let primed_proj = if let TreeMode::Primed { primed_sym, .. } = mode {
        targets_vec
            .iter()
            .position(|t| matches!(t, BindTarget::Name(s) if *s == *primed_sym))
            .map(|pidx| loop_bind_proj(&targets_vec, meta, pidx))
    } else {
        None
    };
    if let Some(proj) = primed_proj {
        let vt = ctx.lower_expr_iter(value)?;
        if bind_needed {
            let bound = bind_local_targets(ctx, &targets_vec, bspan);
            ops.push(BlockOp::BindTargets(bound, vt, bspan));
        }
        let pv = project_kernel_loop_val(ctx, vt, proj, bspan);
        ops.push(BlockOp::UpdateCur(pv, bspan));
        return Ok(());
    }
    if bind_needed {
        let vt = ctx.lower_expr_iter(value)?;
        let bound = bind_local_targets(ctx, &targets_vec, bspan);
        ops.push(BlockOp::BindTargets(bound, vt, bspan));
    }
    if rhs_active {
        let cur_v = kvar(cur_sym, bspan, ctx);
        let sub_t = lower_ktree_expr(ctx, value, mode, cur_v, break_levels, dep_cache, bspan)?;
        if matches!(mode, TreeMode::Break { .. }) && has_active_suffix {
            ops.push(BlockOp::ShortCircuitBreak(sub_t, bspan));
        } else {
            ops.push(BlockOp::UpdateCur(sub_t, bspan));
        }
    }
    Ok(())
}

fn enter_klocal_fn_scope(
    ctx: &mut KernelLowerer<'_>,
    def_id: zed_resolve::DefId,
    name: zed_intern::SymId,
    params: Vec<zed_syntax::ast::Param>,
    body: ExprId,
    sspan: Span,
) -> (usize, Vec<zed_intern::SymId>) {
    let pmark = ctx.sym_undo.len();
    let mut kparams = Vec::with_capacity(params.len());
    for p in &params {
        let ps = ctx.binder_or_fresh(p.name, p.span);
        ctx.bind_scope(p.name, ps);
        kparams.push(ps);
    }
    ctx.func_infos.insert(
        def_id,
        KFuncInfo {
            name,
            params,
            is_method: false,
            body,
            span: sspan,
        },
    );
    (pmark, kparams)
}

fn finish_klocal_fn(
    ctx: &mut KernelLowerer<'_>,
    def_id: zed_resolve::DefId,
    name: zed_intern::SymId,
    pmark: usize,
    kparams: Vec<zed_intern::SymId>,
    bterm: TermId,
    sspan: Span,
) -> BlockOp {
    ctx.rollback_scope(pmark);
    let lam = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: kparams,
            body: bterm,
        },
        sspan,
    );
    let fn_sym = def_sym(def_id);
    ctx.bind_scope(name, fn_sym);
    BlockOp::BindTargets(vec![Some(fn_sym)], lam, sspan)
}

fn fold_ktree_block_ops(
    ctx: &mut KernelLowerer<'_>,
    cur_sym: zed_intern::SymId,
    ops: Vec<BlockOp>,
    mut body: TermId,
) -> TermId {
    for op in ops.into_iter().rev() {
        body = match op {
            BlockOp::UpdateCur(vt, ospan) => klet(cur_sym, vt, body, ospan, ctx),
            BlockOp::ShortCircuitBreak(bt, ospan) => {
                let bs = ctx.fresh_sym();
                let t_lit = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(true)), ospan);
                let bv = kvar(bs, ospan, ctx);
                let br = ctx.arena.alloc_spanned(
                    Term::If {
                        cond: bv,
                        then_br: t_lit,
                        else_br: body,
                    },
                    ospan,
                );
                klet(bs, bt, br, ospan, ctx)
            }
            BlockOp::BindTargets(bound, vt, ospan) => {
                wrap_ktree_bound(ctx, &bound, vt, body, ospan)
            }
        };
    }
    body
}

enum BlockOp {
    UpdateCur(TermId, Span),
    ShortCircuitBreak(TermId, Span),
    BindTargets(Vec<Option<zed_intern::SymId>>, TermId, Span),
}

fn bind_local_targets(
    ctx: &mut KernelLowerer<'_>,
    targets: &[BindTarget],
    span: Span,
) -> Vec<Option<zed_intern::SymId>> {
    targets
        .iter()
        .map(|t| {
            if let BindTarget::Name(sym) = *t {
                let synth = ctx.binder_or_fresh(sym, span);
                ctx.bind_scope(sym, synth);
                Some(synth)
            } else {
                None
            }
        })
        .collect()
}

#[expect(
    clippy::too_many_arguments,
    reason = "match tree lowering translates arms and optional guards in reverse decision order"
)]
fn lower_ktree_match(
    ctx: &mut KernelLowerer<'_>,
    scrutinee: ExprId,
    arms: &[MatchArm],
    mode: &TreeMode,
    entry_val: TermId,
    break_levels: &FastHashMap<StmtId, u32>,
    dep_cache: &mut TreeDepCache,
    span: Span,
) -> Result<TermId, ElabError> {
    let scrut_t = ctx.lower_expr_iter(scrutinee)?;
    let scrut_s = ctx.fresh_sym();
    let mut fallback = entry_val;
    for arm in arms.iter().rev() {
        let mark = ctx.sym_undo.len();
        let kpat = lower_ktree_pat(ctx, arm.pat);
        let body_t = lower_ktree_expr(
            ctx,
            arm.body,
            mode,
            entry_val,
            break_levels,
            dep_cache,
            arm.span,
        )?;
        let arm_res = if let Some(geid) = arm.guard {
            let gt = ctx.lower_expr_iter(geid)?;
            ctx.arena.alloc_spanned(
                Term::If {
                    cond: gt,
                    then_br: body_t,
                    else_br: fallback,
                },
                arm.span,
            )
        } else {
            body_t
        };
        ctx.rollback_scope(mark);
        let sv = kvar(scrut_s, arm.span, ctx);
        fallback = ctx.arena.alloc_spanned(
            Term::Match {
                scrutinee: sv,
                arms: vec![
                    KMatchArm {
                        pattern: kpat,
                        body: arm_res,
                    },
                    KMatchArm {
                        pattern: KPattern::Wildcard,
                        body: fallback,
                    },
                ],
            },
            arm.span,
        );
    }
    Ok(klet(scrut_s, scrut_t, fallback, span, ctx))
}

fn lower_ktree_pat(ctx: &mut KernelLowerer<'_>, pid: PatId) -> KPattern {
    let pspan = ctx.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
    match ctx.ast.pat(pid).cloned() {
        Some(Pat::Wild) => KPattern::Wildcard,
        Some(Pat::Name(sym)) => {
            let synth = match ctx.resolved.pat_resolution(pid) {
                Some(zed_resolve::Resolution::Single(d)) => def_sym(*d),
                _ => ctx.binder_or_fresh(sym, pspan),
            };
            ctx.bind_scope(sym, synth);
            KPattern::Bind(synth)
        }
        Some(Pat::Bool(b)) => KPattern::Lit(Value::Bool(b)),
        Some(Pat::Int { neg, text }) => {
            let raw = ctx.interner.resolve(text).unwrap_or("0");
            parse_int_lexeme(raw, neg).map_or(KPattern::Wildcard, |n| KPattern::Lit(Value::Int(n)))
        }
        Some(Pat::Atom {
            name, positional, ..
        }) => {
            let sub: Vec<KPattern> = positional
                .into_iter()
                .map(|a| lower_ktree_pat(ctx, a))
                .collect();
            let payload = if sub.len() > 1 {
                vec![KPattern::Tuple(sub)]
            } else {
                sub
            };
            KPattern::Atom { name, payload }
        }
        Some(Pat::Tuple(items)) => {
            KPattern::Tuple(items.into_iter().map(|i| lower_ktree_pat(ctx, i)).collect())
        }
        _ => KPattern::Wildcard,
    }
}
