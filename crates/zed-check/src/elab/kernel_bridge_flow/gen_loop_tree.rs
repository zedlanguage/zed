//! Dependency-pruned conditional/block/match tree lowering for [`KernelLowerer`]
//! checkpoint `break` evaluation and conditional primed updates (`p' = ...`),
//! sharing [`TreeDepCache`] with `ZirLowerer` so inactive prefix bindings before
//! `break;` are skipped rather than eagerly evaluated.

use zed_hash::FastHashMap;
use zed_kernel::{Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Decl, Expr, ExprId, MatchArm, Stmt, StmtId};

use crate::elab::block_elab::destruct::{
    loop_bind_proj, project_kernel_loop_val, stmt_bind_parts, stmt_expr_part, wrap_ktree_bound,
};
use crate::elab::kernel_bridge::{KFuncInfo, KernelLowerer, def_sym};
use crate::elab::kernel_bridge_pat::{bind_kpat_syms, build_guarded_kmatch};
use crate::elab::lower_gen_branch::TreeMode;
use crate::elab::lower_gen_branch::deps::TreeDepCache;
use crate::elab::{ElabError, unwrap_annotated};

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
    let scrut_ty = ctx
        .typed
        .expr_type(scrutinee)
        .unwrap_or(ctx.typed.arena.any);
    let scrut_s = ctx.fresh_sym();
    let mut lowered: Vec<(&MatchArm, Option<TermId>, TermId)> = Vec::with_capacity(arms.len());
    for arm in arms {
        let mark = ctx.sym_undo.len();
        bind_kpat_syms(ctx, arm.pat);
        let guard_opt = match arm.guard {
            Some(geid) => Some(ctx.lower_expr_iter(geid)?),
            None => None,
        };
        let body_t = lower_ktree_expr(
            ctx,
            arm.body,
            mode,
            entry_val,
            break_levels,
            dep_cache,
            arm.span,
        )?;
        ctx.rollback_scope(mark);
        lowered.push((arm, guard_opt, body_t));
    }
    let body = build_guarded_kmatch(ctx, scrut_s, scrut_ty, lowered, entry_val)?;
    Ok(klet(scrut_s, scrut_t, body, span, ctx))
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_kernel::Value;
    use zed_num::Int;
    use zed_span::FileId;

    use crate::elab::kernel_bridge::lower_unit_to_kernel;
    use crate::{CheckConfig, check_module_source_with_config};

    fn eval_main(src: &str, cfg: CheckConfig) -> Result<Value, String> {
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source_with_config(FileId(0), src, &mut interner, cfg);
        assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
        assert!(r.errors.is_empty(), "resolve: {:?}", r.errors);
        assert!(!t.has_errors(), "type: {:?}", t.diags.as_slice());
        let oracle = lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner)
            .map_err(|e| format!("{e:?}"))?;
        let main_sym = interner.intern("main");
        oracle
            .eval_call(main_sym, &[], &mut interner)
            .map_err(|e| format!("{e:?}"))
    }

    #[test]
    fn loop_match_or_pattern_binders_and_r2_patterns_preserve_kernel_bindings() {
        let dot_src = r#"
type Node = #leaf(int) | #arr(int) | #set(int) | #rng(int) | #stop(int);
run_items(xs: [Node]) -> int = loop i {
  initial .acc = 0;
  while i < xs.len;
  cur = xs[i] else #outOfBounds -> #leaf(0);
  match cur {
    (#arr(v) | #set(v) | #rng(v)) where v > 5 -> { acc' = acc + v * 2; },
    (#arr(v) | #set(v) | #rng(v)) -> { acc' = acc + v; },
    (#stop(k) | #leaf(k)) where k >= 50 -> { break; },
    #stop(k) -> { acc' = acc + k; },
    #leaf(x) -> { acc' = acc + x; },
  };
}.acc;
run_r2(rs: [{ tag: #a, x: int } | { tag: #b, x: int }], ns: [int | #skip]) -> int {
  dflt = { .tag = #a; .x = 0; };
  res = loop i {
    initial .sr = 0;
    initial .sn = 0;
    while i < rs.len;
    r = rs[i] else #outOfBounds -> dflt;
    match r { ({ tag: #a, x: } | { tag: #b, x: }) -> { sr' = sr + x; } };
    n = ns[i] else #outOfBounds -> #skip;
    match n { (0..=3) -> { sn' = sn + 100; }, (k is int) -> { sn' = sn + k; }, #skip -> { sn' = sn + 1; } };
  };
  res.sr + res.sn
}
main() -> int = run_items([#arr(2), #set(10), #rng(3), #leaf(4), #stop(5), #stop(50), #arr(999)])
  + run_r2([{ tag: #a, x: 7 }, { tag: #b, x: 8 }, { tag: #a, x: 9 }], [2, 11, #skip]);
"#;
        assert_eq!(
            eval_main(dot_src, CheckConfig::DOT_ASSIGN),
            Ok(Value::Int(Int::from(170)))
        );
        let legacy_src = r#"
main() -> int = loop i {
  initial acc = 0;
  while i < 3;
  local cur: (#a(int) | #b(int) | #c) = if i == 0 { #a(10) } else if i == 1 { #b(20) } else { #c };
  match cur { (#a(v) | #b(v)) -> { acc' = acc + v; }, #c -> { acc' = acc + 1; } };
}.acc;
"#;
        assert_eq!(
            eval_main(legacy_src, CheckConfig::UNIFORM_BLOCKS),
            Ok(Value::Int(Int::from(31)))
        );
    }
}
