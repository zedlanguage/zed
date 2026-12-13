//! Generation-loop, conditional-tree, and `for`-wave wiring helpers backing
//! `Expr::MutMethodCall` lowering in both `ZirLowerer` and `KernelLowerer`.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, extract_mut_root_var};
use zed_zir::{EdgeFact, PrimOp, ValueId};

use super::{ZirMutMode, enter_zir_mut_method};
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer};
use crate::elab::lower_gen::GenLowerFrame;
use crate::elab::lower_gen_body::{LoopAdvance, LoopLowerState, LoopStage};
use crate::elab::lower_gen_branch::{GenTreeState, TreeFrame, TreeMode, TreeStep};
use crate::elab::lower_gen_for::{ForLowerState, ForStage};
use crate::elab::lower_gen_parse::{ParsedLoopBody, PrimedUpdateKind, PrimedUpdateStmt};
use crate::elab::lower_gen_tree::commit_primed_val;
use crate::gen_check::GenLoopPlan;

/// Packaged arguments for launching an injective `for`-wave mutation from a `loop`.
pub(crate) struct MutForWaveSpec {
    pub(crate) for_eid: ExprId,
    pub(crate) call_eid: ExprId,
    pub(crate) gv_sym: SymId,
    pub(crate) gv_def: Option<DefId>,
    pub(crate) init_val: ValueId,
    pub(crate) gv_fact: EdgeFact,
}

/// One primed-update target tracked by [`TreeMode::Primed`].
#[derive(Clone, Debug)]
pub(crate) struct PrimedTreeTarget {
    pub(crate) base_sym: SymId,
    pub(crate) primed_sym: Option<SymId>,
    pub(crate) fact: EdgeFact,
}

/// Resolves the interned primed symbol (`"{base}'"`) for a base generation
/// variable name if it exists in `interner`.
#[must_use]
pub(crate) fn lookup_primed_sym(interner: &Interner, base_sym: SymId) -> Option<SymId> {
    let base = interner.resolve(base_sym)?;
    let mut primed = String::with_capacity(base.len() + 1);
    primed.push_str(base);
    primed.push('\'');
    interner.get(&primed)
}

/// Peels outer `Expr::Annotated` wrappers from `eid`.
#[must_use]
pub(crate) fn peel_annot_expr(ast: &AstArena, mut eid: ExprId) -> ExprId {
    while let Some(Expr::Annotated { expr, .. }) = ast.expr(eid) {
        eid = *expr;
    }
    eid
}

/// Returns the matching target slot in `mode` if `eid` is an `Expr::MutMethodCall`
/// rooted at one of the `TreeMode::Primed` targets.
#[must_use]
pub(crate) fn mut_call_target_slot(ast: &AstArena, mode: &TreeMode, eid: ExprId) -> Option<usize> {
    let TreeMode::Primed { targets } = mode else {
        return None;
    };
    let clean = peel_annot_expr(ast, eid);
    let Some(Expr::MutMethodCall { receiver, .. }) = ast.expr(clean) else {
        return None;
    };
    let root = extract_mut_root_var(ast, *receiver)?;
    targets.iter().position(|t| t.base_sym == root)
}

/// Returns `true` if `upd` is a `PrimedUpdateKind::MutCall` whose `call_eid`
/// is ALSO the RHS of any step-local binding in `st.parsed.step_local_stmts`.
#[must_use]
pub(crate) fn mut_call_used_by_step_local(st: &LoopLowerState, call_eid: ExprId) -> bool {
    st.parsed.step_local_stmts.iter().any(|s| {
        matches!(
            s.kind,
            crate::elab::lower_gen_parse::StepLocalKind::Bind { value, .. } if value == call_eid
        )
    })
}

/// Finishes `LoopStage::AfterMutCall` (or `AfterMutFor`) in `ZirLowerer`.
pub(crate) fn finish_zir_loop_mut_update(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    upd_idx: usize,
    cache_ret: bool,
    is_for_wave: bool,
    vals: &mut Vec<ValueId>,
) -> LoopAdvance {
    let raw = vals.pop().unwrap_or(ValueId(0));
    let new_root = if is_for_wave {
        let fact = st
            .parsed
            .primed_updates
            .get(upd_idx)
            .and_then(|u| st.gen_facts.get(u.gv_idx))
            .cloned()
            .unwrap_or_else(EdgeFact::unknown);
        ctx.emit_prim(ctx.cur_region, PrimOp::TupleGet(0), &[raw], fact, st.span)
    } else {
        raw
    };
    if cache_ret {
        let ret_val = vals.pop().unwrap_or(new_root);
        if let Some(upd) = st.parsed.primed_updates.get(upd_idx)
            && let PrimedUpdateKind::MutCall { call_eid } = upd.kind
        {
            st.shared_rhs_cache.insert((st.cur_reg, call_eid), ret_val);
        }
    }
    if let Some(upd) = st.parsed.primed_updates.get(upd_idx) {
        commit_primed_val(ctx, st, upd.gv_idx, upd.primed_sym, upd.span, new_root);
    }
    st.stage = LoopStage::NextItem;
    LoopAdvance::Continue
}

/// Starts ZIR lowering for a `PrimedUpdateKind::MutCall` or `MutFor` loop item.
pub(crate) fn try_step_zir_mut_primed(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    upd_idx: usize,
) -> Option<LoopAdvance> {
    let upd = st.parsed.primed_updates.get(upd_idx)?;
    let (gv_idx, gv_sym, kind) = (upd.gv_idx, upd.base_sym, upd.kind);
    match kind {
        PrimedUpdateKind::MutCall { call_eid } => {
            let cache_ret = mut_call_used_by_step_local(st, call_eid);
            let mode = if cache_ret {
                ZirMutMode::UpdateAndRet
            } else {
                ZirMutMode::UpdateOnly
            };
            st.stage = LoopStage::AfterMutCall {
                upd_idx,
                cache_ret,
                is_for_wave: false,
            };
            Some(LoopAdvance::MutMethod { call_eid, mode })
        }
        PrimedUpdateKind::MutFor { for_eid, call_eid } => {
            let init_val = st.next_gen_vals.get(gv_idx).copied().unwrap_or(ValueId(0));
            let gv_fact = st
                .gen_facts
                .get(gv_idx)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            let fallback = ctx.scope_syms.get(&gv_sym).copied();
            let gv_def = st
                .parsed
                .init_span_by_gv
                .get(gv_idx)
                .copied()
                .flatten()
                .and_then(|isp| ctx.binder_defs.get(&(gv_sym, isp)).copied())
                .or(fallback);
            st.stage = LoopStage::AfterMutCall {
                upd_idx,
                cache_ret: false,
                is_for_wave: true,
            };
            Some(LoopAdvance::MutForWave(Box::new(MutForWaveSpec {
                for_eid,
                call_eid,
                gv_sym,
                gv_def,
                init_val,
                gv_fact,
            })))
        }
        _ => None,
    }
}

/// Suspends `advance_loop_theta` to run `enter_zir_mut_method`.
pub(crate) fn launch_zir_loop_mut_method(
    ctx: &mut ZirLowerer<'_>,
    st: LoopLowerState,
    call_eid: ExprId,
    mode: ZirMutMode,
    work: &mut Vec<LowerStep>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    let resume_at = work.len();
    gen_frames.push(GenLowerFrame {
        resume_at,
        kind: crate::elab::lower_gen::GenFrameKind::AdvanceLoopTheta(Box::new(st)),
    });
    if let Err(e) = enter_zir_mut_method(ctx, call_eid, mode, work) {
        ctx.first_err.get_or_insert(e);
    }
}

/// Launches a `MutForWave` inside `advance_loop_theta`.
pub(crate) fn launch_zir_mut_for_wave(
    ctx: &mut ZirLowerer<'_>,
    st: LoopLowerState,
    spec: MutForWaveSpec,
    work: &mut Vec<LowerStep>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    let Some(Expr::For { gens, guard, body }) = ctx.ast.expr(spec.for_eid).cloned() else {
        return;
    };
    let span = ctx.ast.expr_span(spec.for_eid).unwrap_or(st.span);
    let resume_at = work.len();
    gen_frames.push(GenLowerFrame {
        resume_at,
        kind: crate::elab::lower_gen::GenFrameKind::AdvanceLoopTheta(Box::new(st)),
    });
    enter_for_zir_with_wave(
        ctx,
        gens,
        guard,
        body,
        Some(spec.init_val),
        Some((spec.gv_sym, spec.gv_def, spec.call_eid)),
        spec.gv_fact,
        span,
        work,
        gen_frames,
    );
}

/// Suspends `advance_for_theta` to run one `for`-wave `MutMethodCall` update.
pub(crate) fn launch_zir_for_mut_update(
    ctx: &mut ZirLowerer<'_>,
    st: ForLowerState,
    call_eid: ExprId,
    work: &mut Vec<LowerStep>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    let resume_at = work.len();
    gen_frames.push(GenLowerFrame {
        resume_at,
        kind: crate::elab::lower_gen::GenFrameKind::AdvanceFor(Box::new(st)),
    });
    if let Err(e) = enter_zir_mut_method(ctx, call_eid, ZirMutMode::UpdateOnly, work) {
        ctx.first_err.get_or_insert(e);
    }
}

/// Records top-level or nested `Expr::MutMethodCall` and top-level `for`-wave
/// mutations while scanning a `loop` body in `parse_loop_body_ast`.
#[expect(
    clippy::too_many_arguments,
    reason = "loop-body scanner helper inspects ast, interner, plan, gen-var map, root/cur exprs, seen set, and output"
)]
pub(crate) fn try_record_mut_or_for_update(
    ast: &AstArena,
    interner: &Interner,
    plan: &GenLoopPlan,
    gv_idx_map: &FastHashMap<SymId, usize>,
    root: ExprId,
    clean_root: ExprId,
    cur: ExprId,
    gvs_seen: &mut FastHashSet<usize>,
    out: &mut ParsedLoopBody,
) -> bool {
    match ast.expr(cur) {
        Some(Expr::MutMethodCall { receiver, .. }) => {
            if let Some(base_sym) = extract_mut_root_var(ast, *receiver)
                && let Some(&gv_idx) = gv_idx_map.get(&base_sym)
                && gvs_seen.insert(gv_idx)
            {
                let kind = if cur == clean_root {
                    PrimedUpdateKind::MutCall { call_eid: cur }
                } else {
                    PrimedUpdateKind::CondTree(root)
                };
                out.primed_updates.push(PrimedUpdateStmt {
                    gv_idx,
                    base_sym,
                    primed_sym: lookup_primed_sym(interner, base_sym),
                    kind,
                    span: ast.expr_span(cur).unwrap_or_else(Span::synthetic),
                });
            }
            true
        }
        Some(Expr::For { .. }) if cur == clean_root => {
            if let Some((gv_idx, call_eid)) = detect_for_mut_wave(ast, gv_idx_map, cur)
                && gvs_seen.insert(gv_idx)
            {
                let base_sym = plan.gen_vars[gv_idx].name;
                out.primed_updates.push(PrimedUpdateStmt {
                    gv_idx,
                    base_sym,
                    primed_sym: lookup_primed_sym(interner, base_sym),
                    kind: PrimedUpdateKind::MutFor {
                        for_eid: cur,
                        call_eid,
                    },
                    span: ast.expr_span(cur).unwrap_or_else(Span::synthetic),
                });
            }
            true
        }
        _ => false,
    }
}

/// Enters an `Expr::MutMethodCall` node inside `GenTreeState`.
pub(crate) fn enter_mut_tree_node(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    eid: ExprId,
) -> Option<TreeStep> {
    if let Some(slot) = mut_call_target_slot(ctx.ast, &st.mode, eid) {
        st.frames.push(TreeFrame::MutSlot(slot));
        Some(TreeStep::EvalMutUpdate {
            call_eid: peel_annot_expr(ctx.ast, eid),
            mode: ZirMutMode::UpdateOnly,
        })
    } else {
        st.cur_vals = st.default_vals(ctx, ctx.cur_region, &st.cur_vals);
        None
    }
}

/// Binds the carried `mut_wave` generation variable to `st.cur_params[3]` inside a `for` body.
pub(crate) fn bind_zir_for_mut_wave_var(ctx: &mut ZirLowerer<'_>, st: &ForLowerState) {
    if let Some((gv_sym, gv_def, _)) = st.mut_wave {
        let fallback = ctx.scope_syms.get(&gv_sym).copied();
        let def_id = gv_def.or(fallback).unwrap_or(DefId(u32::MAX));
        if def_id.0 != u32::MAX {
            ctx.bind_local(def_id, Some(gv_sym), st.cur_params[3]);
        }
    }
}

/// Schedules `ForLowerState` with optional `inherited_acc` and `mut_wave`.
#[expect(
    clippy::too_many_arguments,
    reason = "for-loop lowering entry takes generators, optional where guard, body, inherited acc, optional mut wave, fact, span, and worklists"
)]
pub(crate) fn enter_for_zir_with_wave(
    ctx: &mut ZirLowerer<'_>,
    gens: Vec<zed_syntax::ast::ForGen>,
    guard: Option<ExprId>,
    body: ExprId,
    inherited_acc: Option<ValueId>,
    mut_wave: Option<(SymId, Option<DefId>, ExprId)>,
    out_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    let (iter_expr, mut st) = crate::elab::lower_gen::for_theta::init_for_lower_state(
        ctx,
        gens,
        guard,
        body,
        inherited_acc,
        out_fact,
        span,
    );
    st.mut_wave = mut_wave;
    let resume_at = work.len();
    gen_frames.push(GenLowerFrame {
        resume_at,
        kind: crate::elab::lower_gen::GenFrameKind::AdvanceFor(Box::new(st)),
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(iter_expr));
}

/// Suspends `advance_for_theta` to evaluate `exprs` in source order.
pub(crate) fn schedule_zir_for_exprs(
    ctx: &mut ZirLowerer<'_>,
    st: ForLowerState,
    exprs: &[ExprId],
    work: &mut Vec<LowerStep>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    let resume_at = work.len();
    gen_frames.push(GenLowerFrame {
        resume_at,
        kind: crate::elab::lower_gen::GenFrameKind::AdvanceFor(Box::new(st)),
    });
    for &e in exprs.iter().rev() {
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(e));
    }
}

/// Checks if a `for`-body statement is the active `mut_wave` `Expr::MutMethodCall`.
pub(crate) fn match_zir_for_mut_wave_stmt(
    ctx: &ZirLowerer<'_>,
    st: &mut ForLowerState,
    sid: zed_syntax::ast::StmtId,
) -> Option<ExprId> {
    let (_, _, call_eid) = st.mut_wave?;
    let e = crate::elab::block_elab::destruct::stmt_expr_part(ctx.ast, sid)?;
    if peel_annot_expr(ctx.ast, e) == call_eid {
        st.stage = ForStage::SaveMutWaveVal;
        return Some(call_eid);
    }
    None
}

fn detect_for_mut_wave(
    ast: &AstArena,
    gv_idx_map: &FastHashMap<SymId, usize>,
    for_eid: ExprId,
) -> Option<(usize, ExprId)> {
    let Some(Expr::For { body, .. }) = ast.expr(for_eid) else {
        return None;
    };
    let call_eid = extract_single_for_mut_call(ast, *body)?;
    let Some(Expr::MutMethodCall { receiver, .. }) = ast.expr(call_eid) else {
        return None;
    };
    let root = extract_mut_root_var(ast, *receiver)?;
    let &gv_idx = gv_idx_map.get(&root)?;
    Some((gv_idx, call_eid))
}

fn extract_single_for_mut_call(ast: &AstArena, body: ExprId) -> Option<ExprId> {
    let clean = peel_annot_expr(ast, body);
    if matches!(ast.expr(clean), Some(Expr::MutMethodCall { .. })) {
        return Some(clean);
    }
    let Some(Expr::Block { stmts, tail }) = ast.expr(clean) else {
        return None;
    };
    let mut found = None;
    let mut consider = |e: ExprId| -> bool {
        let c = peel_annot_expr(ast, e);
        if matches!(ast.expr(c), Some(Expr::MutMethodCall { .. })) {
            if found.is_some() {
                return false;
            }
            found = Some(c);
        }
        true
    };
    for &sid in stmts {
        if matches!(
            ast.stmt(sid),
            Some(zed_syntax::ast::Stmt::While(_) | zed_syntax::ast::Stmt::Until(_))
        ) {
            continue;
        }
        if let Some(e) = crate::elab::block_elab::destruct::stmt_expr_part(ast, sid)
            && !consider(e)
        {
            return None;
        }
    }
    if let Some(t) = *tail
        && !consider(t)
    {
        return None;
    }
    found
}
