//! Strictly iterative, tail-recursive Z-combinator [`zed_kernel`] elaboration
//! for `Expr::For` loops driven by [`KGenFrameKind::AdvanceFor`] on
//! `ctx.gen_state.frames` (zero Rust call-stack recursion, zero nested
//! `lower_expr_iter` re-entry).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{ExprId, ForGen, Stmt, StmtId};

pub(crate) use super::kfor_ops::KForState;
use super::kfor_ops::{
    KForInnerFold, KForStage, bind_kfor_elem, build_kfor_nested_step_body, finish_kfor_inner_step,
    prepare_kfor_iter_src,
};
use super::kfor_wrap::{
    KForItem, KForSegment, capture_kfor_bind, capture_kfor_decl_items, finalize_kfor_outer,
};
use super::zloop::split_for_body_uniform;
use crate::elab::ElabError;
use crate::elab::block_elab::emit_kernel_form2_record;
use crate::elab::block_plan::expr_has_loose_atoms;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_flow::gen_loop::{KGenFrame, KGenFrameKind, kprim, kvar};
use crate::elab::kernel_bridge_flow::gen_loop_tree::lower_ktree_expr;
use crate::elab::kernel_bridge_step::{KStep, drain_terms, pop_term};
use crate::elab::lower_gen_branch::TreeMode;
use crate::elab::lower_gen_branch::deps::TreeDepCache;
use crate::elab::lower_gen_for_ops::{ForBodyItem, classify_for_iter_fact};
use crate::elab::lower_local_decl::enter_kernel_local_decl;
use crate::elab::lower_ty::lower_type_to_edge_fact;

/// Schedules strictly iterative `zed-kernel` lowering for `Expr::For` onto the
/// shared `work` stack and `ctx.gen_state.frames`.
#[expect(
    clippy::too_many_arguments,
    reason = "for-entry scheduler takes ctx, generator clauses, guard, body, inherited acc, span, worklist, and values"
)]
pub(crate) fn enter_kfor(
    ctx: &mut KernelLowerer<'_>,
    gens: &[ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    inherited_acc: Option<SymId>,
    span: Span,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) {
    let Some((first, rest)) = gens.split_first() else {
        vals.push(ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span));
        return;
    };
    let raw_iter_ty = ctx
        .typed
        .expr_type(first.iter)
        .unwrap_or(ctx.typed.arena.any);
    let raw_iter_fact = lower_type_to_edge_fact(&ctx.typed.arena, raw_iter_ty);
    let (iter_kind, _, _, _, iter_can_atom) = classify_for_iter_fact(&raw_iter_fact);
    let st = KForState::new(
        first.clone(),
        rest.to_vec(),
        guard,
        body,
        inherited_acc,
        ctx.typed.blocks.is_empty_form(body),
        iter_kind,
        iter_can_atom,
        span,
    );
    push_kfor_eval(ctx, st, first.iter, work);
}

/// Advances a [`KForState`] frame until it either suspends waiting for a child
/// `KStep` evaluation on `work` or pushes its completed `TermId` onto `vals`.
pub(crate) fn advance_kfor(
    ctx: &mut KernelLowerer<'_>,
    initial: KForState,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let mut cur = Some(initial);
    while let Some(mut st) = cur.take() {
        cur = match st.stage {
            KForStage::AfterIter => handle_after_iter(ctx, st, work, vals),
            KForStage::AfterNestedGen => {
                handle_after_nested_gen(ctx, st, vals);
                None
            }
            KForStage::AfterWhere => {
                let g_term = pop_term(vals);
                if let Some(g_expr) = st.guard {
                    st.where_term = Some((g_expr, g_term));
                }
                schedule_first_while_or_body(ctx, st, work)
            }
            KForStage::AfterWhile => {
                let w_term = pop_term(vals);
                let w_expr = st.while_conds[st.guard_idx];
                st.while_terms.push((w_expr, w_term));
                st.guard_idx += 1;
                if let Some(&next_w) = st.while_conds.get(st.guard_idx) {
                    push_kfor_eval(ctx, st, next_w, work);
                    None
                } else {
                    Some(enter_kfor_body_scope(ctx, st))
                }
            }
            KForStage::BodyItems => step_kfor_body_items(ctx, st, work)?,
            KForStage::AfterBindStmt { .. }
            | KForStage::AfterDiscardStmt { .. }
            | KForStage::AfterDeclStmt { .. }
            | KForStage::AfterBodyTail
            | KForStage::AfterPostEffect { .. } => finish_kfor_body_eval(ctx, st, work, vals),
            KForStage::AfterUntil => {
                let u_term = pop_term(vals);
                let u_expr = st.until_conds[st.guard_idx];
                st.until_terms.push((u_expr, u_term));
                st.guard_idx += 1;
                if let Some(&next_u) = st.until_conds.get(st.guard_idx) {
                    push_kfor_eval(ctx, st, next_u, work);
                    None
                } else {
                    st.stage = KForStage::FinalizeStep;
                    Some(st)
                }
            }
            KForStage::FinalizeStep => {
                finalize_kfor_innermost(ctx, st, vals);
                None
            }
        };
    }
    Ok(())
}

fn handle_after_iter(
    ctx: &mut KernelLowerer<'_>,
    mut st: KForState,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Option<KForState> {
    st.raw_term = pop_term(vals);
    st.raw_sym = ctx.fresh_sym();
    let (src_sym, len_sym) =
        prepare_kfor_iter_src(ctx, st.raw_sym, st.iter_kind, st.span, &mut st.iter_lets);
    st.len_sym = len_sym;
    st.step_sym = ctx.fresh_sym();
    st.i_sym = ctx.fresh_sym();
    st.acc_sym = ctx.fresh_sym();
    st.outer_mark = ctx.sym_undo.len();
    st.outer_rmark = ctx.gen_state.rebind_undo.len();
    bind_kfor_elem(
        ctx,
        &st.gen_clause,
        st.iter_kind,
        src_sym,
        st.i_sym,
        st.span,
        &mut st.elem_lets,
    );
    if !st.remaining_gens.is_empty() {
        let rem = std::mem::take(&mut st.remaining_gens);
        let guard = st.guard;
        let body = st.body;
        let acc = st.acc_sym;
        let span = st.span;
        st.stage = KForStage::AfterNestedGen;
        let resume_at = work.len();
        ctx.gen_state.frames.push(KGenFrame {
            resume_at,
            kind: KGenFrameKind::AdvanceFor(Box::new(st)),
        });
        enter_kfor(ctx, &rem, guard, body, Some(acc), span, work, vals);
        return None;
    }
    let split = split_for_body_uniform(ctx.ast, ctx.resolved, ctx.typed, ctx.interner, st.body);
    st.while_conds = split.while_conds;
    st.body_items = split.body_items;
    st.post_items = split.post_items;
    st.until_conds = split.until_conds;
    st.body_tail = split.body_tail;
    st.post_effect = split.post_effect;
    if let Some(g) = st.guard {
        st.stage = KForStage::AfterWhere;
        push_kfor_eval(ctx, st, g, work);
        return None;
    }
    schedule_first_while_or_body(ctx, st, work)
}

fn schedule_first_while_or_body(
    ctx: &mut KernelLowerer<'_>,
    mut st: KForState,
    work: &mut Vec<KStep>,
) -> Option<KForState> {
    if let Some(&first_w) = st.while_conds.first() {
        st.guard_idx = 0;
        st.stage = KForStage::AfterWhile;
        push_kfor_eval(ctx, st, first_w, work);
        return None;
    }
    Some(enter_kfor_body_scope(ctx, st))
}

fn enter_kfor_body_scope(ctx: &mut KernelLowerer<'_>, mut st: KForState) -> KForState {
    st.body_mark = ctx.sym_undo.len();
    st.body_rmark = ctx.gen_state.rebind_undo.len();
    st.item_idx = 0;
    st.in_post_items = false;
    st.stage = KForStage::BodyItems;
    st
}

fn step_kfor_body_items(
    ctx: &mut KernelLowerer<'_>,
    mut st: KForState,
    work: &mut Vec<KStep>,
) -> Result<Option<KForState>, ElabError> {
    let items = if st.in_post_items {
        &st.post_items
    } else {
        &st.body_items
    };
    if let Some(&item) = items.get(st.item_idx) {
        st.item_idx += 1;
        return dispatch_kfor_body_item(ctx, st, item, work);
    }
    if !st.in_post_items
        && !st.is_empty_body
        && let Some(tail) = st.body_tail
    {
        st.stage = KForStage::AfterBodyTail;
        push_kfor_eval(ctx, st, tail, work);
        return Ok(None);
    }
    if let Some(eff) = st.post_effect.take() {
        let espan = ctx.ast.expr_span(eff).unwrap_or(st.span);
        let check_atom = expr_has_loose_atoms(ctx.typed, eff);
        st.stage = KForStage::AfterPostEffect {
            check_atom,
            span: espan,
        };
        push_kfor_eval(ctx, st, eff, work);
        return Ok(None);
    }
    Ok(start_kfor_acc_and_until(ctx, st, work))
}

fn dispatch_kfor_body_item(
    ctx: &mut KernelLowerer<'_>,
    mut st: KForState,
    item: ForBodyItem,
    work: &mut Vec<KStep>,
) -> Result<Option<KForState>, ElabError> {
    match item {
        ForBodyItem::BareBreak => {
            st.ended_with_bare_break = true;
            st.stage = KForStage::FinalizeStep;
            Ok(Some(st))
        }
        ForBodyItem::BreakExpr(root) => {
            let mode = TreeMode::Break { target_level: None };
            let init_false = ctx
                .arena
                .alloc_spanned(Term::Lit(Value::Bool(false)), st.span);
            let empty_lvls: FastHashMap<StmtId, u32> = FastHashMap::default();
            let mut cache = TreeDepCache::default();
            let brk_cond = lower_ktree_expr(
                ctx,
                root,
                &mode,
                init_false,
                &empty_lvls,
                &mut cache,
                st.span,
            )?;
            let items = std::mem::take(&mut st.cur_items);
            st.seg_stack.push(KForSegment {
                items,
                break_cond: Some(brk_cond),
            });
            Ok(Some(st))
        }
        ForBodyItem::Stmt(sid) => dispatch_kfor_stmt(ctx, st, sid, work),
    }
}

fn dispatch_kfor_stmt(
    ctx: &mut KernelLowerer<'_>,
    mut st: KForState,
    sid: StmtId,
    work: &mut Vec<KStep>,
) -> Result<Option<KForState>, ElabError> {
    let Some(stmt) = ctx.ast.stmt(sid).cloned() else {
        return Ok(Some(st));
    };
    let sspan = ctx.ast.stmt_span(sid).unwrap_or(st.span);
    match stmt {
        Stmt::Bind { targets, value, .. } => {
            st.stage = KForStage::AfterBindStmt {
                targets,
                value,
                span: sspan,
            };
            push_kfor_eval(ctx, st, value, work);
            Ok(None)
        }
        Stmt::Expr(e) | Stmt::Push { value: e, .. } => {
            let check_atom = matches!(stmt, Stmt::Expr(_)) && expr_has_loose_atoms(ctx.typed, e);
            st.stage = KForStage::AfterDiscardStmt {
                check_atom,
                span: sspan,
            };
            push_kfor_eval(ctx, st, e, work);
            Ok(None)
        }
        Stmt::Decl(raw_did) => {
            let mut decl_items = Vec::new();
            let mut decl_chunks = Vec::new();
            enter_kernel_local_decl(ctx, raw_did, sspan, &mut decl_items, &mut decl_chunks)?;
            if decl_chunks.is_empty() {
                return Ok(Some(st));
            }
            st.stage = KForStage::AfterDeclStmt { decl_items };
            let resume_at = work.len();
            ctx.gen_state.frames.push(KGenFrame {
                resume_at,
                kind: KGenFrameKind::AdvanceFor(Box::new(st)),
            });
            for chunk in decl_chunks.into_iter().rev() {
                work.extend(chunk);
            }
            Ok(None)
        }
        _ => Ok(Some(st)),
    }
}

fn finish_kfor_body_eval(
    ctx: &mut KernelLowerer<'_>,
    mut st: KForState,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Option<KForState> {
    let stage = std::mem::replace(&mut st.stage, KForStage::BodyItems);
    match stage {
        KForStage::AfterBindStmt {
            targets,
            value,
            span,
        } => {
            let val = pop_term(vals);
            st.cur_items
                .push(capture_kfor_bind(ctx, &targets, value, val, span));
            Some(st)
        }
        KForStage::AfterDiscardStmt { check_atom, span } => {
            let val = pop_term(vals);
            if check_atom {
                st.cur_items.push(KForItem::DiscardGuard { val, span });
            } else {
                let sym = ctx.fresh_sym();
                st.cur_items.push(KForItem::Let { sym, val });
            }
            Some(st)
        }
        KForStage::AfterDeclStmt { decl_items } => {
            let terms = drain_terms(vals, decl_items.len());
            capture_kfor_decl_items(ctx, decl_items, terms, &mut st.cur_items);
            Some(st)
        }
        KForStage::AfterBodyTail => {
            let tv = pop_term(vals);
            let sym = ctx.fresh_sym();
            st.cur_items.push(KForItem::Let { sym, val: tv });
            st.bare_val_sym = Some(sym);
            st.in_post_items = true;
            st.item_idx = 0;
            Some(st)
        }
        KForStage::AfterPostEffect { check_atom, span } => {
            let val = pop_term(vals);
            if check_atom {
                st.cur_items.push(KForItem::DiscardGuard { val, span });
            } else {
                let sym = ctx.fresh_sym();
                st.cur_items.push(KForItem::Let { sym, val });
            }
            start_kfor_acc_and_until(ctx, st, work)
        }
        _ => Some(st),
    }
}

fn start_kfor_acc_and_until(
    ctx: &mut KernelLowerer<'_>,
    mut st: KForState,
    work: &mut Vec<KStep>,
) -> Option<KForState> {
    let next_acc_term = if st.is_empty_body {
        kvar(st.acc_sym, st.span, ctx)
    } else {
        let iter_val = if let Some(s) = st.bare_val_sym {
            kvar(s, st.span, ctx)
        } else if let Some(rec) = emit_kernel_form2_record(ctx, st.body, st.span) {
            rec
        } else {
            ctx.arena.alloc_spanned(Term::Lit(Value::Unit), st.span)
        };
        let av = kvar(st.acc_sym, st.span, ctx);
        kprim(Prim::ArrayPush, vec![av, iter_val], st.span, ctx)
    };
    let next_acc_sym = ctx.fresh_sym();
    st.next_acc = Some((next_acc_sym, next_acc_term));
    if let Some(&first_u) = st.until_conds.first() {
        st.guard_idx = 0;
        st.stage = KForStage::AfterUntil;
        push_kfor_eval(ctx, st, first_u, work);
        return None;
    }
    st.stage = KForStage::FinalizeStep;
    Some(st)
}

fn handle_after_nested_gen(ctx: &mut KernelLowerer<'_>, st: KForState, vals: &mut Vec<TermId>) {
    let nested = pop_term(vals);
    let body_term = build_kfor_nested_step_body(ctx, nested, st.step_sym, st.i_sym, st.span);
    ctx.gen_state.rollback_rebinds(st.outer_rmark);
    ctx.rollback_scope(st.outer_mark);
    let out = finalize_kfor_outer(
        ctx,
        (
            st.raw_sym,
            st.raw_term,
            st.step_sym,
            st.i_sym,
            st.len_sym,
            st.acc_sym,
        ),
        (st.inherited_acc, st.is_empty_body, st.iter_can_atom),
        st.iter_lets,
        st.elem_lets,
        body_term,
        st.span,
    );
    vals.push(out);
}

fn finalize_kfor_innermost(ctx: &mut KernelLowerer<'_>, mut st: KForState, vals: &mut Vec<TermId>) {
    ctx.gen_state.rollback_rebinds(st.body_rmark);
    ctx.rollback_scope(st.body_mark);
    st.seg_stack.push(KForSegment {
        items: std::mem::take(&mut st.cur_items),
        break_cond: None,
    });
    ctx.gen_state.rollback_rebinds(st.outer_rmark);
    ctx.rollback_scope(st.outer_mark);
    let fold = KForInnerFold {
        step_sym: st.step_sym,
        i_sym: st.i_sym,
        acc_sym: st.acc_sym,
        ended_with_bare_break: st.ended_with_bare_break,
        next_acc: st.next_acc,
        until_terms: st.until_terms,
        while_terms: st.while_terms,
        where_term: st.where_term,
        seg_stack: st.seg_stack,
        span: st.span,
    };
    let out = finish_kfor_inner_step(
        ctx,
        fold,
        (
            st.raw_sym,
            st.raw_term,
            st.step_sym,
            st.i_sym,
            st.len_sym,
            st.acc_sym,
        ),
        (st.inherited_acc, st.is_empty_body, st.iter_can_atom),
        st.iter_lets,
        st.elem_lets,
    );
    vals.push(out);
}

fn push_kfor_eval(ctx: &mut KernelLowerer<'_>, st: KForState, expr: ExprId, work: &mut Vec<KStep>) {
    let resume_at = work.len();
    ctx.gen_state.frames.push(KGenFrame {
        resume_at,
        kind: KGenFrameKind::AdvanceFor(Box::new(st)),
    });
    work.push(KStep::PopNonTail);
    work.push(KStep::EnterExpr(expr));
    work.push(KStep::PushNonTail);
}
