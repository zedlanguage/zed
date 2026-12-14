//! Iterative RVSDG `Gamma` lowering for fallible discarded statements
//! (`_ = e;`, `a, _ = e;`, bare `e;`, and `prefix_discard`).
//!
//! When a discarded binding or statement may evaluate to a loose failure atom,
//! lowering checks each discarded slot with `PrimOp::IsAnyAtom` in left-to-right
//! order: if triggered, the block short-circuits and returns that atom;
//! otherwise, any named tuple slots are bound and the remaining block
//! statements and tail execute normally.

use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, ExprId};
use zed_zir::{EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::block_elab::{
    finish_zir_post_effect, plan_zir_block_with_norm, push_zir_block_ending,
    schedule_zir_block_finish,
};
use crate::elab::block_plan::{BlockStmtSlice, expr_has_loose_atoms, wild_tuple_atom_slots};
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_step::KBlockItem;
use crate::elab::kernel_bridge_with::wrap_atom_passthrough;
use crate::elab::lower_expr_call::bind_targets;
use crate::elab::lower_expr_step::{LowerStep, ScopeMark, ZirLowerer, pop_val};
use crate::elab::lower_local_decl::order::pre_register_zir_block_at_entry;

/// Plans and schedules a block's statements and ending (including guard-clause
/// `if`s and fallible discard guards) for [`ZirLowerer`].
pub(crate) fn enter_zir_block(
    ctx: &mut ZirLowerer<'_>,
    stmts: BlockStmtSlice,
    tail: Option<ExprId>,
    prefix_discard: Option<ExprId>,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let block_expr = stmts.block_expr;
    let (prefix_discard, plan, post_stmts, post_tail) =
        plan_zir_block_with_norm(ctx, stmts, tail, prefix_discard, span);
    let mark = ctx.mark_scope();
    ctx.active_blocks.push(block_expr);
    ctx.block_returns.push(None);
    schedule_zir_block_finish(
        ctx,
        block_expr,
        &plan.ending,
        post_stmts,
        post_tail,
        fact.clone(),
        mark,
        span,
        work,
    );
    push_zir_block_ending(ctx, plan.ending, fact, span, work);
    for &sid in plan.prefix_stmts.resolve(ctx.ast).iter().rev() {
        work.push(LowerStep::ExecStmt(sid));
    }
    pre_register_zir_block_at_entry(ctx, work)?;
    if let Some(pe) = prefix_discard {
        work.push(LowerStep::PopDiscard);
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(pe));
    }
    Ok(())
}

/// Worklist step frames owned by discard-guard ZIR lowering.
pub(crate) enum DiscardGuardStep {
    /// Runs after `value_expr` has been evaluated, opening nested `IsAnyAtom`
    /// `Gamma` guards and enqueueing the remaining block inside the innermost
    /// non-atom continuation branch.
    AfterValue {
        targets: Vec<BindTarget>,
        wild_tuple_slots: Option<Vec<usize>>,
        rest_stmts: BlockStmtSlice,
        tail: Option<ExprId>,
        block_fact: EdgeFact,
        stmt_span: Span,
        block_span: Span,
    },
    /// Pops the evaluated bare value, saves it as the fallback for `stmts`,
    /// and enters the trailing post-continuation in tail position.
    BeginPostSeq {
        stmts: BlockStmtSlice,
        tail: Option<ExprId>,
        fact: EdgeFact,
        span: Span,
    },
    /// Pops the saved bare-value entry and outer block scope once a
    /// post-continuation finishes.
    PopSavedPostVal { mark: ScopeMark },
    /// Finalizes a block after its trailing non-diverging `post_tail` effect,
    /// guarding loose atoms before returning the saved bare value or Form 2 record.
    FinishPostEffect {
        block_expr: ExprId,
        check_atom: bool,
        fact: EdgeFact,
        mark: ScopeMark,
        span: Span,
    },
    /// Seals the continuation branch and folds the nested `Gamma` nodes back
    /// into `parent`.
    Finish {
        parent: RegionId,
        innermost_rid: RegionId,
        pending_gammas: Vec<(RegionId, ValueId, RegionId, RegionId)>,
        mark: ScopeMark,
        block_fact: EdgeFact,
        span: Span,
    },
}

/// Dispatches a [`DiscardGuardStep`] inside [`crate::elab::lower_expr`].
pub(crate) fn run_discard_guard_step(
    ctx: &mut ZirLowerer<'_>,
    step: DiscardGuardStep,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match step {
        DiscardGuardStep::AfterValue {
            targets,
            wild_tuple_slots,
            rest_stmts,
            tail,
            block_fact,
            stmt_span,
            block_span,
        } => {
            after_discard_value(
                ctx,
                targets,
                wild_tuple_slots,
                rest_stmts,
                tail,
                block_fact,
                (stmt_span, block_span),
                work,
                vals,
            );
            Ok(())
        }
        DiscardGuardStep::BeginPostSeq {
            stmts,
            tail,
            fact,
            span,
        } => {
            let saved = pop_val(vals);
            ctx.saved_block_vals.push((stmts.block_expr, saved));
            enter_zir_block(ctx, stmts, tail, None, fact, span, work)
        }
        DiscardGuardStep::PopSavedPostVal { mark } => {
            let _ = ctx.saved_block_vals.pop();
            let _ = ctx.block_returns.pop();
            ctx.rollback_scope(mark);
            Ok(())
        }
        DiscardGuardStep::FinishPostEffect {
            block_expr,
            check_atom,
            fact,
            mark,
            span,
        } => {
            finish_zir_post_effect(ctx, block_expr, check_atom, fact, mark, span, vals);
            Ok(())
        }
        DiscardGuardStep::Finish {
            parent,
            innermost_rid,
            pending_gammas,
            mark,
            block_fact,
            span,
        } => {
            finish_discard_guard(
                ctx,
                parent,
                innermost_rid,
                pending_gammas,
                mark,
                block_fact,
                span,
                vals,
            );
            Ok(())
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "discard-guard lowering threads targets, wild slots, continuation block, fact, spans, and stacks"
)]
fn after_discard_value(
    ctx: &mut ZirLowerer<'_>,
    targets: Vec<BindTarget>,
    wild_tuple_slots: Option<Vec<usize>>,
    rest_stmts: BlockStmtSlice,
    tail: Option<ExprId>,
    block_fact: EdgeFact,
    meta: (Span, Span),
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) {
    let (stmt_span, block_span) = meta;
    let val = pop_val(vals);
    let parent = ctx.cur_region;
    let mark = ctx.mark_scope();
    let mut cur_owner = parent;
    let mut pending_gammas = Vec::new();

    if let Some(slots) = wild_tuple_slots {
        for slot_idx in slots {
            let elem = ctx.emit_prim(
                cur_owner,
                PrimOp::TupleGet(slot_idx as u32),
                &[val],
                EdgeFact::unknown(),
                stmt_span,
            );
            cur_owner = push_atom_gamma(ctx, cur_owner, elem, stmt_span, &mut pending_gammas);
        }
    } else {
        cur_owner = push_atom_gamma(ctx, cur_owner, val, stmt_span, &mut pending_gammas);
    }
    ctx.cur_region = cur_owner;
    if targets.len() > 1 {
        bind_targets(ctx, &targets, val, stmt_span);
    }
    work.push(LowerStep::DiscardGuard(Box::new(
        DiscardGuardStep::Finish {
            parent,
            innermost_rid: cur_owner,
            pending_gammas,
            mark,
            block_fact: block_fact.clone(),
            span: block_span,
        },
    )));
    work.push(LowerStep::EnterBlock {
        stmts: rest_stmts,
        tail,
        prefix_discard: None,
        fact: block_fact,
        span: block_span,
    });
}

fn push_atom_gamma(
    ctx: &mut ZirLowerer<'_>,
    owner: RegionId,
    check_val: ValueId,
    stmt_span: Span,
    pending: &mut Vec<(RegionId, ValueId, RegionId, RegionId)>,
) -> RegionId {
    let cond = ctx.emit_prim(
        owner,
        PrimOp::IsAnyAtom,
        &[check_val],
        EdgeFact::typed(ZirType::Bool),
        stmt_span,
    );
    let (atom_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    crate::elab::block_elab::stdio_push::inherit_parent_port_states(ctx, owner, atom_rid);
    ctx.set_region_results(atom_rid, &[check_val]);
    let (next_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    crate::elab::block_elab::stdio_push::inherit_parent_port_states(ctx, owner, next_rid);
    pending.push((owner, cond, next_rid, atom_rid));
    next_rid
}

#[expect(
    clippy::too_many_arguments,
    reason = "discard-guard finalization seals innermost branch and folds pending Gammas"
)]
fn finish_discard_guard(
    ctx: &mut ZirLowerer<'_>,
    parent: RegionId,
    innermost_rid: RegionId,
    pending_gammas: Vec<(RegionId, ValueId, RegionId, RegionId)>,
    mark: ScopeMark,
    block_fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let mut cur_val = pop_val(vals);
    ctx.set_region_results(innermost_rid, &[cur_val]);
    ctx.rollback_scope(mark);
    let _ = block_fact;
    let mixed_f = EdgeFact::unknown();
    for (owner, cond, cont_rid, atom_rid) in pending_gammas.into_iter().rev() {
        for name in crate::elab::block_elab::stdio_push::PORT_STATE_NAMES {
            if let Some(sym) = ctx.interner.get(name)
                && ctx.port_states.contains_key(&(cont_rid, sym))
                && !ctx.port_states.contains_key(&(atom_rid, sym))
            {
                let _ = crate::elab::block_elab::stdio_push::ensure_zir_port_state(
                    ctx, atom_rid, sym, span,
                );
            }
        }
        cur_val = crate::elab::block_elab::stdio_push::emit_if_gamma_with_ports(
            ctx, owner, cond, cont_rid, atom_rid, &mixed_f, span,
        );
        if owner != parent {
            ctx.set_region_results(owner, &[cur_val]);
        }
    }
    ctx.cur_region = parent;
    vals.push(cur_val);
}

/// Classifies a kernel block `Stmt::Bind` into a normal bind, single discard
/// guard (`_ = e;`), or multi-target tuple wildcard guard (`a, _ = e;`).
pub(crate) fn classify_kbind_item(
    ctx: &KernelLowerer<'_>,
    targets: Vec<BindTarget>,
    value: ExprId,
    span: Span,
) -> KBlockItem {
    if targets.len() == 1
        && matches!(targets[0], BindTarget::Wild)
        && expr_has_loose_atoms(ctx.typed, value)
    {
        return KBlockItem::DiscardGuard { span };
    }
    let wild_slots = wild_tuple_atom_slots(ctx.typed, &targets, value);
    if wild_slots.is_empty() {
        KBlockItem::Bind { targets, span }
    } else {
        KBlockItem::BindGuard {
            targets,
            wild_slots,
            span,
        }
    }
}

/// Classifies a discarded kernel expression (`Stmt::Expr` or `prefix_discard`).
pub(crate) fn classify_kdiscard_item(
    ctx: &KernelLowerer<'_>,
    expr: ExprId,
    span: Span,
) -> KBlockItem {
    if expr_has_loose_atoms(ctx.typed, expr) {
        KBlockItem::DiscardGuard { span }
    } else {
        KBlockItem::Discard
    }
}

/// Wraps `body` in kernel `Let` bindings and left-to-right `AnyAtom` passthrough
/// guards for any fallible wildcard tuple slots.
pub(crate) fn wrap_kbind_targets(
    ctx: &mut KernelLowerer<'_>,
    targets: &[BindTarget],
    wild_slots: &[usize],
    val_term: TermId,
    mut body: TermId,
    span: Span,
) -> TermId {
    if targets.len() == 1 {
        let name = match targets[0] {
            BindTarget::Name(sym) => ctx.binder_or_fresh(sym, span),
            BindTarget::Wild => ctx.fresh_sym(),
        };
        return ctx.arena.alloc_spanned(
            Term::Let {
                name,
                value: val_term,
                body,
            },
            span,
        );
    }
    let tmp = ctx.fresh_sym();
    for (i, target) in targets.iter().enumerate().rev() {
        if let BindTarget::Name(sym) = *target
            && let Some(&d) = ctx.binder_defs.get(&(sym, span))
        {
            let tmp_ref = ctx.arena.alloc_spanned(Term::Var(tmp), span);
            let idx = ctx
                .arena
                .alloc_spanned(Term::Lit(Value::Int(Int::from(i as i64))), span);
            let proj = ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::TupleGet,
                    args: vec![tmp_ref, idx],
                },
                span,
            );
            body = ctx.arena.alloc_spanned(
                Term::Let {
                    name: def_sym(d),
                    value: proj,
                    body,
                },
                span,
            );
        }
    }
    for &slot in wild_slots.iter().rev() {
        let wsym = ctx.fresh_sym();
        let tmp_ref = ctx.arena.alloc_spanned(Term::Var(tmp), span);
        let idx = ctx
            .arena
            .alloc_spanned(Term::Lit(Value::Int(Int::from(slot as i64))), span);
        let proj = ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::TupleGet,
                args: vec![tmp_ref, idx],
            },
            span,
        );
        let guarded = wrap_atom_passthrough(ctx, wsym, body, span);
        body = ctx.arena.alloc_spanned(
            Term::Let {
                name: wsym,
                value: proj,
                body: guarded,
            },
            span,
        );
    }
    ctx.arena.alloc_spanned(
        Term::Let {
            name: tmp,
            value: val_term,
            body,
        },
        span,
    )
}
