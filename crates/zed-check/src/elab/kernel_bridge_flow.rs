//! Block, lambda, call, and generation-loop translation helpers for [`KernelLowerer`].

#![forbid(unsafe_code)]

pub(crate) mod gen_loop;
mod gen_loop_facets;
mod gen_loop_init;
mod gen_loop_inline;
pub(crate) mod gen_loop_step;
pub(crate) mod gen_loop_step_ops;
pub(crate) mod gen_loop_tree;
mod rec_kernel;
mod rec_kernel_enter;
mod rec_kernel_ops;

pub(crate) use self::gen_loop::{
    drain_kgen_frames, eval_karg, order_gen_callees_first, try_emit_top_faceted_bind,
    try_enter_kgen_or_rec,
};

use zed_intern::SymId;
use zed_kernel::{Term, TermId, Value};
use zed_resolve::DefKind;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId, Param, Stmt, StmtId};

use crate::atom_bubble::prelude_arg_flags;
use crate::elab::block_elab::destruct;
use crate::elab::block_elab::{
    KBlockFinish, collect_kblock_prefix_chunks, finish_kblock_default_body, plan_kblock_with_norm,
    push_kblock_finish_uniform, push_kbranch_spec, schedule_kblock_bare_and_post,
};
use crate::elab::block_plan::{BlockEnding, BlockStmtSlice};
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_record::{enter_kstruct_ctor, wrap_kcall_atom_bubbles};
use crate::elab::kernel_bridge_step::{
    KBlockItem, KCallKind, KStep, drain_terms, emit_kprelude, pop_term,
};
use crate::elab::kernel_bridge_with::wrap_atom_passthrough;
use crate::elab::lower_discard::{classify_kbind_item, classify_kdiscard_item};
use crate::elab::lower_local_decl::order::{order_kblock_chunks, raw_karg_sources};
use crate::elab::lower_local_decl::{enter_kernel_local_decl, enter_klambda_impl, wrap_kdef_let};
use crate::elab::{ArgSource, ElabError, match_call_args_at};

pub(crate) fn enter_klambda(
    ctx: &mut KernelLowerer<'_>,
    params: &[Param],
    body: ExprId,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    enter_klambda_impl(ctx, params, body, None, span, work)
}

pub(crate) fn enter_kblock(
    ctx: &mut KernelLowerer<'_>,
    stmts: BlockStmtSlice,
    tail: Option<ExprId>,
    prefix_discard: Option<ExprId>,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let mark = ctx.sym_undo.len();
    let block_expr = stmts.block_expr;
    let (plan, post_stmts, mut post_tail) = plan_kblock_with_norm(ctx, stmts, tail, span);
    let mut items = Vec::with_capacity(plan.prefix_stmts.len() + 3);
    let mut stmt_chunks: Vec<Vec<KStep>> = Vec::new();
    let item_ranges = collect_kblock_prefix_chunks(
        ctx,
        prefix_discard,
        plan.prefix_stmts,
        span,
        &mut items,
        &mut stmt_chunks,
    )?;
    order_kblock_chunks(ctx, &mut items, &mut stmt_chunks, &item_ranges, span)?;

    let mut ending_steps: Vec<KStep> = Vec::new();
    let (has_result, pop_saved_var) = if (post_stmts.len() > 0 || post_tail.is_some())
        && let BlockEnding::Tail(Some(bare_e)) = plan.ending
    {
        schedule_kblock_bare_and_post(
            ctx,
            bare_e,
            (post_stmts, post_tail.take()),
            span,
            &mut items,
            &mut stmt_chunks,
            &mut ending_steps,
        );
        (true, true)
    } else {
        (
            plan_kblock_ending(ctx, plan.ending, span, &mut items, &mut ending_steps)?,
            false,
        )
    };
    push_kblock_finish_uniform(
        ctx,
        (block_expr, pop_saved_var, post_tail),
        items,
        has_result,
        mark,
        span,
        &mut ending_steps,
        work,
    );
    work.extend(ending_steps);
    for chunk in stmt_chunks.into_iter().rev() {
        work.extend(chunk);
    }
    Ok(())
}

pub(crate) fn push_kprefix_stmt(
    ctx: &mut KernelLowerer<'_>,
    sid: StmtId,
    span: Span,
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
) -> Result<(), ElabError> {
    let Some(stmt) = ctx.ast.stmt(sid).cloned() else {
        return Ok(());
    };
    let sspan = ctx.ast.stmt_span(sid).unwrap_or(span);
    match stmt {
        Stmt::Bind { targets, value, .. } => {
            if gen_loop::try_push_local_faceted_bind(
                ctx,
                &targets,
                value,
                sspan,
                items,
                stmt_chunks,
            ) {
                return Ok(());
            }
            stmt_chunks.push(vec![
                KStep::BindKStmt {
                    targets: targets.clone(),
                    span: sspan,
                },
                KStep::PopNonTail,
                KStep::EnterExpr(value),
                KStep::PushNonTail,
            ]);
            items.push(classify_kbind_item(ctx, targets, value, sspan));
        }
        Stmt::Expr(e) => {
            stmt_chunks.push(vec![
                KStep::PopNonTail,
                KStep::EnterExpr(e),
                KStep::PushNonTail,
            ]);
            items.push(classify_kdiscard_item(ctx, e, sspan));
        }
        Stmt::Push { target, value: e } => destruct::push_kpush_stmt(
            ctx,
            Some(&target),
            ctx.ast.stmt_ack_target(sid),
            e,
            sspan,
            items,
            stmt_chunks,
        ),
        Stmt::Emit { target, value: e } => {
            destruct::push_kpush_stmt(ctx, target.as_ref(), None, e, sspan, items, stmt_chunks)
        }
        Stmt::Decl(did) => {
            enter_kernel_local_decl(ctx, did, sspan, items, stmt_chunks)?;
        }
        Stmt::Initial { .. }
        | Stmt::While(_)
        | Stmt::Until(_)
        | Stmt::Break
        | Stmt::IndexedDef { .. } => {
            return Err(ElabError::UnsupportedExpr {
                kind: "generation statement",
                span: sspan,
            });
        }
        Stmt::Error | Stmt::Return(_) => {}
    }
    Ok(())
}

fn plan_kblock_ending(
    ctx: &KernelLowerer<'_>,
    ending: BlockEnding,
    span: Span,
    items: &mut Vec<KBlockItem>,
    ending_steps: &mut Vec<KStep>,
) -> Result<bool, ElabError> {
    match ending {
        BlockEnding::Tail(Some(t)) => {
            ending_steps.push(KStep::EnterExpr(t));
            Ok(true)
        }
        BlockEnding::Tail(None) | BlockEnding::GuardDiscard { .. } => Ok(false),
        BlockEnding::DirectReturn(sid) => {
            if ctx.non_tail_depth > 0 {
                return Err(ElabError::UnsupportedExpr {
                    kind: "non-tail return inside value expression",
                    span: ctx.ast.stmt_span(sid).unwrap_or(span),
                });
            }
            if let Some(Stmt::Return(es)) = ctx.ast.stmt(sid).cloned() {
                let rspan = ctx.ast.stmt_span(sid).unwrap_or(span);
                ending_steps.push(KStep::PopNonTail);
                for &e in es.iter().rev() {
                    ending_steps.push(KStep::EnterExpr(e));
                }
                ending_steps.push(KStep::PushNonTail);
                items.push(KBlockItem::Return {
                    count: es.len(),
                    span: rspan,
                });
            }
            Ok(false)
        }
        BlockEnding::GuardIf {
            cond,
            then_spec,
            else_spec,
            span: ispan,
        } => {
            ending_steps.push(KStep::FinishIf {
                has_else: true,
                span: ispan,
            });
            push_kbranch_spec(else_spec, ending_steps);
            push_kbranch_spec(then_spec, ending_steps);
            ending_steps.push(KStep::PopNonTail);
            ending_steps.push(KStep::EnterExpr(cond));
            ending_steps.push(KStep::PushNonTail);
            Ok(true)
        }
    }
}

pub(crate) fn finish_kblock(
    ctx: &mut KernelLowerer<'_>,
    fb: KBlockFinish,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    if fb.pop_saved_var {
        let _ = ctx.gen_state.saved_block_vars.pop();
    }
    let mut body = if fb.has_result {
        pop_term(vals)
    } else {
        finish_kblock_default_body(ctx, fb.block_expr, fb.span)
    };
    let (items, mark, span) = (fb.bindings, fb.mark, fb.span);
    for item in items.iter().rev() {
        match item {
            KBlockItem::Return { count, span: rspan } => {
                body = match *count {
                    0 => ctx.arena.alloc_spanned(Term::Lit(Value::Unit), *rspan),
                    1 => pop_term(vals),
                    n => {
                        let elems = drain_terms(vals, n);
                        ctx.arena.alloc_spanned(Term::Tuple(elems), *rspan)
                    }
                };
            }
            KBlockItem::Discard => {
                let expr_val = pop_term(vals);
                let tmp = ctx.fresh_sym();
                body = ctx.arena.alloc_spanned(
                    Term::Let {
                        name: tmp,
                        value: expr_val,
                        body,
                    },
                    span,
                );
            }
            KBlockItem::DiscardGuard { span: gspan } => {
                let expr_val = pop_term(vals);
                let tmp = ctx.fresh_sym();
                let guarded = wrap_atom_passthrough(ctx, tmp, body, *gspan);
                body = ctx.arena.alloc_spanned(
                    Term::Let {
                        name: tmp,
                        value: expr_val,
                        body: guarded,
                    },
                    *gspan,
                );
            }
            KBlockItem::Bind {
                targets,
                span: bspan,
            } => {
                let expr_val = pop_term(vals);
                body = destruct::wrap_kbind(ctx, targets, &[], expr_val, body, *bspan);
            }
            KBlockItem::BindGuard {
                targets,
                wild_slots,
                span: bspan,
            } => {
                let expr_val = pop_term(vals);
                body = destruct::wrap_kbind(ctx, targets, wild_slots, expr_val, body, *bspan);
            }
            KBlockItem::BindDef { sym, span: bspan } => {
                let expr_val = pop_term(vals);
                body = wrap_kdef_let(ctx, *sym, expr_val, body, *bspan);
            }
        }
    }
    ctx.rollback_scope(mark);
    vals.push(body);
    Ok(())
}

pub(crate) fn enter_kcall(
    ctx: &mut KernelLowerer<'_>,
    call_id: ExprId,
    callee: ExprId,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    if let Some(r) = crate::elab::lower_intrinsic::try_enter_target_has_intrinsic_kernel(
        ctx, call_id, callee, args, span, work,
    ) {
        return r;
    }
    if let Some(Expr::Atom(tag)) = ctx.ast.expr(callee) {
        let sources = raw_karg_sources(call_id, 0, args);
        work.push(KStep::FinishCall {
            call_id,
            kind: KCallKind::Atom(*tag),
            arg_count: sources.len(),
            span,
        });
        work.push(KStep::PopNonTail);
        for s in sources.into_iter().rev() {
            work.push(KStep::EvalArg(s));
        }
        work.push(KStep::PushNonTail);
        return Ok(());
    }
    if ctx.typed.selected_call(call_id).is_some() {
        return enter_kselected_call(ctx, call_id, None, args, span, work);
    }
    let sources = raw_karg_sources(call_id, 0, args);
    work.push(KStep::FinishCall {
        call_id,
        kind: KCallKind::Indirect,
        arg_count: sources.len(),
        span,
    });
    work.push(KStep::PopNonTail);
    for s in sources.into_iter().rev() {
        work.push(KStep::EvalArg(s));
    }
    work.push(KStep::EnterExpr(callee));
    work.push(KStep::PushNonTail);
    Ok(())
}

pub(crate) fn enter_kselected_call(
    ctx: &mut KernelLowerer<'_>,
    call_id: ExprId,
    receiver: Option<ExprId>,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let def_id = ctx
        .typed
        .selected_call(call_id)
        .ok_or(ElabError::UnresolvedBinding {
            name: SymId(0),
            span,
        })?;
    if ctx.typed.struct_info(def_id).is_some() {
        return enter_kstruct_ctor(call_id, def_id, args, span, work);
    }
    let arg_offset =
        usize::from(receiver.is_some() && matches!(ctx.ast.expr(call_id), Some(Expr::Call { .. })));
    if let Some(info) = ctx.func_infos.get(&def_id) {
        let ordered = match_call_args_at(
            Some(call_id),
            arg_offset,
            &info.params,
            info.is_method,
            receiver,
            args,
        );
        work.push(KStep::FinishCall {
            call_id,
            kind: KCallKind::Direct(def_sym(def_id)),
            arg_count: ordered.len(),
            span,
        });
        work.push(KStep::PopNonTail);
        for s in ordered.into_iter().rev() {
            work.push(KStep::EvalArg(s));
        }
        work.push(KStep::PushNonTail);
        return Ok(());
    }
    if let Some(info) = ctx.resolved.def(def_id)
        && matches!(info.kind, DefKind::Prelude { is_func: true })
    {
        let mut sources = Vec::with_capacity(args.len() + usize::from(receiver.is_some()));
        if let Some(recv) = receiver {
            sources.push(ArgSource::Expr(recv));
        }
        sources.extend(raw_karg_sources(call_id, arg_offset, args));
        let first_ty = sources.first().and_then(|s| match *s {
            ArgSource::Expr(eid) | ArgSource::Default(eid) => ctx.typed.expr_type(eid),
            ArgSource::Pun { .. } => None,
        });
        let name_text = ctx.interner.resolve(info.name).unwrap_or("");
        let (arg_is_str, identity_ok) = prelude_arg_flags(&ctx.typed.arena, name_text, first_ty);
        work.push(KStep::FinishCall {
            call_id,
            kind: KCallKind::Prelude {
                name: info.name,
                arg_is_str,
                identity_ok,
            },
            arg_count: sources.len(),
            span,
        });
        work.push(KStep::PopNonTail);
        for s in sources.into_iter().rev() {
            work.push(KStep::EvalArg(s));
        }
        work.push(KStep::PushNonTail);
        return Ok(());
    }
    Err(ElabError::UnresolvedBinding {
        name: SymId(0),
        span,
    })
}

pub(crate) fn finish_kcall(
    ctx: &mut KernelLowerer<'_>,
    call_id: ExprId,
    kind: KCallKind,
    arg_count: usize,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let args = drain_terms(vals, arg_count);
    let bubbles = ctx.typed.call_arg_bubbles(call_id);
    let term = match kind {
        KCallKind::Direct(sym) => {
            let callee = ctx.arena.alloc_spanned(Term::Var(sym), span);
            wrap_kcall_atom_bubbles(ctx, args, bubbles, span, |c, call_args| {
                Ok(c.arena.alloc_spanned(
                    Term::App {
                        callee,
                        args: call_args,
                    },
                    span,
                ))
            })?
        }
        KCallKind::Indirect => {
            let callee = pop_term(vals);
            wrap_kcall_atom_bubbles(ctx, args, bubbles, span, |c, call_args| {
                Ok(c.arena.alloc_spanned(
                    Term::App {
                        callee,
                        args: call_args,
                    },
                    span,
                ))
            })?
        }
        KCallKind::TargetHasIntrinsic => {
            ctx.arena.alloc_spanned(Term::Lit(Value::Bool(false)), span)
        }
        KCallKind::Atom(name) => {
            let payload = if args.len() > 1 {
                vec![ctx.arena.alloc_spanned(Term::Tuple(args), span)]
            } else {
                args
            };
            ctx.arena.alloc_spanned(Term::Atom { name, payload }, span)
        }
        KCallKind::Prelude {
            name,
            arg_is_str,
            identity_ok,
        } => wrap_kcall_atom_bubbles(ctx, args, bubbles, span, |c, call_args| {
            emit_kprelude(c, name, arg_is_str, identity_ok, &call_args, span)
        })?,
    };
    vals.push(term);
    Ok(())
}
