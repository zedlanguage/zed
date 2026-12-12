//! Operator, collection, and expression dispatch for [`KernelLowerer`].

use zed_kernel::{Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, Expr, ExprId, RangeKind};

use crate::coll_ops::CollectionOp;
use crate::elab::block_plan::BlockStmtSlice;
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_coll::{KCollStep, enter_kcoll_op, run_kcoll_step};
use crate::elab::kernel_bridge_flow::{
    enter_kblock, enter_kcall, enter_klambda, enter_kselected_call, eval_karg, finish_kblock,
    finish_kcall,
};
use crate::elab::kernel_bridge_pat::{
    bind_else_pat_syms, bind_kpat_syms, finish_kelse, finish_kmatch,
};
use crate::elab::kernel_bridge_r3::{
    enter_kr3_join, enter_kr3_order, enter_kr3_scan, run_kr3_step,
};
use crate::elab::kernel_bridge_rec::finish_klambda;
use crate::elab::kernel_bridge_record::{
    enter_kfield, enter_krecord, enter_kwith, run_krecord_step,
};
use crate::elab::kernel_bridge_remap::{enter_kremap_op, run_kremap_step};
use crate::elab::kernel_bridge_step::{
    KStep, drain_terms, finish_kbinary, finish_kis, finish_kshort, finish_kunary, pop_term,
};
use crate::elab::lower_local_decl::enter_klambda_impl;
use crate::elab::lower_local_decl::order::eval_kpun_arg;
use crate::elab::{ArgSource, ElabError};

pub(crate) fn lower_compound_kexpr(
    ctx: &mut KernelLowerer<'_>,
    eid: ExprId,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    if let Some(q) = ctx.typed.remap_wire.keypath_queries.get(&eid).cloned() {
        return crate::elab::kernel_bridge_keypath::enter_kkeypath(ctx, q, span, work, vals);
    }
    if let Some(plan) = ctx.typed.remap_wire.remap_exprs.get(&eid).cloned() {
        return crate::elab::kernel_bridge_remap_expr::enter_kremap_expr(
            ctx, eid, plan, span, work,
        );
    }
    if crate::elab::lower_r7_wire::try_enter_r7_kernel_expr(ctx, eid, &expr, span, work)? {
        return Ok(());
    }
    if let Some(plan) = ctx.typed.remap_plan(eid).cloned() {
        return enter_kremap_op(ctx, eid, plan, expr, span, work);
    }
    if let Some(plan) = ctx.typed.join_plan(eid).cloned() {
        return enter_kr3_join(plan, expr, span, work);
    }
    if let Some(plan) = ctx.typed.scan_plan(eid).cloned() {
        return enter_kr3_scan(ctx, eid, plan, expr, span, work);
    }
    if let Some(plan) = ctx.typed.streams.get(eid) {
        return crate::elab::lower_stream::enter_kstream_op(plan, expr, span, work);
    }
    if let Some(cop) = ctx.typed.coll_op(eid) {
        return enter_kcoll_op(ctx, eid, cop, expr, span, work);
    }
    if let Some(plan) = ctx.typed.order_plan(eid).cloned()
        && enter_kr3_order(ctx, plan, expr.clone(), span, work)?
    {
        return Ok(());
    }
    match expr {
        Expr::Unary { op, operand } => {
            work.extend([
                KStep::FinishUnary { op, span },
                KStep::PopNonTail,
                KStep::EnterExpr(operand),
                KStep::PushNonTail,
            ]);
            Ok(())
        }
        Expr::Binary { op, lhs, rhs } => {
            crate::elab::kernel_bridge_reduce::enter_kernel_binary(ctx, op, lhs, rhs, span, work)
        }
        Expr::Annotated { expr: inner, .. } => {
            if let Some((pol, _, lhs, rhs)) =
                crate::elab::reduce_plan::unwrap_annotated_reduce(ctx.ast, ctx.interner, eid)
            {
                return crate::elab::kernel_bridge_reduce::enter_kernel_reduce_with_policy(
                    ctx, lhs, rhs, pol, span, work,
                );
            }
            work.push(KStep::EnterExpr(inner));
            Ok(())
        }
        Expr::ParBool { op, operands } => {
            crate::elab::lower_par_bool::enter_kpar_bool(ctx, eid, op, operands, span, work, vals)
        }
        Expr::Tuple(_) | Expr::Array(_) | Expr::Range { .. } => {
            lower_kcoll_expr(ctx, expr, span, work, vals)
        }
        _ => lower_kctrl_expr(ctx, eid, expr, span, work),
    }
}

fn lower_kcoll_expr(
    ctx: &mut KernelLowerer<'_>,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let is_array = matches!(expr, Expr::Array(_));
    match expr {
        Expr::Tuple(items) if items.is_empty() => {
            vals.push(ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span));
            Ok(())
        }
        Expr::Tuple(items) | Expr::Array(items) => {
            let count = items.len();
            work.push(if is_array {
                KStep::Coll(KCollStep::Op {
                    eid: ExprId(u32::MAX),
                    op: CollectionOp::SeqMake,
                    count,
                    span,
                })
            } else {
                KStep::FinishTuple { count, span }
            });
            work.push(KStep::PopNonTail);
            for &it in items.iter().rev() {
                work.push(KStep::EnterExpr(it));
            }
            work.push(KStep::PushNonTail);
            Ok(())
        }
        Expr::Range { start, kind, end } => {
            work.push(KStep::FinishRange {
                inclusive: kind == RangeKind::Through,
                has_end: end.is_some(),
                span,
            });
            work.push(KStep::PopNonTail);
            if let Some(e) = end {
                work.push(KStep::EnterExpr(e));
            }
            work.push(KStep::EnterExpr(start));
            work.push(KStep::PushNonTail);
            Ok(())
        }
        _ => Ok(()),
    }
}

fn lower_kctrl_expr(
    ctx: &mut KernelLowerer<'_>,
    eid: ExprId,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    match expr {
        Expr::Record(fields) => enter_krecord(eid, &fields, span, work),
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            enter_kfield(ctx, eid, receiver, field, span, work)
        }
        Expr::With { base, updates } => enter_kwith(base, updates, span, work),
        Expr::Is {
            expr: target,
            negated,
            ty,
        } => enter_kis(ctx, eid, target, negated, ty, span, work),
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.push(KStep::FinishIf {
                has_else: else_branch.is_some(),
                span,
            });
            if let Some(eb) = else_branch {
                work.push(KStep::EnterExpr(eb));
            }
            work.push(KStep::EnterExpr(then_branch));
            work.push(KStep::PopNonTail);
            work.push(KStep::EnterExpr(cond));
            work.push(KStep::PushNonTail);
            Ok(())
        }
        Expr::Lambda { params, body } => enter_klambda(ctx, eid, &params, body, span, work),
        Expr::Block { tail, .. } => enter_kblock(
            ctx,
            BlockStmtSlice::full(ctx.ast, eid),
            tail,
            None,
            span,
            work,
        ),
        Expr::Call { callee, args } => enter_kcall(ctx, eid, callee, &args, span, work),
        Expr::MethodCall { receiver, args, .. } => {
            enter_kselected_call(ctx, eid, Some(receiver), &args, span, work)
        }
        Expr::MutMethodCall { receiver, args, .. } => {
            crate::elab::lower_mut_method::kernel::enter_kmut_method_expr(
                ctx, eid, receiver, &args, span, work,
            )
        }
        Expr::InfixCall { lhs, rhs, .. } => {
            let args = [
                CallArg {
                    label: None,
                    value: Some(lhs),
                    span,
                },
                CallArg {
                    label: None,
                    value: Some(rhs),
                    span,
                },
            ];
            enter_kselected_call(ctx, eid, None, &args, span, work)
        }
        Expr::Else { .. } | Expr::Match { .. } => lower_kelse_or_match(ctx, expr, span, work),
        Expr::WithFacet { .. } => {
            crate::elab::kernel_bridge_with::enter_kmust_consume(ctx, eid, span, work)
        }
        Expr::Without { base, .. } => {
            work.push(KStep::EnterExpr(base));
            Ok(())
        }
        _ => Err(ElabError::UnsupportedExpr {
            kind: "non-R1 kernel expression",
            span,
        }),
    }
}

fn enter_kis(
    ctx: &KernelLowerer<'_>,
    eid: ExprId,
    target: ExprId,
    negated: bool,
    ty: zed_syntax::ast::TypeId,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let Some(kind) = crate::interval_set::classify_is_expr(ctx.typed, ctx.ast, eid, negated, ty)
    else {
        return Err(ElabError::UnsupportedExpr {
            kind: "dynamic non-atom `is` type test",
            span,
        });
    };
    work.push(KStep::FinishIs {
        negated,
        kind,
        span,
    });
    work.push(KStep::PopNonTail);
    work.push(KStep::EnterExpr(target));
    work.push(KStep::PushNonTail);
    Ok(())
}

fn lower_kelse_or_match(
    ctx: &KernelLowerer<'_>,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    match expr {
        Expr::Else { expr: base, arms } => {
            work.push(KStep::FinishElse {
                arms: arms.clone(),
                span,
            });
            for arm in arms.iter().rev() {
                work.push(KStep::PopScopeMark);
                work.push(KStep::EnterExpr(arm.body));
                work.push(KStep::BindElseArm(arm.pat));
                work.push(KStep::PushScopeMark);
            }
            work.push(KStep::PopNonTail);
            work.push(KStep::EnterExpr(base));
            work.push(KStep::PushNonTail);
            Ok(())
        }
        Expr::Match { scrutinee, arms } => {
            let scrutinee_ty = ctx
                .typed
                .expr_type(scrutinee)
                .unwrap_or(ctx.typed.arena.any);
            work.push(KStep::FinishMatch {
                scrutinee_ty,
                arms: arms.clone(),
                span,
            });
            for arm in arms.iter().rev() {
                work.push(KStep::PopScopeMark);
                work.push(KStep::EnterExpr(arm.body));
                if let Some(g) = arm.guard {
                    work.push(KStep::PopNonTail);
                    work.push(KStep::EnterExpr(g));
                    work.push(KStep::PushNonTail);
                }
                work.push(KStep::BindMatchArm(arm.pat));
                work.push(KStep::PushScopeMark);
            }
            work.push(KStep::PopNonTail);
            work.push(KStep::EnterExpr(scrutinee));
            work.push(KStep::PushNonTail);
            Ok(())
        }
        _ => Ok(()),
    }
}

pub(crate) fn run_k_ctrl_step(
    ctx: &mut KernelLowerer<'_>,
    step: KStep,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    match step {
        KStep::EnterKBlock {
            stmts,
            tail,
            prefix_discard,
            span,
        } => enter_kblock(ctx, stmts, tail, prefix_discard, span, work),
        KStep::EvalArg(ArgSource::Pun { sym, span, site }) => {
            eval_kpun_arg(ctx, sym, span, site, work, vals)
        }
        KStep::EvalArg(src) => eval_karg(ctx, src, work, vals),
        KStep::BindKStmt { targets, span } => bind_k_stmt(ctx, &targets, span),
        KStep::BindLocalSym { name, synth } => {
            ctx.bind_scope(name, synth);
            Ok(())
        }
        KStep::PushUnit(span) => {
            vals.push(ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span));
            Ok(())
        }
        KStep::EnterKLambda {
            params,
            body,
            self_rec_sym,
            span,
        } => enter_klambda_impl(ctx, None, &params, body, self_rec_sym, span, work),
        KStep::BindElseArm(pat) => {
            bind_else_pat_syms(ctx, pat);
            Ok(())
        }
        KStep::BindMatchArm(pat) => {
            bind_kpat_syms(ctx, pat);
            Ok(())
        }
        KStep::FinishCall {
            call_id,
            kind,
            arg_count,
            span,
        } => finish_kcall(ctx, call_id, kind, arg_count, span, vals),
        KStep::CallArgs(st) => {
            crate::elab::kernel_call_args::step_kernel_call_args(ctx, *st, work, vals)
        }
        KStep::FinishBlock(fb) => finish_kblock(ctx, *fb, vals),
        KStep::FinishElse { arms, span } => finish_kelse(ctx, &arms, span, vals),
        KStep::FinishMatch {
            scrutinee_ty,
            arms,
            span,
        } => finish_kmatch(ctx, scrutinee_ty, &arms, span, vals),
        KStep::Record(rs) => run_krecord_step(ctx, rs, work, vals),
        KStep::Coll(cs) => run_kcoll_step(ctx, cs, vals),
        KStep::Remap(rs) => run_kremap_step(ctx, *rs, vals),
        KStep::R3(r3) => run_kr3_step(ctx, *r3, vals),
        KStep::Stream(st) => crate::elab::lower_stream::run_kstream_step(ctx, *st, vals),
        KStep::R7(r7) => crate::elab::lower_r7_wire::run_r7_kernel_step(ctx, *r7, vals),
        KStep::Reduce(st) => crate::elab::kernel_bridge_reduce::run_kernel_reduce(ctx, *st, vals),
        KStep::FinishStringInterp(st) => {
            crate::elab::lower_interp::finish_kernel_string_interp(ctx, st, vals)
        }
        KStep::ParBool(st) => crate::elab::lower_par_bool::step_kpar_bool(ctx, *st, vals),
        other => finish_kterm_step(ctx, other, vals),
    }
}

fn bind_k_stmt(
    ctx: &mut KernelLowerer<'_>,
    targets: &[BindTarget],
    span: Span,
) -> Result<(), ElabError> {
    for t in targets {
        if let BindTarget::Name(sym) = *t
            && let Some(&d) = ctx.binder_defs.get(&(sym, span))
        {
            ctx.bind_scope(sym, def_sym(d));
        }
    }
    Ok(())
}

fn finish_kterm_step(
    ctx: &mut KernelLowerer<'_>,
    step: KStep,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    match step {
        KStep::PushNonTail => ctx.non_tail_depth += 1,
        KStep::PopNonTail => ctx.non_tail_depth = ctx.non_tail_depth.saturating_sub(1),
        KStep::PushScopeMark => ctx.scope_marks.push(ctx.sym_undo.len()),
        KStep::PopScopeMark => {
            if let Some(mark) = ctx.scope_marks.pop() {
                ctx.rollback_scope(mark);
            }
        }
        KStep::FinishUnary { op, span } => return finish_kunary(ctx, op, span, vals),
        KStep::FinishPortPush(port, span) => {
            crate::elab::block_elab::stdio_push::finish_kport_push(ctx, port, span, vals);
        }
        KStep::FinishBinary { op, use_fdiv, span } => {
            return finish_kbinary(ctx, op, use_fdiv, span, vals);
        }
        KStep::FinishShortCircuit { is_and, span } => {
            return finish_kshort(ctx, is_and, span, vals);
        }
        KStep::FinishIs {
            negated,
            kind,
            span,
        } => return finish_kis(ctx, negated, kind, span, vals),
        KStep::FinishTuple { count, span } => {
            let items = drain_terms(vals, count);
            vals.push(ctx.arena.alloc_spanned(Term::Tuple(items), span));
        }
        KStep::FinishRange {
            inclusive,
            has_end,
            span,
        } => {
            let (end, start) = (has_end.then(|| pop_term(vals)), pop_term(vals));
            vals.push(ctx.arena.alloc_spanned(
                Term::Range {
                    start,
                    end,
                    inclusive,
                },
                span,
            ));
        }
        KStep::FinishIf { has_else, span } => {
            let else_br = if has_else {
                pop_term(vals)
            } else {
                ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span)
            };
            let (then_br, cond) = (pop_term(vals), pop_term(vals));
            vals.push(ctx.arena.alloc_spanned(
                Term::If {
                    cond,
                    then_br,
                    else_br,
                },
                span,
            ));
        }
        KStep::FinishLambda {
            params,
            pat_slots,
            mark,
            prev_non_tail,
            self_rec_sym,
            span,
        } => {
            return finish_klambda(
                ctx,
                params,
                &pat_slots,
                mark,
                prev_non_tail,
                self_rec_sym,
                span,
                vals,
            );
        }
        KStep::ProjectMutRet { span } => {
            let raw = pop_term(vals);
            let out = crate::elab::kernel_bridge_flow::gen_loop::ktuple_get(raw, 1, span, ctx);
            vals.push(out);
        }
        _ => {}
    }
    Ok(())
}
