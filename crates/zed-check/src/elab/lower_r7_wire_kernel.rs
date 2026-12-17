//! Iterative `zed-kernel` lowering for `R7-01/rt-compile`, `R7-03b/user-grammar`,
//! and `R7-03b/persist-store` (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};

use super::lower_r7_wire::extract_grammar_arg_exprs;
use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KStep, drain_terms};
use crate::persist_store_wire::StoreOpKind;
use crate::rt_compile_wire::{DEFAULT_RT_COMPILE_MEM_LIMIT, DEFAULT_RT_COMPILE_WORK_LIMIT};
use crate::user_grammar_wire::GrammarOpKind;

/// Kernel worklist step for `R7` runtime compile, user-grammar, and store ops.
pub(crate) enum KR7Step {
    RtCompile {
        target_fid: i64,
        has_work: bool,
        has_mem: bool,
        static_count: usize,
        span: Span,
    },
    Grammar {
        kind: GrammarOpKind,
        rule_idx: u32,
        has_delim: bool,
        span: Span,
    },
    Store {
        kind: StoreOpKind,
        arg_count: usize,
        span: Span,
    },
}

/// Attempts to lower an `R7` expression (`compile`, grammar op, or `store_*`) into `zed-kernel`.
pub(crate) fn try_enter_r7_kernel_expr(
    ctx: &mut KernelLowerer<'_>,
    eid: ExprId,
    expr: &Expr,
    span: Span,
    work: &mut Vec<KStep>,
    vals: &mut Vec<zed_kernel::TermId>,
) -> Result<bool, ElabError> {
    if let Some(plan) = ctx.typed.orders.coll_part_win_plan(eid).cloned() {
        crate::elab::lower_coll_part_win::enter_kernel_coll_part_win(
            ctx,
            plan,
            expr.clone(),
            span,
            work,
            vals,
        )?;
        return Ok(true);
    }
    if let Some(plan) = ctx.typed.r7.rt_compile_sites.get(&eid).cloned() {
        work.push(KStep::R7(Box::new(KR7Step::RtCompile {
            target_fid: -1,
            has_work: plan.work_limit_expr.is_some(),
            has_mem: plan.mem_limit_expr.is_some(),
            static_count: plan.static_args.len(),
            span,
        })));
        work.push(KStep::PopNonTail);
        for &s in plan.static_args.iter().rev() {
            work.push(KStep::EnterExpr(s));
        }
        work.push(KStep::EnterExpr(plan.target_expr));
        if let Some(m) = plan.mem_limit_expr {
            work.push(KStep::EnterExpr(m));
        }
        if let Some(w) = plan.work_limit_expr {
            work.push(KStep::EnterExpr(w));
        }
        work.push(KStep::PushNonTail);
        return Ok(true);
    }
    if let Some(gop) = ctx.typed.r7.grammar_ops.get(&eid).copied() {
        let (arg_exprs, has_delim) = extract_grammar_arg_exprs(expr, gop);
        work.push(KStep::R7(Box::new(KR7Step::Grammar {
            kind: gop.kind,
            rule_idx: gop.rule_idx,
            has_delim,
            span,
        })));
        work.push(KStep::PopNonTail);
        for &e in arg_exprs.iter().rev() {
            work.push(KStep::EnterExpr(e));
        }
        work.push(KStep::PushNonTail);
        return Ok(true);
    }
    if let Some(sop) = ctx.typed.r7.store_ops.get(&eid).cloned() {
        work.push(KStep::R7(Box::new(KR7Step::Store {
            kind: sop.kind,
            arg_count: sop.arg_exprs.len(),
            span,
        })));
        work.push(KStep::PopNonTail);
        for &e in sop.arg_exprs.iter().rev() {
            work.push(KStep::EnterExpr(e));
        }
        work.push(KStep::PushNonTail);
        return Ok(true);
    }
    Ok(false)
}

/// Finishes one [`KR7Step`] on the `zed-kernel` lowering value stack.
pub(crate) fn run_r7_kernel_step(
    ctx: &mut KernelLowerer<'_>,
    step: KR7Step,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    match step {
        KR7Step::RtCompile {
            target_fid,
            has_work,
            has_mem,
            static_count,
            span,
        } => finish_kernel_rt_compile(
            ctx,
            (target_fid, has_work, has_mem, static_count),
            span,
            vals,
        ),
        KR7Step::Grammar {
            kind,
            rule_idx,
            has_delim,
            span,
        } => finish_kernel_grammar(ctx, kind, rule_idx, has_delim, span, vals),
        KR7Step::Store {
            kind,
            arg_count,
            span,
        } => finish_kernel_store(ctx, kind, arg_count, span, vals),
    }
    Ok(())
}

fn finish_kernel_rt_compile(
    ctx: &mut KernelLowerer<'_>,
    spec: (i64, bool, bool, usize),
    span: Span,
    vals: &mut Vec<TermId>,
) {
    let (target_fid, has_work, has_mem, static_count) = spec;
    let pop_n = usize::from(has_work) + usize::from(has_mem) + 1 + static_count;
    let mut drained = drain_terms(vals, pop_n).into_iter();
    let work_t = if has_work {
        drained.next().unwrap_or(TermId(0))
    } else {
        ctx.arena.alloc_spanned(
            Term::Lit(Value::Int(Int::from(DEFAULT_RT_COMPILE_WORK_LIMIT as i64))),
            span,
        )
    };
    let mem_t = if has_mem {
        drained.next().unwrap_or(TermId(0))
    } else {
        ctx.arena.alloc_spanned(
            Term::Lit(Value::Int(Int::from(DEFAULT_RT_COMPILE_MEM_LIMIT as i64))),
            span,
        )
    };
    let target_t = drained.next().unwrap_or(TermId(0));
    let fid_t = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(target_fid))), span);
    let mut args = Vec::with_capacity(4 + static_count);
    args.extend([fid_t, work_t, mem_t, target_t]);
    args.extend(drained);
    vals.push(ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::RtCompile,
            args,
        },
        span,
    ));
}

fn finish_kernel_grammar(
    ctx: &mut KernelLowerer<'_>,
    kind: GrammarOpKind,
    rule_idx: u32,
    has_delim: bool,
    span: Span,
    vals: &mut Vec<TermId>,
) {
    let mut drained = drain_terms(vals, 1 + usize::from(has_delim)).into_iter();
    let input_t = drained.next().unwrap_or(TermId(0));
    let blob_t = ctx.arena.alloc_spanned(
        Term::Lit(Value::Bytes(ctx.typed.r7.user_grammars.zug1_blob.clone())),
        span,
    );
    let rule_t = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(i64::from(rule_idx)))), span);
    let (prim, args) = match kind {
        GrammarOpKind::Parse => (Prim::GrammarParse, vec![blob_t, rule_t, input_t]),
        GrammarOpKind::Serialize => (Prim::GrammarSerialize, vec![blob_t, rule_t, input_t]),
        GrammarOpKind::ParseRecover => {
            let delim_t = if has_delim {
                drained.next().unwrap_or(TermId(0))
            } else {
                ctx.arena
                    .alloc_spanned(Term::Lit(Value::Str("\n".to_owned())), span)
            };
            (
                Prim::GrammarParseRecover,
                vec![blob_t, rule_t, input_t, delim_t],
            )
        }
    };
    vals.push(ctx.arena.alloc_spanned(Term::Prim { prim, args }, span));
}

fn finish_kernel_store(
    ctx: &mut KernelLowerer<'_>,
    kind: StoreOpKind,
    arg_count: usize,
    span: Span,
    vals: &mut Vec<TermId>,
) {
    let arg_terms = drain_terms(vals, arg_count);
    let op_t = ctx.arena.alloc_spanned(
        Term::Lit(Value::Int(Int::from(i64::from(kind as u8)))),
        span,
    );
    let sym_t = ctx.arena.alloc_spanned(
        Term::Lit(Value::Bytes(ctx.typed.r7.store_sym_blob.clone())),
        span,
    );
    let mut args = Vec::with_capacity(2 + arg_terms.len());
    args.push(op_t);
    args.push(sym_t);
    args.extend(arg_terms);
    vals.push(ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::StoreOp,
            args,
        },
        span,
    ));
}
