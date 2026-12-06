//! Iterative ZIR and `zed-kernel` lowering for flat N-ary parallel boolean
//! expressions (`&&&` / `|||`), preserving symmetric compile-time constant
//! folding and `@cryptosafe` eager full-scan evaluation (`design/03-02 §2.6`).

#![forbid(unsafe_code)]

use zed_kernel::{Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{ExprId, ParBoolOp};
use zed_zir::{ConstVal, EdgeFact, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KStep, drain_terms};
use crate::elab::kernel_bridge_with::wrap_atom_passthrough;
use crate::elab::lower_expr_step::{LowerStep, ScopeMark, ZirLowerer, pop_val};

/// Iterative worklist frame for ZIR lowering of `Expr::ParBool`.
pub(crate) enum ZirParBoolStep {
    /// After evaluating operand `idx`, open the short-circuit continuation branch for `rest`.
    AfterOperand {
        is_and: bool,
        rest: Vec<ExprId>,
        fact: EdgeFact,
        span: Span,
    },
    /// Close one short-circuit `Gamma` branch opened by `AfterOperand`.
    CloseBranch {
        parent: RegionId,
        branch_rid: RegionId,
        mark: ScopeMark,
        is_and: bool,
        lhs_val: ValueId,
        fact: EdgeFact,
        span: Span,
    },
    /// Combine all eagerly evaluated `@cryptosafe` secret operands with branchless masks.
    FinishFullScan {
        is_and: bool,
        count: usize,
        fact: EdgeFact,
        span: Span,
    },
}

/// Iterative worklist frame for `zed-kernel` lowering of `Expr::ParBool`.
pub(crate) enum KParBoolStep {
    /// Fold `count` evaluated operand terms into nested `Term::If` (or eager `Term::Let` chain under `@cryptosafe`).
    Finish {
        is_and: bool,
        full_scan: bool,
        count: usize,
        span: Span,
    },
}

fn static_absorbing_bool(
    typed: &crate::env::TypedUnit,
    eid: ExprId,
    op: ParBoolOp,
    operands: &[ExprId],
) -> Option<bool> {
    if typed.is_cryptosafe_full_scan_par_bool(eid) {
        return None;
    }
    let any_dead = operands.iter().any(|&o| typed.is_branch_dead(o));
    if !any_dead {
        return None;
    }
    let ty = typed.expr_type(eid)?;
    if op == ParBoolOp::And && ty == typed.arena.bool_false {
        Some(false)
    } else if op == ParBoolOp::Or && ty == typed.arena.bool_true {
        Some(true)
    } else {
        None
    }
}

/// Schedules iterative ZIR lowering for `Expr::ParBool`.
pub(crate) fn enter_zir_par_bool(
    ctx: &mut ZirLowerer<'_>,
    info: (ExprId, ParBoolOp, Vec<ExprId>, EdgeFact, Span),
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let (eid, op, operands, fact, span) = info;
    let is_and = op == ParBoolOp::And;
    if let Some(b) = static_absorbing_bool(ctx.typed, eid, op, &operands) {
        let v = ctx.emit_const(ctx.cur_region, ConstVal::Bool(b), fact, span);
        vals.push(v);
        return Ok(());
    }
    if ctx.typed.is_cryptosafe_full_scan_par_bool(eid) {
        work.push(LowerStep::ParBool(Box::new(
            ZirParBoolStep::FinishFullScan {
                is_and,
                count: operands.len(),
                fact,
                span,
            },
        )));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        for &opnd in operands.iter().rev() {
            work.push(LowerStep::EnterExpr(opnd));
        }
        return Ok(());
    }
    let Some((&first, rest)) = operands.split_first() else {
        return Ok(());
    };
    work.push(LowerStep::ParBool(Box::new(ZirParBoolStep::AfterOperand {
        is_and,
        rest: rest.to_vec(),
        fact,
        span,
    })));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(first));
    Ok(())
}

/// Steps one [`ZirParBoolStep`] frame during iterative ZIR lowering.
pub(crate) fn step_zir_par_bool(
    ctx: &mut ZirLowerer<'_>,
    step: ZirParBoolStep,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match step {
        ZirParBoolStep::AfterOperand {
            is_and,
            rest,
            fact,
            span,
        } => step_zir_after_operand(ctx, is_and, rest, fact, span, work, vals),
        ZirParBoolStep::CloseBranch {
            parent,
            branch_rid,
            mark,
            is_and,
            lhs_val,
            fact,
            span,
        } => step_zir_close_branch(
            ctx,
            (parent, branch_rid, mark, is_and, lhs_val, fact, span),
            vals,
        ),
        ZirParBoolStep::FinishFullScan {
            is_and,
            count,
            fact,
            span,
        } => step_zir_finish_full_scan(ctx, is_and, count, fact, span, vals),
    }
}

fn step_zir_after_operand(
    ctx: &mut ZirLowerer<'_>,
    is_and: bool,
    rest: Vec<ExprId>,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let lhs_val = pop_val(vals);
    let parent = ctx.cur_region;
    let mark = ctx.mark_scope();
    let (branch_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = branch_rid;
    work.push(LowerStep::ParBool(Box::new(ZirParBoolStep::CloseBranch {
        parent,
        branch_rid,
        mark,
        is_and,
        lhs_val,
        fact: fact.clone(),
        span,
    })));
    let Some((&next, tail)) = rest.split_first() else {
        return Ok(());
    };
    if !tail.is_empty() {
        work.push(LowerStep::ParBool(Box::new(ZirParBoolStep::AfterOperand {
            is_and,
            rest: tail.to_vec(),
            fact,
            span,
        })));
    }
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(next));
    Ok(())
}

fn step_zir_close_branch(
    ctx: &mut ZirLowerer<'_>,
    args: (RegionId, RegionId, ScopeMark, bool, ValueId, EdgeFact, Span),
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let (parent, branch_rid, mark, is_and, lhs_val, fact, span) = args;
    let rhs_val = pop_val(vals);
    ctx.set_region_results(branch_rid, &[rhs_val]);
    ctx.rollback_scope(mark);
    let (short_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let short_const = ctx.emit_const(
        short_rid,
        ConstVal::Bool(!is_and),
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    ctx.set_region_results(short_rid, &[short_const]);
    ctx.cur_region = parent;
    let branches = if is_and {
        [short_rid, branch_rid]
    } else {
        [branch_rid, short_rid]
    };
    let out = ctx.emit_gamma(parent, lhs_val, &[], &branches, &fact, span);
    vals.push(out);
    Ok(())
}

fn step_zir_finish_full_scan(
    ctx: &mut ZirLowerer<'_>,
    is_and: bool,
    count: usize,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let start = vals.len().saturating_sub(count);
    let items: Vec<ValueId> = vals.drain(start..).collect();
    let Some((&first, tail)) = items.split_first() else {
        return Ok(());
    };
    let mut acc = first;
    for &rhs in tail {
        let (true_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (false_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        if is_and {
            let f = ctx.emit_const(
                false_rid,
                ConstVal::Bool(false),
                EdgeFact::typed(ZirType::Bool),
                span,
            );
            ctx.set_region_results(false_rid, &[f]);
            ctx.set_region_results(true_rid, &[rhs]);
        } else {
            let t = ctx.emit_const(
                true_rid,
                ConstVal::Bool(true),
                EdgeFact::typed(ZirType::Bool),
                span,
            );
            ctx.set_region_results(false_rid, &[rhs]);
            ctx.set_region_results(true_rid, &[t]);
        }
        acc = ctx.emit_gamma(
            ctx.cur_region,
            acc,
            &[],
            &[false_rid, true_rid],
            &fact,
            span,
        );
    }
    vals.push(acc);
    Ok(())
}

/// Schedules iterative `zed-kernel` lowering for `Expr::ParBool`.
pub(crate) fn enter_kpar_bool(
    ctx: &mut KernelLowerer<'_>,
    eid: ExprId,
    op: ParBoolOp,
    operands: Vec<ExprId>,
    span: Span,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let is_and = op == ParBoolOp::And;
    if let Some(b) = static_absorbing_bool(ctx.typed, eid, op, &operands) {
        vals.push(ctx.arena.alloc_spanned(Term::Lit(Value::Bool(b)), span));
        return Ok(());
    }
    let full_scan = ctx.typed.is_cryptosafe_full_scan_par_bool(eid);
    work.push(KStep::ParBool(Box::new(KParBoolStep::Finish {
        is_and,
        full_scan,
        count: operands.len(),
        span,
    })));
    work.push(KStep::PopNonTail);
    for &opnd in operands.iter().rev() {
        work.push(KStep::EnterExpr(opnd));
    }
    work.push(KStep::PushNonTail);
    Ok(())
}

/// Steps one [`KParBoolStep`] frame during iterative `zed-kernel` lowering.
pub(crate) fn step_kpar_bool(
    ctx: &mut KernelLowerer<'_>,
    step: KParBoolStep,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let KParBoolStep::Finish {
        is_and,
        full_scan,
        count,
        span,
    } = step;
    let items = drain_terms(vals, count);
    if full_scan {
        let syms: Vec<zed_intern::SymId> = (0..items.len()).map(|_| ctx.fresh_sym()).collect();
        let vars: Vec<TermId> = syms
            .iter()
            .map(|&s| ctx.arena.alloc_spanned(Term::Var(s), span))
            .collect();
        let mut body = fold_kpar_bool_terms(ctx, is_and, &vars, span);
        for (&sym, &val) in syms.iter().zip(&items).rev() {
            let guarded = wrap_atom_passthrough(ctx, sym, body, span);
            body = ctx.arena.alloc_spanned(
                Term::Let {
                    name: sym,
                    value: val,
                    body: guarded,
                },
                span,
            );
        }
        vals.push(body);
        return Ok(());
    }
    vals.push(fold_kpar_bool_terms(ctx, is_and, &items, span));
    Ok(())
}

fn fold_kpar_bool_terms(
    ctx: &mut KernelLowerer<'_>,
    is_and: bool,
    items: &[TermId],
    span: Span,
) -> TermId {
    let Some((&last, init)) = items.split_last() else {
        return ctx
            .arena
            .alloc_spanned(Term::Lit(Value::Bool(is_and)), span);
    };
    let mut acc = last;
    for &lhs in init.iter().rev() {
        let short = ctx
            .arena
            .alloc_spanned(Term::Lit(Value::Bool(!is_and)), span);
        let (then_br, else_br) = if is_and { (acc, short) } else { (short, acc) };
        acc = ctx.arena.alloc_spanned(
            Term::If {
                cond: lhs,
                then_br,
                else_br,
            },
            span,
        );
    }
    acc
}
