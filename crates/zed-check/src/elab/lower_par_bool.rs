//! Iterative ZIR and `zed-kernel` lowering for flat N-ary parallel boolean
//! expressions (`&&&` / `|||`), preserving symmetric compile-time constant
//! folding and `@cryptosafe` eager full-scan evaluation (`design/03-02 §2.6`).

#![forbid(unsafe_code)]

use zed_kernel::{ParBoolOp as KernelParBoolOp, Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{ExprId, ParBoolOp};
use zed_zir::{
    ConstVal, EdgeFact, NodeId, ParBoolOp as ZirParBoolOp, RegionId, RegionKind, ValueId,
};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KStep, drain_terms};
use crate::elab::lower_expr_step::{LowerStep, ScopeMark, ZirLowerer, pop_val};

/// Iterative worklist frame for flat N-ary ZIR lowering of `Expr::ParBool`.
pub(crate) enum ZirParBoolStep {
    /// Closes the active [`RegionKind::ParBoolBranch`] child region, opens the
    /// next operand branch, or emits the single flat N-ary `NodeKind::ParBool`
    /// node once all branches have been lowered.
    NextBranch {
        parent: RegionId,
        op: ZirParBoolOp,
        full_scan: bool,
        cur_branch: RegionId,
        cur_mark: ScopeMark,
        done_branches: Vec<RegionId>,
        remaining: Vec<ExprId>,
        fact: EdgeFact,
        span: Span,
    },
}

/// Iterative worklist frame for `zed-kernel` lowering of `Expr::ParBool`.
pub(crate) enum KParBoolStep {
    /// Emits a single flat N-ary [`Term::ParBool`] node from `count` lowered operands.
    Finish {
        op: KernelParBoolOp,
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
    let absorb = op == ParBoolOp::Or;
    let absorb_ty = if absorb {
        typed.arena.bool_true
    } else {
        typed.arena.bool_false
    };
    (typed.expr_type(eid) == Some(absorb_ty)).then_some(absorb)
}

/// Schedules iterative flat N-ary ZIR lowering for `Expr::ParBool`.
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
    let Some((&first, rest)) = operands.split_first() else {
        let v = ctx.emit_const(ctx.cur_region, ConstVal::Bool(is_and), fact, span);
        vals.push(v);
        return Ok(());
    };
    let full_scan = ctx.typed.is_cryptosafe_full_scan_par_bool(eid);
    let zir_op = if is_and {
        ZirParBoolOp::And
    } else {
        ZirParBoolOp::Or
    };
    let parent = ctx.cur_region;
    let cur_mark = ctx.mark_scope();
    let (cur_branch, _) = ctx.create_region(RegionKind::ParBoolBranch, &[]);
    ctx.cur_region = cur_branch;
    work.push(LowerStep::ParBool(Box::new(ZirParBoolStep::NextBranch {
        parent,
        op: zir_op,
        full_scan,
        cur_branch,
        cur_mark,
        done_branches: Vec::with_capacity(operands.len()),
        remaining: rest.to_vec(),
        fact,
        span,
    })));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(first));
    Ok(())
}

/// Steps one [`ZirParBoolStep`] frame during iterative flat N-ary ZIR lowering.
pub(crate) fn step_zir_par_bool(
    ctx: &mut ZirLowerer<'_>,
    step: ZirParBoolStep,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let ZirParBoolStep::NextBranch {
        parent,
        op,
        full_scan,
        cur_branch,
        cur_mark,
        mut done_branches,
        remaining,
        fact,
        span,
    } = step;
    let val = pop_val(vals);
    ctx.set_region_results(cur_branch, &[val]);
    ctx.rollback_scope(cur_mark);
    done_branches.push(cur_branch);
    if let Some((&next, tail)) = remaining.split_first() {
        let next_mark = ctx.mark_scope();
        let (next_branch, _) = ctx.create_region(RegionKind::ParBoolBranch, &[]);
        ctx.cur_region = next_branch;
        work.push(LowerStep::ParBool(Box::new(ZirParBoolStep::NextBranch {
            parent,
            op,
            full_scan,
            cur_branch: next_branch,
            cur_mark: next_mark,
            done_branches,
            remaining: tail.to_vec(),
            fact,
            span,
        })));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(next));
        return Ok(());
    }
    ctx.cur_region = parent;
    let res = ctx
        .builder
        .emit_par_bool(parent, op, full_scan, &[], &done_branches, fact, span);
    let out = ctx.try_zir(res, (NodeId(0), ValueId(0))).1;
    vals.push(out);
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
    if let Some(b) = static_absorbing_bool(ctx.typed, eid, op, &operands) {
        vals.push(ctx.arena.alloc_spanned(Term::Lit(Value::Bool(b)), span));
        return Ok(());
    }
    let full_scan = ctx.typed.is_cryptosafe_full_scan_par_bool(eid);
    let kop = match op {
        ParBoolOp::And => KernelParBoolOp::And,
        ParBoolOp::Or => KernelParBoolOp::Or,
    };
    work.push(KStep::ParBool(Box::new(KParBoolStep::Finish {
        op: kop,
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
        op,
        full_scan,
        count,
        span,
    } = step;
    let operands = drain_terms(vals, count);
    let tid = ctx.arena.alloc_spanned(
        Term::ParBool {
            op,
            full_scan,
            operands,
        },
        span,
    );
    vals.push(tid);
    Ok(())
}
