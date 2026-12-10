//! Modular ZIR + `zed-kernel` elaboration for surface `Stream(T)`, `ZSet(K, V)`,
//! `.window(...)`, `delay`, `integrate`, `differentiate`, `stream_join`,
//! `nested_fix`, and scoped wave operations (`R5-02a`, `R5-03`).
//!
//! Emits `PrimOp::DbspApply` (ZIR), `Prim::DbspApply` (`zed-kernel`), and
//! populates `ZirModule.stream_plans` via `StreamPlanCollector`.

#![forbid(unsafe_code)]

use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr};
use zed_zir::{ConstVal, EdgeFact, PrimOp, ValueId, ZirType};

use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KStep, drain_terms};
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals};
pub(crate) use crate::elab::lower_stream_plan::StreamPlanCollector;
use crate::elab::{ArgSource, ElabError};
use crate::stream_ops::{StreamOpKind, StreamOpPlan};

/// Worklist completion frame for ZIR lowering of a checked DBSP / stream op.
pub(crate) struct StreamStep {
    pub(crate) plan: StreamOpPlan,
    pub(crate) count: usize,
    pub(crate) fact: EdgeFact,
    pub(crate) span: Span,
}

/// Worklist completion frame for `zed-kernel` lowering of a checked DBSP / stream op.
pub(crate) struct KStreamStep {
    pub(crate) plan: StreamOpPlan,
    pub(crate) count: usize,
    pub(crate) span: Span,
}

/// Enqueues ZIR lowering for a checked [`StreamOpPlan`] call or method call.
pub(crate) fn enter_stream_op(
    ctx: &mut ZirLowerer<'_>,
    plan: StreamOpPlan,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let sources = collect_stream_sources(expr, span)?;
    work.push(LowerStep::Stream(Box::new(StreamStep {
        plan,
        count: sources.len(),
        fact,
        span,
    })));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in sources.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
    Ok(())
}

/// Completes ZIR lowering for one [`StreamStep`], emitting `PrimOp::DbspApply`
/// and recording the corresponding stage(s) in `ctx.stream_plans`.
pub(crate) fn run_stream_step(
    ctx: &mut ZirLowerer<'_>,
    step: StreamStep,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let args = drain_vals(vals, step.count);
    let r = ctx.cur_region;
    let op_v = ctx.emit_const(
        r,
        ConstVal::Int(Int::from(step.plan.kind.code())),
        EdgeFact::typed(ZirType::Int),
        step.span,
    );
    let unit_v = |c: &mut ZirLowerer<'_>| {
        c.emit_const(r, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), step.span)
    };
    let a = match args.first().copied() {
        Some(v) => v,
        None => unit_v(ctx),
    };
    let b = match args.get(1).copied() {
        Some(v) => v,
        None => unit_v(ctx),
    };
    let c = match args.get(2).copied() {
        Some(v) => v,
        None if step.plan.kind == StreamOpKind::StreamWindow => ctx.emit_const(
            r,
            ConstVal::Int(Int::zero()),
            EdgeFact::typed(ZirType::Int),
            step.span,
        ),
        None => unit_v(ctx),
    };
    let out = ctx.emit_prim(r, PrimOp::DbspApply, &[op_v, a, b, c], step.fact, step.span);
    ctx.stream_plans.record(r, step.plan, &args, out);
    vals.push(out);
    Ok(())
}

/// Enqueues `zed-kernel` lowering for a checked [`StreamOpPlan`] expression.
pub(crate) fn enter_kstream_op(
    plan: StreamOpPlan,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let sources = collect_stream_sources(expr, span)?;
    work.push(KStep::Stream(Box::new(KStreamStep {
        plan,
        count: sources.len(),
        span,
    })));
    work.push(KStep::PopNonTail);
    for src in sources.into_iter().rev() {
        work.push(KStep::EvalArg(src));
    }
    work.push(KStep::PushNonTail);
    Ok(())
}

/// Completes `zed-kernel` lowering for one [`KStreamStep`], emitting `Prim::DbspApply`.
pub(crate) fn run_kstream_step(
    ctx: &mut KernelLowerer<'_>,
    step: KStreamStep,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let args = drain_terms(vals, step.count);
    let op_t = ctx.arena.alloc_spanned(
        Term::Lit(Value::Int(Int::from(step.plan.kind.code()))),
        step.span,
    );
    let mk_unit =
        |c: &mut KernelLowerer<'_>| c.arena.alloc_spanned(Term::Lit(Value::Unit), step.span);
    let a = match args.first().copied() {
        Some(v) => v,
        None => mk_unit(ctx),
    };
    let b = match args.get(1).copied() {
        Some(v) => v,
        None => mk_unit(ctx),
    };
    let c = match args.get(2).copied() {
        Some(v) => v,
        None if step.plan.kind == StreamOpKind::StreamWindow => ctx
            .arena
            .alloc_spanned(Term::Lit(Value::Int(Int::zero())), step.span),
        None => mk_unit(ctx),
    };
    let out = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::DbspApply,
            args: vec![op_t, a, b, c],
        },
        step.span,
    );
    vals.push(out);
    Ok(())
}

fn collect_stream_sources(expr: Expr, span: Span) -> Result<Vec<ArgSource>, ElabError> {
    match expr {
        Expr::Call { args, .. } => Ok(args_to_sources(&args)),
        Expr::MethodCall { receiver, args, .. } => {
            let mut out = Vec::with_capacity(args.len() + 1);
            out.push(ArgSource::Expr(receiver));
            out.extend(args_to_sources(&args));
            Ok(out)
        }
        _ => Err(ElabError::UnsupportedExpr {
            kind: "invalid stream/DBSP call expression",
            span,
        }),
    }
}

fn args_to_sources(args: &[CallArg]) -> Vec<ArgSource> {
    args.iter()
        .filter_map(|a| {
            if let Some(e) = a.value {
                Some(ArgSource::Expr(e))
            } else {
                a.label.map(|sym| ArgSource::Pun {
                    sym,
                    span: a.span,
                    site: None,
                })
            }
        })
        .collect()
}
