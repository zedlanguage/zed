//! ZIR emission of the unit pass's runtime rewrites
//! ([`crate::unit_rewrite::UnitRewrite`]).
//!
//! [`intercept`] runs on every popped worklist step of
//! [`crate::elab::lower_expr::lower_expr_iter`]. An expression with a recorded
//! rewrite is replaced by its operands followed by the rewrite program. A
//! built-in `.to("unit")` call without a recorded rewrite is refused, so an
//! unchecked conversion never reaches code generation.

#![forbid(unsafe_code)]

use zed_num::{CanonF32, CanonF64};
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_zir::{ConstVal, EdgeFact, PrimOp, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals, pop_val};
use crate::unit_rewrite::{RwConst, RwNode, RwOp, UnitRewrite};

/// Unit-rewrite worklist steps.
#[derive(Clone, Copy, Debug)]
pub(crate) enum UnitRwStep {
    /// Enter `ExprId` without consulting the rewrite table.
    EnterRaw(ExprId),
    /// Pop the operands of `ExprId`'s rewrite and emit its program.
    Finish(ExprId),
}

/// Handles unit-rewrite steps. Returns the step to run normally, or `None`
/// when the step was consumed here.
pub(crate) fn intercept(
    ctx: &mut ZirLowerer<'_>,
    step: LowerStep,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<Option<LowerStep>, ElabError> {
    match step {
        LowerStep::EnterExpr(eid) => enter(ctx, eid, work).map(|done| (!done).then_some(step)),
        LowerStep::UnitRw(UnitRwStep::EnterRaw(eid)) => Ok(Some(LowerStep::EnterExpr(eid))),
        LowerStep::UnitRw(UnitRwStep::Finish(eid)) => {
            finish(ctx, eid, vals);
            Ok(None)
        }
        other => Ok(Some(other)),
    }
}

fn enter(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    work: &mut Vec<LowerStep>,
) -> Result<bool, ElabError> {
    let Some(rw) = ctx.typed.unit_rewrite(eid) else {
        return reject_unplanned_to(ctx, eid).map(|()| false);
    };
    let operands = match rw {
        UnitRewrite::Value { .. } => vec![eid],
        other => other.operands(),
    };
    work.push(LowerStep::UnitRw(UnitRwStep::Finish(eid)));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for &op in operands.iter().rev() {
        work.push(LowerStep::UnitRw(UnitRwStep::EnterRaw(op)));
    }
    Ok(true)
}

/// Refuses a built-in `x.to("unit")` call that the unit pass did not plan.
pub(crate) fn reject_unplanned_to(ctx: &ZirLowerer<'_>, eid: ExprId) -> Result<(), ElabError> {
    if is_builtin_to(ctx.ast, ctx.interner, ctx.typed, eid) {
        return Err(ElabError::UnsupportedExpr {
            kind: "unit conversion `.to` without a checked unit plan",
            span: ctx.ast.expr_span(eid).unwrap_or(Span::synthetic()),
        });
    }
    Ok(())
}

/// `true` for a `.to` method call that resolved to no user callee.
pub(crate) fn is_builtin_to(
    ast: &zed_syntax::ast::AstArena,
    interner: &zed_intern::Interner,
    typed: &crate::env::TypedUnit,
    eid: ExprId,
) -> bool {
    matches!(ast.expr(eid), Some(Expr::MethodCall { method, .. })
        if interner.resolve(*method) == Some("to"))
        && typed.selected_calls.get(eid.0).is_none()
}

fn finish(ctx: &mut ZirLowerer<'_>, eid: ExprId, vals: &mut Vec<ValueId>) {
    let Some(rw) = ctx.typed.unit_rewrite(eid) else {
        return;
    };
    let span = ctx.ast.expr_span(eid).unwrap_or(Span::synthetic());
    let typed = ctx.typed;
    let num_fact = ctx.ty_cache.lower_opt(&typed.arena, Some(rw.carrier()));
    let bool_fact = ctx
        .ty_cache
        .lower_opt(&typed.arena, Some(typed.arena.bool_ty));
    let inputs = match rw {
        UnitRewrite::Value { .. } => vec![pop_val(vals)],
        other => drain_vals(vals, other.operands().len()),
    };
    let mut out: Vec<ValueId> = Vec::with_capacity(rw.prog().nodes.len());
    for node in &rw.prog().nodes {
        let v = match node {
            RwNode::Input(i) => inputs.get(usize::from(*i)).copied().unwrap_or(ValueId(0)),
            RwNode::Const(c) => {
                let fact = match c {
                    RwConst::Bool(_) => bool_fact.clone(),
                    RwConst::Atom(sym) => EdgeFact::typed(ZirType::Atom(Some(*sym))),
                    _ => num_fact.clone(),
                };
                ctx.emit_const(ctx.cur_region, zir_const(c), fact, span)
            }
            RwNode::Prim(op, a, b) => {
                let at = |k: u16| out.get(usize::from(k)).copied().unwrap_or(ValueId(0));
                let args = if op.is_unary() {
                    vec![at(*a)]
                } else {
                    vec![at(*a), at(*b)]
                };
                let fact = if op.yields_bool() {
                    bool_fact.clone()
                } else {
                    num_fact.clone()
                };
                ctx.emit_prim(ctx.cur_region, zir_prim(*op), &args, fact, span)
            }
        };
        out.push(v);
    }
    vals.push(out.last().copied().unwrap_or(ValueId(0)));
}

fn zir_const(c: &RwConst) -> ConstVal {
    match c {
        RwConst::Int(n) => ConstVal::Int(n.clone()),
        RwConst::Rat(r) => ConstVal::Rat(r.clone()),
        RwConst::F64(b) => ConstVal::F64(CanonF64::new(f64::from_bits(*b))),
        RwConst::F32(b) => ConstVal::F32(CanonF32::new(f32::from_bits(*b))),
        RwConst::Bool(b) => ConstVal::Bool(*b),
        RwConst::Str(s) => ConstVal::Str(s.clone()),
        RwConst::Atom(s) => ConstVal::Atom(*s),
    }
}

const fn zir_prim(op: RwOp) -> PrimOp {
    match op {
        RwOp::Add => PrimOp::Add,
        RwOp::Mul => PrimOp::Mul,
        RwOp::Div => PrimOp::Div,
        RwOp::Neg => PrimOp::Neg,
        RwOp::Lt => PrimOp::Lt,
        RwOp::Le => PrimOp::Le,
        RwOp::Eq => PrimOp::Eq,
        RwOp::Ne => PrimOp::Ne,
    }
}
