//! Kernel-oracle emission of the unit pass's runtime rewrites
//! ([`crate::unit_rewrite::UnitRewrite`]), mirroring
//! [`crate::elab::lower_unit_rw`] for the ZIR path. The kernel has one float
//! type (`f64`), so `f32` constants are widened exactly as kernel float
//! literals are.

#![forbid(unsafe_code)]

use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::CanonF64;
use zed_span::Span;
use zed_syntax::ast::ExprId;

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KStep, drain_terms, pop_term};
use crate::elab::lower_unit_rw::{UnitRwStep, is_builtin_to};
use crate::unit_rewrite::{RwConst, RwNode, RwOp, UnitRewrite};

impl KernelLowerer<'_> {
    /// Enters `eid`, applying its unit rewrite when one is recorded.
    pub(crate) fn enter_unit_rw(
        &mut self,
        eid: ExprId,
        work: &mut Vec<KStep>,
        vals: &mut Vec<TermId>,
    ) -> Result<(), ElabError> {
        if enter(self, eid, work)? {
            return Ok(());
        }
        self.enter_kexpr(eid, work, vals)
    }

    /// Runs one unit-rewrite worklist step.
    pub(crate) fn run_unit_rw(
        &mut self,
        step: UnitRwStep,
        work: &mut Vec<KStep>,
        vals: &mut Vec<TermId>,
    ) -> Result<(), ElabError> {
        match step {
            UnitRwStep::EnterRaw(eid) => self.enter_kexpr(eid, work, vals),
            UnitRwStep::Finish(eid) => {
                finish(self, eid, vals);
                Ok(())
            }
        }
    }
}

fn enter(
    ctx: &mut KernelLowerer<'_>,
    eid: ExprId,
    work: &mut Vec<KStep>,
) -> Result<bool, ElabError> {
    let Some(rw) = ctx.typed.unit_rewrite(eid) else {
        if is_builtin_to(ctx.ast, ctx.interner, ctx.typed, eid) {
            return Err(ElabError::UnsupportedExpr {
                kind: "unit conversion `.to` without a checked unit plan",
                span: ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic),
            });
        }
        return Ok(false);
    };
    let operands = match rw {
        UnitRewrite::Value { .. } => vec![eid],
        other => other.operands(),
    };
    work.push(KStep::UnitRw(UnitRwStep::Finish(eid)));
    work.push(KStep::PopNonTail);
    for &op in operands.iter().rev() {
        work.push(KStep::UnitRw(UnitRwStep::EnterRaw(op)));
    }
    work.push(KStep::PushNonTail);
    Ok(true)
}

fn finish(ctx: &mut KernelLowerer<'_>, eid: ExprId, vals: &mut Vec<TermId>) {
    let Some(rw) = ctx.typed.unit_rewrite(eid) else {
        return;
    };
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    let inputs = match rw {
        UnitRewrite::Value { .. } => vec![pop_term(vals)],
        other => drain_terms(vals, other.operands().len()),
    };
    let mut out: Vec<TermId> = Vec::with_capacity(rw.prog().nodes.len());
    for node in &rw.prog().nodes {
        let t = match node {
            RwNode::Input(i) => inputs.get(usize::from(*i)).copied().unwrap_or(TermId(0)),
            RwNode::Const(c) => ctx.arena.alloc_spanned(Term::Lit(kernel_const(c)), span),
            RwNode::Prim(op, a, b) => {
                let at = |k: u16| out.get(usize::from(k)).copied().unwrap_or(TermId(0));
                let args = if op.is_unary() {
                    vec![at(*a)]
                } else {
                    vec![at(*a), at(*b)]
                };
                let prim = kernel_prim(*op);
                ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
            }
        };
        out.push(t);
    }
    vals.push(out.last().copied().unwrap_or(TermId(0)));
}

fn kernel_const(c: &RwConst) -> Value {
    match c {
        RwConst::Int(n) => Value::Int(n.clone()),
        RwConst::Rat(r) => Value::Rat(r.clone()),
        RwConst::F64(b) => Value::F64(CanonF64::new(f64::from_bits(*b))),
        RwConst::F32(b) => Value::F64(CanonF64::new(f64::from(f32::from_bits(*b)))),
        RwConst::Bool(b) => Value::Bool(*b),
        RwConst::Str(s) => Value::Str(s.clone()),
        RwConst::Atom(s) => Value::Atom {
            name: *s,
            payload: Vec::new(),
        },
    }
}

/// Kernel primitive for `op` (`RwOp::Div` is emitted only for integer `BitToByteCeil`).
const fn kernel_prim(op: RwOp) -> Prim {
    match op {
        RwOp::Add => Prim::Add,
        RwOp::Mul => Prim::Mul,
        RwOp::Div => Prim::Div,
        RwOp::Neg => Prim::Neg,
        RwOp::Lt => Prim::Lt,
        RwOp::Le => Prim::Le,
        RwOp::Eq => Prim::Eq,
        RwOp::Ne => Prim::Ne,
    }
}
