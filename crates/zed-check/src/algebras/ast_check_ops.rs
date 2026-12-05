//! Power, reduction, and array-literal finishing helpers backing
//! [`super::ast_check_expr`] (each function `<= 70` LOC).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::{Bound, Interval};
use zed_span::Span;
use zed_syntax::ast::{BinOp, Expr, ExprId};

use super::ast_check::{AstBindingType, literal_int_val};
use super::ast_check_expr::ExprEvalCtx;
use super::elem_ops::{ElementaryFn, check_elementary_call};
use super::laws::check_reduction_op;
use super::model::{
    AlgebraBinOp, AlgebraType, DivisionAlgebraKind, ReductionKind, ReductionOp, ScalarCarrier,
};
use super::ops::{check_algebra_binary, fmt_opt_unit, normalize_algebra_unit};
use super::{E_ALG_INVALID_OP, E_ALG_UNIT_MISMATCH};

impl ExprEvalCtx<'_> {
    pub(super) fn finish_pow(
        &mut self,
        eid: ExprId,
        lt: &AlgebraType,
        l_iv: Option<Interval>,
        rhs: Option<AstBindingType>,
        rhs_id: ExprId,
        span: Span,
    ) {
        let Some(AstBindingType::Algebra {
            ty: rt,
            interval: r_iv,
        }) = rhs
        else {
            self.vals.push(None);
            return;
        };
        let ru = match normalize_algebra_unit(rt.unit.as_ref(), self.env, self.interner, span) {
            Ok(u) => u,
            Err(d) => {
                self.report.diagnostics.push(*d);
                self.vals.push(None);
                return;
            }
        };
        if ru.is_some() {
            self.report.diagnostics.push(DiagDoc::error(
                E_ALG_UNIT_MISMATCH,
                span,
                format!(
                    "power exponent must be dimensionless `1`, found `{}`",
                    fmt_opt_unit(ru.as_ref(), self.env, self.interner),
                ),
            ));
            self.vals.push(None);
            return;
        }
        if rt.kind == DivisionAlgebraKind::Real
            && rt.carrier == ScalarCarrier::Int
            && let Some(exp) = literal_int_val(self.ast, self.interner, rhs_id)
                .and_then(|v| v.to_i128())
                .and_then(|v| i64::try_from(v).ok())
        {
            self.record_alg_result(
                eid,
                check_algebra_binary(
                    AlgebraBinOp::PowInt(exp),
                    lt,
                    &rt,
                    self.env,
                    self.interner,
                    span,
                ),
            );
            return;
        }
        self.finish_runtime_pow(eid, lt, l_iv, rt, r_iv, span);
    }

    fn finish_runtime_pow(
        &mut self,
        eid: ExprId,
        lt: &AlgebraType,
        l_iv: Option<Interval>,
        rt: AlgebraType,
        r_iv: Option<Interval>,
        span: Span,
    ) {
        if lt.kind == DivisionAlgebraKind::Real && lt.carrier.is_float() && rt.carrier.is_float() {
            let res = check_elementary_call(
                ElementaryFn::Pow,
                &[lt.clone(), rt],
                &[l_iv, r_iv],
                self.env,
                self.interner,
                span,
            )
            .map(|r| r.ty);
            self.record_alg_result(eid, res);
            return;
        }
        if rt.kind != DivisionAlgebraKind::Real || rt.carrier != ScalarCarrier::Int {
            self.report.diagnostics.push(DiagDoc::error(
                E_ALG_INVALID_OP,
                span,
                format!(
                    "power exponent on `{}` must be scalar `int`, found `{}` ({})",
                    lt.kind.display_name(),
                    rt.kind.display_name(),
                    rt.carrier.display_name(),
                ),
            ));
            self.vals.push(None);
            return;
        }
        self.finish_runtime_int_pow(eid, lt, r_iv.as_ref(), span);
    }

    fn finish_runtime_int_pow(
        &mut self,
        eid: ExprId,
        lt: &AlgebraType,
        r_iv: Option<&Interval>,
        span: Span,
    ) {
        let lu = match normalize_algebra_unit(lt.unit.as_ref(), self.env, self.interner, span) {
            Ok(u) => u,
            Err(d) => {
                self.report.diagnostics.push(*d);
                self.vals.push(None);
                return;
            }
        };
        if lu.is_some() {
            self.report.diagnostics.push(DiagDoc::error(
                E_ALG_UNIT_MISMATCH,
                span,
                format!(
                    "runtime exponent requires dimensionless base `1`, found `{}`",
                    fmt_opt_unit(lu.as_ref(), self.env, self.interner),
                ),
            ));
            self.vals.push(None);
            return;
        }
        if !lt.carrier.supports_exact_div()
            && !r_iv
                .and_then(Interval::lo)
                .is_some_and(|b| matches!(b, Bound::Finite(v) if !v.is_negative()))
        {
            self.report.diagnostics.push(DiagDoc::error(
                E_ALG_INVALID_OP,
                span,
                "potentially negative runtime integer exponent requires `rat` or float carrier, not `int`",
            ));
            self.vals.push(None);
            return;
        }
        self.push_resolved(
            eid,
            AstBindingType::Algebra {
                ty: AlgebraType {
                    kind: lt.kind,
                    carrier: lt.carrier,
                    unit: None,
                },
                interval: None,
            },
        );
    }

    pub(super) fn finish_reduce(
        &mut self,
        eid: ExprId,
        lhs: Option<AstBindingType>,
        rhs_id: ExprId,
        span: Span,
    ) {
        let Some(AstBindingType::Array { elem, .. }) = lhs else {
            self.vals.push(None);
            return;
        };
        let red_op = match self.ast.expr(rhs_id) {
            Some(Expr::OpFunc(BinOp::Add)) => ReductionOp::Add,
            Some(Expr::OpFunc(BinOp::Mul)) => ReductionOp::Mul,
            _ => {
                self.vals.push(None);
                return;
            }
        };
        match check_reduction_op(&elem, ReductionKind::UnorderedReduce, red_op, false, span) {
            Ok(dec) => {
                self.report.reduction_decisions.insert(eid, dec);
                self.push_resolved(
                    eid,
                    AstBindingType::Algebra {
                        ty: elem,
                        interval: None,
                    },
                );
            }
            Err(d) => {
                self.report.diagnostics.push(*d);
                self.vals.push(None);
            }
        }
    }

    pub(super) fn finish_array(&mut self, eid: ExprId, count: usize, span: Span) {
        let start = self.vals.len().saturating_sub(count);
        let elems: Vec<Option<AstBindingType>> = self.vals.drain(start..).collect();
        let mut first: Option<AlgebraType> = None;
        for b in elems.iter().flatten() {
            let Some(ty) = b.as_algebra() else {
                continue;
            };
            if let Some(ref base) = first {
                if let Err(d) =
                    check_algebra_binary(AlgebraBinOp::Add, base, ty, self.env, self.interner, span)
                {
                    self.report.diagnostics.push(*d);
                    self.vals.push(None);
                    return;
                }
            } else {
                first = Some(ty.clone());
            }
        }
        if let Some(elem) = first {
            self.push_resolved(
                eid,
                AstBindingType::Array {
                    elem,
                    len: Some(count),
                },
            );
        } else {
            self.vals.push(None);
        }
    }
}
