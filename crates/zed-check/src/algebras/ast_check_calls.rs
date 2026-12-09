//! Call and facet-attachment handlers backing [`super::ast_check_expr`].

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::Unit;
use zed_domains::{Bound, Interval};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};

use super::E_ALG_INVALID_OP;
use super::ast_check::AstBindingType;
use super::ast_check_expr::ExprEvalCtx;
use super::elem_ops::{ElementaryFn, check_elementary_call};
use super::int_ops::{ExactIntOp, check_exact_int_domain_call};
use super::laws::{check_reassociation_allowed, check_reduction_op, embed_same_carrier};
use super::model::{
    AlgebraType, AlgebraUnaryOp, DivisionAlgebraKind, ReductionDecision, ReductionKind,
    ReductionOp, ScalarCarrier,
};
use super::ops::{check_algebra_unary, check_component_units, normalize_algebra_unit};

pub(super) fn is_recognized_algebra_fn(name: &str) -> bool {
    matches!(
        name,
        "complex"
            | "quat"
            | "quat4"
            | "oct"
            | "oct8"
            | "conj"
            | "normSq"
            | "abs"
            | "alg_abs"
            | "inv"
            | "re"
            | "im"
            | "foldl"
            | "foldr"
            | "reassociate_add"
            | "reassociate_mul"
    ) || ExactIntOp::from_name(name).is_some()
        || ElementaryFn::from_name(name).is_some()
}

impl ExprEvalCtx<'_> {
    pub(super) fn finish_call(
        &mut self,
        eid: ExprId,
        callee_sym: Option<SymId>,
        name: &str,
        arg_count: usize,
        span: Span,
    ) {
        let start = self.vals.len().saturating_sub(arg_count);
        let args: Vec<Option<AstBindingType>> = self.vals.drain(start..).collect();
        let shadowed = callee_sym.and_then(|s| self.fn_rets.get(&(s, args.len())).cloned());
        match name {
            "complex" | "quat" | "quat4" | "oct" | "oct8" => {
                self.finish_ctor_call(eid, name, &args, span);
            }
            "conj" | "normSq" | "abs" | "alg_abs" | "inv" | "re" | "im" => {
                self.finish_unary_call(eid, name, &args, span);
            }
            "foldl" | "foldr" => self.finish_fold_call(eid, name, &args, span),
            "reassociate_add" | "reassociate_mul" => {
                self.finish_reassoc_call(eid, name, &args, span);
            }
            _ => {
                if let Some(op) = ExactIntOp::from_name(name)
                    && (args.len() == op.arity() || shadowed.is_none())
                {
                    self.finish_exact_int_call(eid, op, &args, span);
                } else if let Some(efn) = ElementaryFn::from_name(name)
                    && (args.len() == efn.arity() || shadowed.is_none())
                {
                    self.finish_elem_call(eid, efn, &args, span);
                } else if let Some(Some(ret)) = shadowed {
                    self.push_resolved(eid, ret);
                } else {
                    self.vals.push(None);
                }
            }
        }
    }

    fn finish_ctor_call(
        &mut self,
        eid: ExprId,
        name: &str,
        args: &[Option<AstBindingType>],
        span: Span,
    ) {
        let kind = match name {
            "complex" => DivisionAlgebraKind::Complex,
            "quat" | "quat4" => DivisionAlgebraKind::Quat,
            _ => DivisionAlgebraKind::Oct,
        };
        let Some(Some(AstBindingType::Algebra { ty: re_ty, .. })) = args.first() else {
            self.vals.push(None);
            return;
        };
        if re_ty.kind != DivisionAlgebraKind::Real {
            self.report.diagnostics.push(DiagDoc::error(
                E_ALG_INVALID_OP,
                span,
                format!(
                    "`{name}` real component must be a scalar `Real`, found `{}`",
                    re_ty.kind.display_name(),
                ),
            ));
            self.vals.push(None);
            return;
        }
        let (im_carrier, im_units) =
            match collect_ctor_im_parts(name, kind, re_ty.carrier, args, span) {
                Ok(parts) => parts,
                Err(d) => {
                    self.report.diagnostics.push(*d);
                    self.vals.push(None);
                    return;
                }
            };
        let dummy_im = AlgebraType::real(im_carrier);
        if let Err(d) = embed_same_carrier(re_ty, &dummy_im, span) {
            self.report.diagnostics.push(*d);
            self.vals.push(None);
            return;
        }
        let res = check_component_units(
            kind,
            re_ty.carrier,
            re_ty.unit.as_ref(),
            &im_units,
            self.env,
            self.interner,
            span,
        );
        self.record_alg_result(eid, res);
    }

    fn finish_unary_call(
        &mut self,
        eid: ExprId,
        name: &str,
        args: &[Option<AstBindingType>],
        span: Span,
    ) {
        let Some(Some(AstBindingType::Algebra { ty, .. })) = args.first() else {
            self.vals.push(None);
            return;
        };
        let op = match name {
            "conj" => AlgebraUnaryOp::Conj,
            "normSq" => AlgebraUnaryOp::NormSq,
            "abs" | "alg_abs" => AlgebraUnaryOp::Abs,
            "inv" => AlgebraUnaryOp::Inv,
            "re" => AlgebraUnaryOp::Re,
            _ => AlgebraUnaryOp::Im,
        };
        let res = check_algebra_unary(op, ty, self.env, self.interner, span);
        if op == AlgebraUnaryOp::Im
            && matches!(
                ty.kind,
                DivisionAlgebraKind::Quat | DivisionAlgebraKind::Oct
            )
        {
            match res {
                Ok(elem) => self.push_resolved(
                    eid,
                    AstBindingType::Array {
                        elem,
                        len: Some(usize::from(ty.kind.imag_dim())),
                    },
                ),
                Err(d) => {
                    self.report.diagnostics.push(*d);
                    self.vals.push(None);
                }
            }
            return;
        }
        self.record_alg_result(eid, res);
    }

    fn finish_fold_call(
        &mut self,
        eid: ExprId,
        name: &str,
        args: &[Option<AstBindingType>],
        span: Span,
    ) {
        let Some(Some(AstBindingType::Array { elem, .. })) = args.first() else {
            self.vals.push(None);
            return;
        };
        let rk = if name == "foldl" {
            ReductionKind::OrderedFoldL
        } else {
            ReductionKind::OrderedFoldR
        };
        let dec = check_reduction_op(elem, rk, ReductionOp::Mul, false, span)
            .unwrap_or(ReductionDecision::SequentialFoldOnly);
        self.report.reduction_decisions.insert(eid, dec);
        self.push_resolved(
            eid,
            AstBindingType::Algebra {
                ty: elem.clone(),
                interval: None,
            },
        );
    }

    fn finish_reassoc_call(
        &mut self,
        eid: ExprId,
        name: &str,
        args: &[Option<AstBindingType>],
        span: Span,
    ) {
        let Some(Some(AstBindingType::Algebra { ty, .. })) = args.first() else {
            self.vals.push(None);
            return;
        };
        let op = if name == "reassociate_add" {
            ReductionOp::Add
        } else {
            ReductionOp::Mul
        };
        match check_reassociation_allowed(ty, op, false, span) {
            Ok(()) => self.push_resolved(
                eid,
                AstBindingType::Algebra {
                    ty: ty.clone(),
                    interval: None,
                },
            ),
            Err(d) => {
                self.report.diagnostics.push(*d);
                self.vals.push(None);
            }
        }
    }

    fn finish_exact_int_call(
        &mut self,
        eid: ExprId,
        op: ExactIntOp,
        args: &[Option<AstBindingType>],
        span: Span,
    ) {
        let ivs: Vec<Interval> = args
            .iter()
            .map(|a| {
                a.as_ref()
                    .and_then(|b| b.interval().cloned())
                    .unwrap_or_else(Interval::top)
            })
            .collect();
        match check_exact_int_domain_call(op, &ivs, span) {
            Ok(out_iv) => self.push_resolved(
                eid,
                AstBindingType::Algebra {
                    ty: AlgebraType::real(ScalarCarrier::Int),
                    interval: Some(out_iv),
                },
            ),
            Err(d) => {
                self.report.diagnostics.push(*d);
                self.vals.push(None);
            }
        }
    }

    fn finish_elem_call(
        &mut self,
        eid: ExprId,
        efn: ElementaryFn,
        args: &[Option<AstBindingType>],
        span: Span,
    ) {
        let mut alg_args = Vec::with_capacity(args.len());
        let mut ivs = Vec::with_capacity(args.len());
        for a in args {
            let Some(AstBindingType::Algebra { ty, interval }) = a else {
                self.vals.push(None);
                return;
            };
            alg_args.push(ty.clone());
            ivs.push(interval.clone());
        }
        match check_elementary_call(efn, &alg_args, &ivs, self.env, self.interner, span) {
            Ok(res) => self.push_resolved(
                eid,
                AstBindingType::Algebra {
                    ty: res.ty,
                    interval: None,
                },
            ),
            Err(d) => {
                self.report.diagnostics.push(*d);
                self.vals.push(None);
            }
        }
    }

    pub(super) fn finish_with_facet(
        &mut self,
        eid: ExprId,
        facet_name: &str,
        unit_text: Option<&str>,
        has_reals_law: bool,
        span: Span,
    ) {
        let inner = self.vals.pop().flatten();
        let Some(AstBindingType::Algebra { ty, interval }) = inner else {
            self.vals.push(inner);
            return;
        };
        if (facet_name == "units" || facet_name == "assumedUnits")
            && let Some(txt) = unit_text
        {
            match self.env.resolve_unit_text(txt, self.interner, span) {
                Ok(u) => {
                    let checked = if ty.kind == DivisionAlgebraKind::Real {
                        Some(u)
                    } else {
                        match normalize_algebra_unit(Some(&u), self.env, self.interner, span) {
                            Ok(norm) => norm,
                            Err(d) => {
                                self.report.diagnostics.push(*d);
                                self.vals.push(None);
                                return;
                            }
                        }
                    };
                    self.push_resolved(
                        eid,
                        AstBindingType::Algebra {
                            ty: ty.with_unit(checked),
                            interval,
                        },
                    );
                }
                Err(d) => {
                    self.report.diagnostics.push(*d);
                    self.vals.push(None);
                }
            }
            return;
        }
        if has_reals_law {
            let _ = check_reassociation_allowed(&ty, ReductionOp::Add, true, span);
        }
        self.push_resolved(eid, AstBindingType::Algebra { ty, interval });
    }
}

fn collect_ctor_im_parts<'a>(
    name: &str,
    kind: DivisionAlgebraKind,
    default_carrier: ScalarCarrier,
    args: &'a [Option<AstBindingType>],
    span: Span,
) -> Result<(ScalarCarrier, Vec<Option<&'a Unit>>), Box<DiagDoc>> {
    let allow_array = matches!(name, "quat" | "oct");
    let expected_scalars = usize::from(kind.dimension());
    if allow_array
        && args.len() == 2
        && let Some(Some(AstBindingType::Array { elem, len })) = args.get(1)
    {
        if elem.kind != DivisionAlgebraKind::Real {
            return Err(Box::new(DiagDoc::error(
                E_ALG_INVALID_OP,
                span,
                format!(
                    "`{name}` imaginary array must hold scalar `Real` elements, found `{}`",
                    elem.kind.display_name(),
                ),
            )));
        }
        let count = len.unwrap_or_else(|| usize::from(kind.imag_dim()));
        return Ok((elem.carrier, vec![elem.unit.as_ref(); count]));
    }
    if args.len() != expected_scalars {
        return Err(Box::new(DiagDoc::error(
            E_ALG_INVALID_OP,
            span,
            format!(
                "`{name}` expects {expected_scalars} scalar component(s){}, found {}",
                if allow_array { " or `(re, imVec)`" } else { "" },
                args.len(),
            ),
        )));
    }
    let mut im_units = Vec::with_capacity(expected_scalars - 1);
    let mut im_carrier = default_carrier;
    for (idx, a) in args.iter().skip(1).enumerate() {
        let Some(AstBindingType::Algebra { ty, .. }) = a else {
            return Err(Box::new(DiagDoc::error(
                E_ALG_INVALID_OP,
                span,
                format!("`{name}` component #{} must be a scalar `Real`", idx + 1),
            )));
        };
        if ty.kind != DivisionAlgebraKind::Real {
            return Err(Box::new(DiagDoc::error(
                E_ALG_INVALID_OP,
                span,
                format!(
                    "`{name}` component #{} must be scalar `Real`, found `{}`",
                    idx + 1,
                    ty.kind.display_name(),
                ),
            )));
        }
        if ty.carrier != default_carrier {
            im_carrier = ty.carrier;
        }
        im_units.push(ty.unit.as_ref());
    }
    Ok((im_carrier, im_units))
}

pub(super) fn classify_float_literal(raw: &str) -> ScalarCarrier {
    if raw.ends_with("f32") {
        ScalarCarrier::F32
    } else if raw.ends_with("bf16") {
        ScalarCarrier::Bf16
    } else if raw.ends_with("f16") {
        ScalarCarrier::F16
    } else {
        ScalarCarrier::F64
    }
}

pub(super) fn has_reals_atom_arg(ast: &AstArena, args: &[CallArg], interner: &Interner) -> bool {
    args.iter().any(|a| {
        a.value.and_then(|eid| ast.expr(eid)).is_some_and(
            |e| matches!(e, Expr::Atom(sym) if interner.resolve(*sym) == Some("reals")),
        )
    })
}

pub(super) fn negate_interval(iv: &Interval) -> Interval {
    let (Some(lo_b), Some(hi_b)) = (iv.lo(), iv.hi()) else {
        return Interval::empty();
    };
    let lo = match hi_b {
        Bound::Finite(v) => Bound::Finite(v.neg()),
        Bound::PosInf => Bound::NegInf,
        Bound::NegInf => Bound::PosInf,
    };
    let hi = match lo_b {
        Bound::Finite(v) => Bound::Finite(v.neg()),
        Bound::NegInf => Bound::PosInf,
        Bound::PosInf => Bound::NegInf,
    };
    Interval::closed(lo, hi)
}
