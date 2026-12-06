//! `@approx(...)` annotation parsing and `zed-domains` parameter-bound
//! extraction (`design/04-05 §4.1, §4.3`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, CanonFloat, FloatInterval};
use zed_intern::Interner;
use zed_num::Rat;
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BinOp, Decl, DeclId, Expr, ExprId, UnaryOp};
use zed_types::{FloatDomain, FloatKind, TypeId, TypeNode};

use crate::env::TypedUnit;
use crate::lit::{eval_const_f64, eval_const_int, parse_rat_lit};

use super::{ApproxPrefer, ApproxSpec, BoundInterval, ErrorBoundRefusal, NumericCarrier};

/// Parses an `@approx(absErr:, relErr:, prefer:, strategy:)` annotation.
pub fn parse_approx_annot(
    ast: &AstArena,
    interner: &Interner,
    annot: &Annot,
) -> Result<ApproxSpec, ErrorBoundRefusal> {
    let mut abs_err = None;
    let mut rel_err = None;
    let mut prefer = ApproxPrefer::Default;
    let mut strategy = None;
    for arg in &annot.args {
        let label = arg.label.and_then(|s| interner.resolve(s)).unwrap_or("");
        let Some(val_eid) = arg.value else {
            return Err(ErrorBoundRefusal::InvalidBudget {
                span: arg.span,
                detail: format!("`@approx` argument `{label}` is missing a value"),
            });
        };
        match label {
            "absErr" => abs_err = Some(eval_const_rat(ast, interner, val_eid, arg.span)?),
            "relErr" => rel_err = Some(eval_const_rat(ast, interner, val_eid, arg.span)?),
            "prefer" => prefer = parse_prefer_atom(ast, interner, val_eid, arg.span)?,
            "strategy" => strategy = Some(parse_atom_name(ast, interner, val_eid, arg.span)?),
            _ => {
                return Err(ErrorBoundRefusal::InvalidBudget {
                    span: arg.span,
                    detail: format!("unknown `@approx` parameter `{label}`"),
                });
            }
        }
    }
    Ok(ApproxSpec {
        abs_err,
        rel_err,
        prefer,
        strategy,
        span: annot.span,
    })
}

pub(super) fn collect_approx_annots<'a>(
    ast: &'a AstArena,
    interner: &Interner,
    mut did: DeclId,
) -> (Vec<&'a Annot>, DeclId) {
    let mut out = Vec::new();
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(did) {
        for a in annots {
            if interner.resolve(a.name) == Some("approx") {
                out.push(a);
            }
        }
        did = *decl;
    }
    (out, did)
}

pub(super) fn infer_fn_carrier(
    typed: &TypedUnit,
    ret_ty: Option<TypeId>,
    span: Span,
) -> Result<NumericCarrier, ErrorBoundRefusal> {
    ret_ty
        .and_then(|rt| type_to_carrier(typed, rt))
        .ok_or_else(|| ErrorBoundRefusal::UnsupportedExpr {
            span,
            detail: "`@approx` function return type must be numeric".to_owned(),
        })
}

fn type_to_carrier(typed: &TypedUnit, tid: TypeId) -> Option<NumericCarrier> {
    match typed.arena.get(tid)? {
        TypeNode::Float(fd) => Some(match fd.kind() {
            FloatKind::F16 => NumericCarrier::F16,
            FloatKind::Bf16 => NumericCarrier::Bf16,
            FloatKind::F32 => NumericCarrier::F32,
            FloatKind::F64 => NumericCarrier::F64,
        }),
        TypeNode::Rat | TypeNode::Int(_) => Some(NumericCarrier::Exact),
        _ => None,
    }
}

pub(super) fn extract_param_bounds(
    typed: &TypedUnit,
    tid: TypeId,
    param_name: &str,
    span: Span,
) -> Result<BoundInterval, ErrorBoundRefusal> {
    match typed.arena.get(tid) {
        Some(TypeNode::Float(fd)) => float_domain_to_bound(*fd, param_name, span),
        Some(TypeNode::Int(id)) => match (id.interval().lo(), id.interval().hi()) {
            (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) if lo <= hi => Ok(BoundInterval {
                lo: Rat::from_int(lo.clone()),
                hi: Rat::from_int(hi.clone()),
            }),
            _ => Err(ErrorBoundRefusal::UnboundedInput {
                span,
                param: param_name.to_owned(),
            }),
        },
        _ => Err(ErrorBoundRefusal::UnboundedInput {
            span,
            param: param_name.to_owned(),
        }),
    }
}

fn float_domain_to_bound(
    fd: FloatDomain,
    param_name: &str,
    span: Span,
) -> Result<BoundInterval, ErrorBoundRefusal> {
    match fd {
        FloatDomain::F16(iv) => float_iv_to_bound(iv, param_name, span),
        FloatDomain::Bf16(iv) => float_iv_to_bound(iv, param_name, span),
        FloatDomain::F32(iv) => float_iv_to_bound(iv, param_name, span),
        FloatDomain::F64(iv) => float_iv_to_bound(iv, param_name, span),
    }
}

fn float_iv_to_bound<F: CanonFloat>(
    iv: FloatInterval<F>,
    param_name: &str,
    span: Span,
) -> Result<BoundInterval, ErrorBoundRefusal> {
    let fail = || ErrorBoundRefusal::UnboundedInput {
        span,
        param: param_name.to_owned(),
    };
    let Some((lo_f, hi_f)) = iv.bounds() else {
        return Err(fail());
    };
    if iv.may_nan() || lo_f.is_infinite() || hi_f.is_infinite() {
        return Err(fail());
    }
    let lo = Rat::from_f64(lo_f.to_f64()).unwrap_or_default();
    let hi = Rat::from_f64(hi_f.to_f64()).unwrap_or_default();
    if lo <= hi {
        Ok(BoundInterval { lo, hi })
    } else {
        Err(fail())
    }
}

fn eval_const_rat(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
) -> Result<Rat, ErrorBoundRefusal> {
    if let Some(Expr::Rat(sym)) = ast.expr(eid)
        && let Some(r) = interner.resolve(*sym).and_then(parse_rat_lit)
    {
        return Ok(r);
    }
    if let Some(iv) = eval_const_int(ast, interner, eid) {
        return Ok(Rat::from_int(iv));
    }
    if let Some(Expr::Float(sym)) = ast.expr(eid)
        && let Some(r) = interner
            .resolve(*sym)
            .and_then(super::lower_util::parse_decimal_rat)
    {
        return Ok(r);
    }
    if let Some(fv) = eval_const_f64(ast, interner, eid)
        && let Ok(r) = Rat::from_f64(fv)
    {
        return Ok(r);
    }
    if let Some(Expr::Binary {
        op: BinOp::Div,
        lhs,
        rhs,
    }) = ast.expr(eid)
        && let (Some(a), Some(b)) = (
            eval_const_int(ast, interner, *lhs),
            eval_const_int(ast, interner, *rhs),
        )
        && let Ok(r) = Rat::new(a, b)
    {
        return Ok(r);
    }
    if let Some(Expr::Unary {
        op: UnaryOp::Neg,
        operand,
    }) = ast.expr(eid)
        && let Some(Expr::Rat(sym)) = ast.expr(*operand)
        && let Some(r) = interner.resolve(*sym).and_then(parse_rat_lit)
    {
        return Ok(r.neg());
    }
    Err(ErrorBoundRefusal::InvalidBudget {
        span,
        detail: "`@approx` budget must be a compile-time numeric constant".to_owned(),
    })
}

fn parse_prefer_atom(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
) -> Result<ApproxPrefer, ErrorBoundRefusal> {
    let name = parse_atom_name(ast, interner, eid, span)?;
    match name.as_str() {
        "fixed" => Ok(ApproxPrefer::Fixed),
        "fast" => Ok(ApproxPrefer::Fast),
        _ => Err(ErrorBoundRefusal::InvalidBudget {
            span,
            detail: format!("unknown `@approx` `prefer:` atom `#{name}`"),
        }),
    }
}

fn parse_atom_name(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
) -> Result<String, ErrorBoundRefusal> {
    match ast.expr(eid) {
        Some(Expr::Atom(sym)) => Ok(interner.resolve(*sym).unwrap_or("").to_owned()),
        _ => Err(ErrorBoundRefusal::InvalidBudget {
            span,
            detail: "expected atom literal such as `#fixed` or `#fast`".to_owned(),
        }),
    }
}
