//! Transparent comparison, congruence, length, float, and single-variable
//! linear integer translators for [`super::normalize`] (`design/04-02 §1.2`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::{Congruence, IntDomain, Interval};
use zed_intern::SymId;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_types::{TypeArena, TypeId, TypeNode};

use super::E_WHERE_INVALID_PREDICATE;
use super::normalize::{RefinedType, apply_polarity, is_var};
use super::normalize_float::try_apply_float_cmp;
use super::opaque::OpaqueFormula;
use super::predicate::{WhereBinOp, WhereExpr, WhereUnaryOp};

/// Bundled evaluation context for transparent comparison lowering.
#[derive(Clone, Copy)]
pub(crate) struct EvalCtx {
    pub(crate) base_ty: TypeId,
    pub(crate) binder: SymId,
    pub(crate) pol: bool,
    pub(crate) span: Span,
}

/// Attempts to translate a comparison `lhs op rhs` into an exact transparent
/// domain refinement, returning `Ok(None)` when the comparison falls outside
/// the decidable transparent fragment.
pub(crate) fn try_eval_transparent_cmp(
    arena: &mut TypeArena,
    ctx: EvalCtx,
    op: WhereBinOp,
    lhs: &WhereExpr,
    rhs: &WhereExpr,
) -> Result<Option<RefinedType>, Box<DiagDoc>> {
    if op.negate_cmp().is_none() {
        return Ok(None);
    }
    if matches!(op, WhereBinOp::Eq | WhereBinOp::Ne)
        && let Some(res) = try_eval_mod_cmp(arena, ctx, op, lhs, rhs)?
    {
        return Ok(Some(res));
    }
    if let Some((len_op, k)) = match_len_cmp(op, lhs, rhs, ctx.binder)
        && let Some(res) = apply_len_cmp(arena, ctx.base_ty, len_op, &k, ctx.pol)
    {
        return Ok(Some(res));
    }
    if let Some((f_op, f_val)) = match_float_cmp(op, lhs, rhs, ctx.binder)
        && let Some(res) = try_apply_float_cmp(arena, ctx.base_ty, f_op, f_val, ctx.pol)
    {
        return Ok(Some(res));
    }
    if let Some((a, b, c)) = match_linear_int_cmp(lhs, rhs, ctx.binder) {
        let eff_op = if ctx.pol {
            op
        } else {
            op.negate_cmp().unwrap_or(op)
        };
        let dom_ty = solve_linear_int_cmp(arena, &a, &b, &c, eff_op);
        let base = apply_polarity(arena, ctx.base_ty, dom_ty, true);
        return Ok(Some(RefinedType::unrefined(base)));
    }
    if matches!(op, WhereBinOp::Eq | WhereBinOp::Ne)
        && let Some(lit_ty) = match_scalar_lit_eq(arena, lhs, rhs, ctx.binder)
    {
        let eff_pos = ctx.pol ^ (op == WhereBinOp::Ne);
        let base = apply_polarity(arena, ctx.base_ty, lit_ty, eff_pos);
        return Ok(Some(RefinedType::unrefined(base)));
    }
    Ok(None)
}

fn try_eval_mod_cmp(
    arena: &mut TypeArena,
    ctx: EvalCtx,
    op: WhereBinOp,
    lhs: &WhereExpr,
    rhs: &WhereExpr,
) -> Result<Option<RefinedType>, Box<DiagDoc>> {
    let extracted = match (lhs, rhs) {
        (WhereExpr::Binary(WhereBinOp::Mod, v, m), WhereExpr::IntLit(r))
            if is_var(v, ctx.binder) =>
        {
            match m.as_ref() {
                WhereExpr::IntLit(modulus) => Some((modulus, r)),
                _ => None,
            }
        }
        (WhereExpr::IntLit(r), WhereExpr::Binary(WhereBinOp::Mod, v, m))
            if is_var(v, ctx.binder) =>
        {
            match m.as_ref() {
                WhereExpr::IntLit(modulus) => Some((modulus, r)),
                _ => None,
            }
        }
        _ => None,
    };
    let Some((modulus, rem)) = extracted else {
        return Ok(None);
    };
    if *modulus <= Int::zero() {
        return Err(Box::new(DiagDoc::error(
            E_WHERE_INVALID_PREDICATE,
            ctx.span,
            format!("congruence modulus must be positive (`m > 0`), got `{modulus}`"),
        )));
    }
    let eff_pos = ctx.pol ^ (op == WhereBinOp::Ne);
    let cong_ty = if *rem < Int::zero() || *rem >= *modulus {
        arena.never
    } else {
        arena.int_congruence(Congruence::new(modulus.clone(), rem.clone()))
    };
    let base = apply_polarity(arena, ctx.base_ty, cong_ty, eff_pos);
    Ok(Some(RefinedType::unrefined(base)))
}

fn match_len_cmp(
    op: WhereBinOp,
    lhs: &WhereExpr,
    rhs: &WhereExpr,
    binder: SymId,
) -> Option<(WhereBinOp, Int)> {
    if matches!(lhs, WhereExpr::Len(inner) if is_var(inner, binder))
        && let WhereExpr::IntLit(k) = rhs
    {
        return Some((op, k.clone()));
    }
    if matches!(rhs, WhereExpr::Len(inner) if is_var(inner, binder))
        && let WhereExpr::IntLit(k) = lhs
        && let Some(flipped) = op.flip_cmp()
    {
        return Some((flipped, k.clone()));
    }
    None
}

fn apply_len_cmp(
    arena: &mut TypeArena,
    base_ty: TypeId,
    op: WhereBinOp,
    k: &Int,
    pol: bool,
) -> Option<RefinedType> {
    let eff_op = if pol { op } else { op.negate_cmp()? };
    let nonneg = Interval::at_least(Int::zero());
    let iv = match eff_op {
        WhereBinOp::Eq => Interval::singleton(k.clone()).meet(&nonneg),
        WhereBinOp::Lt => Interval::at_most(k.sub(&Int::one())).meet(&nonneg),
        WhereBinOp::Le => Interval::at_most(k.clone()).meet(&nonneg),
        WhereBinOp::Gt => Interval::at_least(k.add(&Int::one())).meet(&nonneg),
        WhereBinOp::Ge => Interval::at_least(k.clone()).meet(&nonneg),
        WhereBinOp::Ne => {
            if k.is_zero() {
                Interval::at_least(Int::one())
            } else if *k < Int::zero() {
                nonneg
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let Some(dom) = IntDomain::reduce(iv, Congruence::top(), None) else {
        return Some(RefinedType::unrefined(arena.never));
    };
    if let Some(TypeNode::Array { elem, len }) = arena.get(base_ty).cloned() {
        let merged = match len {
            Some(prev) => prev
                .meet(&dom, zed_num::DEFAULT_CRT_MAX_BITS)
                .ok()
                .flatten(),
            None => Some(dom),
        };
        let next = match merged {
            Some(tight) => arena.array_len(elem, tight),
            None => arena.never,
        };
        return Some(RefinedType::unrefined(next));
    }
    Some(RefinedType {
        base: base_ty,
        opaque: OpaqueFormula::Top,
        len_domain: Some(dom),
        derived_outer_bounds: Vec::new(),
    })
}

fn match_float_cmp(
    op: WhereBinOp,
    lhs: &WhereExpr,
    rhs: &WhereExpr,
    binder: SymId,
) -> Option<(WhereBinOp, CanonF64)> {
    if is_var(lhs, binder)
        && let WhereExpr::FloatLit(f) = rhs
    {
        Some((op, *f))
    } else if is_var(rhs, binder)
        && let WhereExpr::FloatLit(f) = lhs
        && let Some(flipped) = op.flip_cmp()
    {
        Some((flipped, *f))
    } else {
        None
    }
}

fn match_linear_int_cmp(
    lhs: &WhereExpr,
    rhs: &WhereExpr,
    binder: SymId,
) -> Option<(Int, Int, Int)> {
    let (la, lb) = extract_affine_int(lhs, binder)?;
    let (ra, rb) = extract_affine_int(rhs, binder)?;
    let a = la.sub(&ra);
    if a.is_zero() {
        return None;
    }
    Some((a, lb, rb))
}

enum AffineStep<'a> {
    Eval(&'a WhereExpr),
    Neg,
    Add,
    Sub,
    Mul,
}

fn extract_affine_int(expr: &WhereExpr, binder: SymId) -> Option<(Int, Int)> {
    let mut work = vec![AffineStep::Eval(expr)];
    let mut vals: Vec<(Int, Int)> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            AffineStep::Eval(e) => match e {
                WhereExpr::Var(s) if *s == binder => vals.push((Int::one(), Int::zero())),
                WhereExpr::IntLit(n) => vals.push((Int::zero(), n.clone())),
                WhereExpr::Unary(WhereUnaryOp::Neg, inner) => {
                    work.push(AffineStep::Neg);
                    work.push(AffineStep::Eval(inner));
                }
                WhereExpr::Binary(op, l, r) => {
                    let combine = match op {
                        WhereBinOp::Add => AffineStep::Add,
                        WhereBinOp::Sub => AffineStep::Sub,
                        WhereBinOp::Mul => AffineStep::Mul,
                        _ => return None,
                    };
                    work.push(combine);
                    work.push(AffineStep::Eval(r));
                    work.push(AffineStep::Eval(l));
                }
                _ => return None,
            },
            AffineStep::Neg => {
                let (a, b) = vals.pop()?;
                vals.push((a.neg(), b.neg()));
            }
            AffineStep::Add => {
                let ((ra, rb), (la, lb)) = (vals.pop()?, vals.pop()?);
                vals.push((la.add(&ra), lb.add(&rb)));
            }
            AffineStep::Sub => {
                let ((ra, rb), (la, lb)) = (vals.pop()?, vals.pop()?);
                vals.push((la.sub(&ra), lb.sub(&rb)));
            }
            AffineStep::Mul => {
                let ((ra, rb), (la, lb)) = (vals.pop()?, vals.pop()?);
                if la.is_zero() {
                    vals.push((lb.mul(&ra), lb.mul(&rb)));
                } else if ra.is_zero() {
                    vals.push((la.mul(&rb), lb.mul(&rb)));
                } else {
                    return None;
                }
            }
        }
    }
    vals.pop()
}

fn solve_linear_int_cmp(
    arena: &mut TypeArena,
    a: &Int,
    b: &Int,
    c: &Int,
    op: WhereBinOp,
) -> TypeId {
    let (coeff, rhs, eff_op) = if a.is_negative() {
        (a.neg(), b.sub(c), op.flip_cmp().unwrap_or(op))
    } else {
        (a.clone(), c.sub(b), op)
    };
    match eff_op {
        WhereBinOp::Eq => match rhs.div_floor(&coeff) {
            Ok(q) if q.mul(&coeff) == rhs => arena.int_singleton(q),
            _ => arena.never,
        },
        WhereBinOp::Ne => match rhs.div_floor(&coeff) {
            Ok(q) if q.mul(&coeff) == rhs => {
                let s = arena.int_singleton(q);
                arena.diff(arena.int_ty, s)
            }
            _ => arena.int_ty,
        },
        WhereBinOp::Le => {
            let hi = rhs.div_floor(&coeff).unwrap_or_default();
            arena.int_interval(Interval::at_most(hi))
        }
        WhereBinOp::Lt => {
            let hi = rhs.sub(&Int::one()).div_floor(&coeff).unwrap_or_default();
            arena.int_interval(Interval::at_most(hi))
        }
        WhereBinOp::Ge => {
            let lo = rhs
                .add(&coeff)
                .sub(&Int::one())
                .div_floor(&coeff)
                .unwrap_or_default();
            arena.int_interval(Interval::at_least(lo))
        }
        WhereBinOp::Gt => {
            let lo = rhs.add(&coeff).div_floor(&coeff).unwrap_or_default();
            arena.int_interval(Interval::at_least(lo))
        }
        _ => arena.int_ty,
    }
}

fn match_scalar_lit_eq(
    arena: &mut TypeArena,
    lhs: &WhereExpr,
    rhs: &WhereExpr,
    binder: SymId,
) -> Option<TypeId> {
    let lit = if is_var(lhs, binder) {
        rhs
    } else if is_var(rhs, binder) {
        lhs
    } else {
        return None;
    };
    match lit {
        WhereExpr::BoolLit(b) => Some(arena.bool_lit(*b)),
        WhereExpr::AtomLit(sym) => Some(arena.atom(*sym)),
        _ => None,
    }
}

/// Resolves a bare identifier inside numeric bracket refinement (`int[N]`,
/// `int[0, N]`) against an in-scope compile-time singleton constant.
pub(super) fn resolve_const_bracket_word(
    env: &mut crate::env::TypeEnv,
    base: TypeId,
    name: SymId,
    span: zed_span::Span,
) -> Option<TypeId> {
    use crate::lit::{ConstRangeVal, singleton_const_from_env};
    let def_id = env.lookup_scope_sym(name)?;
    match singleton_const_from_env(env, def_id)? {
        ConstRangeVal::Int(k)
            if zed_types::is_subtype(&env.arena, base, env.arena.int_ty).unwrap_or(false) =>
        {
            let single = env.arena.int_singleton(k);
            let next = env.arena.inter([base, single]);
            Some(if next == env.arena.never {
                super::push_invalid_range(env, span, "empty integer constant refinement")
            } else {
                next
            })
        }
        ConstRangeVal::Float(v, fk)
            if super::normalize_float::detect_base_float_kind(&env.arena, base) == Some(fk) =>
        {
            let refined = super::normalize_float::try_apply_float_cmp(
                &mut env.arena,
                base,
                WhereBinOp::Eq,
                zed_num::CanonF64::new(v),
                true,
            )?;
            Some(if refined.base == env.arena.never {
                super::push_invalid_range(env, span, "empty floating-point constant refinement")
            } else {
                refined.base
            })
        }
        _ => None,
    }
}

fn dom_implies(act: Option<&IntDomain>, exp: Option<&IntDomain>, stat: Option<Int>) -> bool {
    let Some(exp) = exp else {
        return true;
    };
    act.is_some_and(|d| d.is_subset_of(exp)) || stat.is_some_and(|v| exp.contains(&v))
}

fn where_clauses_imply(
    act: Option<&super::ExtraRefinement>,
    expected: &super::ExtraRefinement,
    const_eval: Option<(&crate::infer::CheckInputs<'_>, zed_syntax::ast::ExprId)>,
) -> bool {
    let store = super::opaque::ImplicationStore::new();
    expected.where_clauses.iter().all(|clause| {
        act.is_some_and(|a| {
            a.where_clauses
                .iter()
                .any(|c| c.refined.opaque.implies(&clause.refined.opaque, &store))
        }) || const_eval.is_some_and(|(inp, e)| {
            super::contract::eval_const_where_clause(inp, clause, e) == Some(true)
        })
    })
}

/// Pure, diagnostic-free check of whether `val_expr` statically proves `expected`
/// (used for structural `with` field updates and record literals).
pub(super) fn extra_proved_by_expr_quiet(
    env: &crate::env::TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    expected: &super::ExtraRefinement,
    val_expr: zed_syntax::ast::ExprId,
) -> bool {
    let actual = super::subtype::resolve_expr_extra_refinement(env, inputs, val_expr);
    let act = actual.as_ref();
    let (act_len, act_card, act_num, act_den) = match act {
        Some(a) => (
            a.len_domain.as_ref(),
            a.card_domain.as_ref(),
            a.num_domain.as_ref(),
            a.den_domain.as_ref(),
        ),
        None => (None, None, None, None),
    };
    let len_stat = expected
        .len_domain
        .as_ref()
        .and_then(|_| super::predicate::eval_static_len(inputs, val_expr).map(Int::from));
    let card_stat = expected
        .card_domain
        .as_ref()
        .and_then(|_| super::predicate::eval_static_card(inputs.ast, val_expr).map(Int::from));
    let lit_rat = (expected.num_domain.is_some() || expected.den_domain.is_some())
        .then(|| super::normalize_float::eval_static_rat(inputs, val_expr))
        .flatten();
    dom_implies(act_len, expected.len_domain.as_ref(), len_stat)
        && dom_implies(act_card, expected.card_domain.as_ref(), card_stat)
        && dom_implies(
            act_num,
            expected.num_domain.as_ref(),
            lit_rat.as_ref().map(zed_num::Rat::num),
        )
        && dom_implies(
            act_den,
            expected.den_domain.as_ref(),
            lit_rat.as_ref().map(zed_num::Rat::den),
        )
        && where_clauses_imply(act, expected, Some((inputs, val_expr)))
}

pub(super) fn extra_implies_scalar(
    actual: &super::ExtraRefinement,
    expected: &super::ExtraRefinement,
) -> bool {
    dom_implies(
        actual.len_domain.as_ref(),
        expected.len_domain.as_ref(),
        None,
    ) && dom_implies(
        actual.card_domain.as_ref(),
        expected.card_domain.as_ref(),
        None,
    ) && dom_implies(
        actual.num_domain.as_ref(),
        expected.num_domain.as_ref(),
        None,
    ) && dom_implies(
        actual.den_domain.as_ref(),
        expected.den_domain.as_ref(),
        None,
    ) && where_clauses_imply(Some(actual), expected, None)
}
