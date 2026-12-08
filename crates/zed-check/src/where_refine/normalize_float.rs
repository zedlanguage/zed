//! Bit-exact IEEE 754 float comparison narrowing across `f64`, `f32`, `f16`,
//! and `bf16` carriers (`design/04-02 §1.2.1`).

#![forbid(unsafe_code)]

use zed_domains::{
    Bound, CanonFloat, Congruence, FloatInterval16, FloatInterval32, FloatInterval64,
    FloatIntervalBf16, IntDomain, Interval,
};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};
use zed_resolve::ResolvedUnit;
use zed_span::Span;
use zed_syntax::ast::{AstArena, ExprId, MeasureConstraint, RangeKind, RefineCmpOp, RefineMeasure};
use zed_types::{Carrier, FloatDomain, FloatKind, TypeArena, TypeId, TypeNode, is_subtype};

use crate::env::TypeEnv;
use crate::lit::{ConstRangeVal, eval_const_bound, round_int_float};

use super::normalize::{RefinedType, apply_polarity};
use super::predicate::WhereBinOp;
use super::{ExtraRefinement, meet_opt_dom, push_invalid_range};

struct FloatCutInputs {
    k_neg_inf: u64,
    k_pos_inf: u64,
    k_nz: u64,
    k_pz: u64,
    v: f64,
    lo_f64: f64,
    k_lo: u64,
    hi_f64: f64,
    k_hi: u64,
}

struct FloatCutKeys {
    k_neg_inf: u64,
    k_pos_inf: u64,
    eq_range: Option<(u64, u64)>,
    lt_hi: Option<u64>,
    le_hi: Option<u64>,
    gt_lo: Option<u64>,
    ge_lo: Option<u64>,
}

/// Evaluates `x op rhs` (or its negation when `pol == false`) bit-exactly
/// over the matching IEEE 754 float carrier of `base_ty`.
///
/// Returns `None` when `base_ty` does not belong to a single float precision
/// carrier (falling back soundly to an opaque predicate).
pub(crate) fn try_apply_float_cmp(
    arena: &mut TypeArena,
    base_ty: TypeId,
    op: WhereBinOp,
    rhs: CanonF64,
    pol: bool,
) -> Option<RefinedType> {
    let kind = detect_float_kind(arena, base_ty)?;
    let (eff_op, eff_pol) = if op == WhereBinOp::Ne {
        (WhereBinOp::Eq, !pol)
    } else {
        (op, pol)
    };
    let pos_dom = exact_float_pos_domain(kind, eff_op, rhs)?;
    let pos_ty = if pos_dom.is_empty() {
        arena.never
    } else {
        arena.float(pos_dom)
    };
    let base = apply_polarity(arena, base_ty, pos_ty, eff_pol);
    Some(RefinedType::unrefined(base))
}

/// Returns the exact finite IEEE-754 domain for `kind` (excluding `NaN`, `-Inf`, and `+Inf`).
pub(crate) fn float_finite_domain(kind: FloatKind) -> FloatDomain {
    let Some((k_neg_inf, k_pos_inf)) = FloatDomain::top(kind).key_range() else {
        return FloatDomain::empty(kind);
    };
    FloatDomain::from_key_range(kind, Some((k_neg_inf + 1, k_pos_inf - 1)), false)
}

/// Applies the semantic `[finite]` float-class refinement to `base_ty`.
///
/// Returns `None` when `base_ty` is not a floating-point carrier.
pub(crate) fn apply_float_class_finite(arena: &mut TypeArena, base_ty: TypeId) -> Option<TypeId> {
    let kind = detect_float_kind(arena, base_ty)?;
    let finite_ty = arena.float(float_finite_domain(kind));
    Some(apply_polarity(arena, base_ty, finite_ty, true))
}

/// Returns the single IEEE-754 float precision carrier of `base_ty`, if any.
pub(crate) fn detect_base_float_kind(arena: &TypeArena, base_ty: TypeId) -> Option<FloatKind> {
    detect_float_kind(arena, base_ty)
}

fn detect_float_kind(arena: &TypeArena, base_ty: TypeId) -> Option<FloatKind> {
    if let Some(TypeNode::Float(fd)) = arena.get(base_ty) {
        return Some(fd.kind());
    }
    let candidates = [
        (arena.f64_ty, FloatKind::F64),
        (arena.f32_ty, FloatKind::F32),
        (arena.f16_ty, FloatKind::F16),
        (arena.bf16_ty, FloatKind::Bf16),
    ];
    for (top_ty, kind) in candidates {
        if is_subtype(arena, base_ty, top_ty).unwrap_or(false) {
            return Some(kind);
        }
    }
    None
}

fn exact_float_pos_domain(kind: FloatKind, op: WhereBinOp, rhs: CanonF64) -> Option<FloatDomain> {
    if rhs.is_nan() {
        return Some(FloatDomain::empty(kind));
    }
    let inputs = match kind {
        FloatKind::F64 => extract_inputs::<CanonF64>(rhs.get(), |v| {
            FloatDomain::F64(FloatInterval64::singleton(v))
        }),
        FloatKind::F32 => extract_inputs::<CanonF32>(rhs.get(), |v| {
            FloatDomain::F32(FloatInterval32::singleton(v))
        }),
        FloatKind::F16 => extract_inputs::<CanonF16>(rhs.get(), |v| {
            FloatDomain::F16(FloatInterval16::singleton(v))
        }),
        FloatKind::Bf16 => extract_inputs::<CanonBf16>(rhs.get(), |v| {
            FloatDomain::Bf16(FloatIntervalBf16::singleton(v))
        }),
    };
    let cuts = compute_cuts(inputs);
    let range = match op {
        WhereBinOp::Eq => cuts.eq_range,
        WhereBinOp::Lt => cuts.lt_hi.map(|hi| (cuts.k_neg_inf, hi)),
        WhereBinOp::Le => cuts.le_hi.map(|hi| (cuts.k_neg_inf, hi)),
        WhereBinOp::Gt => cuts.gt_lo.map(|lo| (lo, cuts.k_pos_inf)),
        WhereBinOp::Ge => cuts.ge_lo.map(|lo| (lo, cuts.k_pos_inf)),
        _ => return None,
    };
    Some(FloatDomain::from_key_range(kind, range, false))
}

fn float_key(dom: FloatDomain) -> u64 {
    dom.key_range().map_or(0, |(k, _)| k)
}

fn extract_inputs<F: CanonFloat>(v: f64, mk: fn(F) -> FloatDomain) -> FloatCutInputs {
    let lo_f = F::from_f64_down(v);
    let hi_f = F::from_f64_up(v);
    FloatCutInputs {
        k_neg_inf: float_key(mk(F::neg_inf())),
        k_pos_inf: float_key(mk(F::pos_inf())),
        k_nz: float_key(mk(F::neg_zero())),
        k_pz: float_key(mk(F::pos_zero())),
        v,
        lo_f64: lo_f.to_f64(),
        k_lo: float_key(mk(lo_f)),
        hi_f64: hi_f.to_f64(),
        k_hi: float_key(mk(hi_f)),
    }
}

fn compute_cuts(inp: FloatCutInputs) -> FloatCutKeys {
    if inp.v == 0.0 {
        return FloatCutKeys {
            k_neg_inf: inp.k_neg_inf,
            k_pos_inf: inp.k_pos_inf,
            eq_range: Some((inp.k_nz, inp.k_pz)),
            lt_hi: Some(inp.k_nz - 1),
            le_hi: Some(inp.k_pz),
            gt_lo: Some(inp.k_pz + 1),
            ge_lo: Some(inp.k_nz),
        };
    }
    if inp.lo_f64 == inp.v {
        let k = inp.k_lo;
        return FloatCutKeys {
            k_neg_inf: inp.k_neg_inf,
            k_pos_inf: inp.k_pos_inf,
            eq_range: Some((k, k)),
            lt_hi: (k > inp.k_neg_inf).then(|| k - 1),
            le_hi: Some(k),
            gt_lo: (k < inp.k_pos_inf).then(|| k + 1),
            ge_lo: Some(k),
        };
    }
    let k_below = if inp.lo_f64 == 0.0 {
        inp.k_pz
    } else {
        inp.k_lo
    };
    let k_above = if inp.hi_f64 == 0.0 {
        inp.k_nz
    } else {
        inp.k_hi
    };
    FloatCutKeys {
        k_neg_inf: inp.k_neg_inf,
        k_pos_inf: inp.k_pos_inf,
        eq_range: None,
        lt_hi: Some(k_below),
        le_hi: Some(k_below),
        gt_lo: Some(k_above),
        ge_lo: Some(k_above),
    }
}

fn eval_const_range_int(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    root: ExprId,
) -> Option<Int> {
    match eval_const_bound(env, ast, resolved, interner, None, root)? {
        ConstRangeVal::Int(n) => Some(n),
        ConstRangeVal::Float(_, _) => None,
    }
}

fn eval_const_range_f64(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    target_float: Option<FloatKind>,
    root: ExprId,
) -> Option<f64> {
    match eval_const_bound(env, ast, resolved, interner, target_float, root)? {
        ConstRangeVal::Float(v, _) => Some(v),
        ConstRangeVal::Int(n) => Some(round_int_float(&n, target_float.unwrap_or(FloatKind::F64))),
    }
}

pub(super) fn lower_cmp_refinement(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    base: TypeId,
    (op, rhs, span): (RefineCmpOp, ExprId, Span),
) -> TypeId {
    if is_subtype(&env.arena, base, env.arena.int_ty).unwrap_or(false) {
        let Some(k) = eval_const_range_int(env, ast, resolved, interner, rhs) else {
            return push_invalid_range(
                env,
                span,
                "integer comparison refinement bound must be a compile-time integer constant",
            );
        };
        let range_ty = env.arena.int_interval(cmp_to_int_interval(op, &k));
        let next = env.arena.inter([base, range_ty]);
        return if next == env.arena.never {
            push_invalid_range(env, span, "empty integer comparison refinement")
        } else {
            next
        };
    }
    if let Some(fkind) = detect_base_float_kind(&env.arena, base) {
        let Some(v) = eval_const_range_f64(env, ast, resolved, interner, Some(fkind), rhs) else {
            return push_invalid_range(
                env,
                span,
                "floating-point comparison refinement bound must be a compile-time numeric constant",
            );
        };
        let Some(refined) = try_apply_float_cmp(
            &mut env.arena,
            base,
            refine_cmp_to_where(op),
            CanonF64::new(v),
            true,
        ) else {
            return push_invalid_range(env, span, "invalid floating-point comparison refinement");
        };
        return if refined.base == env.arena.never {
            push_invalid_range(env, span, "empty floating-point comparison refinement")
        } else {
            refined.base
        };
    }
    push_invalid_range(
        env,
        span,
        "comparison refinement base must be `int` or a floating-point type",
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "measure refinement lowering requires env, AST/resolver, base type, measure/constraint, span, and extra accumulator"
)]
pub(super) fn lower_measure_refinement(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    base: TypeId,
    measure: RefineMeasure,
    constraint: MeasureConstraint,
    span: Span,
    extra: &mut ExtraRefinement,
) -> TypeId {
    let min_bound = match measure {
        RefineMeasure::Len | RefineMeasure::Card => Some(Int::zero()),
        RefineMeasure::Den => Some(Int::one()),
        RefineMeasure::Num => None,
    };
    let Some(dom) = eval_measure_domain(env, ast, resolved, interner, constraint, min_bound, span)
    else {
        return env.arena.never;
    };
    let carriers = env.arena.carriers(base);
    match measure {
        RefineMeasure::Len => apply_len_measure(env, base, dom, span, extra),
        RefineMeasure::Card => {
            if carriers.contains(Carrier::Set) || carriers.contains(Carrier::Map) {
                if !meet_opt_dom(&mut extra.card_domain, Some(dom)) {
                    return push_invalid_range(env, span, "empty `card` refinement");
                }
                base
            } else {
                push_invalid_range(
                    env,
                    span,
                    "measure `card` requires a `Set` or `Map` base type",
                )
            }
        }
        RefineMeasure::Num | RefineMeasure::Den => {
            if !carriers.contains(Carrier::Rat) {
                return push_invalid_range(
                    env,
                    span,
                    "measure `num`/`den` requires base type `rat`",
                );
            }
            let slot = if measure == RefineMeasure::Num {
                &mut extra.num_domain
            } else {
                &mut extra.den_domain
            };
            if !meet_opt_dom(slot, Some(dom)) {
                return push_invalid_range(env, span, "empty rational measure refinement");
            }
            base
        }
    }
}

fn apply_len_measure(
    env: &mut TypeEnv,
    base: TypeId,
    dom: IntDomain,
    span: Span,
    extra: &mut ExtraRefinement,
) -> TypeId {
    if let Some(TypeNode::Array { elem, len }) = env.arena.get(base).cloned() {
        let merged = match len {
            Some(prev) => prev
                .meet(&dom, zed_num::DEFAULT_CRT_MAX_BITS)
                .ok()
                .flatten(),
            None => Some(dom),
        };
        return match merged {
            Some(tight) => env.arena.array_len(elem, tight),
            None => push_invalid_range(env, span, "empty array `len` refinement"),
        };
    }
    let carriers = env.arena.carriers(base);
    if carriers.contains(Carrier::Utf8String) || carriers.contains(Carrier::Bytes) {
        if !meet_opt_dom(&mut extra.len_domain, Some(dom)) {
            return push_invalid_range(env, span, "empty `len` refinement");
        }
        base
    } else {
        push_invalid_range(
            env,
            span,
            "measure `len` requires a string, `Bytes`, or array base type",
        )
    }
}

fn eval_measure_domain(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    constraint: MeasureConstraint,
    min_bound: Option<Int>,
    span: Span,
) -> Option<IntDomain> {
    let raw_iv = match constraint {
        MeasureConstraint::Cmp { op, rhs } => {
            let Some(k) = eval_const_range_int(env, ast, resolved, interner, rhs) else {
                let _ =
                    push_invalid_range(env, span, "measure bound must be a compile-time integer");
                return None;
            };
            cmp_to_int_interval(op, &k)
        }
        MeasureConstraint::Range { low, kind, high } => {
            let lo = match low {
                None => Bound::NegInf,
                Some(e) => match eval_const_range_int(env, ast, resolved, interner, e) {
                    Some(v) => Bound::Finite(v),
                    None => {
                        let _ = push_invalid_range(
                            env,
                            span,
                            "measure range lower bound must be a compile-time integer",
                        );
                        return None;
                    }
                },
            };
            let hi = match (kind, high) {
                (RangeKind::Open, _) | (_, None) => Bound::PosInf,
                (RangeKind::Through | RangeKind::Below, Some(e)) => {
                    let Some(v) = eval_const_range_int(env, ast, resolved, interner, e) else {
                        let _ = push_invalid_range(
                            env,
                            span,
                            "measure range upper bound must be a compile-time integer",
                        );
                        return None;
                    };
                    Bound::Finite(if kind == RangeKind::Below {
                        v.sub(&Int::one())
                    } else {
                        v
                    })
                }
            };
            Interval::closed(lo, hi)
        }
    };
    let iv = match min_bound {
        Some(min_v) => raw_iv.meet(&Interval::at_least(min_v)),
        None => raw_iv,
    };
    match IntDomain::reduce(iv, Congruence::top(), None) {
        Some(dom) => Some(dom),
        None => {
            let _ = push_invalid_range(env, span, "empty or out-of-domain measure refinement");
            None
        }
    }
}

fn cmp_to_int_interval(op: RefineCmpOp, k: &Int) -> Interval {
    match op {
        RefineCmpOp::Lt => Interval::at_most(k.sub(&Int::one())),
        RefineCmpOp::Le => Interval::at_most(k.clone()),
        RefineCmpOp::Gt => Interval::at_least(k.add(&Int::one())),
        RefineCmpOp::Ge => Interval::at_least(k.clone()),
        RefineCmpOp::Eq => Interval::singleton(k.clone()),
    }
}

fn refine_cmp_to_where(op: RefineCmpOp) -> WhereBinOp {
    match op {
        RefineCmpOp::Lt => WhereBinOp::Lt,
        RefineCmpOp::Le => WhereBinOp::Le,
        RefineCmpOp::Gt => WhereBinOp::Gt,
        RefineCmpOp::Ge => WhereBinOp::Ge,
        RefineCmpOp::Eq => WhereBinOp::Eq,
    }
}

pub(super) fn eval_static_rat(
    inputs: &crate::infer::CheckInputs<'_>,
    mut expr: ExprId,
) -> Option<zed_num::Rat> {
    let mut neg = false;
    loop {
        expr = super::predicate::unwrap_annot_or_block(inputs.ast, expr);
        match inputs.ast.expr(expr)? {
            zed_syntax::ast::Expr::Rat(s) => {
                let r = crate::lit::parse_rat_lit(inputs.interner.resolve(*s)?)?;
                return Some(if neg { r.neg() } else { r });
            }
            zed_syntax::ast::Expr::Int(_) => {
                let n = crate::lit::eval_const_int(inputs.ast, inputs.interner, expr)?;
                return zed_num::Rat::new(if neg { n.neg() } else { n }, Int::one()).ok();
            }
            zed_syntax::ast::Expr::Unary {
                op: zed_syntax::ast::UnaryOp::Neg,
                operand,
            } => {
                neg = !neg;
                expr = *operand;
            }
            _ => return None,
        }
    }
}
