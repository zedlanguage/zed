//! Numeric domain extraction and sound interval power / float arithmetic
//! helpers for [`crate::ops`].

use zed_domains::{Bound, IntDomain, Interval};
use zed_num::Int;
use zed_syntax::ast::BinOp;
use zed_types::{Carrier, FloatDomain, TypeArena, TypeId, TypeNode};

use crate::env::TypeEnv;

/// Soundly computes the integer interval of `a ^ e` for non-negative bounded
/// intervals by evaluating all four corners `(al, el), (al, eh), (ah, el), (ah, eh)`.
/// Because `0^0 = 1` while `0^e = 0` for `e >= 1`, evaluating all four corners
/// soundly includes `0` whenever `al == 0 && eh > 0` while preserving `1` for `0^0`.
pub(crate) fn synth_int_pow(env: &mut TypeEnv, a_iv: &Interval, e_iv: &Interval) -> TypeId {
    if let (Some(a), Some(e)) = (a_iv.as_singleton(), e_iv.as_singleton())
        && !e.is_negative()
        && let Ok(res) = a.pow_checked(e, 256)
    {
        return env.arena.int_singleton(res);
    }
    if let (
        Some(Bound::Finite(al)),
        Some(Bound::Finite(ah)),
        Some(Bound::Finite(el)),
        Some(Bound::Finite(eh)),
    ) = (a_iv.lo(), a_iv.hi(), e_iv.lo(), e_iv.hi())
        && !al.is_negative()
        && !el.is_negative()
        && let (Ok(c00), Ok(c01), Ok(c10), Ok(c11)) = (
            al.pow_checked(el, 256),
            al.pow_checked(eh, 256),
            ah.pow_checked(el, 256),
            ah.pow_checked(eh, 256),
        )
    {
        let mut lo_b = c00.clone();
        let mut hi_b = c00;
        for c in [c01, c10, c11] {
            if c < lo_b {
                lo_b = c.clone();
            }
            if c > hi_b {
                hi_b = c;
            }
        }
        return env
            .arena
            .int_interval(Interval::closed(Bound::Finite(lo_b), Bound::Finite(hi_b)));
    }
    env.arena.int_ty
}

pub(crate) fn synth_float_arith(op: BinOp, a: FloatDomain, b: FloatDomain) -> FloatDomain {
    match (a, b) {
        (FloatDomain::F64(x), FloatDomain::F64(y)) => FloatDomain::F64(match op {
            BinOp::Add => x.add(&y),
            BinOp::Sub => x.sub(&y),
            BinOp::Mul => x.mul(&y),
            _ => zed_domains::FloatInterval64::top(),
        }),
        (FloatDomain::F32(x), FloatDomain::F32(y)) => FloatDomain::F32(match op {
            BinOp::Add => x.add(&y),
            BinOp::Sub => x.sub(&y),
            BinOp::Mul => x.mul(&y),
            _ => zed_domains::FloatInterval32::top(),
        }),
        (FloatDomain::F16(x), FloatDomain::F16(y)) => FloatDomain::F16(match op {
            BinOp::Add => x.add(&y),
            BinOp::Sub => x.sub(&y),
            BinOp::Mul => x.mul(&y),
            _ => zed_domains::FloatInterval16::top(),
        }),
        (FloatDomain::Bf16(x), FloatDomain::Bf16(y)) => FloatDomain::Bf16(match op {
            BinOp::Add => x.add(&y),
            BinOp::Sub => x.sub(&y),
            BinOp::Mul => x.mul(&y),
            _ => zed_domains::FloatIntervalBf16::top(),
        }),
        _ => FloatDomain::top(a.kind()),
    }
}

/// Soundly extracts an over-approximating [`IntDomain`] when `ty` is an integer type.
#[must_use]
pub fn extract_int_domain(arena: &TypeArena, ty: TypeId) -> Option<IntDomain> {
    if arena.carriers(ty) != Carrier::Int.mask() {
        return None;
    }
    match arena.get(ty)? {
        TypeNode::Int(d) => Some(d.clone()),
        TypeNode::Union(items) => {
            let mut acc: Option<IntDomain> = None;
            for &item in items {
                let d = extract_int_domain(arena, item)?;
                acc = Some(match acc {
                    None => d,
                    Some(prev) => prev.join(&d),
                });
            }
            acc
        }
        TypeNode::Diff(lhs, _) => extract_int_domain(arena, *lhs),
        _ => Some(IntDomain::top()),
    }
}

/// Soundly extracts a single-precision [`FloatDomain`] when `ty` is a float type.
#[must_use]
pub fn extract_float_domain(arena: &TypeArena, ty: TypeId) -> Option<FloatDomain> {
    match arena.get(ty)? {
        TypeNode::Float(fd) => Some(*fd),
        TypeNode::Union(items) => {
            let mut acc: Option<FloatDomain> = None;
            for &item in items {
                let fd = extract_float_domain(arena, item)?;
                acc = Some(match acc {
                    None => fd,
                    Some(prev) if prev.kind() == fd.kind() => join_float_domains(prev, fd),
                    Some(_) => return None,
                });
            }
            acc
        }
        _ => None,
    }
}

fn join_float_domains(a: FloatDomain, b: FloatDomain) -> FloatDomain {
    match (a, b) {
        (FloatDomain::F64(x), FloatDomain::F64(y)) => FloatDomain::F64(x.join(y)),
        (FloatDomain::F32(x), FloatDomain::F32(y)) => FloatDomain::F32(x.join(y)),
        (FloatDomain::F16(x), FloatDomain::F16(y)) => FloatDomain::F16(x.join(y)),
        (FloatDomain::Bf16(x), FloatDomain::Bf16(y)) => FloatDomain::Bf16(x.join(y)),
        _ => FloatDomain::top(a.kind()),
    }
}

/// Converts a semantic [`TypeId`] into its best sound [`zed_domains::ScalarDomain`]
/// approximation for `zed-domains::preimage::narrow_guard`.
#[must_use]
pub fn type_to_scalar_domain(arena: &TypeArena, ty: TypeId) -> zed_domains::ScalarDomain {
    use zed_domains::ScalarDomain;
    match arena.get(ty) {
        Some(TypeNode::Never) => ScalarDomain::Bottom,
        Some(TypeNode::Int(dom)) => ScalarDomain::Int(dom.clone()),
        Some(TypeNode::Float(fd)) => match fd {
            FloatDomain::F64(iv) => ScalarDomain::Float64(*iv),
            FloatDomain::F32(iv) => ScalarDomain::Float32(*iv),
            FloatDomain::F16(iv) => ScalarDomain::Float16(*iv),
            FloatDomain::Bf16(iv) => ScalarDomain::Bf16(*iv),
        },
        Some(TypeNode::Diff(lhs, _)) => type_to_scalar_domain(arena, *lhs),
        Some(TypeNode::Inter(items)) => items
            .iter()
            .find_map(|&item| match arena.get(item) {
                Some(TypeNode::Int(d)) => Some(ScalarDomain::Int(d.clone())),
                _ => None,
            })
            .unwrap_or(ScalarDomain::Top),
        _ => ScalarDomain::Top,
    }
}

/// Maximum intermediate integer bit length for constant/interval arithmetic (CHK-M-02).
pub(crate) const MAX_CONST_INT_BITS: u64 = 4096;

fn interval_max_bits(iv: &Interval) -> u64 {
    let lo_bits = match iv.lo() {
        Some(Bound::Finite(v)) => v.bit_len(),
        _ => 0,
    };
    let hi_bits = match iv.hi() {
        Some(Bound::Finite(v)) => v.bit_len(),
        _ => 0,
    };
    lo_bits.max(hi_bits)
}

pub(crate) fn capped_int_add(dl: &IntDomain, dr: &IntDomain) -> IntDomain {
    if interval_max_bits(dl.interval()).max(interval_max_bits(dr.interval())) >= MAX_CONST_INT_BITS
    {
        return IntDomain::top();
    }
    dl.add(dr)
}

pub(crate) fn capped_int_sub(dl: &IntDomain, dr: &IntDomain) -> IntDomain {
    if interval_max_bits(dl.interval()).max(interval_max_bits(dr.interval())) >= MAX_CONST_INT_BITS
    {
        return IntDomain::top();
    }
    dl.sub(dr)
}

pub(crate) fn capped_int_mul(dl: &IntDomain, dr: &IntDomain) -> IntDomain {
    if interval_max_bits(dl.interval()).saturating_add(interval_max_bits(dr.interval()))
        > MAX_CONST_INT_BITS
    {
        return IntDomain::top();
    }
    dl.mul(dr)
}

/// Soundly types integer `a ^ e`:
/// - Caps intermediate bigint growth (CHK-M-02).
/// - Includes `#invalid` whenever `e` is not proven non-negative (CHK-M-01).
pub(crate) fn synth_int_pow_checked(
    env: &mut TypeEnv,
    dl: &IntDomain,
    dr: &IntDomain,
    rhs: TypeId,
) -> TypeId {
    let nonneg_iv = Interval::at_least(zed_num::Int::zero());
    let nonneg_ty = env.arena.int_interval(nonneg_iv.clone());
    let proved_nonneg = zed_types::is_subtype(&env.arena, rhs, nonneg_ty).unwrap_or(false);
    let nonneg_dr = dr.interval().meet(&nonneg_iv);
    if nonneg_dr.is_empty() {
        return env.remaps.invalid_ty;
    }
    let base = if let Some(exp) = nonneg_dr
        .as_singleton()
        .and_then(zed_num::Int::as_small)
        .and_then(|v| u32::try_from(v).ok())
        && exp <= 64
        && interval_max_bits(dl.interval()).saturating_mul(u64::from(exp)) <= MAX_CONST_INT_BITS
    {
        env.arena.int_domain(dl.pow(exp))
    } else {
        synth_int_pow(env, dl.interval(), &nonneg_dr)
    };
    if proved_nonneg {
        base
    } else {
        env.arena.union([base, env.remaps.invalid_ty])
    }
}

/// Evaluates a constant integer `Add`, `Sub`, or `Mul` if the result stays within
/// [`MAX_CONST_INT_BITS`]; returns `None` otherwise to prevent compile-time bigint DoS.
pub(crate) fn eval_const_int_bin(op: zed_syntax::ast::BinOp, a: &Int, b: &Int) -> Option<Int> {
    match op {
        zed_syntax::ast::BinOp::Add if a.bit_len().max(b.bit_len()) < MAX_CONST_INT_BITS => {
            Some(a.add(b))
        }
        zed_syntax::ast::BinOp::Sub if a.bit_len().max(b.bit_len()) < MAX_CONST_INT_BITS => {
            Some(a.sub(b))
        }
        zed_syntax::ast::BinOp::Mul
            if a.bit_len().saturating_add(b.bit_len()) <= MAX_CONST_INT_BITS =>
        {
            Some(a.mul(b))
        }
        _ => None,
    }
}
