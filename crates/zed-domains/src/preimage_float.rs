//! Exact IEEE 754 floating-point comparison preimage narrowing (`-0.0 == +0.0`,
//! `NaN != NaN`, ordered comparisons exclude `NaN`) for [`crate::preimage`].

use crate::constraint::CmpOp;
use crate::float_interval::{CanonFloat, FloatInterval};
use crate::product::ScalarDomain;

/// Narrows a single float interval `iv` under IEEE 754 `x op rhs`.
///
/// Obeys IEEE 754 comparison semantics across all four canonical carriers
/// (`f64`, `f32`, `f16`, `bf16`): `-0.0 == +0.0`, `NaN == NaN` is `false`,
/// `NaN != NaN` is `true`, and ordered comparisons (`<`, `<=`, `>`, `>=`)
/// always exclude `NaN`.
#[must_use]
pub fn narrow_float_cmp_const<F: CanonFloat>(
    iv: FloatInterval<F>,
    op: CmpOp,
    rhs: F,
) -> FloatInterval<F> {
    if iv.is_empty() {
        return FloatInterval::empty();
    }
    narrow_float_pair(iv, op, FloatInterval::singleton(rhs))
        .map_or_else(FloatInterval::empty, |(narrowed, _)| narrowed)
}

/// Narrows `env[ix]` for same-variable comparison `x op x` when `env[ix]` is a
/// float carrier. Returns `None` when `env[ix]` is not a float carrier.
pub(crate) fn narrow_float_same_var(
    env: &mut [ScalarDomain],
    ix: usize,
    op: CmpOp,
) -> Option<bool> {
    let next = match env[ix] {
        ScalarDomain::Float64(iv) => narrow_float_self(iv, op).map(ScalarDomain::float64),
        ScalarDomain::Float32(iv) => narrow_float_self(iv, op).map(ScalarDomain::float32),
        ScalarDomain::Float16(iv) => narrow_float_self(iv, op).map(ScalarDomain::float16),
        ScalarDomain::Bf16(iv) => narrow_float_self(iv, op).map(ScalarDomain::bf16),
        _ => return None,
    };
    Some(store_float_opt(env, ix, next))
}

/// Narrows `(env[ix], env[iy])` for distinct-variable comparison `x op y` when
/// at least one side is a float carrier (matching precision or paired with `Top`).
/// Returns `None` for non-float pairs or incompatible carriers.
pub(crate) fn narrow_float_var_cmp_var(
    env: &mut [ScalarDomain],
    ix: usize,
    op: CmpOp,
    iy: usize,
) -> Option<bool> {
    match (&env[ix], &env[iy]) {
        (ScalarDomain::Float64(a), ScalarDomain::Float64(b)) => Some(store_float_pair(
            env,
            ix,
            iy,
            narrow_float_pair(*a, op, *b),
            ScalarDomain::float64,
        )),
        (ScalarDomain::Float32(a), ScalarDomain::Float32(b)) => Some(store_float_pair(
            env,
            ix,
            iy,
            narrow_float_pair(*a, op, *b),
            ScalarDomain::float32,
        )),
        (ScalarDomain::Float16(a), ScalarDomain::Float16(b)) => Some(store_float_pair(
            env,
            ix,
            iy,
            narrow_float_pair(*a, op, *b),
            ScalarDomain::float16,
        )),
        (ScalarDomain::Bf16(a), ScalarDomain::Bf16(b)) => Some(store_float_pair(
            env,
            ix,
            iy,
            narrow_float_pair(*a, op, *b),
            ScalarDomain::bf16,
        )),
        _ => narrow_float_top_pair(env, ix, op, iy),
    }
}

fn narrow_float_top_pair(
    env: &mut [ScalarDomain],
    ix: usize,
    op: CmpOp,
    iy: usize,
) -> Option<bool> {
    match (&env[ix], &env[iy]) {
        (ScalarDomain::Float64(a), ScalarDomain::Top) => Some(narrow_float_vs_top(
            env,
            ix,
            iy,
            *a,
            op,
            ScalarDomain::float64,
        )),
        (ScalarDomain::Float32(a), ScalarDomain::Top) => Some(narrow_float_vs_top(
            env,
            ix,
            iy,
            *a,
            op,
            ScalarDomain::float32,
        )),
        (ScalarDomain::Float16(a), ScalarDomain::Top) => Some(narrow_float_vs_top(
            env,
            ix,
            iy,
            *a,
            op,
            ScalarDomain::float16,
        )),
        (ScalarDomain::Bf16(a), ScalarDomain::Top) => {
            Some(narrow_float_vs_top(env, ix, iy, *a, op, ScalarDomain::bf16))
        }
        (ScalarDomain::Top, ScalarDomain::Float64(b)) => Some(narrow_float_vs_top(
            env,
            iy,
            ix,
            *b,
            op.flip(),
            ScalarDomain::float64,
        )),
        (ScalarDomain::Top, ScalarDomain::Float32(b)) => Some(narrow_float_vs_top(
            env,
            iy,
            ix,
            *b,
            op.flip(),
            ScalarDomain::float32,
        )),
        (ScalarDomain::Top, ScalarDomain::Float16(b)) => Some(narrow_float_vs_top(
            env,
            iy,
            ix,
            *b,
            op.flip(),
            ScalarDomain::float16,
        )),
        (ScalarDomain::Top, ScalarDomain::Bf16(b)) => Some(narrow_float_vs_top(
            env,
            iy,
            ix,
            *b,
            op.flip(),
            ScalarDomain::bf16,
        )),
        _ => None,
    }
}

fn narrow_float_vs_top<F: CanonFloat>(
    env: &mut [ScalarDomain],
    fi: usize,
    ti: usize,
    iv: FloatInterval<F>,
    op: CmpOp,
    wrap: fn(FloatInterval<F>) -> ScalarDomain,
) -> bool {
    if op == CmpOp::Ne {
        return true;
    }
    let clean = strip_nan(iv);
    let Some((lo, hi)) = clean.bounds() else {
        env[fi] = ScalarDomain::Bottom;
        env[ti] = ScalarDomain::Bottom;
        return false;
    };
    if (op == CmpOp::Gt && hi == F::neg_inf()) || (op == CmpOp::Lt && lo == F::pos_inf()) {
        env[fi] = ScalarDomain::Bottom;
        env[ti] = ScalarDomain::Bottom;
        return false;
    }
    env[fi] = wrap(clean);
    if op == CmpOp::Eq {
        env[ti] = wrap(widen_signed_zeros(clean));
    }
    true
}

fn store_float_opt(env: &mut [ScalarDomain], idx: usize, dom: Option<ScalarDomain>) -> bool {
    match dom {
        Some(d) if !d.is_bottom() => {
            env[idx] = d;
            true
        }
        _ => {
            env[idx] = ScalarDomain::Bottom;
            false
        }
    }
}

fn store_float_pair<F: CanonFloat>(
    env: &mut [ScalarDomain],
    ix: usize,
    iy: usize,
    res: Option<(FloatInterval<F>, FloatInterval<F>)>,
    wrap: fn(FloatInterval<F>) -> ScalarDomain,
) -> bool {
    match res {
        Some((na, nb)) => {
            env[ix] = wrap(na);
            env[iy] = wrap(nb);
            true
        }
        None => {
            env[ix] = ScalarDomain::Bottom;
            env[iy] = ScalarDomain::Bottom;
            false
        }
    }
}

fn narrow_float_self<F: CanonFloat>(iv: FloatInterval<F>, op: CmpOp) -> Option<FloatInterval<F>> {
    match op {
        CmpOp::Eq | CmpOp::Le | CmpOp::Ge => {
            let clean = strip_nan(iv);
            (!clean.is_empty()).then_some(clean)
        }
        CmpOp::Ne => iv.may_nan().then(FloatInterval::nan_only),
        CmpOp::Lt | CmpOp::Gt => None,
    }
}

fn narrow_float_pair<F: CanonFloat>(
    a: FloatInterval<F>,
    op: CmpOp,
    b: FloatInterval<F>,
) -> Option<(FloatInterval<F>, FloatInterval<F>)> {
    match op {
        CmpOp::Eq => {
            let a_clean = strip_nan(a);
            let b_clean = strip_nan(b);
            let na = a_clean.meet(widen_signed_zeros(b_clean));
            let nb = b_clean.meet(widen_signed_zeros(a_clean));
            if na.is_empty() || nb.is_empty() {
                None
            } else {
                Some((na, nb))
            }
        }
        CmpOp::Ne => narrow_float_ne(a, b),
        CmpOp::Le => narrow_float_le(a, b),
        CmpOp::Lt => narrow_float_lt(a, b),
        CmpOp::Ge => narrow_float_le(b, a).map(|(nb, na)| (na, nb)),
        CmpOp::Gt => narrow_float_lt(b, a).map(|(nb, na)| (na, nb)),
    }
}

fn narrow_float_ne<F: CanonFloat>(
    a: FloatInterval<F>,
    b: FloatInterval<F>,
) -> Option<(FloatInterval<F>, FloatInterval<F>)> {
    if same_ieee_singleton_bounds(a, b) {
        match (a.may_nan(), b.may_nan()) {
            (false, false) => return None,
            (true, false) => return Some((FloatInterval::nan_only(), b)),
            (false, true) => return Some((a, FloatInterval::nan_only())),
            (true, true) => return Some((a, b)),
        }
    }
    Some((a, b))
}

fn narrow_float_le<F: CanonFloat>(
    a: FloatInterval<F>,
    b: FloatInterval<F>,
) -> Option<(FloatInterval<F>, FloatInterval<F>)> {
    let (Some((la, ha)), Some((lb, hb))) = (a.bounds(), b.bounds()) else {
        return None;
    };
    let hb_eff = if hb == F::neg_zero() {
        F::pos_zero()
    } else {
        hb
    };
    let la_eff = if la == F::pos_zero() {
        F::neg_zero()
    } else {
        la
    };
    let na = FloatInterval::closed(la, ha.min(hb_eff), false);
    let nb = FloatInterval::closed(lb.max(la_eff), hb, false);
    if na.is_empty() || nb.is_empty() {
        None
    } else {
        Some((na, nb))
    }
}

fn narrow_float_lt<F: CanonFloat>(
    a: FloatInterval<F>,
    b: FloatInterval<F>,
) -> Option<(FloatInterval<F>, FloatInterval<F>)> {
    let (Some((la, ha)), Some((lb, hb))) = (a.bounds(), b.bounds()) else {
        return None;
    };
    if !ieee_lt(la, hb) {
        return None;
    }
    let ha_cap = if hb == F::pos_zero() {
        F::neg_zero()
    } else {
        hb
    };
    let lb_cap = if la == F::neg_zero() {
        F::pos_zero()
    } else {
        la
    };
    let na = FloatInterval::closed(la, ha.min(ha_cap), false);
    let nb = FloatInterval::closed(lb.max(lb_cap), hb, false);
    if na.is_empty() || nb.is_empty() {
        None
    } else {
        Some((na, nb))
    }
}

fn strip_nan<F: CanonFloat>(iv: FloatInterval<F>) -> FloatInterval<F> {
    match iv.bounds() {
        Some((lo, hi)) => FloatInterval::closed(lo, hi, false),
        None => FloatInterval::empty(),
    }
}

fn widen_signed_zeros<F: CanonFloat>(iv: FloatInterval<F>) -> FloatInterval<F> {
    let Some((mut lo, mut hi)) = iv.bounds() else {
        return FloatInterval::empty();
    };
    if iv.may_neg_zero() || iv.may_pos_zero() {
        lo = lo.min(F::neg_zero());
        hi = hi.max(F::pos_zero());
    }
    FloatInterval::closed(lo, hi, false)
}

fn is_zero<F: CanonFloat>(v: F) -> bool {
    v == F::neg_zero() || v == F::pos_zero()
}

fn ieee_lt<F: CanonFloat>(a: F, b: F) -> bool {
    a < b && !(is_zero(a) && is_zero(b))
}

fn same_ieee_singleton_bounds<F: CanonFloat>(a: FloatInterval<F>, b: FloatInterval<F>) -> bool {
    let (Some((la, ha)), Some((lb, hb))) = (a.bounds(), b.bounds()) else {
        return false;
    };
    if is_zero(la) && is_zero(ha) && is_zero(lb) && is_zero(hb) {
        return true;
    }
    la == ha && lb == hb && la == lb
}
