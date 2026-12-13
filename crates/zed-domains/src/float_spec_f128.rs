//! Native outward-rounded IEEE 754 binary128 ([`CanonF128`]) endpoint helpers
//! for [`crate::FloatInterval128`], avoiding lossy `f64` narrowing and overflow bridges.

#![forbid(unsafe_code)]

use zed_num::CanonF128;

#[inline]
const fn is_zero(x: CanonF128) -> bool {
    (x.to_bits() & !(1u128 << 127)) == 0
}

#[inline]
const fn is_neg(x: CanonF128) -> bool {
    (x.to_bits() >> 127) != 0
}

#[inline]
const fn finite_overflow(neg: bool) -> (CanonF128, CanonF128) {
    if neg {
        (CanonF128::NEG_INF, CanonF128::MIN)
    } else {
        (CanonF128::MAX, CanonF128::POS_INF)
    }
}

#[inline]
const fn finite_underflow(neg: bool) -> (CanonF128, CanonF128) {
    if neg {
        (CanonF128::NEG_ZERO.next_down(), CanonF128::NEG_ZERO)
    } else {
        (CanonF128::POS_ZERO, CanonF128::POS_ZERO.next_up())
    }
}

/// Dekker's exact `FastTwoSum` rounding residual for finite `lhs`, `rhs`, and finite `s = lhs + rhs`.
fn fast_two_sum_err(lhs: CanonF128, rhs: CanonF128, s: CanonF128) -> CanonF128 {
    let (big, small) = if lhs.abs() >= rhs.abs() {
        (lhs, rhs)
    } else {
        (rhs, lhs)
    };
    small.sub_rne(s.sub_rne(big))
}

/// Outward-rounded lower bound for `lhs + rhs` in binary128.
pub(crate) fn f128_add_down(lhs: CanonF128, rhs: CanonF128) -> CanonF128 {
    if lhs == CanonF128::NEG_INF || rhs == CanonF128::NEG_INF {
        return CanonF128::NEG_INF;
    }
    if lhs == CanonF128::POS_INF || rhs == CanonF128::POS_INF {
        return CanonF128::POS_INF;
    }
    let s = lhs.add_rne(rhs);
    if s.is_infinite() {
        return finite_overflow(is_neg(s)).0;
    }
    if is_zero(s) {
        return s;
    }
    let err = fast_two_sum_err(lhs, rhs, s);
    if !is_zero(err) && is_neg(err) {
        s.next_down()
    } else {
        s
    }
}

/// Outward-rounded upper bound for `lhs + rhs` in binary128.
pub(crate) fn f128_add_up(lhs: CanonF128, rhs: CanonF128) -> CanonF128 {
    if lhs == CanonF128::POS_INF || rhs == CanonF128::POS_INF {
        return CanonF128::POS_INF;
    }
    if lhs == CanonF128::NEG_INF || rhs == CanonF128::NEG_INF {
        return CanonF128::NEG_INF;
    }
    let s = lhs.add_rne(rhs);
    if s.is_infinite() {
        return finite_overflow(is_neg(s)).1;
    }
    if is_zero(s) {
        return s;
    }
    let err = fast_two_sum_err(lhs, rhs, s);
    if !is_zero(err) && !is_neg(err) {
        s.next_up()
    } else {
        s
    }
}

/// Outward-rounded `(lo, hi)` bounds for `lhs * rhs`, or `None` if `NaN`.
pub(crate) fn f128_mul_bounds(lhs: CanonF128, rhs: CanonF128) -> Option<(CanonF128, CanonF128)> {
    let p = lhs.mul_rne(rhs);
    if p.is_nan() {
        return None;
    }
    if p.is_infinite() {
        return Some(if lhs.is_infinite() || rhs.is_infinite() {
            (p, p)
        } else {
            finite_overflow(is_neg(p))
        });
    }
    if is_zero(p) {
        return Some(if is_zero(lhs) || is_zero(rhs) {
            (p, p)
        } else {
            finite_underflow(is_neg(p))
        });
    }
    Some((p.next_down(), p.next_up()))
}

/// Outward-rounded `(lo, hi)` bounds for `lhs / rhs`, or `None` if `NaN`.
pub(crate) fn f128_div_bounds(lhs: CanonF128, rhs: CanonF128) -> Option<(CanonF128, CanonF128)> {
    let q = lhs.div_rne(rhs);
    if q.is_nan() {
        return None;
    }
    if q.is_infinite() {
        return Some(if lhs.is_infinite() || is_zero(rhs) {
            (q, q)
        } else {
            finite_overflow(is_neg(q))
        });
    }
    if is_zero(q) {
        return Some(if is_zero(lhs) || rhs.is_infinite() {
            (q, q)
        } else {
            finite_underflow(is_neg(q))
        });
    }
    Some((q.next_down(), q.next_up()))
}
