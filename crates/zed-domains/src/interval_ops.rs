//! Internal division and exponentiation transfer helpers for [`Interval`].

use zed_num::{DEFAULT_POW_MAX_BITS, Int};

use crate::bound::Bound;
use crate::interval::Interval;

pub(crate) fn div_same_sign(
    l1: &Bound,
    h1: &Bound,
    c: &Bound,
    d: &Bound,
    positive_div: bool,
) -> Interval {
    let corners = [
        div_corner(l1, c, positive_div),
        div_corner(l1, d, positive_div),
        div_corner(h1, c, positive_div),
        div_corner(h1, d, positive_div),
    ];
    let lo = corners[0]
        .clone()
        .min(corners[1].clone())
        .min(corners[2].clone())
        .min(corners[3].clone());
    let hi = corners[0]
        .clone()
        .max(corners[1].clone())
        .max(corners[2].clone())
        .max(corners[3].clone());
    Interval::closed(lo, hi)
}

fn div_corner(num: &Bound, den: &Bound, positive_div: bool) -> Bound {
    match (num, den) {
        (Bound::Finite(a), Bound::Finite(b)) => Bound::Finite(a.div_floor(b).unwrap_or_default()),
        (Bound::Finite(a), Bound::PosInf) => {
            if a.is_negative() {
                Bound::Finite(Int::from(-1))
            } else {
                Bound::Finite(Int::zero())
            }
        }
        (Bound::Finite(a), Bound::NegInf) => {
            if a.is_positive() {
                Bound::Finite(Int::from(-1))
            } else {
                Bound::Finite(Int::zero())
            }
        }
        (Bound::NegInf, _) => {
            if positive_div {
                Bound::NegInf
            } else {
                Bound::PosInf
            }
        }
        (Bound::PosInf, _) => {
            if positive_div {
                Bound::PosInf
            } else {
                Bound::NegInf
            }
        }
    }
}

pub(crate) fn pow_interval(iv: &Interval, exp: u32) -> Interval {
    let Interval::Range { lo, hi } = iv else {
        return Interval::Empty;
    };
    if exp == 0 {
        return Interval::singleton(Int::one());
    }
    if exp == 1 {
        return iv.clone();
    }
    if exp % 2 == 1 {
        return Interval::closed(pow_bound(lo, exp, true), pow_bound(hi, exp, false));
    }
    let zero = Bound::Finite(Int::zero());
    if *lo >= zero {
        Interval::closed(pow_bound(lo, exp, true), pow_bound(hi, exp, false))
    } else if *hi <= zero {
        Interval::closed(pow_bound(hi, exp, true), pow_bound(lo, exp, false))
    } else {
        let hi_out = pow_bound(lo, exp, false).max(pow_bound(hi, exp, false));
        Interval::closed(zero, hi_out)
    }
}

fn pow_bound(b: &Bound, exp: u32, round_down: bool) -> Bound {
    match b {
        Bound::NegInf => {
            if exp % 2 == 1 {
                Bound::NegInf
            } else {
                Bound::PosInf
            }
        }
        Bound::PosInf => Bound::PosInf,
        Bound::Finite(n) => {
            if let Ok(v) = n.pow_checked(&Int::from(u64::from(exp)), DEFAULT_POW_MAX_BITS) {
                return Bound::Finite(v);
            }
            if n.is_negative() && exp % 2 == 1 {
                if round_down {
                    Bound::NegInf
                } else {
                    Bound::Finite(Int::from(-1))
                }
            } else if round_down {
                Bound::Finite(Int::zero())
            } else {
                Bound::PosInf
            }
        }
    }
}
