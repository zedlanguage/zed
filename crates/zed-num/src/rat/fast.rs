//! Stack-allocated `i128` fast paths for canonical [`Rat`] construction and
//! arithmetic when operands fit in `IntRepr::Small(i64)`.

use crate::int::{Int, gcd_u64};
use crate::rat::Rat;

/// Canonicalizes `num / den` for small `i64` inputs without intermediate heap
/// allocation (`den != 0`, `num != 0`).
#[inline]
pub(super) fn new_small(n: i64, d: i64) -> Rat {
    let (n128, d_u) = if d < 0 {
        (-i128::from(n), d.unsigned_abs())
    } else {
        (i128::from(n), d as u64)
    };
    let g = gcd_u64(n.unsigned_abs(), d_u);
    Rat::from_raw_parts(Int::from(n128 / i128::from(g)), Int::from(d_u / g))
}

/// Computes `an / ad + bn / bd` in exact `i128` arithmetic, returning `None`
/// only when the unreduced numerator overflows `i128`.
#[inline]
pub(super) fn add_small_signed(an: i64, ad: i64, bn: i128, bd: i64) -> Option<Rat> {
    let ad_u = ad as u64;
    let bd_u = bd as u64;
    let g = gcd_u64(ad_u, bd_u);
    let a_den = ad_u / g;
    let b_den = bd_u / g;
    let lhs = i128::from(an).checked_mul(i128::from(b_den))?;
    let rhs = bn.checked_mul(i128::from(a_den))?;
    let num = lhs.checked_add(rhs)?;
    if num == 0 {
        return Some(Rat::zero());
    }
    let den = u128::from(a_den) * u128::from(bd_u);
    if g == 1 {
        return Some(Rat::from_raw_parts(Int::from(num), Int::from(den)));
    }
    let rem = (num.unsigned_abs() % u128::from(g)) as u64;
    let g2 = gcd_u64(rem, g);
    Some(Rat::from_raw_parts(
        Int::from(num / i128::from(g2)),
        Int::from(den / u128::from(g2)),
    ))
}

/// Computes `(an / ad) * (bn / bd_u)` in exact `i128` arithmetic with
/// cross-cancellation (`ad > 0`, `bd_u > 0`, `|bn| <= 2^63`).
#[inline]
pub(super) fn mul_small_signed(an: i64, ad: i64, bn: i128, bd_u: u64) -> Rat {
    let g1 = gcd_u64(an.unsigned_abs(), bd_u);
    let g2 = gcd_u64(bn.unsigned_abs() as u64, ad as u64);
    let num = (i128::from(an) / i128::from(g1)) * (bn / i128::from(g2));
    let den = u128::from((ad as u64) / g2) * u128::from(bd_u / g1);
    Rat::from_raw_parts(Int::from(num), Int::from(den))
}
