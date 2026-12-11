//! Prelude-only scalar domain transfer refinement (`abs`, `min`, `max`,
//! `bitOr`, `bitAnd`, `shr`, `shl`) for [`crate::calls_match`]
//! (`R9-04/string-char-primitives`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_types::{Carrier, TypeId, without_atoms};

use crate::calls::ResolvedCallArg;
use crate::env::{FnSig, TypeEnv};
use crate::ops::extract_int_domain;

const MAX_SHL_REFINE_BITS: usize = 62;
const MAX_SHL_BASE_BITS: u64 = 1024;

/// Refines return intervals for standard prelude numeric/bitwise helpers (`abs`,
/// `min`, `max`, `bitOr`, `bitAnd`, `shr`, `shl`). Strictly gated on
/// `sig.is_prelude` so user-defined functions with the same names are never rewritten.
pub(crate) fn refine_prelude_return(
    env: &mut TypeEnv,
    interner: &Interner,
    sig: &FnSig,
    args: &[ResolvedCallArg],
) -> TypeId {
    if !sig.is_prelude {
        return sig.ret_ty;
    }
    let Some(name) = interner.resolve(sig.name) else {
        return sig.ret_ty;
    };
    if let Some(ty) = crate::prelude_corpus::refine_corpus_prelude_return(env, name, args) {
        return ty;
    }
    match (name, args) {
        ("int", [a]) => {
            let non_atom = env.arena.carriers(a.ty).diff(Carrier::Atom.mask());
            if non_atom.diff(Carrier::Int.mask()).is_empty() {
                without_atoms(&mut env.arena, a.ty)
            } else if non_atom.diff(Carrier::Rat.mask()).is_empty() {
                env.arena.int_ty
            } else if non_atom.contains(Carrier::Utf8String) {
                sig.ret_ty
            } else {
                env.arena.union([env.arena.int_ty, env.not_finite_ty])
            }
        }
        ("abs", [a]) => extract_int_domain(&env.arena, a.ty)
            .map_or(sig.ret_ty, |d| env.arena.int_interval(d.interval().abs())),
        ("min" | "max" | "bitOr" | "bitAnd" | "shr" | "shl", [a, b]) => {
            let (Some(da), Some(db)) = (
                extract_int_domain(&env.arena, a.ty),
                extract_int_domain(&env.arena, b.ty),
            ) else {
                return sig.ret_ty;
            };
            let iv = match name {
                "min" => da.interval().min(db.interval()),
                "max" => da.interval().max(db.interval()),
                "bitOr" => match nonneg_bitor_interval(da.interval(), db.interval()) {
                    Some(iv) => iv,
                    None => return sig.ret_ty,
                },
                "bitAnd" => match bitand_interval(da.interval(), db.interval()) {
                    Some(iv) => iv,
                    None => return sig.ret_ty,
                },
                "shr" => match shr_interval(da.interval(), db.interval()) {
                    Some(iv) => iv,
                    None => return sig.ret_ty,
                },
                _ => match shl_interval(da.interval(), db.interval()) {
                    Some(iv) => iv,
                    None => return sig.ret_ty,
                },
            };
            env.arena.int_interval(iv)
        }
        _ => sig.ret_ty,
    }
}

fn nonneg_finite_upper(iv: &Interval) -> Option<&Int> {
    match iv {
        Interval::Range {
            lo: Bound::Finite(lo),
            hi: Bound::Finite(hi),
        } if lo.signum() >= 0 => Some(hi),
        _ => None,
    }
}

/// Sound two's-complement `bitAnd(a, b)` interval transfer: if either operand
/// is non-negative with finite upper bound `hi`, every bit above `hi` is `0`
/// for all `x: int` (positive or negative), so `0 <= a & b <= min_finite_hi`.
fn bitand_interval(a: &Interval, b: &Interval) -> Option<Interval> {
    if let (
        Interval::Range {
            lo: Bound::Finite(la),
            hi: Bound::Finite(ha),
        },
        Interval::Range {
            lo: Bound::Finite(lb),
            hi: Bound::Finite(hb),
        },
    ) = (a, b)
        && la == ha
        && lb == hb
    {
        let exact = Int::from_bigint(la.as_bigint() & lb.as_bigint());
        return Some(Interval::singleton(exact));
    }
    let hi = match (nonneg_finite_upper(a), nonneg_finite_upper(b)) {
        (Some(ha), Some(hb)) => ha.min(hb).clone(),
        (Some(ha), None) => ha.clone(),
        (None, Some(hb)) => hb.clone(),
        (None, None) => return None,
    };
    Some(Interval::closed(
        Bound::Finite(Int::zero()),
        Bound::Finite(hi),
    ))
}

fn nonneg_bitor_interval(a: &Interval, b: &Interval) -> Option<Interval> {
    let (
        Interval::Range {
            lo: Bound::Finite(la),
            hi: Bound::Finite(ha),
        },
        Interval::Range {
            lo: Bound::Finite(lb),
            hi: Bound::Finite(hb),
        },
    ) = (a, b)
    else {
        return None;
    };
    if la.signum() < 0 || lb.signum() < 0 {
        return None;
    }
    let bits = ha.max(hb).bit_len();
    let mask = if bits == 0 {
        Int::zero()
    } else if bits <= 126 {
        Int::from((1i128 << bits) - 1)
    } else {
        return None;
    };
    Some(Interval::closed(
        Bound::Finite(la.max(lb).clone()),
        Bound::Finite(mask),
    ))
}

fn shr_nonneg_int(val: &Int, shift: &Int) -> Int {
    let bits = val.bit_len();
    let Some(s) = shift.to_i64().and_then(|n| u64::try_from(n).ok()) else {
        return Int::zero();
    };
    if s >= bits {
        Int::zero()
    } else {
        let s_usize = usize::try_from(s).unwrap_or(usize::MAX);
        Int::from_bigint(val.as_bigint() >> s_usize)
    }
}

/// Monotone interval transfer for arithmetic right-shift `shr(a, s)` on
/// non-negative `a` and non-negative shift count `s`.
fn shr_interval(a: &Interval, s: &Interval) -> Option<Interval> {
    let Interval::Range {
        lo: Bound::Finite(la),
        hi: ha_bound,
    } = a
    else {
        return None;
    };
    let Interval::Range {
        lo: Bound::Finite(s_lo),
        hi: s_hi_bound,
    } = s
    else {
        return None;
    };
    if la.signum() < 0 || s_lo.signum() < 0 {
        return None;
    }
    let lo = match s_hi_bound {
        Bound::Finite(s_hi) => shr_nonneg_int(la, s_hi),
        Bound::PosInf => Int::zero(),
        Bound::NegInf => return None,
    };
    let hi = match ha_bound {
        Bound::Finite(ha) => Bound::Finite(shr_nonneg_int(ha, s_lo)),
        Bound::PosInf => Bound::PosInf,
        Bound::NegInf => return None,
    };
    Some(Interval::closed(Bound::Finite(lo), hi))
}

/// Monotone interval transfer for left-shift `shl(a, s)` on finite non-negative
/// `a` and finite non-negative shift count `s <= 62`.
fn shl_interval(a: &Interval, s: &Interval) -> Option<Interval> {
    let (
        Interval::Range {
            lo: Bound::Finite(la),
            hi: Bound::Finite(ha),
        },
        Interval::Range {
            lo: Bound::Finite(s_lo),
            hi: Bound::Finite(s_hi),
        },
    ) = (a, s)
    else {
        return None;
    };
    if la.signum() < 0 || s_lo.signum() < 0 || ha.bit_len() > MAX_SHL_BASE_BITS {
        return None;
    }
    let s_lo_u = s_lo.to_i64().and_then(|n| usize::try_from(n).ok())?;
    let s_hi_u = s_hi.to_i64().and_then(|n| usize::try_from(n).ok())?;
    if s_hi_u > MAX_SHL_REFINE_BITS {
        return None;
    }
    let lo = Int::from_bigint(la.as_bigint() << s_lo_u);
    let hi = Int::from_bigint(ha.as_bigint() << s_hi_u);
    Some(Interval::closed(Bound::Finite(lo), Bound::Finite(hi)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bitand_shr_shl_interval_transfers_are_tight_and_sound() {
        let all = Interval::closed(Bound::NegInf, Bound::PosInf);
        let u8_iv = Interval::from_i64(0, 255);
        let mask15 = Interval::from_i64(15, 15);
        let neg_iv = Interval::from_i64(-10, -1);

        assert_eq!(
            bitand_interval(&all, &mask15),
            Some(Interval::from_i64(0, 15))
        );
        assert_eq!(
            bitand_interval(&mask15, &all),
            Some(Interval::from_i64(0, 15))
        );
        assert_eq!(
            bitand_interval(&Interval::from_i64(0, 10), &u8_iv),
            Some(Interval::from_i64(0, 10))
        );
        assert_eq!(
            bitand_interval(
                &Interval::from_i64(0x55, 0x55),
                &Interval::from_i64(0x0F, 0x0F)
            ),
            Some(Interval::from_i64(5, 5))
        );
        assert_eq!(bitand_interval(&neg_iv, &all), None);

        assert_eq!(
            shr_interval(&u8_iv, &Interval::from_i64(4, 4)),
            Some(Interval::from_i64(0, 15))
        );
        assert_eq!(
            shr_interval(&Interval::from_i64(16, 255), &Interval::from_i64(2, 4)),
            Some(Interval::from_i64(1, 63))
        );
        assert_eq!(
            shr_interval(&u8_iv, &Interval::at_least(Int::from(2))),
            Some(Interval::from_i64(0, 63))
        );
        assert_eq!(
            shr_interval(&u8_iv, &Interval::from_i64(10, 10)),
            Some(Interval::from_i64(0, 0))
        );
        assert_eq!(
            shr_interval(&Interval::at_least(Int::zero()), &Interval::from_i64(1, 2)),
            Some(Interval::at_least(Int::zero()))
        );
        assert_eq!(shr_interval(&neg_iv, &Interval::from_i64(1, 1)), None);
        assert_eq!(shr_interval(&u8_iv, &neg_iv), None);
        assert_eq!(
            shr_interval(&Interval::Empty, &Interval::from_i64(1, 1)),
            None
        );

        assert_eq!(
            shl_interval(&Interval::from_i64(0, 15), &Interval::from_i64(4, 4)),
            Some(Interval::from_i64(0, 240))
        );
        assert_eq!(
            shl_interval(&Interval::from_i64(1, 1), &Interval::from_i64(0, 7)),
            Some(Interval::from_i64(1, 128))
        );
        assert_eq!(shl_interval(&u8_iv, &Interval::from_i64(0, 63)), None);
        assert_eq!(shl_interval(&neg_iv, &Interval::from_i64(1, 2)), None);
        assert_eq!(shl_interval(&all, &Interval::from_i64(1, 2)), None);
    }
}
