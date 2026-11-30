//! Hardening regression tests for `Rat::pow_checked`, `Rat::cmp` bit-length
//! pre-check, `Rat::cmp_f64` subnormals, `Int::sub` mixed fast path, and
//! clone-free `Rat::sort_slice` wide key computation (`S1-18`, `S1-19`,
//! `S1-23`, `S1-24`).

use std::cmp::Ordering;

use zed_num::{Int, NumError, Rat};

#[test]
fn rat_cmp_f64_subnormal_boundaries() {
    let min_sub = f64::from_bits(1); // 2^-1074
    let max_sub = f64::from_bits(0x000f_ffff_ffff_ffff); // (2^52 - 1) * 2^-1074

    let r_min = Rat::from_f64(min_sub).unwrap();
    let r_below_min = Rat::new(Int::one(), Int::from(2).pow(1075)).unwrap();
    let r_above_min = Rat::new(Int::from(3), Int::from(2).pow(1075)).unwrap();
    assert_eq!(r_below_min.cmp_f64(min_sub), Some(Ordering::Less));
    assert_eq!(r_min.cmp_f64(min_sub), Some(Ordering::Equal));
    assert_eq!(r_above_min.cmp_f64(min_sub), Some(Ordering::Greater));

    // Negative smallest subnormal (-2^-1074).
    assert_eq!(r_above_min.neg().cmp_f64(-min_sub), Some(Ordering::Less));
    assert_eq!(r_min.neg().cmp_f64(-min_sub), Some(Ordering::Equal));
    assert_eq!(r_below_min.neg().cmp_f64(-min_sub), Some(Ordering::Greater));

    // Largest positive & negative subnormals.
    let r_max = Rat::from_f64(max_sub).unwrap();
    let eps = Rat::new(Int::one(), Int::from(2).pow(1080)).unwrap();
    assert_eq!(r_max.sub(&eps).cmp_f64(max_sub), Some(Ordering::Less));
    assert_eq!(r_max.cmp_f64(max_sub), Some(Ordering::Equal));
    assert_eq!(r_max.add(&eps).cmp_f64(max_sub), Some(Ordering::Greater));

    assert_eq!(
        r_max.neg().sub(&eps).cmp_f64(-max_sub),
        Some(Ordering::Less)
    );
    assert_eq!(r_max.neg().cmp_f64(-max_sub), Some(Ordering::Equal));
    assert_eq!(
        r_max.neg().add(&eps).cmp_f64(-max_sub),
        Some(Ordering::Greater)
    );
}

#[test]
fn rat_pow_checked_bounds_and_edge_cases() {
    let base = Rat::new(Int::from(-2), Int::from(3)).unwrap();
    assert_eq!(base.pow_checked(&Int::zero(), 1), Ok(Rat::one()));
    assert_eq!(Rat::zero().pow_checked(&Int::zero(), 1), Ok(Rat::one()));
    assert_eq!(
        Rat::zero().pow_checked(&Int::from(2).pow(100), 64),
        Ok(Rat::zero())
    );
    assert_eq!(
        Rat::zero().pow_checked(&Int::from(-1), 64),
        Err(NumError::DivisionByZero)
    );
    assert_eq!(
        base.pow_checked(&Int::from(3), 64),
        Ok(Rat::new(Int::from(-8), Int::from(27)).unwrap())
    );
    assert_eq!(
        base.pow_checked(&Int::from(-3), 64),
        Ok(Rat::new(Int::from(-27), Int::from(8)).unwrap())
    );
    // Unit bases remain bounded even for huge exponents.
    assert_eq!(
        Rat::from_int(Int::from(-1)).pow_checked(&Int::from(2).pow(100).add(&Int::one()), 16),
        Ok(Rat::from_int(Int::from(-1)))
    );
    // Overflow triggered on numerator or denominator (positive and negative exponent).
    assert_eq!(
        base.pow_checked(&Int::from(200), 64),
        Err(NumError::ExponentOverflow { max_bits: 64 })
    );
    assert_eq!(
        Rat::new(Int::one(), Int::from(3))
            .unwrap()
            .pow_checked(&Int::from(100), 64),
        Err(NumError::ExponentOverflow { max_bits: 64 })
    );
    assert_eq!(
        base.pow_checked(&Int::from(-200), 64),
        Err(NumError::ExponentOverflow { max_bits: 64 })
    );
}

#[test]
fn rat_cmp_bit_length_precheck_and_int_sub_mixed() {
    // S1-23: exercise all 4 bit-length pre-check exits (lhs >> rhs and rhs >> lhs,
    // both positive and negative) plus the |L - R| <= 1 cross-multiply fallthrough.
    let big_hi = Rat::new(Int::from(2).pow(220).add(&Int::one()), Int::from(3)).unwrap();
    let big_lo = Rat::new(Int::from(2).pow(200).add(&Int::one()), Int::from(5)).unwrap();
    assert_eq!(big_hi.cmp(&big_lo), Ordering::Greater);
    assert_eq!(big_lo.cmp(&big_hi), Ordering::Less);
    assert_eq!(big_hi.neg().cmp(&big_lo.neg()), Ordering::Less);
    assert_eq!(big_lo.neg().cmp(&big_hi.neg()), Ordering::Greater);

    // Adjacent bit-length boundary (|L - R| == 1) where cross-multiplication is required:
    // L = bl(2^120) + bl(2^121) = 121 + 122 = 243; R = bl(3*2^119) + bl(3*2^119) = 121 + 121 = 242,
    // yet 2^120 * 2^121 = 8 * 2^238 < 9 * 2^238 = (3*2^119)^2!
    let a = Rat::new(
        Int::from(2).pow(120),
        Int::from(3).mul(&Int::from(2).pow(119)),
    )
    .unwrap();
    let b = Rat::new(
        Int::from(3).mul(&Int::from(2).pow(119)),
        Int::from(2).pow(121),
    )
    .unwrap();
    assert_eq!(a.cmp(&b), Ordering::Less);
    assert_eq!(b.cmp(&a), Ordering::Greater);
    assert_eq!(a.neg().cmp(&b.neg()), Ordering::Greater);
    assert_eq!(b.neg().cmp(&a.neg()), Ordering::Less);

    // S1-24: mixed (Small, Big) subtraction without temporary BigInt::from(*a).
    let big_pos = Int::from(2).pow(100);
    let big_neg = big_pos.neg();
    assert_eq!(Int::from(5).sub(&big_pos), big_pos.sub(&Int::from(5)).neg());
    assert_eq!(Int::from(-5).sub(&big_neg), big_pos.sub(&Int::from(5)));
    assert_eq!(
        Int::from(i64::MIN).sub(&big_pos),
        Int::from(i64::MIN).add(&big_neg)
    );
}

#[test]
fn rat_sort_slice_wide_small_and_big_paths() {
    // Exercises `scaled_ratio_top25` across both (Small, Small) > 2^53 (shift >= 0 and shift < 0)
    // and BigInt numerators/denominators (shift >= 0 and shift < 0), plus extreme i64::MIN / i64::MAX.
    let mut vals = Vec::with_capacity(200);
    vals.push(Rat::new(Int::from(i64::MIN), Int::from(3)).unwrap());
    vals.push(Rat::new(Int::from(i64::MAX), Int::from(3)).unwrap());
    vals.push(Rat::new(Int::one(), Int::from(i64::MAX)).unwrap());
    vals.push(Rat::new(Int::from(-1), Int::from(i64::MAX)).unwrap());
    let wide_base = 1i64 << 56;
    for k in -48..48i64 {
        // (Small, Small) > 2^53 with shift >= 0 (approx_e ~ 0).
        vals.push(Rat::new(Int::from(wide_base + k * 7), Int::from(wide_base + 11)).unwrap());
        // (Small, Small) > 2^53 with shift < 0 (approx_e > 24).
        vals.push(
            Rat::new(
                Int::from(wide_base + k * 13),
                Int::from(3 + (k.unsigned_abs() % 5) as i64),
            )
            .unwrap(),
        );
    }
    // (Big, Small) with shift < 0 and (Small, Big) with shift >= 0.
    let big100 = Int::from(2).pow(100);
    vals.push(Rat::new(big100.add(&Int::from(7)), Int::from(3)).unwrap());
    vals.push(Rat::new(big100.add(&Int::from(9)), Int::from(3)).unwrap());
    vals.push(Rat::new(Int::from(-7), big100.add(&Int::from(5))).unwrap());
    vals.push(Rat::new(Int::from(7), big100.add(&Int::from(5))).unwrap());

    let mut expected = vals.clone();
    expected.sort();
    Rat::sort_slice(&mut vals);
    assert_eq!(vals, expected);
}
