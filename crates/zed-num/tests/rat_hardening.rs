//! Hardening regression tests for `Rat::pow_checked`, `Rat::cmp` bit-length
//! pre-check, `Rat::cmp_f64` subnormals, `Int::sub` mixed fast path, and
//! clone-free `Rat::sort_slice` wide key computation (`S1-18`, `S1-19`,
//! `S1-23`, `S1-24`).

use std::cmp::Ordering;

use zed_num::{CanonF64, Int, NumError, Rat};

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
    // `A1-08`: bit cap 0 rejects results requiring 1 bit (`1`, `-1`, `Rat(0)` with `den = 1`),
    // while `Int(0).pow_checked(2, 0)` succeeds because `0.bit_len() == 0`.
    assert_eq!(
        Int::from(2).pow_checked(&Int::zero(), 0),
        Err(NumError::ExponentOverflow { max_bits: 0 })
    );
    assert_eq!(
        Int::one().pow_checked(&Int::from(5), 0),
        Err(NumError::ExponentOverflow { max_bits: 0 })
    );
    assert_eq!(
        Int::from(-1).pow_checked(&Int::from(5), 0),
        Err(NumError::ExponentOverflow { max_bits: 0 })
    );
    assert_eq!(Int::zero().pow_checked(&Int::from(2), 0), Ok(Int::zero()));
    assert_eq!(
        Rat::zero().pow_checked(&Int::from(2), 0),
        Err(NumError::ExponentOverflow { max_bits: 0 })
    );
    assert_eq!(
        Rat::one().pow_checked(&Int::zero(), 0),
        Err(NumError::ExponentOverflow { max_bits: 0 })
    );
    assert_eq!(
        Int::from(2).pow_checked(&Int::from(1u128 << 32), 1u64 << 32),
        Err(NumError::ExponentOverflow {
            max_bits: 1u64 << 32
        })
    );
    assert_eq!(
        Int::from(2).pow_checked(&Int::from(1u128 << 80), 1024),
        Err(NumError::ExponentOverflow { max_bits: 1024 })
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

    // A1-28: genuinely irreducible wide rationals with |L - R| == 1 that MUST take the
    // wide cross-product path (`t = 2^119`: `(2t+1)/(3t+1)` vs `(3t+1)/(4t+1)`,
    // `(2t+1)(4t+1) - (3t+1)^2 = -t^2 < 0`).
    let t = Int::from(2).pow(119);
    let two_t1 = t.mul(&Int::from(2)).add(&Int::one());
    let three_t1 = t.mul(&Int::from(3)).add(&Int::one());
    let four_t1 = t.mul(&Int::from(4)).add(&Int::one());
    let a = Rat::new(two_t1, three_t1.clone()).unwrap();
    let b = Rat::new(three_t1, four_t1).unwrap();
    assert!(a.num_ref().as_small().is_none() && a.den_ref().as_small().is_none());
    assert!(b.num_ref().as_small().is_none() && b.den_ref().as_small().is_none());
    let lhs_bits = a.num_ref().bit_len() + b.den_ref().bit_len();
    let rhs_bits = b.num_ref().bit_len() + a.den_ref().bit_len();
    assert_eq!(lhs_bits.abs_diff(rhs_bits), 1);
    assert_eq!(a.cmp(&b), Ordering::Less);
    assert_eq!(b.cmp(&a), Ordering::Greater);
    assert_eq!(a.neg().cmp(&b.neg()), Ordering::Greater);
    assert_eq!(b.neg().cmp(&a.neg()), Ordering::Less);

    // A1-31: wide `Rat::mul` identity fast paths & borrow-without-clone coprime ops.
    assert_eq!(a.mul(&Rat::one()), a);
    assert_eq!(Rat::one().mul(&a), a);
    assert_eq!(a.add(&a.neg()), Rat::zero());
    let coprime_p = Rat::new(Int::from(2).pow(100).add(&Int::one()), Int::from(3)).unwrap();
    let coprime_q = Rat::new(Int::from(2).pow(100).add(&Int::from(3)), Int::from(5)).unwrap();
    let sum_pq = coprime_p.add(&coprime_q);
    assert_eq!(sum_pq.den_ref(), &Int::from(15));
    let cancel_a = Rat::new(Int::from(5), Int::from(3)).unwrap();
    let cancel_b = Rat::new(Int::from(-5), Int::from(3)).unwrap();
    assert_eq!(cancel_a.add(&cancel_b), Rat::zero());
    let coprime_cancel = Rat::new(Int::from(1), Int::from(2)).unwrap();
    assert_eq!(
        coprime_cancel.add(&Rat::new(Int::from(-1), Int::from(2)).unwrap()),
        Rat::zero()
    );
    // Coprime-denominator sum cancelling to 0 (`a/1 + (-a)/1` with `gcd(1, 1) == 1`).
    assert_eq!(
        Rat::from_int(Int::from(7)).add(&Rat::from_int(Int::from(-7))),
        Rat::zero()
    );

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

#[test]
fn sort_slice_rule4_crossover_differential_parity_126_to_130() {
    // `C1-13`: straddle exact `len < 128` crossover (`126..=130`) for both `CanonF64::sort_slice`
    // and `Rat::sort_slice` (pure <= 2^53 AND mixed > 2^53 slices).
    for len in 126..=130usize {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64 ^ (len as u64);
        let mut floats = Vec::with_capacity(len);
        let mut small_rats = Vec::with_capacity(len);
        let mut mixed_rats = Vec::with_capacity(len);
        for i in 0..len {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let f = match i % 11 {
                0 => f64::NAN,
                1 => -0.0,
                2 => 0.0,
                3 => f64::INFINITY,
                4 => f64::NEG_INFINITY,
                _ => f64::from_bits(seed),
            };
            floats.push(CanonF64::new(f));

            let n = ((seed >> 34) as i64) - (1i64 << 29);
            let d = ((seed & 0xff) as i64) + 1;
            small_rats.push(Rat::new(Int::from(n), Int::from(d)).unwrap());

            let wide_n = if i == len - 1 {
                Int::from(1i64 << 55).add(&Int::from(i as i64))
            } else {
                Int::from(n)
            };
            mixed_rats.push(Rat::new(wide_n, Int::from(d)).unwrap());
        }

        let mut f_exp = floats.clone();
        f_exp.sort();
        CanonF64::sort_slice(&mut floats);
        assert_eq!(floats, f_exp);

        let mut s_exp = small_rats.clone();
        s_exp.sort();
        Rat::sort_slice(&mut small_rats);
        assert_eq!(small_rats, s_exp);

        let mut m_exp = mixed_rats.clone();
        m_exp.sort();
        Rat::sort_slice(&mut mixed_rats);
        assert_eq!(mixed_rats, m_exp);
    }
}
