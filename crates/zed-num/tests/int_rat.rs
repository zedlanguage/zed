//! Exhaustive unit and regression tests for `Int` and `Rat`.

use std::cmp::Ordering;
use std::collections::HashSet;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use num_bigint::BigInt;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, DEFAULT_POW_MAX_BITS, Int, NumError, Rat};

fn hash_of<T: Hash>(value: &T) -> u64 {
    let mut h = DefaultHasher::new();
    value.hash(&mut h);
    h.finish()
}

#[test]
fn int_inline_promotion_demotion_and_basic_ops() {
    assert_eq!(Int::default(), Int::zero());
    assert!(Int::zero().is_zero());
    assert!(!Int::one().is_zero());
    assert!(Int::one().is_positive());
    assert!(Int::from(-1i8).is_negative());
    assert_eq!(Int::zero().signum(), 0);
    assert_eq!(Int::from(5i16).signum(), 1);
    assert_eq!(Int::from(-5i32).signum(), -1);
    assert_eq!(Int::zero().bit_len(), 0);
    assert_eq!(Int::one().bit_len(), 1);
    assert_eq!(Int::from(i64::MIN).bit_len(), 64);

    // Overflow from Small(i64) to Big and demotion back to Small(i64).
    let max = Int::from(i64::MAX);
    let min = Int::from(i64::MIN);
    assert_eq!(max.as_small(), Some(i64::MAX));
    assert_eq!(min.as_small(), Some(i64::MIN));

    let over_max = max.add(&Int::one());
    assert_eq!(over_max.as_small(), None);
    assert_eq!(over_max.signum(), 1);
    assert_eq!(over_max.bit_len(), 64);
    assert!(over_max.is_positive());
    assert!(!over_max.is_negative());
    assert!(!over_max.is_odd());
    assert_eq!(over_max.sub(&Int::one()), max);
    assert_eq!(over_max.sub(&Int::one()).as_small(), Some(i64::MAX));

    let under_min = min.sub(&Int::one());
    assert_eq!(under_min.as_small(), None);
    assert_eq!(under_min.signum(), -1);
    assert!(under_min.is_negative());
    assert!(under_min.is_odd());
    assert_eq!(under_min.add(&Int::one()), min);
    assert_eq!(under_min.add(&Int::one()).as_small(), Some(i64::MIN));

    // i64::MIN negation and abs overflow i64 -> promote cleanly.
    let neg_min = min.neg();
    assert_eq!(neg_min, over_max);
    assert_eq!(min.abs(), over_max);
    assert_eq!(over_max.neg(), min);
    assert_eq!(under_min.abs(), over_max.add(&Int::one()));

    // Mixed Small/Big arithmetic and ordering.
    let prod = max.mul(&max);
    assert_eq!(prod.as_small(), None);
    assert_eq!(Int::from(2u8).mul(&prod), prod.add(&prod));
    assert_eq!(prod.mul(&Int::from(2u16)), prod.add(&prod));
    assert_eq!(prod.mul(&prod).signum(), 1);
    assert_eq!(
        Int::from(3u32).add(&over_max),
        over_max.add(&Int::from(3u32))
    );
    assert_eq!(
        Int::from(3u32).sub(&over_max),
        over_max.sub(&Int::from(3u32)).neg()
    );
    assert_eq!(
        over_max.sub(&under_min),
        over_max.mul(&Int::from(2)).add(&Int::one())
    );

    // Ordering across Small and Big (positive and negative).
    assert!(under_min < min);
    assert!(min < Int::zero());
    assert!(Int::zero() < max);
    assert!(max < over_max);
    assert!(over_max > max);
    assert!(under_min < max);
    assert!(max > under_min);
    assert_eq!(over_max.partial_cmp(&max), Some(Ordering::Greater));
    assert_ne!(over_max, max);
    assert_eq!(over_max.to_string(), "9223372036854775808");
    assert_eq!(Int::from(-42i64).to_string(), "-42");
    assert_eq!(over_max.as_bigint(), BigInt::from(1u128 << 63));
    assert_eq!(Int::from(12i64).as_bigint(), BigInt::from(12i64));
    assert_eq!(over_max.to_bigint(), BigInt::from(1u128 << 63));
    assert_eq!(Int::from(12i64).to_bigint(), BigInt::from(12i64));
}

#[test]
fn int_wide_hash_avoids_signum_collision() {
    let base = Int::from(1u128 << 100);
    let mut hashes = HashSet::new();
    let mut set = HashSet::new();
    for i in 0..256i64 {
        let v = base.add(&Int::from(i));
        assert_eq!(v.as_small(), None);
        hashes.insert(hash_of(&v));
        set.insert(v);
    }
    // Wide values must hash all magnitude words rather than collapsing to signum.
    assert!(
        hashes.len() > 240,
        "wide Int hashes must be well-distributed"
    );
    assert_eq!(set.len(), 256);
    assert!(set.contains(&base.add(&Int::from(123))));
    assert!(!set.contains(&base.add(&Int::from(999))));

    // Negative wide values hash distinctly from positive wide values too.
    let neg_v = base.neg();
    assert_ne!(hash_of(&base), hash_of(&neg_v));
}

#[test]
fn int_division_modes_all_signs_and_bigints() {
    // (a, b, div_floor, mod_floor, div_euclid, rem_euclid)
    let cases = [
        (7i64, 3i64, 2i64, 1i64, 2i64, 1i64),
        (-7, 3, -3, 2, -3, 2),
        (7, -3, -3, -2, -2, 1),
        (-7, -3, 2, -1, 3, 2),
        (6, 3, 2, 0, 2, 0),
        (-6, 3, -2, 0, -2, 0),
        (6, -3, -2, 0, -2, 0),
        (-6, -3, 2, 0, 2, 0),
    ];
    for (a, b, df, mf, de, re) in cases {
        let ia = Int::from(a);
        let ib = Int::from(b);
        assert_eq!(ia.div_floor(&ib), Ok(Int::from(df)));
        assert_eq!(ia.mod_floor(&ib), Ok(Int::from(mf)));
        assert_eq!(ia.div_euclid(&ib), Ok(Int::from(de)));
        assert_eq!(ia.rem_euclid(&ib), Ok(Int::from(re)));
        // Invariant: a == q * b + r
        assert_eq!(Int::from(df).mul(&ib).add(&Int::from(mf)), ia);
        assert_eq!(Int::from(de).mul(&ib).add(&Int::from(re)), ia);
    }

    // i64::MIN / -1 promotes cleanly instead of panicking.
    let min = Int::from(i64::MIN);
    let m1 = Int::from(-1);
    assert_eq!(min.div_floor(&m1), Ok(Int::from(1u128 << 63)));
    assert_eq!(min.mod_floor(&m1), Ok(Int::zero()));
    assert_eq!(min.div_euclid(&m1), Ok(Int::from(1u128 << 63)));
    assert_eq!(min.rem_euclid(&m1), Ok(Int::zero()));

    // BigInt operands across all 4 sign combinations.
    let big_a = Int::from(1i128 << 80).add(&Int::from(7));
    let big_b = Int::from(1i128 << 70).add(&Int::from(3));
    for (sa, sb) in [(1, 1), (-1, 1), (1, -1), (-1, -1)] {
        let a = if sa < 0 { big_a.neg() } else { big_a.clone() };
        let b = if sb < 0 { big_b.neg() } else { big_b.clone() };
        let qf = a.div_floor(&b).unwrap();
        let rf = a.mod_floor(&b).unwrap();
        assert_eq!(qf.mul(&b).add(&rf), a);
        assert!(rf.is_zero() || rf.signum() == b.signum());
        assert!(rf.abs() < b.abs());

        let qe = a.div_euclid(&b).unwrap();
        let re = a.rem_euclid(&b).unwrap();
        assert_eq!(qe.mul(&b).add(&re), a);
        assert!(!re.is_negative());
        assert!(re < b.abs());
    }

    // Division by zero & non-positive modulus errors.
    let zero = Int::zero();
    assert_eq!(Int::one().div_floor(&zero), Err(NumError::DivisionByZero));
    assert_eq!(Int::one().mod_floor(&zero), Err(NumError::DivisionByZero));
    assert_eq!(Int::one().div_euclid(&zero), Err(NumError::DivisionByZero));
    assert_eq!(Int::one().rem_euclid(&zero), Err(NumError::DivisionByZero));
    assert_eq!(
        Int::one().rem_positive(&zero),
        Err(NumError::NonPositiveModulus)
    );
    assert_eq!(
        Int::one().rem_positive(&Int::from(-3)),
        Err(NumError::NonPositiveModulus)
    );
    assert_eq!(Int::from(-7).rem_positive(&Int::from(3)), Ok(Int::from(2)));
}

#[test]
fn int_pow_and_checked_conversions() {
    assert_eq!(Int::zero().pow(0), Int::one());
    assert_eq!(Int::zero().pow(5), Int::zero());
    assert_eq!(Int::one().pow(999), Int::one());
    assert_eq!(Int::from(-1).pow(4), Int::one());
    assert_eq!(Int::from(-1).pow(5), Int::from(-1));
    assert_eq!(Int::from(3).pow(5), Int::from(243));
    assert_eq!(Int::from(2).pow(64), Int::from(1u128 << 64));
    assert_eq!(Int::pow2(0), Int::one());
    assert_eq!(Int::pow2(62), Int::from(1i64 << 62));
    assert_eq!(Int::pow2(63), Int::from(1u128 << 63));
    assert_eq!(Int::pow2(256), Int::from(2).pow(256));
    assert_eq!(
        Int::from(1u128 << 64).pow(2),
        Int::from_bigint(BigInt::from(1u8) << 128)
    );

    // pow_checked edge cases and overflow refusal.
    assert_eq!(
        Int::from(2).pow_checked(&Int::from(-1), 64),
        Err(NumError::NegativeExponent)
    );
    assert_eq!(Int::from(5).pow_checked(&Int::zero(), 1), Ok(Int::one()));
    let huge_exp = Int::from(1u128 << 100);
    assert_eq!(Int::zero().pow_checked(&huge_exp, 16), Ok(Int::zero()));
    assert_eq!(Int::one().pow_checked(&huge_exp, 16), Ok(Int::one()));
    assert_eq!(Int::from(-1).pow_checked(&huge_exp, 16), Ok(Int::one()));
    assert_eq!(
        Int::from(-1).pow_checked(&huge_exp.add(&Int::one()), 16),
        Ok(Int::from(-1))
    );
    assert_eq!(
        Int::from(2).pow_checked(&huge_exp, DEFAULT_POW_MAX_BITS),
        Err(NumError::ExponentOverflow {
            max_bits: DEFAULT_POW_MAX_BITS
        })
    );
    assert_eq!(
        Int::from(2).pow_checked(&Int::from(100), 50),
        Err(NumError::ExponentOverflow { max_bits: 50 })
    );
    assert_eq!(
        Int::from(3).pow_checked(&Int::from(10), 15),
        Err(NumError::ExponentOverflow { max_bits: 15 })
    );
    assert_eq!(
        Int::from(3).pow_checked(&Int::from(10), 16),
        Ok(Int::from(59049))
    );

    // Checked conversions for all 10 primitive integer types.
    assert_eq!(Int::from(i8::MIN).to_i8(), Some(i8::MIN));
    assert_eq!(Int::from(i8::MAX).to_i8(), Some(i8::MAX));
    assert_eq!(Int::from(128i32).to_i8(), None);
    assert_eq!(Int::from(i16::MIN).to_i16(), Some(i16::MIN));
    assert_eq!(Int::from(i16::MAX).to_i16(), Some(i16::MAX));
    assert_eq!(Int::from(40_000i32).to_i16(), None);
    assert_eq!(Int::from(i32::MIN).to_i32(), Some(i32::MIN));
    assert_eq!(Int::from(i32::MAX).to_i32(), Some(i32::MAX));
    assert_eq!(Int::from(i64::MAX).to_i32(), None);
    assert_eq!(Int::from(i64::MIN).to_i64(), Some(i64::MIN));
    assert_eq!(Int::from(i128::MAX).to_i64(), None);
    assert_eq!(Int::from(i128::MIN).to_i128(), Some(i128::MIN));
    assert_eq!(Int::from(i128::MAX).to_i128(), Some(i128::MAX));
    assert_eq!(Int::from(i64::MAX).to_i128(), Some(i128::from(i64::MAX)));
    assert_eq!(Int::from(u128::MAX).to_i128(), None);

    assert_eq!(Int::from(u8::MAX).to_u8(), Some(u8::MAX));
    assert_eq!(Int::from(-1).to_u8(), None);
    assert_eq!(Int::from(u16::MAX).to_u16(), Some(u16::MAX));
    assert_eq!(Int::from(-1).to_u16(), None);
    assert_eq!(Int::from(u32::MAX).to_u32(), Some(u32::MAX));
    assert_eq!(Int::from(-1).to_u32(), None);
    assert_eq!(Int::from(u64::MAX).to_u64(), Some(u64::MAX));
    assert_eq!(Int::from(42u64).to_u64(), Some(42));
    assert_eq!(Int::from(-1).to_u64(), None);
    assert_eq!(Int::from(u128::MAX).to_u128(), Some(u128::MAX));
    assert_eq!(Int::from(42u128).to_u128(), Some(42));
    assert_eq!(Int::from(-1).to_u128(), None);
    assert_eq!(Int::from(2).pow(200).to_u128(), None);

    // gcd & lcm on small and big.
    assert_eq!(Int::from(12).gcd(&Int::from(18)), Int::from(6));
    assert_eq!(Int::from(12).lcm(&Int::from(18)), Int::from(36));
    assert_eq!(Int::zero().lcm(&Int::from(18)), Int::zero());
    let big_g = Int::from(1u128 << 70);
    assert_eq!(
        big_g.mul(&Int::from(6)).gcd(&big_g.mul(&Int::from(15))),
        big_g.mul(&Int::from(3))
    );
    assert_eq!(
        big_g.mul(&Int::from(6)).lcm(&big_g.mul(&Int::from(15))),
        big_g.mul(&Int::from(30))
    );
}

#[test]
fn rat_arithmetic_rounding_and_huge_ord_transitivity() {
    assert_eq!(Rat::default(), Rat::zero());
    assert!(Rat::zero().is_zero());
    assert!(Rat::one().is_positive());
    assert!(Rat::one().is_integer());
    assert_eq!(Rat::new(Int::zero(), Int::from(-7)), Ok(Rat::zero()));
    assert_eq!(
        Rat::new(Int::one(), Int::zero()),
        Err(NumError::DivisionByZero)
    );

    let a = Rat::new(Int::from(2), Int::from(-4)).unwrap();
    let b = Rat::new(Int::from(-1), Int::from(2)).unwrap();
    let c = Rat::new(Int::from(1), Int::from(3)).unwrap();
    assert_eq!(a, b);
    assert_eq!(hash_of(&a), hash_of(&b));
    assert!(a.is_negative());
    assert!(!a.is_integer());
    assert_eq!(a.num(), Int::from(-1));
    assert_eq!(a.den(), Int::from(2));
    assert_eq!(a.num_ref(), &Int::from(-1));
    assert_eq!(a.den_ref(), &Int::from(2));
    assert_eq!(a.to_string(), "-1/2r");
    assert_eq!(Rat::from_int(Int::from(5)).to_string(), "5r");

    // Arithmetic: add (zero, coprime, shared factor, secondary reduction, cancel to 0), sub, mul, div, pow.
    assert_eq!(Rat::zero().add(&c), c);
    assert_eq!(c.add(&Rat::zero()), c);
    assert_eq!(a.add(&c), Rat::new(Int::from(-1), Int::from(6)).unwrap());
    let s1 = Rat::new(Int::from(1), Int::from(6)).unwrap();
    let s2 = Rat::new(Int::from(5), Int::from(6)).unwrap();
    assert_eq!(s1.add(&s2), Rat::one());
    assert_eq!(s1.add(&s1.neg()), Rat::zero());
    assert_eq!(c.sub(&a), Rat::new(Int::from(5), Int::from(6)).unwrap());
    assert_eq!(Rat::zero().mul(&c), Rat::zero());
    assert_eq!(
        Rat::new(Int::from(6), Int::from(35))
            .unwrap()
            .mul(&Rat::new(Int::from(14), Int::from(9)).unwrap()),
        Rat::new(Int::from(4), Int::from(15)).unwrap()
    );
    assert_eq!(a.abs(), Rat::new(Int::from(1), Int::from(2)).unwrap());
    assert_eq!(a.recip(), Ok(Rat::from_int(Int::from(-2))));
    assert_eq!(c.recip(), Ok(Rat::from_int(Int::from(3))));
    assert_eq!(Rat::zero().recip(), Err(NumError::DivisionByZero));
    assert_eq!(
        a.div(&c),
        Ok(Rat::new(Int::from(-3), Int::from(2)).unwrap())
    );
    assert_eq!(a.div(&Rat::zero()), Err(NumError::DivisionByZero));
    assert_eq!(a.pow_checked(&Int::zero(), 64), Ok(Rat::one()));
    assert_eq!(
        a.pow_checked(&Int::from(3), 64),
        Ok(Rat::new(Int::from(-1), Int::from(8)).unwrap())
    );
    assert_eq!(
        a.pow_checked(&Int::from(-3), 64),
        Ok(Rat::from_int(Int::from(-8)))
    );
    assert_eq!(
        Rat::zero().pow_checked(&Int::from(-1), 64),
        Err(NumError::DivisionByZero)
    );

    // floor / ceil / trunc.
    let p = Rat::new(Int::from(7), Int::from(3)).unwrap();
    let n = Rat::new(Int::from(-7), Int::from(3)).unwrap();
    let exact_neg = Rat::from_int(Int::from(-2));
    assert_eq!(p.floor(), Int::from(2));
    assert_eq!(p.ceil(), Int::from(3));
    assert_eq!(p.trunc(), Int::from(2));
    assert_eq!(n.floor(), Int::from(-3));
    assert_eq!(n.ceil(), Int::from(-2));
    assert_eq!(n.trunc(), Int::from(-2));
    assert_eq!(exact_neg.floor(), Int::from(-2));
    assert_eq!(exact_neg.ceil(), Int::from(-2));
    assert_eq!(exact_neg.trunc(), Int::from(-2));

    // Exact mathematical Ord transitivity on huge 300-bit rationals (zero fallback).
    let big = Int::from(2).pow(300);
    let mut vals = Vec::new();
    for k in 1..=12i64 {
        let num = big.add(&Int::from(k));
        let den = big.add(&Int::from(k + 1));
        vals.push(Rat::new(num, den).unwrap());
    }
    for i in 0..vals.len() {
        for j in (i + 1)..vals.len() {
            assert_eq!(vals[i].cmp(&vals[j]), Ordering::Less);
            assert_eq!(vals[j].cmp(&vals[i]), Ordering::Greater);
            assert_eq!(vals[i].partial_cmp(&vals[j]), Some(Ordering::Less));
        }
    }
    // Same-denominator fast path & sign fast path.
    assert!(s1 < s2);
    assert!(a < c);

    // Rat::sort_slice on small (< 128), large small-int (>= 128), and huge 300-bit tie arrays!
    let mut small_rats = vec![
        c.clone(),
        a.clone(),
        Rat::zero(),
        Rat::one(),
        s2.clone(),
        s1.clone(),
    ];
    let mut small_expected = small_rats.clone();
    small_expected.sort();
    Rat::sort_slice(&mut small_rats);
    assert_eq!(small_rats, small_expected);

    let mut large_small_rats = Vec::with_capacity(256);
    for i in -128..128i64 {
        let den = (i.unsigned_abs() % 17 + 1) as i64;
        large_small_rats.push(Rat::new(Int::from(i * 37), Int::from(den)).unwrap());
    }
    let mut large_expected = large_small_rats.clone();
    large_expected.sort();
    Rat::sort_slice(&mut large_small_rats);
    assert_eq!(large_small_rats, large_expected);

    // Mixed huge rationals: extreme > 2^128, < 2^-127, negative, zero, and tight 300-bit ties!
    let mut huge_rats = Vec::with_capacity(160);
    huge_rats.push(Rat::zero());
    huge_rats.push(Rat::from_int(Int::from(2).pow(200)));
    huge_rats.push(Rat::from_int(Int::from(2).pow(200).neg()));
    huge_rats.push(Rat::new(Int::one(), Int::from(2).pow(200)).unwrap());
    huge_rats.push(Rat::new(Int::from(-1), Int::from(2).pow(200)).unwrap());
    huge_rats.push(Rat::new(Int::from(2).pow(128), Int::one()).unwrap());
    huge_rats.push(Rat::new(Int::one(), Int::from(2).pow(127)).unwrap());
    huge_rats.push(Rat::new(Int::from(2).pow(160), Int::from(3).pow(90)).unwrap());
    for k in (1..=152i64).rev() {
        let num = big.add(&Int::from(k));
        let den = big.add(&Int::from(k + 1));
        huge_rats.push(Rat::new(num, den).unwrap());
    }
    let mut huge_expected = huge_rats.clone();
    huge_expected.sort();
    Rat::sort_slice(&mut huge_rats);
    assert_eq!(huge_rats, huge_expected);

    // Single varying radix byte (exercises uniform-byte skip + odd-pass copy-back).
    let mut single_byte: Vec<Rat> = (0..180i64)
        .rev()
        .map(|k| Rat::new(Int::from(1_000_000 + k), Int::from(1_000_000)).unwrap())
        .collect();
    let mut single_expected = single_byte.clone();
    single_expected.sort();
    Rat::sort_slice(&mut single_byte);
    assert_eq!(single_byte, single_expected);
}

#[test]
fn rat_exact_comparisons_with_int_and_ieee_floats() {
    let half = Rat::new(Int::from(1), Int::from(2)).unwrap();
    assert_eq!(half.cmp_int(&Int::zero()), Ordering::Greater);
    assert_eq!(half.cmp_int(&Int::one()), Ordering::Less);
    assert_eq!(
        Rat::from_int(Int::from(2).pow(100)).cmp_int(&Int::from(2).pow(100)),
        Ordering::Equal
    );

    // 0.1_f64 is strictly larger than exact 1/10!
    let one_tenth = Rat::new(Int::from(1), Int::from(10)).unwrap();
    assert_eq!(one_tenth.cmp_f64(0.1_f64), Some(Ordering::Less));
    assert_eq!(one_tenth.cmp_f32(0.1_f32), Some(Ordering::Less));
    assert_eq!(half.cmp_f64(0.5_f64), Some(Ordering::Equal));
    assert_eq!(half.cmp_f64(f64::NAN), None);
    assert_eq!(half.cmp_f64(f64::INFINITY), Some(Ordering::Less));
    assert_eq!(half.cmp_f64(f64::NEG_INFINITY), Some(Ordering::Greater));
    assert_eq!(half.cmp_f64(0.0), Some(Ordering::Greater));
    assert_eq!(half.cmp_f64(-0.0), Some(Ordering::Greater));
    assert_eq!(half.cmp_f64(-1.0), Some(Ordering::Greater));

    // Exact conversion of extremes: subnormal, MIN_POSITIVE, MAX, -0.0, NaN/Inf error.
    assert_eq!(Rat::from_f64(0.0), Ok(Rat::zero()));
    assert_eq!(Rat::from_f64(-0.0), Ok(Rat::zero()));
    assert_eq!(Rat::from_f64(f64::NAN), Err(NumError::InvalidFloat));
    assert_eq!(Rat::from_f64(f64::INFINITY), Err(NumError::InvalidFloat));
    assert_eq!(
        Rat::from_f64(f64::NEG_INFINITY),
        Err(NumError::InvalidFloat)
    );
    assert_eq!(
        Rat::from_f32(1.5_f32),
        Ok(Rat::new(Int::from(3), Int::from(2)).unwrap())
    );
    assert_eq!(Rat::from_f64(-4.0_f64), Ok(Rat::from_int(Int::from(-4))));
    let min_sub = Rat::from_f64(f64::from_bits(1)).unwrap();
    assert_eq!(min_sub.num(), Int::one());
    assert_eq!(min_sub.den(), Int::from(2).pow(1074));
    let fmax = Rat::from_f64(f64::MAX).unwrap();
    assert!(fmax.is_integer());
    assert_eq!(fmax.cmp_f64(f64::MAX), Some(Ordering::Equal));

    // Canonical float wrapper comparisons.
    assert_eq!(
        half.cmp_canon_f64(CanonF64::new(0.5)),
        Some(Ordering::Equal)
    );
    assert_eq!(
        half.cmp_canon_f32(CanonF32::new(0.5)),
        Some(Ordering::Equal)
    );
    assert_eq!(
        half.cmp_canon_f16(CanonF16::from_f32(0.5)),
        Some(Ordering::Equal)
    );
    assert_eq!(
        half.cmp_canon_bf16(CanonBf16::from_f32(0.5)),
        Some(Ordering::Equal)
    );
}
