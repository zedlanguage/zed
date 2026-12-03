//! Exhaustive unit and regression tests for `zed_num::arith`.

use zed_num::{
    DEFAULT_CRT_MAX_BITS, Int, NumError, ceil_div, crt, crt_many, egcd, floor_div, gcd, iroot,
    isqrt, lcm, lcm_checked,
};

#[test]
fn arith_gcd_lcm_and_egcd() {
    assert_eq!(gcd(&Int::from(-18), &Int::from(24)), Int::from(6));
    assert_eq!(lcm(&Int::from(-18), &Int::from(24)), Int::from(72));
    assert_eq!(
        lcm_checked(&Int::zero(), &Int::from(5), 10),
        Ok(Int::zero())
    );
    assert_eq!(
        lcm_checked(&Int::from(12), &Int::from(18), 10),
        Ok(Int::from(36))
    );
    assert_eq!(
        lcm_checked(&Int::from(1u128 << 40), &Int::from((1u128 << 40) + 1), 64),
        Err(NumError::ModulusOverflow { max_bits: 64 })
    );
    assert_eq!(
        lcm_checked(&Int::from(5), &Int::from(7), 5),
        Err(NumError::ModulusOverflow { max_bits: 5 })
    );

    for (a, b) in [
        (Int::zero(), Int::zero()),
        (Int::from(-12), Int::zero()),
        (Int::zero(), Int::from(-15)),
        (Int::from(240), Int::from(46)),
        (Int::from(-240), Int::from(46)),
        (Int::from(240), Int::from(-46)),
        (
            Int::from(2).pow(100).add(&Int::from(7)),
            Int::from(2).pow(90).add(&Int::from(11)),
        ),
        (Int::from(2).pow(100).neg(), Int::from(3).pow(60).neg()),
        // i64::MIN boundary cases (S1-18).
        (Int::from(i64::MIN), Int::from(i64::MIN)),
        (Int::from(i64::MIN), Int::zero()),
        (Int::zero(), Int::from(i64::MIN)),
        (Int::from(i64::MIN), Int::from(7)),
        (Int::from(7), Int::from(i64::MIN)),
        (Int::from(i64::MIN), Int::from(i64::MAX)),
    ] {
        let (g, x, y) = egcd(&a, &b);
        assert_eq!(g, gcd(&a, &b));
        assert_eq!(a.mul(&x).add(&b.mul(&y)), g);
    }

    assert_eq!(
        gcd(&Int::from(i64::MIN), &Int::from(i64::MIN)),
        Int::from(1u128 << 63)
    );
    assert_eq!(gcd(&Int::from(i64::MIN), &Int::from(6)), Int::from(2));
    assert_eq!(
        lcm(&Int::from(i64::MIN), &Int::from(3)),
        Int::from(3u128 << 63)
    );
    assert_eq!(
        lcm(&Int::from(i64::MIN), &Int::from(i64::MIN)),
        Int::from(1u128 << 63)
    );

    // Upfront O(1) bit-length guard before gcd (S1-09).
    let giant_a = Int::from(2).pow(10_000).add(&Int::one());
    let giant_b = Int::from(2).pow(10_000).add(&Int::from(3));
    assert_eq!(
        lcm_checked(&giant_a, &Int::from(5), 4096),
        Err(NumError::ModulusOverflow { max_bits: 4096 })
    );
    assert_eq!(
        lcm_checked(&Int::from(5), &giant_b, 4096),
        Err(NumError::ModulusOverflow { max_bits: 4096 })
    );
}

#[test]
fn arith_crt_coprime_non_coprime_and_overflow_refusal() {
    assert_eq!(
        crt(
            &Int::from(2),
            &Int::from(3),
            &Int::from(3),
            &Int::from(5),
            DEFAULT_CRT_MAX_BITS
        ),
        Ok(Some((Int::from(8), Int::from(15))))
    );
    assert_eq!(
        crt(
            &Int::from(-1),
            &Int::from(6),
            &Int::from(3),
            &Int::from(4),
            DEFAULT_CRT_MAX_BITS
        ),
        Ok(Some((Int::from(11), Int::from(12))))
    );
    assert_eq!(
        crt(
            &Int::from(1),
            &Int::from(6),
            &Int::from(2),
            &Int::from(4),
            DEFAULT_CRT_MAX_BITS
        ),
        Ok(None)
    );
    assert_eq!(
        crt(
            &Int::from(1),
            &Int::zero(),
            &Int::from(1),
            &Int::from(3),
            64
        ),
        Err(NumError::NonPositiveModulus)
    );

    // Bounded CRT refuses immediately with ModulusOverflow instead of unbounded allocation.
    let p1 = Int::from(1_000_003);
    let p2 = Int::from(1_000_033);
    assert_eq!(
        crt(&Int::from(5), &p1, &Int::from(9), &p2, 32),
        Err(NumError::ModulusOverflow { max_bits: 32 })
    );
    assert_eq!(
        crt(
            &Int::from(1),
            &Int::from(5),
            &Int::from(2),
            &Int::from(7),
            5
        ),
        Err(NumError::ModulusOverflow { max_bits: 5 })
    );

    assert_eq!(crt_many(&[], 64), Ok(Some((Int::zero(), Int::one()))));
    let many = vec![
        (Int::from(2), Int::from(3)),
        (Int::from(3), Int::from(5)),
        (Int::from(2), Int::from(7)),
    ];
    assert_eq!(
        crt_many(&many, DEFAULT_CRT_MAX_BITS),
        Ok(Some((Int::from(23), Int::from(105))))
    );
    let bad_many = vec![(Int::from(0), Int::from(4)), (Int::from(1), Int::from(2))];
    assert_eq!(crt_many(&bad_many, DEFAULT_CRT_MAX_BITS), Ok(None));

    // Balanced-tree crt_many regressions: single-element normalization & validation,
    // odd/even multi-level merges, upper-level conflict, upper-level overflow, and
    // wide (> 64-bit) coprime systems.
    assert_eq!(
        crt_many(&[(Int::from(-1), Int::from(5))], 64),
        Ok(Some((Int::from(4), Int::from(5))))
    );
    assert_eq!(
        crt_many(&[(Int::from(1), Int::zero())], 64),
        Err(NumError::NonPositiveModulus)
    );
    assert_eq!(
        crt_many(&[(Int::from(1), Int::from(1000))], 8),
        Err(NumError::ModulusOverflow { max_bits: 8 })
    );
    // Odd-length remainder validation error.
    assert_eq!(
        crt_many(
            &[
                (Int::from(1), Int::from(3)),
                (Int::from(2), Int::from(5)),
                (Int::from(0), Int::from(-7)),
            ],
            64
        ),
        Err(NumError::NonPositiveModulus)
    );
    // Pairwise-consistent leaves whose upper tree merge conflicts (`x ≡ 1 mod 6` vs `x ≡ 2 mod 9`).
    let upper_conflict = vec![
        (Int::from(1), Int::from(2)),
        (Int::from(1), Int::from(3)),
        (Int::from(2), Int::from(9)),
        (Int::from(0), Int::from(5)),
        (Int::from(3), Int::from(7)),
    ];
    assert_eq!(crt_many(&upper_conflict, DEFAULT_CRT_MAX_BITS), Ok(None));
    // Upper-level bit-width refusal (leaves and pairs fit in 16 bits, combined 4-way exceeds).
    let upper_overflow = vec![
        (Int::from(1), Int::from(101)),
        (Int::from(2), Int::from(103)),
        (Int::from(3), Int::from(107)),
        (Int::from(4), Int::from(109)),
    ];
    assert_eq!(
        crt_many(&upper_overflow, 16),
        Err(NumError::ModulusOverflow { max_bits: 16 })
    );
    // 32 pairwise-coprime primes (> 256-bit combined modulus) verified against every congruence.
    let primes32 = [
        101u64, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
        191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
    ];
    let target = Int::from(1u128 << 95).add(&Int::from(987_654_321u64));
    let wide_congs: Vec<(Int, Int)> = primes32
        .iter()
        .map(|&p| {
            let m = Int::from(p);
            let r = target.mod_floor(&m).unwrap();
            (r, m)
        })
        .collect();
    let (solved_r, solved_m) = crt_many(&wide_congs, DEFAULT_CRT_MAX_BITS)
        .unwrap()
        .unwrap();
    assert_eq!(solved_r, target);
    assert!(solved_m.bit_len() > 200);
    for (r, m) in &wide_congs {
        assert_eq!(solved_r.mod_floor(m).unwrap(), *r);
    }

    // S1-09: upfront O(1) bit-length check in `crt` before `egcd`.
    let giant_m1 = Int::from(2).pow(20_000).add(&Int::one());
    let giant_m2 = Int::from(2).pow(20_000).add(&Int::from(3));
    assert_eq!(
        crt(
            &Int::one(),
            &giant_m1,
            &Int::from(2),
            &Int::from(5),
            DEFAULT_CRT_MAX_BITS
        ),
        Err(NumError::ModulusOverflow {
            max_bits: DEFAULT_CRT_MAX_BITS
        })
    );
    assert_eq!(
        crt(
            &Int::one(),
            &Int::from(5),
            &Int::from(2),
            &giant_m2,
            DEFAULT_CRT_MAX_BITS
        ),
        Err(NumError::ModulusOverflow {
            max_bits: DEFAULT_CRT_MAX_BITS
        })
    );
    // S1-09 non-vacuous inconsistent oversized pair: gcd(m1, m2) == 2 and r1 != r2 (mod 2),
    // so reverting the upfront bit_len guard returns `Ok(None)` instead of `Err(ModulusOverflow)`.
    let even_giant_1 = Int::from(2).mul(&Int::pow2(10_000).add(&Int::one()));
    let even_giant_2 = Int::from(2).mul(&Int::pow2(10_000).add(&Int::from(3)));
    assert_eq!(
        crt(
            &Int::zero(),
            &even_giant_1,
            &Int::one(),
            &even_giant_2,
            DEFAULT_CRT_MAX_BITS
        ),
        Err(NumError::ModulusOverflow {
            max_bits: DEFAULT_CRT_MAX_BITS
        })
    );

    // S1-10: upfront O(k) validation in `crt_many` is order-independent even after an
    // inconsistent prefix.
    let trailing_zero = vec![
        (Int::zero(), Int::from(2)),
        (Int::one(), Int::from(2)),
        (Int::zero(), Int::zero()),
    ];
    let leading_zero = vec![
        (Int::zero(), Int::zero()),
        (Int::zero(), Int::from(2)),
        (Int::one(), Int::from(2)),
    ];
    assert_eq!(
        crt_many(&trailing_zero, DEFAULT_CRT_MAX_BITS),
        Err(NumError::NonPositiveModulus)
    );
    assert_eq!(
        crt_many(&leading_zero, DEFAULT_CRT_MAX_BITS),
        Err(NumError::NonPositiveModulus)
    );
    let trailing_overflow = vec![
        (Int::zero(), Int::from(2)),
        (Int::one(), Int::from(2)),
        (Int::zero(), Int::from(1000)),
    ];
    assert_eq!(
        crt_many(&trailing_overflow, 8),
        Err(NumError::ModulusOverflow { max_bits: 8 })
    );
    assert_eq!(
        crt_many(
            &[(Int::zero(), Int::from(1000)), (Int::zero(), Int::zero())],
            8
        ),
        Err(NumError::NonPositiveModulus)
    );

    // A1-09 / C1-08: empty system respects `max_bits == 0`, and `crt_many` is 100%
    // permutation-invariant when inconsistency competes with pairwise modulus overflow.
    assert_eq!(
        crt_many(&[], 0),
        Err(NumError::ModulusOverflow { max_bits: 0 })
    );
    let competing_3 = [
        (Int::zero(), Int::from(2)),
        (Int::one(), Int::from(2)),
        (Int::zero(), Int::from(5)),
        (Int::zero(), Int::from(7)),
    ];
    for i in 0..4 {
        for j in 0..4 {
            if j == i {
                continue;
            }
            for k in 0..4 {
                if k == i || k == j {
                    continue;
                }
                let l = 6 - i - j - k;
                let perm = [
                    competing_3[i].clone(),
                    competing_3[j].clone(),
                    competing_3[k].clone(),
                    competing_3[l].clone(),
                ];
                assert_eq!(crt_many(&perm, 3), Ok(None));
            }
        }
    }
    let competing_4 = [
        (Int::zero(), Int::from(2)),
        (Int::one(), Int::from(2)),
        (Int::zero(), Int::from(9)),
    ];
    for p in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let perm = [
            competing_4[p[0]].clone(),
            competing_4[p[1]].clone(),
            competing_4[p[2]].clone(),
        ];
        assert_eq!(crt_many(&perm, 4), Ok(None));
    }
    // Non-equal-modulus conflict (`2` vs `4`) competing with `lcm(5, 7) = 35` overflow at max_bits = 3.
    let diff_mod_a = [
        (Int::zero(), Int::from(5)),
        (Int::zero(), Int::from(7)),
        (Int::zero(), Int::from(2)),
        (Int::one(), Int::from(4)),
    ];
    let diff_mod_b = [
        (Int::zero(), Int::from(2)),
        (Int::one(), Int::from(4)),
        (Int::zero(), Int::from(5)),
        (Int::zero(), Int::from(7)),
    ];
    assert_eq!(crt_many(&diff_mod_a, 3), Ok(None));
    assert_eq!(crt_many(&diff_mod_b, 3), Ok(None));
    // Duplicate consistent congruences collapse cleanly to single element.
    assert_eq!(
        crt_many(
            &[(Int::from(7), Int::from(5)), (Int::from(2), Int::from(5))],
            8
        ),
        Ok(Some((Int::from(2), Int::from(5))))
    );
}

#[test]
fn arith_roots_and_floor_ceil_div() {
    assert_eq!(isqrt(&Int::from(-1)), Err(NumError::NegativeRoot));
    assert_eq!(isqrt(&Int::zero()), Ok(Int::zero()));
    assert_eq!(isqrt(&Int::from(15)), Ok(Int::from(3)));
    assert_eq!(isqrt(&Int::from(16)), Ok(Int::from(4)));
    assert_eq!(isqrt(&Int::from(2).pow(200)), Ok(Int::from(2).pow(100)));

    assert_eq!(iroot(&Int::from(8), 0), Err(NumError::NonPositiveDegree));
    assert_eq!(iroot(&Int::from(-8), 1), Ok(Int::from(-8)));
    assert_eq!(iroot(&Int::from(9), 2), Ok(Int::from(3)));
    assert_eq!(iroot(&Int::from(-16), 4), Err(NumError::NegativeRoot));
    assert_eq!(iroot(&Int::zero(), 5), Ok(Int::zero()));
    assert_eq!(iroot(&Int::from(27), 3), Ok(Int::from(3)));
    assert_eq!(iroot(&Int::from(26), 3), Ok(Int::from(2)));
    assert_eq!(iroot(&Int::from(-27), 3), Ok(Int::from(-3)));
    assert_eq!(iroot(&Int::from(-28), 3), Ok(Int::from(-3)));
    assert_eq!(iroot(&Int::from(i64::MIN), 3), Ok(Int::from(-2_097_152)));
    assert_eq!(iroot(&Int::from(i64::MIN), 63), Ok(Int::from(-2)));
    assert_eq!(iroot(&Int::from(i64::MIN), 65), Ok(Int::from(-1)));
    assert_eq!(iroot(&Int::from(3).pow(150), 3), Ok(Int::from(3).pow(50)));

    assert_eq!(floor_div(&Int::from(-7), &Int::from(3)), Ok(Int::from(-3)));
    assert_eq!(ceil_div(&Int::from(7), &Int::from(3)), Ok(Int::from(3)));
    assert_eq!(ceil_div(&Int::from(6), &Int::from(3)), Ok(Int::from(2)));
    assert_eq!(ceil_div(&Int::from(-7), &Int::from(3)), Ok(Int::from(-2)));
    assert_eq!(ceil_div(&Int::from(7), &Int::from(-3)), Ok(Int::from(-2)));
    assert_eq!(ceil_div(&Int::from(-7), &Int::from(-3)), Ok(Int::from(3)));
    assert_eq!(
        ceil_div(&Int::from(i64::MIN), &Int::from(-1)),
        Ok(Int::from(1u128 << 63))
    );
    assert_eq!(
        ceil_div(&Int::from(1), &Int::zero()),
        Err(NumError::DivisionByZero)
    );
}
