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
    ] {
        let (g, x, y) = egcd(&a, &b);
        assert_eq!(g, gcd(&a, &b));
        assert_eq!(a.mul(&x).add(&b.mul(&y)), g);
    }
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
