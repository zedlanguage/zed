//! Adversarial audit regressions for `zed-num`:
//! exact `rat_to_int_trunc` parity with `Rat::trunc` across small, big,
//! signed, exact-integer, and fractional rationals.

#![forbid(unsafe_code)]

use zed_num::{Int, Rat, rat_to_int_trunc};

#[test]
fn rat_to_int_trunc_matches_exact_rat_trunc_across_all_regimes()
-> Result<(), Box<dyn std::error::Error>> {
    let cases = [
        (Int::from(0), Int::from(1), Int::from(0)),
        (Int::from(7), Int::from(2), Int::from(3)),
        (Int::from(-7), Int::from(2), Int::from(-3)),
        (Int::from(8), Int::from(2), Int::from(4)),
        (Int::from(-8), Int::from(2), Int::from(-4)),
        (Int::from(1), Int::from(3), Int::from(0)),
        (Int::from(-1), Int::from(3), Int::from(0)),
        (Int::from(i64::MIN), Int::from(1), Int::from(i64::MIN)),
        (Int::from(i64::MAX), Int::from(1), Int::from(i64::MAX)),
        (Int::from(i64::MIN), Int::from(2), Int::from(i64::MIN / 2)),
    ];
    for (num, den, expected) in cases {
        let r = Rat::new(num, den)?;
        assert_eq!(rat_to_int_trunc(&r), expected);
        assert_eq!(rat_to_int_trunc(&r), r.trunc());
    }

    // Large BigInt numerator and denominator (both positive and negative).
    let big_base = Int::pow2(180);
    let big_den = Int::pow2(90).add(&Int::from(7));
    let q_exact = big_base.add(&Int::from(12345));
    let rem = Int::from(19);
    let pos_num = q_exact.mul(&big_den).add(&rem);
    let pos_rat = Rat::new(pos_num, big_den.clone())?;
    assert_eq!(rat_to_int_trunc(&pos_rat), q_exact);
    assert_eq!(rat_to_int_trunc(&pos_rat), pos_rat.trunc());

    let neg_rat = pos_rat.neg();
    assert_eq!(rat_to_int_trunc(&neg_rat), q_exact.neg());
    assert_eq!(rat_to_int_trunc(&neg_rat), neg_rat.trunc());

    // Exact big integer divided by big denominator (zero remainder).
    let exact_big = Rat::new(q_exact.mul(&big_den), big_den)?;
    assert_eq!(rat_to_int_trunc(&exact_big), q_exact);
    assert_eq!(rat_to_int_trunc(&exact_big.neg()), q_exact.neg());
    Ok(())
}
