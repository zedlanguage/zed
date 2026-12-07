//! Exact rational rounding tests covering all six modes, `places:`,
//! largest-remainder `allocate`, and overflow refusal (`design/03-04 §2.2–2.4`).

#![forbid(unsafe_code)]

use zed_num::{Int, NumError, Rat, RoundMode};

fn r(num: i64, den: i64) -> Result<Rat, NumError> {
    Rat::new(Int::from(num), Int::from(den))
}

#[test]
fn round_int_matches_all_six_modes() -> Result<(), NumError> {
    let cases = [
        // (num, den, floor, ceil, trunc, away, ties_even, ties_away)
        (5, 2, 2, 3, 2, 3, 2, 3),
        (7, 2, 3, 4, 3, 4, 4, 4),
        (-5, 2, -3, -2, -2, -3, -2, -3),
        (-7, 2, -4, -3, -3, -4, -4, -4),
        (1, 2, 0, 1, 0, 1, 0, 1),
        (-1, 2, -1, 0, 0, -1, 0, -1),
        (11, 4, 2, 3, 2, 3, 3, 3),
        (-11, 4, -3, -2, -2, -3, -3, -3),
        (9, 4, 2, 3, 2, 3, 2, 2),
        (-9, 4, -3, -2, -2, -3, -2, -2),
        (4, 1, 4, 4, 4, 4, 4, 4),
        (-4, 1, -4, -4, -4, -4, -4, -4),
    ];
    for (n, d, fl, ce, tr, aw, te, ta) in cases {
        let v = r(n, d)?;
        assert_eq!(v.round_int(RoundMode::Floor), Int::from(fl));
        assert_eq!(v.round_int(RoundMode::Ceil), Int::from(ce));
        assert_eq!(v.round_int(RoundMode::Trunc), Int::from(tr));
        assert_eq!(v.away_from_zero(), Int::from(aw));
        assert_eq!(v.round_ties_even(), Int::from(te));
        assert_eq!(v.round_ties_away(), Int::from(ta));
    }
    Ok(())
}

#[test]
fn round_places_positive_negative_and_overflow_refusal() -> Result<(), NumError> {
    assert_eq!(
        r(1250, 1)?.round_places(-2, RoundMode::TiesEven)?,
        r(1200, 1)?
    );
    assert_eq!(
        r(1250, 1)?.round_places(-2, RoundMode::TiesAway)?,
        r(1300, 1)?
    );
    assert_eq!(r(25, 100)?.round_places(1, RoundMode::TiesEven)?, r(2, 10)?);
    assert_eq!(r(35, 100)?.round_places(1, RoundMode::TiesEven)?, r(4, 10)?);
    assert_eq!(
        r(-25, 100)?.round_places(1, RoundMode::TiesEven)?,
        r(-2, 10)?
    );
    assert_eq!(
        r(-25, 100)?.round_places(1, RoundMode::TiesAway)?,
        r(-3, 10)?
    );
    assert_eq!(
        r(1234, 1000)?.round_places(2, RoundMode::Floor)?,
        r(123, 100)?
    );
    assert_eq!(
        r(1234, 1000)?.round_places(2, RoundMode::Ceil)?,
        r(124, 100)?
    );
    assert_eq!(
        r(-1234, 1000)?.round_places(2, RoundMode::Trunc)?,
        r(-123, 100)?
    );
    assert_eq!(
        r(-1234, 1000)?.round_places(2, RoundMode::AwayFromZero)?,
        r(-124, 100)?
    );
    assert!(matches!(
        Rat::one().round_places(i64::MAX, RoundMode::TiesEven),
        Err(NumError::ExponentOverflow { .. })
    ));
    assert!(matches!(
        Rat::one().round_places(i64::MIN, RoundMode::TiesEven),
        Err(NumError::ExponentOverflow { .. })
    ));
    Ok(())
}

#[test]
fn allocate_largest_remainder_and_invalid_inputs() -> Result<(), NumError> {
    let ones = [Int::one(), Int::one(), Int::one()];
    assert_eq!(
        r(10, 1)?.allocate(&ones, 2)?,
        Some(vec![r(334, 100)?, r(333, 100)?, r(333, 100)?])
    );
    assert_eq!(
        r(-10, 1)?.allocate(&ones, 2)?,
        Some(vec![r(-334, 100)?, r(-333, 100)?, r(-333, 100)?])
    );
    assert_eq!(r(10, 1)?.allocate(&[], 2)?, None);
    assert_eq!(r(10, 1)?.allocate(&[Int::zero(), Int::zero()], 2)?, None);
    assert_eq!(r(1, 3)?.allocate(&[Int::one()], 2)?, None);
    assert_eq!(r(10, 1)?.allocate(&[Int::from(-1), Int::from(2)], 0)?, None);
    Ok(())
}
