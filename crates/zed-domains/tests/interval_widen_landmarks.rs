//! Unit tests for `Interval::widen_with` and `WtoLattice::widen_with`
//! landmark-guided widening.

#![forbid(unsafe_code)]

use zed_domains::{Bound, FloatInterval64, Interval, ScalarDomain, WtoLattice};
use zed_num::{CanonF64, Int};

#[test]
fn interval_widen_with_landmarks_stops_at_nearest_landmark() {
    let lm10 = [Int::from(10)];
    let zero = Interval::singleton(Int::zero());
    let zero_one = Interval::from_i64(0, 1);

    assert_eq!(zero.widen_with(&zero_one, &lm10), Interval::from_i64(0, 10));
    assert_eq!(
        zero.widen_with(&zero_one, &[]),
        Interval::at_least(Int::zero())
    );
    assert_eq!(zero.widen(&zero_one), Interval::at_least(Int::zero()));

    // Symmetric lower and upper landmark snapping over a sorted table.
    let table = [
        Int::from(-20),
        Int::from(-5),
        Int::zero(),
        Int::from(5),
        Int::from(10),
        Int::from(50),
    ];
    let base = Interval::from_i64(0, 10);
    assert_eq!(
        base.widen_with(&Interval::from_i64(-1, 10), &table),
        Interval::from_i64(-5, 10)
    );
    assert_eq!(
        base.widen_with(&Interval::from_i64(-6, 11), &table),
        Interval::from_i64(-20, 50)
    );
    // Out-of-table growth falls back to ±∞.
    assert_eq!(
        base.widen_with(&Interval::from_i64(-25, 60), &table),
        Interval::top()
    );
    // Non-growing endpoints stay unchanged.
    assert_eq!(
        base.widen_with(&Interval::from_i64(2, 8), &table),
        Interval::from_i64(0, 10)
    );
    // Empty and infinite endpoint edge cases.
    assert_eq!(
        Interval::empty().widen_with(&zero_one, &table),
        Interval::from_i64(0, 1)
    );
    assert_eq!(
        zero_one.widen_with(&Interval::empty(), &table),
        Interval::from_i64(0, 1)
    );
    assert_eq!(
        zero_one.widen_with(&Interval::closed(Bound::NegInf, Bound::PosInf), &table),
        Interval::top()
    );
}

#[test]
fn wto_lattice_widen_with_override_and_default_implementations() {
    let landmarks = [Int::from(10)];
    let iv = WtoLattice::widen_with(
        &Interval::singleton(Int::zero()),
        &Interval::from_i64(0, 1),
        &landmarks,
    );
    assert_eq!(iv, Interval::from_i64(0, 10));

    let f0 = FloatInterval64::singleton(CanonF64::new(0.0));
    let f1 = FloatInterval64::closed(CanonF64::new(0.0), CanonF64::new(1.0), false);
    assert_eq!(WtoLattice::widen_with(&f0, &f1, &landmarks), f0.widen(f1));

    let s0 = ScalarDomain::int_interval(Interval::singleton(Int::zero()));
    let s1 = ScalarDomain::int_interval(Interval::from_i64(0, 1));
    assert_eq!(WtoLattice::widen_with(&s0, &s1, &landmarks), s0.widen(&s1));
}
