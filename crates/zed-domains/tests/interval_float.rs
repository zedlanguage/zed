//! Comprehensive unit tests for R1-02a `Bound`, `Interval`, and `FloatInterval`
//! across all four IEEE 754 precisions (`f64`, `f32`, `f16`, `bf16`).

use std::cmp::Ordering;

use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};

use zed_domains::{
    Bound, FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16, Interval,
};

#[test]
fn bound_and_interval_arithmetic_and_lattice_ops() {
    assert!(Bound::NegInf < Bound::Finite(Int::zero()));
    assert!(Bound::Finite(Int::zero()) < Bound::PosInf);
    assert_eq!(Bound::NegInf.cmp(&Bound::NegInf), Ordering::Equal);
    assert_eq!(Bound::PosInf.cmp(&Bound::PosInf), Ordering::Equal);
    assert_eq!(
        Bound::PosInf.partial_cmp(&Bound::NegInf),
        Some(Ordering::Greater)
    );
    assert_eq!(Bound::NegInf.as_finite(), None);
    assert!(!Bound::PosInf.is_finite());
    assert!(Bound::Finite(Int::from(3)).is_finite());
    assert_eq!(Bound::NegInf.neg(), Bound::PosInf);
    assert_eq!(Bound::PosInf.neg(), Bound::NegInf);
    assert_eq!(
        Bound::Finite(Int::zero()).mul_endpoint(&Bound::PosInf),
        Bound::Finite(Int::zero())
    );
    assert_eq!(
        Bound::Finite(Int::from(-2)).mul_endpoint(&Bound::PosInf),
        Bound::NegInf
    );
    assert_eq!(
        Bound::Finite(Int::from(2)).mul_endpoint(&Bound::NegInf),
        Bound::NegInf
    );
    assert_eq!(Bound::NegInf.mul_endpoint(&Bound::NegInf), Bound::PosInf);
    assert_eq!(Bound::NegInf.mul_endpoint(&Bound::PosInf), Bound::NegInf);
    assert_eq!(
        Bound::NegInf.div_floor_by_nonzero(&Int::from(-2)),
        Bound::PosInf
    );
    assert_eq!(
        Bound::PosInf.div_floor_by_nonzero(&Int::from(-2)),
        Bound::NegInf
    );
    assert_eq!(
        Bound::NegInf.div_floor_by_nonzero(&Int::from(2)),
        Bound::NegInf
    );
    assert_eq!(
        Bound::PosInf.div_floor_by_nonzero(&Int::from(2)),
        Bound::PosInf
    );
    assert_eq!(
        Bound::Finite(Int::from(-7)).div_floor_by_nonzero(&Int::from(3)),
        Bound::Finite(Int::from(-3))
    );
    assert_eq!(Bound::NegInf.to_string(), "-inf");
    assert_eq!(Bound::PosInf.to_string(), "+inf");
    assert_eq!(Bound::Finite(Int::from(9)).to_string(), "9");

    assert_eq!(Interval::default(), Interval::empty());
    assert!(Interval::empty().is_empty());
    assert!(Interval::top().is_top());
    assert_eq!(Interval::empty().lo(), None);
    assert_eq!(Interval::empty().hi(), None);
    assert_eq!(Interval::empty().width(), Some(Int::zero()));
    assert_eq!(Interval::top().width(), None);
    assert_eq!(Interval::from_i64(2, 5).width(), Some(Int::from(4)));
    assert_eq!(
        Interval::singleton(Int::from(7)).as_singleton(),
        Some(&Int::from(7))
    );
    assert_eq!(Interval::from_i64(1, 3).as_singleton(), None);
    assert!(Interval::top().contains(&Int::from(123)));
    assert!(!Interval::empty().contains(&Int::zero()));
    assert!(Interval::from_i64(1, 5).contains(&Int::from(3)));
    assert!(!Interval::from_i64(1, 5).contains(&Int::from(6)));
    assert!(Interval::empty().is_subset_of(&Interval::top()));
    assert!(!Interval::top().is_subset_of(&Interval::empty()));
    assert!(Interval::from_i64(2, 4).is_subset_of(&Interval::from_i64(1, 5)));
    assert_eq!(Interval::empty().to_string(), "empty");
    assert_eq!(Interval::from_i64(1, 5).to_string(), "[1, 5]");

    // Join, meet, widen, narrow.
    let a = Interval::from_i64(1, 5);
    let b = Interval::from_i64(4, 9);
    assert_eq!(a.join(&Interval::empty()), a);
    assert_eq!(Interval::empty().join(&b), b);
    assert_eq!(a.join(&b), Interval::from_i64(1, 9));
    assert_eq!(a.meet(&Interval::empty()), Interval::empty());
    assert_eq!(a.meet(&b), Interval::from_i64(4, 5));
    assert_eq!(
        a.widen(&Interval::from_i64(1, 6)),
        Interval::at_least(Int::from(1))
    );
    assert_eq!(
        a.widen(&Interval::from_i64(0, 5)),
        Interval::at_most(Int::from(5))
    );
    assert_eq!(Interval::empty().widen(&a), a);
    assert_eq!(a.widen(&Interval::empty()), a);
    assert_eq!(
        Interval::at_least(Int::from(0)).narrow(&Interval::from_i64(0, 10)),
        Interval::from_i64(0, 10)
    );
    assert_eq!(
        Interval::at_most(Int::from(10)).narrow(&Interval::from_i64(0, 10)),
        Interval::from_i64(0, 10)
    );
    assert_eq!(Interval::empty().narrow(&a), Interval::empty());

    // Exact arithmetic: neg, abs, add, sub, mul, div_floor, rem_euclid, min, max.
    assert_eq!(Interval::empty().neg(), Interval::empty());
    assert_eq!(Interval::empty().abs(), Interval::empty());
    assert_eq!(Interval::from_i64(-5, -2).abs(), Interval::from_i64(2, 5));
    assert_eq!(Interval::from_i64(2, 5).abs(), Interval::from_i64(2, 5));
    assert_eq!(Interval::from_i64(-5, 3).abs(), Interval::from_i64(0, 5));
    assert_eq!(a.add(&b), Interval::from_i64(5, 14));
    assert_eq!(a.add(&Interval::top()), Interval::top());
    assert_eq!(a.add(&Interval::empty()), Interval::empty());
    assert_eq!(a.sub(&b), Interval::from_i64(-8, 1));
    assert_eq!(
        Interval::from_i64(-2, 3).mul(&Interval::from_i64(-4, 5)),
        Interval::from_i64(-12, 15)
    );
    assert_eq!(Interval::empty().mul(&a), Interval::empty());

    // Floor division across positive, negative, zero-crossing, and unbounded divisors.
    assert_eq!(
        Interval::from_i64(10, 20).div_floor(&Interval::from_i64(2, 5)),
        Interval::from_i64(2, 10)
    );
    assert_eq!(
        Interval::from_i64(-7, 7).div_floor(&Interval::singleton(Int::from(3))),
        Interval::from_i64(-3, 2)
    );
    assert_eq!(
        Interval::from_i64(10, 20).div_floor(&Interval::from_i64(-2, 2)),
        Interval::from_i64(-20, 20)
    );
    assert_eq!(
        Interval::from_i64(-5, -1).div_floor(&Interval::at_least(Int::one())),
        Interval::from_i64(-5, -1)
    );
    assert_eq!(
        Interval::from_i64(1, 5).div_floor(&Interval::at_most(Int::from(-1))),
        Interval::from_i64(-5, -1)
    );
    assert_eq!(
        Interval::from_i64(-5, -1).div_floor(&Interval::at_most(Int::from(-1))),
        Interval::from_i64(0, 5)
    );
    assert_eq!(
        Interval::top().div_floor(&Interval::at_least(Int::one())),
        Interval::top()
    );
    assert_eq!(
        Interval::top().div_floor(&Interval::at_most(Int::from(-1))),
        Interval::top()
    );
    assert_eq!(
        a.div_floor(&Interval::singleton(Int::zero())),
        Interval::empty()
    );
    assert_eq!(Interval::empty().div_floor(&a), Interval::empty());
    assert_eq!(a.div_floor(&Interval::empty()), Interval::empty());

    // Euclidean remainder.
    assert_eq!(
        Interval::singleton(Int::from(-7)).rem_euclid(&Interval::singleton(Int::from(3))),
        Interval::singleton(Int::from(2))
    );
    assert_eq!(
        Interval::from_i64(10, 11).rem_euclid(&Interval::singleton(Int::from(4))),
        Interval::from_i64(2, 3)
    );
    assert_eq!(
        Interval::from_i64(10, 15).rem_euclid(&Interval::singleton(Int::from(4))),
        Interval::from_i64(0, 3)
    );
    assert_eq!(
        Interval::from_i64(2, 5).rem_euclid(&Interval::from_i64(1, 10)),
        Interval::from_i64(0, 5)
    );
    assert_eq!(
        Interval::from_i64(-5, 5).rem_euclid(&Interval::from_i64(2, 8)),
        Interval::from_i64(0, 7)
    );
    assert_eq!(
        Interval::from_i64(-5, 5).rem_euclid(&Interval::at_least(Int::one())),
        Interval::at_least(Int::zero())
    );
    assert_eq!(
        a.rem_euclid(&Interval::singleton(Int::zero())),
        Interval::empty()
    );
    assert_eq!(Interval::empty().rem_euclid(&a), Interval::empty());

    assert_eq!(a.min(&b), Interval::from_i64(1, 5));
    assert_eq!(a.max(&b), Interval::from_i64(4, 9));
    assert_eq!(a.min(&Interval::empty()), Interval::empty());
    assert_eq!(a.max(&Interval::empty()), Interval::empty());
}

#[test]
fn float_intervals_all_four_precisions_special_values_and_outward_rounding() {
    // IEEE 754 totalOrder tracking of -0.0, +0.0, ±Inf, NaN on f64.
    assert_eq!(FloatInterval64::default(), FloatInterval64::empty());
    let neg_z = FloatInterval64::singleton(CanonF64::new(-0.0));
    let pos_z = FloatInterval64::singleton(CanonF64::new(0.0));
    assert!(neg_z.may_neg_zero() && !neg_z.may_pos_zero());
    assert!(!pos_z.may_neg_zero() && pos_z.may_pos_zero());
    assert!(neg_z.is_finite_only());
    let both_z = neg_z.join(pos_z);
    assert!(both_z.may_neg_zero() && both_z.may_pos_zero());
    assert_eq!(neg_z.meet(pos_z), FloatInterval64::empty());

    let nan_iv = FloatInterval64::singleton(CanonF64::new(f64::NAN));
    assert!(nan_iv.may_nan() && nan_iv.bounds().is_none() && !nan_iv.is_empty());
    assert!(nan_iv.contains(CanonF64::new(f64::NAN)));
    assert!(!nan_iv.is_subset_of(pos_z));
    assert!(FloatInterval64::empty().is_subset_of(nan_iv));
    assert!(!pos_z.is_subset_of(nan_iv));
    assert!(pos_z.is_subset_of(FloatInterval64::top()));
    assert!(FloatInterval64::top().may_neg_inf() && FloatInterval64::top().may_pos_inf());
    assert_eq!(
        FloatInterval64::closed(CanonF64::new(2.0), CanonF64::new(1.0), false),
        FloatInterval64::empty()
    );

    // Outward-rounded f64 addition: 1.0 + 2^-53 is strictly > 1.0, so upper bound must be next_up!
    let one = FloatInterval64::singleton(CanonF64::new(1.0));
    let tiny = FloatInterval64::singleton(CanonF64::new(2.0_f64.powi(-53)));
    let sum = one.add(&tiny);
    let (lo, hi) = sum.bounds().unwrap();
    assert_eq!(lo, CanonF64::new(1.0));
    assert_eq!(hi, CanonF64::new(1.0_f64.next_up()));

    // Negative error residual in sum & mul, plus Inf + (-Inf) => NaN and 0 * Inf => NaN!
    let neg_sum = FloatInterval64::singleton(CanonF64::new(-1.0)).add(&FloatInterval64::singleton(
        CanonF64::new(-(2.0_f64.powi(-53))),
    ));
    assert_eq!(
        neg_sum.bounds().unwrap().0,
        CanonF64::new((-1.0_f64).next_down())
    );

    let pinf = FloatInterval64::singleton(CanonF64::new(f64::INFINITY));
    let ninf = FloatInterval64::singleton(CanonF64::new(f64::NEG_INFINITY));
    assert_eq!(pinf.add(&ninf), nan_iv);
    assert_eq!(ninf.add(&pinf), nan_iv);
    let neg_ray =
        FloatInterval64::closed(CanonF64::new(f64::NEG_INFINITY), CanonF64::new(0.0), false);
    let pos_ray = FloatInterval64::closed(CanonF64::new(0.0), CanonF64::new(f64::INFINITY), false);
    assert!(neg_ray.add(&pos_ray).may_nan());
    assert!(pos_ray.add(&neg_ray).may_nan());
    let huge = FloatInterval64::singleton(CanonF64::new(f64::MAX));
    assert!(huge.add(&huge).may_pos_inf());
    assert_eq!(pos_z.mul(&pinf), nan_iv);
    // Pure zero times [-Inf, +Inf] must include [-0.0, +0.0] (finite operands) AND NaN!
    let all_reals = FloatInterval64::closed(
        CanonF64::new(f64::NEG_INFINITY),
        CanonF64::new(f64::INFINITY),
        false,
    );
    let zero_times_all = pos_z.mul(&all_reals);
    assert!(
        zero_times_all.may_nan() && zero_times_all.may_neg_zero() && zero_times_all.may_pos_zero()
    );
    let all_times_zero = all_reals.mul(&pos_z);
    assert!(
        all_times_zero.may_nan() && all_times_zero.may_neg_zero() && all_times_zero.may_pos_zero()
    );
    // Half-infinite intervals times ±0.0 must preserve every reachable signed zero (and never
    // fabricate zeros when multiplied by pure [+Inf, +Inf]).
    let neg_inf_to_one =
        FloatInterval64::closed(CanonF64::new(f64::NEG_INFINITY), CanonF64::new(1.0), false);
    let neg_one_to_pos_inf =
        FloatInterval64::closed(CanonF64::new(-1.0), CanonF64::new(f64::INFINITY), false);
    let expected_both_z_nan =
        FloatInterval64::closed(CanonF64::new(-0.0), CanonF64::new(0.0), true);
    assert_eq!(pos_z.mul(&neg_inf_to_one), expected_both_z_nan);
    assert_eq!(neg_inf_to_one.mul(&pos_z), expected_both_z_nan);
    assert_eq!(pos_z.mul(&neg_one_to_pos_inf), expected_both_z_nan);
    assert_eq!(neg_z.mul(&neg_inf_to_one), expected_both_z_nan);
    assert_eq!(both_z.mul(&pinf), nan_iv);
    // Subnormal underflow in f64 mul must round outward to ±min_subnormal!
    let tiny_p = FloatInterval64::singleton(CanonF64::new(1e-200));
    let tiny_n = FloatInterval64::singleton(CanonF64::new(-1e-200));
    assert_eq!(
        tiny_p.mul(&tiny_p).bounds(),
        Some((CanonF64::new(0.0), CanonF64::new(0.0_f64.next_up())))
    );
    assert_eq!(
        tiny_n.mul(&tiny_p).bounds(),
        Some((CanonF64::new((-0.0_f64).next_down()), CanonF64::new(-0.0)))
    );
    assert!(pinf.mul(&ninf).contains(CanonF64::new(f64::NEG_INFINITY)));
    assert_eq!(FloatInterval64::empty().add(&one), FloatInterval64::empty());
    assert_eq!(FloatInterval64::empty().mul(&one), FloatInterval64::empty());
    assert_eq!(nan_iv.add(&one), nan_iv);
    assert_eq!(nan_iv.mul(&one), nan_iv);

    // Sub, neg, abs, min, max, widen, Display.
    let iv = FloatInterval64::closed(CanonF64::new(-3.0), CanonF64::new(2.0), false);
    assert_eq!(
        iv.neg(),
        FloatInterval64::closed(CanonF64::new(-2.0), CanonF64::new(3.0), false)
    );
    assert_eq!(
        iv.abs(),
        FloatInterval64::closed(CanonF64::new(0.0), CanonF64::new(3.0), false)
    );
    assert_eq!(one.abs(), one);
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(-4.0)).abs(),
        FloatInterval64::singleton(CanonF64::new(4.0))
    );
    assert_eq!(
        iv.sub(&one),
        FloatInterval64::closed(CanonF64::new(-4.0), CanonF64::new(1.0), false)
    );
    assert_eq!(
        iv.min(one),
        FloatInterval64::closed(CanonF64::new(-3.0), CanonF64::new(1.0), false)
    );
    assert_eq!(
        iv.max(one),
        FloatInterval64::closed(CanonF64::new(1.0), CanonF64::new(2.0), false)
    );
    assert_eq!(iv.min(FloatInterval64::empty()), FloatInterval64::empty());
    assert_eq!(iv.max(FloatInterval64::empty()), FloatInterval64::empty());
    assert_eq!(iv.min(nan_iv), nan_iv);
    assert_eq!(iv.max(nan_iv), nan_iv);
    assert_eq!(
        iv.widen(FloatInterval64::closed(
            CanonF64::new(-3.0),
            CanonF64::new(4.0),
            false
        )),
        FloatInterval64::closed(CanonF64::new(-3.0), CanonF64::new(f64::INFINITY), false)
    );
    assert_eq!(
        iv.widen(FloatInterval64::closed(
            CanonF64::new(-5.0),
            CanonF64::new(2.0),
            false
        )),
        FloatInterval64::closed(CanonF64::new(f64::NEG_INFINITY), CanonF64::new(2.0), false)
    );
    assert_eq!(FloatInterval64::empty().widen(iv), iv);
    assert_eq!(iv.widen(FloatInterval64::empty()), iv);
    assert_eq!(FloatInterval64::empty().to_string(), "empty");
    assert_eq!(nan_iv.to_string(), "{NaN}");
    assert_eq!(one.to_string(), "[1, 1]");
    assert_eq!(
        FloatInterval64::closed(CanonF64::new(1.0), CanonF64::new(2.0), true).to_string(),
        "[1, 2] | NaN"
    );

    // Directed outward rounding across f32, f16, and bf16!
    let f32_a = FloatInterval32::singleton(CanonF32::new(1.0));
    let f32_b = FloatInterval32::singleton(CanonF32::new(2.0_f32.powi(-24)));
    let f32_sum = f32_a.add(&f32_b);
    assert_eq!(f32_sum.bounds().unwrap().0, CanonF32::new(1.0));
    assert_eq!(
        f32_sum.bounds().unwrap().1,
        CanonF32::new(1.0_f32.next_up())
    );
    assert_eq!(
        FloatInterval32::singleton(CanonF32::new(-2.0)).abs(),
        FloatInterval32::singleton(CanonF32::new(2.0))
    );
    assert_eq!(FloatInterval32::top().neg(), FloatInterval32::top());

    let f16_a = FloatInterval16::singleton(CanonF16::from_f32(1.0));
    let f16_b = FloatInterval16::singleton(CanonF16::from_f32(2.0_f32.powi(-11)));
    let f16_sum = f16_a.add(&f16_b);
    assert_eq!(f16_sum.bounds().unwrap().0, CanonF16::from_f32(1.0));
    assert_eq!(
        f16_sum.bounds().unwrap().1,
        CanonF16::from_f32(1.0).next_up()
    );
    assert_eq!(
        FloatInterval16::singleton(CanonF16::from_f32(-2.0)).abs(),
        FloatInterval16::singleton(CanonF16::from_f32(2.0))
    );
    assert_eq!(FloatInterval16::top().neg(), FloatInterval16::top());
    assert!(
        FloatInterval16::singleton(CanonF16::from_f32(256.0))
            .mul(&FloatInterval16::singleton(CanonF16::from_f32(256.0)))
            .may_pos_inf()
    );

    let bf_a = FloatIntervalBf16::singleton(CanonBf16::from_f32(1.0));
    let bf_b = FloatIntervalBf16::singleton(CanonBf16::from_f32(2.0_f32.powi(-8)));
    let bf_sum = bf_a.add(&bf_b);
    assert_eq!(bf_sum.bounds().unwrap().0, CanonBf16::from_f32(1.0));
    assert_eq!(
        bf_sum.bounds().unwrap().1,
        CanonBf16::from_f32(1.0).next_up()
    );
    assert_eq!(
        FloatIntervalBf16::singleton(CanonBf16::from_f32(-2.0)).abs(),
        FloatIntervalBf16::singleton(CanonBf16::from_f32(2.0))
    );
    assert_eq!(FloatIntervalBf16::top().neg(), FloatIntervalBf16::top());
    assert!(
        FloatIntervalBf16::singleton(CanonBf16::from_f32(1e30))
            .mul(&FloatIntervalBf16::singleton(CanonBf16::from_f32(1e30)))
            .may_pos_inf()
    );
}
