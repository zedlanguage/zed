//! Adversarial boundary, overflow, and soundness regression tests for Layer 0–2
//! foundation crates (`zed-domains::units_affine`, `float_interval`, `interval`,
//! `congruence`).

use std::cmp::Ordering;

use zed_domains::float_interval::FloatInterval;
use zed_domains::units_affine::float_exact::{cmp_float_affine_f32, cmp_float_affine_f64};
use zed_domains::{Bound, Congruence, Interval};
use zed_num::{CanonF32, CanonF64, CanonF128, Int, Rat};

#[test]
fn cmp_float_affine_f64_handles_negative_zero_scales_and_infinities() {
    let neg1 = Rat::from_int(Int::from(-1));
    let neg2 = Rat::from_int(Int::from(-2));
    let pos1 = Rat::from_int(Int::from(1));
    let zero = Rat::zero();
    let off = Rat::from_int(Int::from(5));

    // Equal negative scale reverses finite order: (-1)*1 + 5 = 4 > (-1)*2 + 5 = 3.
    assert_eq!(
        cmp_float_affine_f64(1.0, &neg1, &off, 2.0, &neg1, &off),
        Some(Ordering::Greater)
    );
    assert_eq!(
        cmp_float_affine_f64(2.0, &neg1, &off, 1.0, &neg1, &off),
        Some(Ordering::Less)
    );
    assert_eq!(
        cmp_float_affine_f64(1.5, &neg1, &off, 1.5, &neg1, &off),
        Some(Ordering::Equal)
    );

    // Equal zero scale collapses all finite readings to equal offset.
    assert_eq!(
        cmp_float_affine_f64(-100.0, &zero, &off, 100.0, &zero, &off),
        Some(Ordering::Equal)
    );

    // Equal positive scale preserves finite order.
    assert_eq!(
        cmp_float_affine_f64(1.0, &pos1, &off, 2.0, &pos1, &off),
        Some(Ordering::Less)
    );

    // Infinities scaled by negative, positive, and zero scales.
    assert_eq!(
        cmp_float_affine_f64(f64::INFINITY, &neg1, &zero, 0.0, &pos1, &zero),
        Some(Ordering::Less)
    );
    assert_eq!(
        cmp_float_affine_f64(f64::NEG_INFINITY, &neg1, &zero, 0.0, &pos1, &zero),
        Some(Ordering::Greater)
    );
    assert_eq!(
        cmp_float_affine_f64(f64::INFINITY, &pos1, &zero, f64::NEG_INFINITY, &neg1, &zero),
        Some(Ordering::Equal)
    );
    assert_eq!(
        cmp_float_affine_f64(f64::INFINITY, &neg1, &zero, f64::INFINITY, &pos1, &zero),
        Some(Ordering::Less)
    );
    assert_eq!(
        cmp_float_affine_f64(f64::INFINITY, &zero, &off, 0.0, &pos1, &zero),
        None
    );
    assert_eq!(
        cmp_float_affine_f64(0.0, &pos1, &zero, f64::NEG_INFINITY, &zero, &off),
        None
    );

    // NaN propagation.
    assert_eq!(
        cmp_float_affine_f64(f64::NAN, &pos1, &zero, 1.0, &pos1, &zero),
        None
    );
    assert_eq!(
        cmp_float_affine_f64(1.0, &pos1, &zero, f64::NAN, &pos1, &zero),
        None
    );

    // Distinct negative/positive affine maps (general exact Rat path): (-2)*1 + 5 = 3 == 1*3 + 0.
    assert_eq!(
        cmp_float_affine_f64(1.0, &neg2, &off, 3.0, &pos1, &zero),
        Some(Ordering::Equal)
    );
}

#[test]
fn cmp_float_affine_f32_handles_negative_zero_scales_and_infinities() {
    let neg1 = Rat::from_int(Int::from(-1));
    let neg2 = Rat::from_int(Int::from(-2));
    let pos1 = Rat::from_int(Int::from(1));
    let zero = Rat::zero();
    let off = Rat::from_int(Int::from(5));

    assert_eq!(
        cmp_float_affine_f32(1.0, &neg1, &off, 2.0, &neg1, &off),
        Some(Ordering::Greater)
    );
    assert_eq!(
        cmp_float_affine_f32(-10.0, &zero, &off, 10.0, &zero, &off),
        Some(Ordering::Equal)
    );
    assert_eq!(
        cmp_float_affine_f32(1.0, &pos1, &off, 2.0, &pos1, &off),
        Some(Ordering::Less)
    );
    assert_eq!(
        cmp_float_affine_f32(f32::INFINITY, &neg1, &zero, 0.0, &pos1, &zero),
        Some(Ordering::Less)
    );
    assert_eq!(
        cmp_float_affine_f32(f32::NEG_INFINITY, &neg1, &zero, 0.0, &pos1, &zero),
        Some(Ordering::Greater)
    );
    assert_eq!(
        cmp_float_affine_f32(f32::INFINITY, &zero, &off, 0.0, &pos1, &zero),
        None
    );
    assert_eq!(
        cmp_float_affine_f32(f32::NAN, &pos1, &zero, 1.0, &pos1, &zero),
        None
    );
    assert_eq!(
        cmp_float_affine_f32(1.0, &neg2, &off, 3.0, &pos1, &zero),
        Some(Ordering::Equal)
    );
}

#[test]
fn float_interval_f64_f32_f128_boundary_soundness() {
    let pts = [
        f64::NEG_INFINITY,
        -f64::MAX,
        -1.0,
        -f64::MIN_POSITIVE,
        -f64::from_bits(1),
        -0.0,
        0.0,
        f64::from_bits(1),
        f64::MIN_POSITIVE,
        1.0,
        f64::MAX,
        f64::INFINITY,
        f64::NAN,
    ];
    let mut ivs: Vec<(FloatInterval<CanonF64>, Vec<f64>)> = pts
        .iter()
        .map(|&p| (FloatInterval::singleton(CanonF64::new(p)), vec![p]))
        .collect();
    ivs.push((
        FloatInterval::closed(CanonF64::new(-1.0), CanonF64::new(1.0), false),
        vec![-1.0, -0.0, 0.0, 1.0],
    ));
    ivs.push((
        FloatInterval::closed(CanonF64::new(-0.0), CanonF64::new(0.0), false),
        vec![-0.0, 0.0],
    ));

    for (a, a_pts) in &ivs {
        let neg_a = a.neg();
        let abs_a = a.abs();
        for &x in a_pts {
            assert!(neg_a.contains(CanonF64::new(-x)));
            assert!(abs_a.contains(CanonF64::new(x.abs())));
        }
        for (b, b_pts) in &ivs {
            let add = a.add(b);
            let sub = a.sub(b);
            let mul = a.mul(b);
            let div = a.div(b);
            for &x in a_pts {
                for &y in b_pts {
                    assert!(add.contains(CanonF64::new(x + y)));
                    assert!(sub.contains(CanonF64::new(x - y)));
                    assert!(mul.contains(CanonF64::new(x * y)));
                    assert!(div.contains(CanonF64::new(x / y)));
                }
            }
        }
    }
    // Sanity check f32 and f128 carriers on signed zeros and infinities.
    let f32_z = FloatInterval::closed(CanonF32::new(-0.0), CanonF32::new(0.0), false);
    assert!(f32_z.contains(CanonF32::new(-0.0)));
    assert!(f32_z.contains(CanonF32::new(0.0)));
    let f128_z = FloatInterval::closed(CanonF128::from_f64(-0.0), CanonF128::from_f64(0.0), false);
    assert!(f128_z.contains(CanonF128::from_f64(-0.0)));
    assert!(f128_z.contains(CanonF128::from_f64(0.0)));
}

#[test]
fn interval_and_congruence_boundary_soundness() {
    let ivs = [
        Interval::from_i64(-5, -2),
        Interval::from_i64(-3, 4),
        Interval::from_i64(0, 0),
        Interval::from_i64(2, 6),
        Interval::closed(Bound::NegInf, Bound::Finite(Int::from(3))),
        Interval::closed(Bound::Finite(Int::from(-2)), Bound::PosInf),
    ];
    for a in &ivs {
        let sa: Vec<i64> = (-7..=7).filter(|&x| a.contains(&Int::from(x))).collect();
        for b in &ivs {
            let sb: Vec<i64> = (-7..=7).filter(|&x| b.contains(&Int::from(x))).collect();
            let div_e = a.div_euclid(b);
            let rem_e = a.rem_euclid(b);
            for &x in &sa {
                for &y in &sb {
                    if y != 0 {
                        let (ix, iy) = (Int::from(x), Int::from(y));
                        assert!(div_e.contains(&ix.div_euclid(&iy).unwrap()));
                        assert!(rem_e.contains(&ix.rem_euclid(&iy).unwrap()));
                    }
                }
            }
        }
    }
    let c1 = Congruence::new(Int::from(4), Int::from(1));
    let c2 = Congruence::new(Int::from(6), Int::from(5));
    let band = c1.bit_and(&c2);
    let bor = c1.bit_or(&c2);
    let bxor = c1.bit_xor(&c2);
    for x in (-12..=12).filter(|&v| c1.contains(&Int::from(v))) {
        for y in (-12..=12).filter(|&v| c2.contains(&Int::from(v))) {
            assert!(band.contains(&Int::from(x & y)));
            assert!(bor.contains(&Int::from(x | y)));
            assert!(bxor.contains(&Int::from(x ^ y)));
        }
    }
}
