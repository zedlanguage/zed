//! Adversarial audit regressions for `zed-domains`:
//! 1. Shape affine unifier unary inequality absorption (`<=`, `<`, `>=`, `>`,
//!    `==`, endpoint `!=`, interior `!=` retained for downstream narrowing,
//!    non-integer `!=`, and 2-variable collapse to unary).
//! 2. Exact single-rounded `rat_to_f64_exact` / `rat_to_f32_exact` delegation
//!    across subnormals, RNE ties, overflow, underflow, and huge ratios.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use zed_domains::constraint::CmpOp;
use zed_domains::interval::Interval;
use zed_domains::shapes::{AffineSize, ShapeError, ShapeUnifier, SizeExpr};
use zed_domains::units::BaseExpansion;
use zed_domains::units_affine::{
    cmp_float_scaled_f32, cmp_float_scaled_f64, eval_expansion_factor_f32,
    eval_expansion_factor_f64, rat_to_f32_exact, rat_to_f64_exact,
};
use zed_num::{Int, Rat};

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[test]
fn shape_unifier_absorbs_unary_inequalities_and_catches_contradictions() -> TestRes {
    // 1. Direct unary inequality `2*n <= 5` tightens `n` to `[0, 2]`.
    let mut u = ShapeUnifier::new();
    let n = u.fresh_var();
    let two_n = SizeExpr::Affine(AffineSize::new(Int::zero(), vec![(n, Int::from(2))]));
    assert!(
        u.add_cmp(&two_n, CmpOp::Le, &SizeExpr::from_usize(5))
            .is_ok()
    );
    let sol = u.solve()?;
    assert_eq!(sol.bounds(n), Some(&Interval::from_i64(0, 2)));

    // 2. Contradictory unary inequality `n < 0` on `int[0..]` fails closed immediately.
    let mut u2 = ShapeUnifier::new();
    let a = u2.fresh_var();
    assert!(
        u2.add_cmp(&SizeExpr::var(a), CmpOp::Lt, &SizeExpr::from_usize(0))
            .is_ok()
    );
    assert!(matches!(
        u2.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // 3. Endpoint disequality `n != 0` on `[0, +inf)` tightens lower bound to `[1, +inf)` and absorbs.
    let mut u3 = ShapeUnifier::new();
    let b = u3.fresh_var();
    assert!(
        u3.add_cmp(&SizeExpr::var(b), CmpOp::Ne, &SizeExpr::from_usize(0))
            .is_ok()
    );
    let sol3 = u3.solve()?;
    assert_eq!(sol3.bounds(b), Some(&Interval::at_least(Int::one())));

    // 4. Interior disequality `n != 5` on `[0, 10]` must stay active so narrowing `n == 5` fails UNSAT!
    let mut u4 = ShapeUnifier::new();
    let c = u4.fresh_var();
    assert!(
        u4.add_cmp(&SizeExpr::var(c), CmpOp::Le, &SizeExpr::from_usize(10))
            .is_ok()
    );
    assert!(
        u4.add_cmp(&SizeExpr::var(c), CmpOp::Ne, &SizeExpr::from_usize(5))
            .is_ok()
    );
    assert!(
        u4.unify_size(0, &SizeExpr::var(c), &SizeExpr::from_usize(5))
            .is_ok()
    );
    assert!(matches!(
        u4.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // 5. Interior disequality `n != 5` stays satisfiable when `n == 6`.
    let mut u5 = ShapeUnifier::new();
    let d = u5.fresh_var();
    assert!(
        u5.add_cmp(&SizeExpr::var(d), CmpOp::Le, &SizeExpr::from_usize(10))
            .is_ok()
    );
    assert!(
        u5.add_cmp(&SizeExpr::var(d), CmpOp::Ne, &SizeExpr::from_usize(5))
            .is_ok()
    );
    assert!(
        u5.unify_size(0, &SizeExpr::var(d), &SizeExpr::from_usize(6))
            .is_ok()
    );
    let sol5 = u5.solve()?;
    assert_eq!(sol5.bounds(d), Some(&Interval::singleton(Int::from(6))));

    // 6. Non-integer unary disequality `2*x != 3` is trivially satisfied over integers and absorbed.
    let mut u6 = ShapeUnifier::new();
    let e = u6.fresh_var();
    let two_e = SizeExpr::Affine(AffineSize::new(Int::zero(), vec![(e, Int::from(2))]));
    assert!(
        u6.add_cmp(&two_e, CmpOp::Ne, &SizeExpr::from_usize(3))
            .is_ok()
    );
    let sol6 = u6.solve()?;
    assert_eq!(sol6.bounds(e), Some(&Interval::at_least(Int::zero())));

    // 7. 2-variable inequality `x + y <= 5` collapsing to unary `x <= 1` when `y == 4`,
    //    and conflicting with `x >= 2`.
    let mut u7 = ShapeUnifier::new();
    let x = u7.fresh_var();
    let y = u7.fresh_var();
    let x_plus_y = SizeExpr::Affine(AffineSize::var(x).add(&AffineSize::var(y)));
    assert!(
        u7.add_cmp(&x_plus_y, CmpOp::Le, &SizeExpr::from_usize(5))
            .is_ok()
    );
    assert!(
        u7.unify_size(0, &SizeExpr::var(y), &SizeExpr::from_usize(4))
            .is_ok()
    );
    assert!(
        u7.add_cmp(&SizeExpr::var(x), CmpOp::Ge, &SizeExpr::from_usize(2))
            .is_ok()
    );
    assert!(matches!(
        u7.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // 8. Constant contradiction `5 < 3` and constant tautology `5 >= 3`.
    let mut u8 = ShapeUnifier::new();
    assert!(
        u8.add_cmp(
            &SizeExpr::from_usize(5),
            CmpOp::Ge,
            &SizeExpr::from_usize(3)
        )
        .is_ok()
    );
    assert!(u8.solve().is_ok());
    assert!(
        u8.add_cmp(
            &SizeExpr::from_usize(5),
            CmpOp::Lt,
            &SizeExpr::from_usize(3)
        )
        .is_ok()
    );
    assert!(matches!(
        u8.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));
    Ok(())
}

#[test]
fn units_affine_rat_to_float_exact_matches_single_rounded_rne() -> TestRes {
    // Zero and simple exact rationals.
    assert_eq!(rat_to_f64_exact(&Rat::zero()).to_bits(), 0.0_f64.to_bits());
    assert_eq!(rat_to_f32_exact(&Rat::zero()).to_bits(), 0.0_f32.to_bits());

    // Exact f32 tie to even: (2^24 + 1) rounds to even 2^24; (2^24 + 3) rounds up to 2^24 + 4.
    let tie_even = Rat::from_int(Int::from((1i64 << 24) + 1));
    let tie_odd = Rat::from_int(Int::from((1i64 << 24) + 3));
    assert_eq!(rat_to_f32_exact(&tie_even), (1u32 << 24) as f32);
    assert_eq!(rat_to_f32_exact(&tie_odd), ((1u32 << 24) + 4) as f32);

    // Double-rounding trap: rational strictly between f32 midpoint and next f64.
    // 2^24 + 1 - 2^-40 is < midpoint 2^24 + 1, so single rounding to f32 must round DOWN to 2^24,
    // even if an intermediate f64 rounded it to 2^24 + 1.
    let p40 = Int::from(1i64 << 40);
    let num = Int::from((1i64 << 24) + 1).mul(&p40).sub(&Int::one());
    let trap = Rat::new(num, p40)?;
    assert_eq!(rat_to_f32_exact(&trap), (1u32 << 24) as f32);

    // Subnormal f64 and f32 boundaries.
    let min_sub_f64 = Rat::new(Int::one(), Int::pow2(1074))?;
    assert_eq!(rat_to_f64_exact(&min_sub_f64).to_bits(), 1u64);
    assert_eq!(
        rat_to_f64_exact(&min_sub_f64.neg()).to_bits(),
        (1u64 << 63) | 1u64
    );

    let half_min_sub_f64 = Rat::new(Int::one(), Int::pow2(1075))?;
    assert_eq!(rat_to_f64_exact(&half_min_sub_f64).to_bits(), 0u64);

    // Overflow to +-Inf and underflow to +-0.0 for extreme exponents.
    let huge = Rat::from_int(Int::pow2(2000));
    assert_eq!(rat_to_f64_exact(&huge), f64::INFINITY);
    assert_eq!(rat_to_f64_exact(&huge.neg()), f64::NEG_INFINITY);
    assert_eq!(rat_to_f32_exact(&huge), f32::INFINITY);
    assert_eq!(rat_to_f32_exact(&huge.neg()), f32::NEG_INFINITY);

    let tiny = Rat::new(Int::one(), Int::pow2(2000))?;
    assert_eq!(rat_to_f64_exact(&tiny).to_bits(), 0.0_f64.to_bits());
    assert_eq!(
        rat_to_f64_exact(&tiny.neg()).to_bits(),
        (-0.0_f64).to_bits()
    );
    assert_eq!(rat_to_f32_exact(&tiny).to_bits(), 0.0_f32.to_bits());
    assert_eq!(
        rat_to_f32_exact(&tiny.neg()).to_bits(),
        (-0.0_f32).to_bits()
    );

    // Exact rational expansion factor fast paths + f32 FMA inequality + exact decomposed ey > ex.
    let mut exp_half = BaseExpansion::one();
    exp_half.rational_factor = Rat::new(Int::from(3), Int::from(2))?;
    assert_eq!(eval_expansion_factor_f64(&exp_half), 1.5_f64);
    assert_eq!(eval_expansion_factor_f32(&exp_half), 1.5_f32);
    assert_eq!(
        cmp_float_scaled_f32(1.0_f32, &Int::from(2), 3.0_f32, &Int::from(1)),
        Some(Ordering::Less)
    );
    assert_eq!(
        cmp_float_scaled_f64(
            2.0_f64.powi(60),
            &Int::pow2(100),
            2.0_f64.powi(61),
            &Int::pow2(99),
        ),
        Some(Ordering::Equal)
    );
    Ok(())
}
