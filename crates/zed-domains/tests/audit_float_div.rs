//! Audit remediation regressions (`S3-01` IEEE float preimage narrowing and
//! `S2-07` exact Euclidean interval/domain division).

use zed_domains::{
    CmpOp, FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16, Guard,
    PreimageOutcome, ScalarDomain, VarId, narrow_float_cmp_const, narrow_guard,
};
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64};

#[test]
fn s3_01_ieee_float_signed_zero_nan_and_ordered_preimage_narrowing() {
    let neg_zero = FloatInterval64::singleton(CanonF64::new(-0.0));
    let pos_zero = FloatInterval64::singleton(CanonF64::new(0.0));
    let nan_only = FloatInterval64::nan_only();
    let with_nan = FloatInterval64::closed(CanonF64::new(-1.0), CanonF64::new(1.0), true);
    let no_nan = FloatInterval64::closed(CanonF64::new(-1.0), CanonF64::new(1.0), false);

    // -0.0 == +0.0 is TRUE in IEEE 754 (must NOT collapse to Empty!).
    let eq_zeros = narrow_guard(
        &[
            ScalarDomain::float64(neg_zero),
            ScalarDomain::float64(pos_zero),
        ],
        &Guard::VarCmpVar {
            x: VarId(0),
            op: CmpOp::Eq,
            y: VarId(1),
        },
    )
    .unwrap();
    assert_eq!(
        eq_zeros,
        PreimageOutcome::Narrowed(vec![
            ScalarDomain::float64(neg_zero),
            ScalarDomain::float64(pos_zero),
        ])
    );

    // -0.0 != +0.0 is FALSE without NaN, and narrows to NaN-only when one side may be NaN.
    assert_eq!(
        narrow_guard(
            &[
                ScalarDomain::float64(neg_zero),
                ScalarDomain::float64(pos_zero),
            ],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Ne,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Empty)
    );
    let nz_nan = FloatInterval64::closed(CanonF64::new(-0.0), CanonF64::new(-0.0), true);
    let pz_nan = FloatInterval64::closed(CanonF64::new(0.0), CanonF64::new(0.0), true);
    assert_eq!(
        narrow_guard(
            &[
                ScalarDomain::float64(nz_nan),
                ScalarDomain::float64(pos_zero)
            ],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Ne,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Narrowed(vec![
            ScalarDomain::float64(nan_only),
            ScalarDomain::float64(pos_zero),
        ]))
    );
    assert_eq!(
        narrow_guard(
            &[
                ScalarDomain::float64(neg_zero),
                ScalarDomain::float64(pz_nan)
            ],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Ne,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Narrowed(vec![
            ScalarDomain::float64(neg_zero),
            ScalarDomain::float64(nan_only),
        ]))
    );
    assert_eq!(
        narrow_guard(
            &[ScalarDomain::float64(nz_nan), ScalarDomain::float64(pz_nan)],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Ne,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Narrowed(vec![
            ScalarDomain::float64(nz_nan),
            ScalarDomain::float64(pz_nan),
        ]))
    );

    // Same-var x != x holds iff may_nan (narrowing to NaN-only); x == x / <= / >= clear may_nan.
    assert_eq!(
        narrow_guard(
            &[ScalarDomain::float64(with_nan)],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Ne,
                y: VarId(0),
            },
        ),
        Ok(PreimageOutcome::Narrowed(vec![ScalarDomain::float64(
            nan_only
        )]))
    );
    assert_eq!(
        narrow_guard(
            &[ScalarDomain::float64(no_nan)],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Ne,
                y: VarId(0),
            },
        ),
        Ok(PreimageOutcome::Empty)
    );
    for op in [CmpOp::Eq, CmpOp::Le, CmpOp::Ge] {
        assert_eq!(
            narrow_guard(
                &[ScalarDomain::float64(with_nan)],
                &Guard::VarCmpVar {
                    x: VarId(0),
                    op,
                    y: VarId(0),
                },
            ),
            Ok(PreimageOutcome::Narrowed(vec![ScalarDomain::float64(
                no_nan
            )]))
        );
        assert_eq!(
            narrow_guard(
                &[ScalarDomain::float64(nan_only)],
                &Guard::VarCmpVar {
                    x: VarId(0),
                    op,
                    y: VarId(0),
                },
            ),
            Ok(PreimageOutcome::Empty)
        );
    }
    for op in [CmpOp::Lt, CmpOp::Gt] {
        assert_eq!(
            narrow_guard(
                &[ScalarDomain::float64(with_nan)],
                &Guard::VarCmpVar {
                    x: VarId(0),
                    op,
                    y: VarId(0),
                },
            ),
            Ok(PreimageOutcome::Empty)
        );
    }
    assert_eq!(
        narrow_guard(
            &[ScalarDomain::Top],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Ne,
                y: VarId(0),
            },
        ),
        Ok(PreimageOutcome::Narrowed(vec![ScalarDomain::Top]))
    );
    assert_eq!(
        narrow_guard(
            &[ScalarDomain::Top],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Lt,
                y: VarId(0),
            },
        ),
        Ok(PreimageOutcome::Empty)
    );

    // Ordered float comparisons: +0.0 <= -0.0 TRUE, -0.0 < +0.0 FALSE, NaN excluded.
    assert!(matches!(
        narrow_guard(
            &[
                ScalarDomain::float64(pos_zero),
                ScalarDomain::float64(neg_zero),
            ],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Le,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Narrowed(_))
    ));
    assert!(matches!(
        narrow_guard(
            &[
                ScalarDomain::float64(neg_zero),
                ScalarDomain::float64(pos_zero),
            ],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Ge,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Narrowed(_))
    ));
    assert_eq!(
        narrow_guard(
            &[
                ScalarDomain::float64(neg_zero),
                ScalarDomain::float64(pos_zero),
            ],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Lt,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Empty)
    );
    assert_eq!(
        narrow_guard(
            &[
                ScalarDomain::float64(pos_zero),
                ScalarDomain::float64(neg_zero),
            ],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Gt,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Empty)
    );
    assert_eq!(
        narrow_guard(
            &[
                ScalarDomain::float64(with_nan),
                ScalarDomain::float64(pos_zero)
            ],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Lt,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Narrowed(vec![
            ScalarDomain::float64(FloatInterval64::closed(
                CanonF64::new(-1.0),
                CanonF64::new(-0.0),
                false,
            )),
            ScalarDomain::float64(pos_zero),
        ]))
    );
    assert_eq!(
        narrow_guard(
            &[
                ScalarDomain::float64(neg_zero),
                ScalarDomain::float64(with_nan)
            ],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Lt,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Narrowed(vec![
            ScalarDomain::float64(neg_zero),
            ScalarDomain::float64(FloatInterval64::closed(
                CanonF64::new(0.0),
                CanonF64::new(1.0),
                false,
            )),
        ]))
    );
    for op in [CmpOp::Le, CmpOp::Lt] {
        assert_eq!(
            narrow_guard(
                &[
                    ScalarDomain::float64(nan_only),
                    ScalarDomain::float64(no_nan)
                ],
                &Guard::VarCmpVar {
                    x: VarId(0),
                    op,
                    y: VarId(1),
                },
            ),
            Ok(PreimageOutcome::Empty)
        );
    }
    assert_eq!(
        narrow_guard(
            &[
                ScalarDomain::float64(FloatInterval64::closed(
                    CanonF64::new(2.0),
                    CanonF64::new(3.0),
                    false,
                )),
                ScalarDomain::float64(FloatInterval64::closed(
                    CanonF64::new(0.0),
                    CanonF64::new(1.0),
                    false,
                )),
            ],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Le,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Empty)
    );

    // Float vs Top in both directions + all 4 float carriers (f64, f32, f16, bf16).
    let both_zeros = FloatInterval64::closed(CanonF64::new(-0.0), CanonF64::new(0.0), false);
    assert_eq!(
        narrow_guard(
            &[ScalarDomain::float64(neg_zero), ScalarDomain::Top],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Eq,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Narrowed(vec![
            ScalarDomain::float64(neg_zero),
            ScalarDomain::float64(both_zeros),
        ]))
    );
    assert_eq!(
        narrow_guard(
            &[ScalarDomain::Top, ScalarDomain::float64(nan_only)],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Eq,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Empty)
    );
    assert_eq!(
        narrow_guard(
            &[ScalarDomain::Top, ScalarDomain::float64(nan_only)],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Ne,
                y: VarId(1),
            },
        ),
        Ok(PreimageOutcome::Narrowed(vec![
            ScalarDomain::Top,
            ScalarDomain::float64(nan_only),
        ]))
    );
    let f32_z = ScalarDomain::float32(FloatInterval32::singleton(CanonF32::new(-0.0)));
    let f32_p = ScalarDomain::float32(FloatInterval32::singleton(CanonF32::new(0.0)));
    let f16_z = ScalarDomain::float16(FloatInterval16::singleton(CanonF16::from_f32(-0.0)));
    let f16_p = ScalarDomain::float16(FloatInterval16::singleton(CanonF16::from_f32(0.0)));
    let bf_z = ScalarDomain::bf16(FloatIntervalBf16::singleton(CanonBf16::from_f32(-0.0)));
    let bf_p = ScalarDomain::bf16(FloatIntervalBf16::singleton(CanonBf16::from_f32(0.0)));
    for (a, b) in [(f32_z, f32_p), (f16_z, f16_p), (bf_z, bf_p)] {
        assert!(matches!(
            narrow_guard(
                std::slice::from_ref(&a),
                &Guard::VarCmpVar {
                    x: VarId(0),
                    op: CmpOp::Eq,
                    y: VarId(0)
                }
            ),
            Ok(PreimageOutcome::Narrowed(_))
        ));
        assert!(matches!(
            narrow_guard(
                &[a.clone(), b.clone()],
                &Guard::VarCmpVar {
                    x: VarId(0),
                    op: CmpOp::Eq,
                    y: VarId(1)
                }
            ),
            Ok(PreimageOutcome::Narrowed(_))
        ));
        assert!(matches!(
            narrow_guard(
                &[a, ScalarDomain::Top],
                &Guard::VarCmpVar {
                    x: VarId(0),
                    op: CmpOp::Le,
                    y: VarId(1)
                }
            ),
            Ok(PreimageOutcome::Narrowed(_))
        ));
        assert!(matches!(
            narrow_guard(
                &[ScalarDomain::Top, b],
                &Guard::VarCmpVar {
                    x: VarId(0),
                    op: CmpOp::Ge,
                    y: VarId(1)
                }
            ),
            Ok(PreimageOutcome::Narrowed(_))
        ));
    }

    // narrow_float_cmp_const parity.
    assert_eq!(
        narrow_float_cmp_const(FloatInterval64::empty(), CmpOp::Eq, CanonF64::new(0.0)),
        FloatInterval64::empty()
    );
    assert_eq!(
        narrow_float_cmp_const(neg_zero, CmpOp::Eq, CanonF64::new(0.0)),
        neg_zero
    );
    assert_eq!(
        narrow_float_cmp_const(neg_zero, CmpOp::Ne, CanonF64::new(0.0)),
        FloatInterval64::empty()
    );
    assert_eq!(
        narrow_float_cmp_const(with_nan, CmpOp::Eq, CanonF64::new(f64::NAN)),
        FloatInterval64::empty()
    );
    assert_eq!(
        narrow_float_cmp_const(with_nan, CmpOp::Ne, CanonF64::new(f64::NAN)),
        with_nan
    );
    // Satisfiable Gt + non-zero singleton Ne -> Empty.
    let two = FloatInterval64::singleton(CanonF64::new(2.0));
    assert_eq!(
        narrow_float_cmp_const(two, CmpOp::Ne, CanonF64::new(2.0)),
        FloatInterval64::empty()
    );
    assert_eq!(
        narrow_float_cmp_const(
            FloatInterval64::closed(CanonF64::new(1.0), CanonF64::new(3.0), true),
            CmpOp::Gt,
            CanonF64::new(1.5),
        ),
        FloatInterval64::closed(CanonF64::new(1.5), CanonF64::new(3.0), false)
    );
}
