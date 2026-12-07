//! Wave 7d regression tests for backward preimage narrowing (`A3-07`, `C3-16(1)`, `C3-16(2)`).

use zed_num::{CanonF64, Int, Rat};

use zed_domains::{
    AcyclicLinearSolver, CmpOp, Congruence, DiffConstraint, DiffGraph, FloatInterval64, Guard,
    InjectivityOutcome, IntDomain, Interval, KeyDomain, KeyExpr, LinearConstraint, LinearSolution,
    LinearTerm, PieceBranch, PreimageOutcome, RefusalKind, ScalarDomain, UtvpiConstraint,
    UtvpiSolution, UtvpiSolver, VarId, check_injective, narrow_guard,
};

#[test]
fn a3_07_and_c3_16_preimage_top_preservation_congruence_and_float_infs() {
    // A3-07: ordered comparison on [Top, Top] preserves both Top carriers!
    for op in [CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge, CmpOp::Ne] {
        let out = narrow_guard(
            &[ScalarDomain::Top, ScalarDomain::Top],
            &Guard::VarCmpVar {
                x: VarId(0),
                op,
                y: VarId(1),
            },
        )
        .unwrap();
        assert_eq!(
            out,
            PreimageOutcome::Narrowed(vec![ScalarDomain::Top, ScalarDomain::Top])
        );
    }
    // Established integer carrier on one side still narrows the Top peer cleanly.
    let established = narrow_guard(
        &[
            ScalarDomain::int_interval(Interval::from_i64(0, 5)),
            ScalarDomain::Top,
        ],
        &Guard::VarCmpVar {
            x: VarId(0),
            op: CmpOp::Lt,
            y: VarId(1),
        },
    )
    .unwrap();
    assert_eq!(
        established,
        PreimageOutcome::Narrowed(vec![
            ScalarDomain::int_interval(Interval::from_i64(0, 5)),
            ScalarDomain::int_interval(Interval::at_least(Int::one())),
        ])
    );

    // C3-16(1): congruence propagation in AddCmpConst / SubCmpConst (Eq).
    let even = ScalarDomain::Int(
        IntDomain::reduce(
            Interval::top(),
            Congruence::new(Int::from(2), Int::zero()),
            None,
        )
        .unwrap(),
    );
    assert_eq!(
        narrow_guard(
            &[even.clone(), even.clone()],
            &Guard::AddCmpConst {
                x: VarId(0),
                y: VarId(1),
                op: CmpOp::Eq,
                rhs: Int::from(5),
            }
        )
        .unwrap(),
        PreimageOutcome::Empty
    );
    assert_eq!(
        narrow_guard(
            &[even.clone(), even.clone()],
            &Guard::SubCmpConst {
                x: VarId(0),
                y: VarId(1),
                op: CmpOp::Eq,
                rhs: Int::one(),
            }
        )
        .unwrap(),
        PreimageOutcome::Empty
    );
    let narrowed_odd = narrow_guard(
        &[even, ScalarDomain::Top],
        &Guard::AddCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Eq,
            rhs: Int::from(5),
        },
    )
    .unwrap();
    let expected_odd = ScalarDomain::Int(
        IntDomain::reduce(
            Interval::top(),
            Congruence::new(Int::from(2), Int::one()),
            None,
        )
        .unwrap(),
    );
    assert!(matches!(
        narrowed_odd,
        PreimageOutcome::Narrowed(ref v) if v[1] == expected_odd
    ));

    // C3-16(2): Top < [-Inf, -Inf], Top > [+Inf, +Inf], [-Inf, -Inf] > Top, [+Inf, +Inf] < Top => Empty.
    let neg_inf =
        ScalarDomain::float64(FloatInterval64::singleton(CanonF64::new(f64::NEG_INFINITY)));
    let pos_inf = ScalarDomain::float64(FloatInterval64::singleton(CanonF64::new(f64::INFINITY)));
    assert_eq!(
        narrow_guard(
            &[ScalarDomain::Top, neg_inf.clone()],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Lt,
                y: VarId(1),
            }
        )
        .unwrap(),
        PreimageOutcome::Empty
    );
    assert_eq!(
        narrow_guard(
            &[ScalarDomain::Top, pos_inf.clone()],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Gt,
                y: VarId(1),
            }
        )
        .unwrap(),
        PreimageOutcome::Empty
    );
    assert_eq!(
        narrow_guard(
            &[neg_inf.clone(), ScalarDomain::Top],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Gt,
                y: VarId(1),
            }
        )
        .unwrap(),
        PreimageOutcome::Empty
    );
    assert_eq!(
        narrow_guard(
            &[pos_inf, ScalarDomain::Top],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Lt,
                y: VarId(1),
            }
        )
        .unwrap(),
        PreimageOutcome::Empty
    );
    assert!(matches!(
        narrow_guard(
            &[ScalarDomain::Top, neg_inf],
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Le,
                y: VarId(1),
            }
        )
        .unwrap(),
        PreimageOutcome::Narrowed(_)
    ));
}

#[test]
fn wave7d_targeted_branch_coverage_for_ops_acyclic_bfct_piecewise_and_utvpi() {
    // 1. float_interval/ops.rs: shift < 0 in div_endpoint_bounds, ±0.0 / finite, ±Inf + finite, NaN RHS.
    let sub_hi = f64::from_bits(0x001f_ffff_ffff_ffff);
    let pow2_53 = (1_u64 << 53) as f64;
    let d_shift_neg = FloatInterval64::singleton(CanonF64::new(sub_hi))
        .div(&FloatInterval64::singleton(CanonF64::new(pow2_53)));
    assert!(d_shift_neg.bounds().is_some());
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(0.0))
            .div(&FloatInterval64::singleton(CanonF64::new(2.0))),
        FloatInterval64::singleton(CanonF64::new(0.0))
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(-0.0))
            .div(&FloatInterval64::singleton(CanonF64::new(2.0))),
        FloatInterval64::singleton(CanonF64::new(-0.0))
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(f64::INFINITY))
            .add(&FloatInterval64::singleton(CanonF64::new(1.0))),
        FloatInterval64::singleton(CanonF64::new(f64::INFINITY))
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(f64::NEG_INFINITY))
            .add(&FloatInterval64::singleton(CanonF64::new(1.0))),
        FloatInterval64::singleton(CanonF64::new(f64::NEG_INFINITY))
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(1.0)).div(&FloatInterval64::nan_only()),
        FloatInterval64::nan_only()
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(1.0)).mul(&FloatInterval64::nan_only()),
        FloatInterval64::nan_only()
    );

    // 2. acyclic_lin + acyclic_lin_tree: non-int unary Ne, GCD > 1 division, denom lcm overflow,
    //    Eq interval upper/lower Unsat, and multi-hop tree congruence Unsat.
    let mut s_nonint_ne = AcyclicLinearSolver::with_bounds(vec![Interval::from_i64(0, 5)]);
    s_nonint_ne
        .add(LinearConstraint::new(
            vec![LinearTerm {
                var: VarId(0),
                coeff: Rat::from_int(Int::from(2)),
            }],
            CmpOp::Ne,
            Rat::from_int(Int::from(3)),
        ))
        .unwrap();
    assert_eq!(
        s_nonint_ne.solve(),
        Ok(LinearSolution::Narrowed {
            bounds: vec![Interval::from_i64(0, 5)]
        })
    );

    let mut s_gcd_div = AcyclicLinearSolver::new(2);
    s_gcd_div
        .add(LinearConstraint::new(
            vec![
                LinearTerm {
                    var: VarId(0),
                    coeff: Rat::from_int(Int::from(2)),
                },
                LinearTerm {
                    var: VarId(1),
                    coeff: Rat::from_int(Int::from(2)),
                },
            ],
            CmpOp::Eq,
            Rat::from_int(Int::from(6)),
        ))
        .unwrap();
    assert!(matches!(
        s_gcd_div.solve(),
        Ok(LinearSolution::Narrowed { .. })
    ));

    let mut big2 = Int::from(2);
    for _ in 0..12 {
        big2 = big2.mul(&big2);
    }
    let mut big3 = Int::from(3);
    for _ in 0..11 {
        big3 = big3.mul(&big3);
    }
    let mut s_ovf = AcyclicLinearSolver::new(2);
    s_ovf
        .add(LinearConstraint::new(
            vec![
                LinearTerm {
                    var: VarId(0),
                    coeff: Rat::new(Int::one(), big2).unwrap(),
                },
                LinearTerm {
                    var: VarId(1),
                    coeff: Rat::new(Int::one(), big3).unwrap(),
                },
            ],
            CmpOp::Eq,
            Rat::one(),
        ))
        .unwrap();
    assert_eq!(
        s_ovf.solve().unwrap_err().kind,
        RefusalKind::ModulusOverflow
    );

    let mut s_eq_hi = AcyclicLinearSolver::with_bounds(vec![Interval::from_i64(0, 5); 2]);
    s_eq_hi
        .add(LinearConstraint::new(
            vec![
                LinearTerm {
                    var: VarId(0),
                    coeff: Rat::one(),
                },
                LinearTerm {
                    var: VarId(1),
                    coeff: Rat::one(),
                },
            ],
            CmpOp::Eq,
            Rat::from_int(Int::from(100)),
        ))
        .unwrap();
    assert_eq!(s_eq_hi.solve(), Ok(LinearSolution::Unsat));

    let mut s_eq_lo = AcyclicLinearSolver::with_bounds(vec![Interval::from_i64(0, 5); 2]);
    s_eq_lo
        .add(LinearConstraint::new(
            vec![
                LinearTerm {
                    var: VarId(0),
                    coeff: Rat::one(),
                },
                LinearTerm {
                    var: VarId(1),
                    coeff: Rat::one(),
                },
            ],
            CmpOp::Eq,
            Rat::from_int(Int::from(-100)),
        ))
        .unwrap();
    assert_eq!(s_eq_lo.solve(), Ok(LinearSolution::Unsat));

    // 3. diff_scc_bfct: unresolved mixed-sign multi-child SCC refuses cleanly with CoupledDenseSystem.
    let mut g_sib = DiffGraph::new(6);
    for (from, to, w) in [
        (0, 1, 1),
        (1, 2, -2),
        (1, 3, -2),
        (1, 4, -2),
        (2, 5, 1),
        (3, 5, 1),
        (4, 5, 1),
        (5, 0, 2),
        (2, 3, -1),
        (3, 4, -1),
        (4, 2, 3),
    ] {
        g_sib
            .add(DiffConstraint::diff(VarId(to), VarId(from), Int::from(w)))
            .unwrap();
    }
    assert!(matches!(
        g_sib.solve(),
        Err(ref refusal) if refusal.kind == RefusalKind::CoupledDenseSystem
    ));

    // 4. piecewise_cover: left boundary gap + unbounded negative-slope overlap witness.
    let left_gap = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![PieceBranch {
            domain: Interval::from_i64(1, 10),
            expr: KeyExpr::Coord(0),
        }],
    };
    let dom_010 = KeyDomain::Int(
        IntDomain::reduce(Interval::from_i64(0, 10), Congruence::top(), None).unwrap(),
    );
    assert!(matches!(
        check_injective(&left_gap, &[dom_010]),
        InjectivityOutcome::Refused(_)
    ));

    let neg_slope_unb = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::at_most(Int::zero()),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(-2))],
                    offset: Int::zero(),
                },
            },
            PieceBranch {
                domain: Interval::at_least(Int::one()),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(3))],
                    offset: Int::zero(),
                },
            },
        ],
    };
    assert!(matches!(
        check_injective(&neg_slope_unb, &[KeyDomain::Int(IntDomain::top())]),
        InjectivityOutcome::Collision(_)
    ));

    let neg_both_unb = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::at_most(Int::zero()),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(-2))],
                    offset: Int::zero(),
                },
            },
            PieceBranch {
                domain: Interval::at_least(Int::one()),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(-3))],
                    offset: Int::from(15),
                },
            },
        ],
    };
    assert!(matches!(
        check_injective(&neg_both_unb, &[KeyDomain::Int(IntDomain::top())]),
        InjectivityOutcome::Collision(_)
    ));

    // 5. utvpi_tight_search: pair-mode target_dijkstra_rw (caps + stale heap entries) + full_dijkstra_rw stale entries.
    let mut u_pair = UtvpiSolver::new(4);
    for i in 0..4 {
        u_pair
            .add(UtvpiConstraint::upper(VarId(i), Int::from(5)))
            .unwrap();
        u_pair
            .add(UtvpiConstraint::lower(VarId(i), Int::from(-5)))
            .unwrap();
    }
    for (a, b, w) in [(0, 1, 1), (1, 2, 1), (0, 2, 4), (2, 3, 1), (1, 3, 5)] {
        u_pair
            .add(UtvpiConstraint::diff(VarId(b), VarId(a), Int::from(w)))
            .unwrap();
    }
    for (a, b, w) in [(0, 1, 9), (1, 2, 8), (2, 3, 7), (0, 3, 9)] {
        u_pair
            .add(UtvpiConstraint::sum(VarId(a), VarId(b), Int::from(w)))
            .unwrap();
        u_pair
            .add(UtvpiConstraint::neg_sum(VarId(a), VarId(b), Int::from(w)))
            .unwrap();
    }
    assert!(matches!(u_pair.solve(), Ok(UtvpiSolution::Sat { .. })));

    // Portal-mode full_dijkstra_rw with diamond producing stale heap entry.
    let mut u_portal = UtvpiSolver::new(8);
    for i in 0..7 {
        u_portal
            .add(UtvpiConstraint::diff(VarId(i + 1), VarId(i), Int::from(2)))
            .unwrap();
    }
    u_portal
        .add(UtvpiConstraint::diff(VarId(3), VarId(0), Int::from(10)))
        .unwrap();
    u_portal
        .add(UtvpiConstraint::diff(VarId(6), VarId(3), Int::from(10)))
        .unwrap();
    u_portal
        .add(UtvpiConstraint::sum(VarId(0), VarId(1), Int::from(4)))
        .unwrap();
    assert!(matches!(u_portal.solve(), Ok(UtvpiSolution::Sat { .. })));
}
