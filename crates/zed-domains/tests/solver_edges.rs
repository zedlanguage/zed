//! Targeted edge-case tests for `AcyclicLinearSolver` and `preimage` narrowing.

use zed_num::{CanonF64, Int, Rat};

use zed_domains::{
    AcyclicLinearSolver, CmpOp, FloatInterval64, Guard, IntDomain, Interval, LinearConstraint,
    LinearSolution, LinearTerm, PreimageOutcome, RefusalKind, ScalarDomain, VarId, narrow_guard,
    narrow_guards,
};

fn term(v: u32, c: i64) -> LinearTerm {
    LinearTerm {
        var: VarId(v),
        coeff: Rat::from_int(Int::from(c)),
    }
}

fn lc(terms: Vec<LinearTerm>, op: CmpOp, rhs: i64) -> LinearConstraint {
    LinearConstraint::new(terms, op, Rat::from_int(Int::from(rhs)))
}

#[test]
fn acyclic_linear_all_branches_and_unsat_paths() {
    assert_eq!(
        AcyclicLinearSolver::with_bounds(vec![Interval::empty()]).solve(),
        Ok(LinearSolution::Unsat)
    );

    let mut s_const = AcyclicLinearSolver::new(1);
    for (op, rhs) in [
        (CmpOp::Lt, 1),
        (CmpOp::Le, 0),
        (CmpOp::Eq, 0),
        (CmpOp::Ne, 1),
        (CmpOp::Ge, 0),
        (CmpOp::Gt, -1),
    ] {
        s_const.add(lc(vec![], op, rhs)).unwrap();
    }
    assert!(matches!(
        s_const.solve(),
        Ok(LinearSolution::Narrowed { .. })
    ));

    let mut s_frac = AcyclicLinearSolver::with_bounds(vec![Interval::from_i64(0, 5)]);
    s_frac.add(lc(vec![term(0, 2)], CmpOp::Lt, 7)).unwrap();
    s_frac.add(lc(vec![term(0, 2)], CmpOp::Gt, 1)).unwrap();
    s_frac.add(lc(vec![term(0, 1)], CmpOp::Ne, 3)).unwrap();
    s_frac.add(lc(vec![term(0, 1)], CmpOp::Ne, 9)).unwrap();
    assert_eq!(
        s_frac.solve(),
        Ok(LinearSolution::Narrowed {
            bounds: vec![Interval::from_i64(1, 2)]
        })
    );

    // 3-var triangular equality chain (triggers leaf-peeling push) + Ge inequality + unbounded term.
    let mut s_chain = AcyclicLinearSolver::with_bounds(vec![
        Interval::from_i64(0, 10),
        Interval::top(),
        Interval::top(),
        Interval::top(),
        Interval::top(),
    ]);
    s_chain.add(lc(vec![term(0, 1)], CmpOp::Eq, 2)).unwrap();
    s_chain
        .add(lc(vec![term(0, 1), term(1, 1)], CmpOp::Eq, 6))
        .unwrap();
    s_chain
        .add(lc(vec![term(1, 1), term(2, 1)], CmpOp::Eq, 11))
        .unwrap();
    s_chain
        .add(lc(vec![term(2, 1), term(3, 1)], CmpOp::Ge, 20))
        .unwrap();
    s_chain
        .add(lc(vec![term(3, 1), term(4, 1)], CmpOp::Ge, 5))
        .unwrap();
    assert_eq!(
        s_chain.solve(),
        Ok(LinearSolution::Narrowed {
            bounds: vec![
                Interval::singleton(Int::from(2)),
                Interval::singleton(Int::from(4)),
                Interval::singleton(Int::from(7)),
                Interval::at_least(Int::from(13)),
                Interval::top(),
            ]
        })
    );

    // Contradictory equality on pinned vars, contradictory singleton Ne, and contradictory inequalities.
    let mut s_bad_eq = AcyclicLinearSolver::with_bounds(vec![
        Interval::singleton(Int::from(2)),
        Interval::singleton(Int::from(3)),
    ]);
    s_bad_eq
        .add(lc(vec![term(0, 1), term(1, 1)], CmpOp::Eq, 9))
        .unwrap();
    assert_eq!(s_bad_eq.solve(), Ok(LinearSolution::Unsat));

    let mut s_bad_eq2 = AcyclicLinearSolver::with_bounds(vec![
        Interval::singleton(Int::from(2)),
        Interval::from_i64(10, 20),
    ]);
    s_bad_eq2
        .add(lc(vec![term(0, 1), term(1, 2)], CmpOp::Eq, 5))
        .unwrap();
    assert_eq!(s_bad_eq2.solve(), Ok(LinearSolution::Unsat));

    let mut s_bad_ne = AcyclicLinearSolver::with_bounds(vec![Interval::singleton(Int::from(5))]);
    s_bad_ne.add(lc(vec![term(0, 1)], CmpOp::Ne, 5)).unwrap();
    assert_eq!(s_bad_ne.solve(), Ok(LinearSolution::Unsat));

    let mut s_bad_ineq =
        AcyclicLinearSolver::with_bounds(vec![Interval::from_i64(0, 2), Interval::from_i64(0, 2)]);
    s_bad_ineq
        .add(lc(vec![term(0, 1), term(1, 1)], CmpOp::Ge, 10))
        .unwrap();
    assert_eq!(s_bad_ineq.solve(), Ok(LinearSolution::Unsat));

    let mut s_bad_le =
        AcyclicLinearSolver::with_bounds(vec![Interval::from_i64(5, 8), Interval::from_i64(5, 8)]);
    s_bad_le
        .add(lc(vec![term(0, 1), term(1, 1)], CmpOp::Le, 3))
        .unwrap();
    assert_eq!(s_bad_le.solve(), Ok(LinearSolution::Unsat));

    // Multi-var Ne on pinned vars + post-propagation Ne violation + reverse-pass conflict.
    let mut s_bad_multi_ne = AcyclicLinearSolver::with_bounds(vec![
        Interval::singleton(Int::from(2)),
        Interval::singleton(Int::from(3)),
    ]);
    s_bad_multi_ne
        .add(lc(vec![term(0, 1), term(1, 1)], CmpOp::Ne, 5))
        .unwrap();
    assert_eq!(s_bad_multi_ne.solve(), Ok(LinearSolution::Unsat));

    let mut s_post_ne = AcyclicLinearSolver::with_bounds(vec![
        Interval::from_i64(0, 10),
        Interval::from_i64(0, 10),
    ]);
    s_post_ne.add(lc(vec![term(0, 1)], CmpOp::Eq, 2)).unwrap();
    s_post_ne
        .add(lc(vec![term(0, 1), term(1, 1)], CmpOp::Eq, 5))
        .unwrap();
    s_post_ne
        .add(lc(vec![term(0, 1), term(1, 1)], CmpOp::Ne, 5))
        .unwrap();
    assert_eq!(s_post_ne.solve(), Ok(LinearSolution::Unsat));

    let mut s_rev_ineq = AcyclicLinearSolver::with_bounds(vec![
        Interval::from_i64(0, 10),
        Interval::from_i64(0, 10),
        Interval::from_i64(0, 2),
    ]);
    s_rev_ineq
        .add(lc(vec![term(0, 1), term(1, 1)], CmpOp::Le, 10))
        .unwrap();
    s_rev_ineq
        .add(lc(vec![term(1, 1), term(2, 1)], CmpOp::Ge, 15))
        .unwrap();
    assert_eq!(s_rev_ineq.solve(), Ok(LinearSolution::Unsat));
}

#[test]
fn preimage_full_op_and_environment_matrix() {
    let float_only = vec![ScalarDomain::float64(FloatInterval64::singleton(
        CanonF64::new(1.0),
    ))];
    assert_eq!(
        narrow_guard(
            &float_only,
            &Guard::VarCmpConst {
                var: VarId(9),
                op: CmpOp::Eq,
                rhs: Int::zero()
            }
        )
        .unwrap_err()
        .kind,
        RefusalKind::VarOutOfBounds
    );

    let env_misc = vec![
        ScalarDomain::Bottom,
        ScalarDomain::float64(FloatInterval64::singleton(CanonF64::new(1.0))),
        ScalarDomain::Top,
    ];
    assert_eq!(
        narrow_guard(
            &env_misc,
            &Guard::VarCmpConst {
                var: VarId(0),
                op: CmpOp::Eq,
                rhs: Int::zero()
            }
        ),
        Ok(PreimageOutcome::Empty)
    );
    assert_eq!(
        narrow_guards(
            &env_misc,
            &[Guard::VarCmpConst {
                var: VarId(1),
                op: CmpOp::Eq,
                rhs: Int::zero()
            }]
        ),
        Ok(PreimageOutcome::Empty)
    );

    for g in [
        Guard::VarCmpConst {
            var: VarId(0),
            op: CmpOp::Eq,
            rhs: Int::zero(),
        },
        Guard::ScaleCmpConst {
            coeff: Int::from(2),
            x: VarId(0),
            op: CmpOp::Eq,
            rhs: Int::zero(),
        },
        Guard::ModEq {
            x: VarId(0),
            modulus: Int::from(2),
            rem: Int::zero(),
        },
        Guard::AddCmpConst {
            x: VarId(0),
            y: VarId(0),
            op: CmpOp::Le,
            rhs: Int::zero(),
        },
        Guard::VarCmpVar {
            x: VarId(0),
            op: CmpOp::Eq,
            y: VarId(0),
        },
    ] {
        assert!(matches!(
            narrow_guard(&float_only, &g),
            Ok(PreimageOutcome::Narrowed(_))
        ));
    }

    let top_env = vec![
        ScalarDomain::Top,
        ScalarDomain::int_interval(Interval::from_i64(0, 10)),
    ];
    for op in [
        CmpOp::Lt,
        CmpOp::Le,
        CmpOp::Eq,
        CmpOp::Ne,
        CmpOp::Ge,
        CmpOp::Gt,
    ] {
        let _ = narrow_guard(
            &top_env,
            &Guard::VarCmpConst {
                var: VarId(0),
                op,
                rhs: Int::from(5),
            },
        );
        let _ = narrow_guard(
            &top_env,
            &Guard::ScaleCmpConst {
                coeff: Int::zero(),
                x: VarId(0),
                op,
                rhs: Int::from(5),
            },
        );
        let _ = narrow_guard(
            &top_env,
            &Guard::ScaleCmpConst {
                coeff: Int::from(2),
                x: VarId(0),
                op,
                rhs: Int::from(6),
            },
        );
        let _ = narrow_guard(
            &top_env,
            &Guard::ScaleCmpConst {
                coeff: Int::from(2),
                x: VarId(0),
                op,
                rhs: Int::from(5),
            },
        );
        let _ = narrow_guard(
            &top_env,
            &Guard::AddCmpConst {
                x: VarId(1),
                y: VarId(1),
                op,
                rhs: Int::from(8),
            },
        );
        let _ = narrow_guard(
            &top_env,
            &Guard::SubCmpConst {
                x: VarId(1),
                y: VarId(1),
                op,
                rhs: Int::zero(),
            },
        );
        let _ = narrow_guard(
            &top_env,
            &Guard::AddCmpConst {
                x: VarId(0),
                y: VarId(1),
                op,
                rhs: Int::from(8),
            },
        );
        let _ = narrow_guard(
            &top_env,
            &Guard::SubCmpConst {
                x: VarId(0),
                y: VarId(1),
                op,
                rhs: Int::from(2),
            },
        );
    }

    let sing = vec![
        ScalarDomain::Int(IntDomain::singleton(Int::from(3))),
        ScalarDomain::int_interval(Interval::from_i64(3, 5)),
    ];
    let ne_res = narrow_guard(
        &sing,
        &Guard::VarCmpVar {
            x: VarId(0),
            op: CmpOp::Ne,
            y: VarId(1),
        },
    )
    .unwrap();
    assert_eq!(
        ne_res,
        PreimageOutcome::Narrowed(vec![
            ScalarDomain::Int(IntDomain::singleton(Int::from(3))),
            ScalarDomain::int_interval(Interval::from_i64(4, 5)),
        ])
    );
    let sing_rev = vec![
        ScalarDomain::int_interval(Interval::from_i64(3, 5)),
        ScalarDomain::Int(IntDomain::singleton(Int::from(3))),
    ];
    assert_eq!(
        narrow_guard(
            &sing_rev,
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Ne,
                y: VarId(1),
            }
        ),
        Ok(PreimageOutcome::Narrowed(vec![
            ScalarDomain::int_interval(Interval::from_i64(4, 5)),
            ScalarDomain::Int(IntDomain::singleton(Int::from(3))),
        ]))
    );
    let sing_same = vec![
        ScalarDomain::Int(IntDomain::singleton(Int::from(3))),
        ScalarDomain::Int(IntDomain::singleton(Int::from(3))),
    ];
    assert_eq!(
        narrow_guard(
            &sing_same,
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Ne,
                y: VarId(1)
            }
        ),
        Ok(PreimageOutcome::Empty)
    );
    assert_eq!(
        narrow_guard(
            &sing_same,
            &Guard::AddCmpConst {
                x: VarId(0),
                y: VarId(1),
                op: CmpOp::Ne,
                rhs: Int::from(6)
            }
        ),
        Ok(PreimageOutcome::Empty)
    );
    assert_eq!(
        narrow_guard(
            &sing_same,
            &Guard::SubCmpConst {
                x: VarId(0),
                y: VarId(1),
                op: CmpOp::Ne,
                rhs: Int::zero()
            }
        ),
        Ok(PreimageOutcome::Empty)
    );
    let disj = vec![
        ScalarDomain::int_interval(Interval::from_i64(0, 2)),
        ScalarDomain::int_interval(Interval::from_i64(5, 8)),
    ];
    assert_eq!(
        narrow_guard(
            &disj,
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Eq,
                y: VarId(1)
            }
        ),
        Ok(PreimageOutcome::Empty)
    );
    assert_eq!(
        narrow_guard(
            &disj,
            &Guard::ModEq {
                x: VarId(0),
                modulus: Int::from(10),
                rem: Int::from(7)
            }
        ),
        Ok(PreimageOutcome::Empty)
    );
    assert_eq!(
        narrow_guards(
            &disj,
            &[Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Eq,
                y: VarId(1)
            }]
        ),
        Ok(PreimageOutcome::Empty)
    );
}
