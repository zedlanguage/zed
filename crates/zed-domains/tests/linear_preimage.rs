//! Comprehensive unit tests for R1-02b `AcyclicLinearSolver` and exact
//! backward preimage narrowing (`narrow_guard`, `narrow_guards`, `guard_to_utvpi`).

use zed_num::{Int, Rat};

use zed_domains::{
    AcyclicLinearSolver, CmpOp, Congruence, FiniteSet, Guard, IntDomain, Interval,
    LinearConstraint, LinearSolution, LinearTerm, PreimageOutcome, RefusalKind, ScalarDomain,
    VarId, guard_to_utvpi, narrow_guard, narrow_guards,
};

#[test]
fn acyclic_linear_solver_triangular_propagation_and_cyclic_refusal() {
    // 1. Triangular equalities + acyclic inequality + unary rational bounds:
    //    2*v0 == 6 => v0 = 3; v1 - 2*v0 == 1 => v1 = 7; v2 + v1 <= 20 => v2 <= 13; -v2 <= -10 => v2 >= 10.
    let mut s = AcyclicLinearSolver::new(3);
    s.add(LinearConstraint::new(
        vec![LinearTerm {
            var: VarId(0),
            coeff: Rat::from_int(Int::from(2)),
        }],
        CmpOp::Eq,
        Rat::from_int(Int::from(6)),
    ))
    .unwrap();
    s.add(LinearConstraint::new(
        vec![
            LinearTerm {
                var: VarId(1),
                coeff: Rat::one(),
            },
            LinearTerm {
                var: VarId(0),
                coeff: Rat::from_int(Int::from(-2)),
            },
        ],
        CmpOp::Eq,
        Rat::one(),
    ))
    .unwrap();
    s.add(LinearConstraint::new(
        vec![
            LinearTerm {
                var: VarId(2),
                coeff: Rat::one(),
            },
            LinearTerm {
                var: VarId(1),
                coeff: Rat::one(),
            },
        ],
        CmpOp::Le,
        Rat::from_int(Int::from(20)),
    ))
    .unwrap();
    s.add(LinearConstraint::new(
        vec![LinearTerm {
            var: VarId(2),
            coeff: Rat::from_int(Int::from(-1)),
        }],
        CmpOp::Le,
        Rat::from_int(Int::from(-10)),
    ))
    .unwrap();
    // Redundant true constant constraint 0 <= 5.
    s.add(LinearConstraint::new(
        vec![],
        CmpOp::Le,
        Rat::from_int(Int::from(5)),
    ))
    .unwrap();
    // Disequality v0 + v1 != 11 (true since 3 + 7 = 10).
    s.add(LinearConstraint::new(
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
        CmpOp::Ne,
        Rat::from_int(Int::from(11)),
    ))
    .unwrap();

    let lsol = s.solve().unwrap();
    assert!(matches!(lsol, LinearSolution::Narrowed { .. }));
    if let LinearSolution::Narrowed { bounds } = lsol {
        assert_eq!(bounds[0], Interval::singleton(Int::from(3)));
        assert_eq!(bounds[1], Interval::singleton(Int::from(7)));
        assert_eq!(bounds[2], Interval::from_i64(10, 13));
    }

    // 2. Non-integer equality 2*x == 5 => Unsat; strict < / > / != unary tightening.
    let mut s_nonint = AcyclicLinearSolver::new(1);
    s_nonint
        .add(LinearConstraint::new(
            vec![LinearTerm {
                var: VarId(0),
                coeff: Rat::from_int(Int::from(2)),
            }],
            CmpOp::Eq,
            Rat::from_int(Int::from(5)),
        ))
        .unwrap();
    assert_eq!(s_nonint.solve(), Ok(LinearSolution::Unsat));

    let mut s_strict = AcyclicLinearSolver::with_bounds(vec![Interval::from_i64(0, 10)]);
    s_strict
        .add(LinearConstraint::new(
            vec![LinearTerm {
                var: VarId(0),
                coeff: Rat::from_int(Int::from(2)),
            }],
            CmpOp::Gt,
            Rat::from_int(Int::from(4)), // x > 2 => x >= 3
        ))
        .unwrap();
    s_strict
        .add(LinearConstraint::new(
            vec![LinearTerm {
                var: VarId(0),
                coeff: Rat::from_int(Int::from(2)),
            }],
            CmpOp::Lt,
            Rat::from_int(Int::from(10)), // x < 5 => x <= 4
        ))
        .unwrap();
    s_strict
        .add(LinearConstraint::new(
            vec![LinearTerm {
                var: VarId(0),
                coeff: Rat::one(),
            }],
            CmpOp::Ne,
            Rat::from_int(Int::from(3)), // trims lo from 3 to 4
        ))
        .unwrap();
    assert_eq!(
        s_strict.solve(),
        Ok(LinearSolution::Narrowed {
            bounds: vec![Interval::singleton(Int::from(4))]
        })
    );

    // 3. Coupled cyclic equalities (x + y == 5, x - y == 1) => CoupledDenseSystem refusal!
    let mut s_cyc = AcyclicLinearSolver::new(2);
    s_cyc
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
            Rat::from_int(Int::from(5)),
        ))
        .unwrap();
    s_cyc
        .add(LinearConstraint::new(
            vec![
                LinearTerm {
                    var: VarId(0),
                    coeff: Rat::one(),
                },
                LinearTerm {
                    var: VarId(1),
                    coeff: Rat::from_int(Int::from(-1)),
                },
            ],
            CmpOp::Eq,
            Rat::one(),
        ))
        .unwrap();
    assert_eq!(
        s_cyc.solve().unwrap_err().kind,
        RefusalKind::CoupledDenseSystem
    );

    // 4. Coupled cyclic inequalities => CoupledDenseSystem refusal!
    let mut s_icyc = AcyclicLinearSolver::new(2);
    s_icyc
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
            CmpOp::Le,
            Rat::from_int(Int::from(10)),
        ))
        .unwrap();
    s_icyc
        .add(LinearConstraint::new(
            vec![
                LinearTerm {
                    var: VarId(0),
                    coeff: Rat::one(),
                },
                LinearTerm {
                    var: VarId(1),
                    coeff: Rat::from_int(Int::from(-1)),
                },
            ],
            CmpOp::Ge,
            Rat::zero(),
        ))
        .unwrap();
    assert_eq!(
        s_icyc.solve().unwrap_err().kind,
        RefusalKind::CoupledDenseSystem
    );

    // 5. Out-of-bounds var & constant-false check.
    assert_eq!(
        s_cyc
            .add(LinearConstraint::new(
                vec![LinearTerm {
                    var: VarId(9),
                    coeff: Rat::one()
                }],
                CmpOp::Eq,
                Rat::zero(),
            ))
            .unwrap_err()
            .kind,
        RefusalKind::VarOutOfBounds
    );
    let mut s_false = AcyclicLinearSolver::new(1);
    s_false
        .add(LinearConstraint::new(vec![], CmpOp::Gt, Rat::zero()))
        .unwrap();
    assert_eq!(s_false.solve(), Ok(LinearSolution::Unsat));
}

#[test]
fn preimage_narrowing_for_all_guard_forms_and_utvpi_bridge() {
    let env = vec![
        ScalarDomain::int_interval(Interval::from_i64(0, 20)),
        ScalarDomain::int_set(FiniteSet::from_elements([
            Int::from(1),
            Int::from(4),
            Int::from(7),
            Int::from(10),
        ])),
    ];
    let guards = vec![
        Guard::ScaleCmpConst {
            coeff: Int::from(2),
            x: VarId(0),
            op: CmpOp::Le,
            rhs: Int::from(15),
        }, // v0 <= 7
        Guard::ModEq {
            x: VarId(0),
            modulus: Int::from(2),
            rem: Int::one(),
        }, // v0 odd -> [1, 7]
        Guard::AddCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Ge,
            rhs: Int::from(12),
        }, // v0 >= 2 -> [3, 7], v1 >= 5 -> {7, 10}
        Guard::VarCmpConst {
            var: VarId(1),
            op: CmpOp::Ne,
            rhs: Int::from(10),
        }, // v1 = {7}
        Guard::SubCmpConst {
            x: VarId(1),
            y: VarId(0),
            op: CmpOp::Le,
            rhs: Int::from(2),
        }, // v0 >= 5 -> [5, 7]
        Guard::VarCmpVar {
            x: VarId(0),
            op: CmpOp::Lt,
            y: VarId(1),
        }, // v0 < 7 -> v0 = 5!
    ];
    let pre = narrow_guards(&env, &guards).unwrap();
    assert!(matches!(pre, PreimageOutcome::Narrowed(_)));
    if let PreimageOutcome::Narrowed(out) = pre {
        assert_eq!(
            out[0],
            ScalarDomain::Int(IntDomain::singleton(Int::from(5)))
        );
        assert_eq!(
            out[1],
            ScalarDomain::Int(IntDomain::singleton(Int::from(7)))
        );
    }

    // Scale edge cases: k == 0, k < 0, non-divisible Eq, divisible Ne, ModEq errors & impossible rem.
    let e1 = vec![ScalarDomain::int_interval(Interval::from_i64(-10, 10))];
    assert_eq!(
        narrow_guard(
            &e1,
            &Guard::ScaleCmpConst {
                coeff: Int::zero(),
                x: VarId(0),
                op: CmpOp::Eq,
                rhs: Int::one()
            }
        ),
        Ok(PreimageOutcome::Empty)
    );
    assert!(matches!(
        narrow_guard(
            &e1,
            &Guard::ScaleCmpConst {
                coeff: Int::zero(),
                x: VarId(0),
                op: CmpOp::Le,
                rhs: Int::zero()
            }
        ),
        Ok(PreimageOutcome::Narrowed(_))
    ));
    assert_eq!(
        narrow_guard(
            &e1,
            &Guard::ScaleCmpConst {
                coeff: Int::from(-2),
                x: VarId(0),
                op: CmpOp::Eq,
                rhs: Int::from(3)
            }
        ),
        Ok(PreimageOutcome::Empty)
    );
    assert_eq!(
        narrow_guard(
            &e1,
            &Guard::ScaleCmpConst {
                coeff: Int::from(-2),
                x: VarId(0),
                op: CmpOp::Gt,
                rhs: Int::from(-5)
            }
        ),
        Ok(PreimageOutcome::Narrowed(vec![ScalarDomain::int_interval(
            Interval::from_i64(-10, 2)
        )]))
    );
    assert_eq!(
        narrow_guard(
            &e1,
            &Guard::ModEq {
                x: VarId(0),
                modulus: Int::zero(),
                rem: Int::zero()
            }
        )
        .unwrap_err()
        .kind,
        RefusalKind::InvalidConstraint
    );
    assert_eq!(
        narrow_guard(
            &e1,
            &Guard::ModEq {
                x: VarId(0),
                modulus: Int::from(3),
                rem: Int::from(3)
            }
        ),
        Ok(PreimageOutcome::Empty)
    );

    // VarCmpVar Eq / Ne / self-comparison.
    let e2 = vec![
        ScalarDomain::int_reduced(
            Interval::from_i64(0, 10),
            Congruence::new(Int::from(2), Int::zero()),
            None,
        ),
        ScalarDomain::int_interval(Interval::from_i64(5, 15)),
    ];
    let eq_res = narrow_guard(
        &e2,
        &Guard::VarCmpVar {
            x: VarId(0),
            op: CmpOp::Eq,
            y: VarId(1),
        },
    )
    .unwrap();
    assert!(matches!(eq_res, PreimageOutcome::Narrowed(_)));
    if let PreimageOutcome::Narrowed(eq_out) = eq_res {
        assert_eq!(eq_out[0], eq_out[1]);
    }
    assert_eq!(
        narrow_guard(
            &e2,
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Lt,
                y: VarId(0)
            }
        ),
        Ok(PreimageOutcome::Empty)
    );
    assert!(matches!(
        narrow_guard(
            &e2,
            &Guard::VarCmpVar {
                x: VarId(0),
                op: CmpOp::Le,
                y: VarId(0)
            }
        ),
        Ok(PreimageOutcome::Narrowed(_))
    ));

    // Assert exact boundary equivalence of guard_to_utvpi across all operators.
    let (x, y, rhs) = (VarId(0), VarId(1), Int::from(5));
    for (op, wants) in [
        (CmpOp::Lt, Some([true, false, false])),
        (CmpOp::Le, Some([true, true, false])),
        (CmpOp::Eq, Some([false, true, false])),
        (CmpOp::Ge, Some([false, true, true])),
        (CmpOp::Gt, Some([false, false, true])),
        (CmpOp::Ne, None),
    ] {
        for (g, pts) in [
            (
                Guard::VarCmpConst {
                    var: x,
                    op,
                    rhs: rhs.clone(),
                },
                [(4, 0), (5, 0), (6, 0)],
            ),
            (
                Guard::AddCmpConst {
                    x,
                    y,
                    op,
                    rhs: rhs.clone(),
                },
                [(2, 2), (2, 3), (3, 3)],
            ),
            (
                Guard::SubCmpConst {
                    x,
                    y,
                    op,
                    rhs: rhs.clone(),
                },
                [(7, 3), (8, 3), (9, 3)],
            ),
            (Guard::VarCmpVar { x, op, y }, [(4, 5), (5, 5), (6, 5)]),
        ] {
            let cs = guard_to_utvpi(&g);
            if let Some(ws) = wants {
                assert!(!cs.is_empty());
                for (pt, w) in pts.into_iter().zip(ws) {
                    assert_eq!(cs.iter().all(|c| eval_utvpi_pt(c, pt)), w, "{g:?} {pt:?}");
                }
            } else {
                assert!(cs.is_empty(), "Ne must be empty: {g:?}");
            }
        }
    }
    let m = Guard::ModEq {
        x,
        modulus: Int::from(2),
        rem: Int::zero(),
    };
    assert!(guard_to_utvpi(&m).is_empty());
}

fn eval_utvpi_pt(c: &zed_domains::UtvpiConstraint, (x, y): (i64, i64)) -> bool {
    let v = |id: VarId| Int::from(if id.0 == 0 { x } else { y });
    use zed_domains::UtvpiConstraint as U;
    match c {
        U::Upper { var, bound } => v(*var) <= *bound,
        U::Lower { var, bound } => v(*var) >= *bound,
        U::Diff { x: a, y: d, bound } => v(*a).sub(&v(*d)) <= *bound,
        U::Sum { x: a, y: d, bound } => v(*a).add(&v(*d)) <= *bound,
        U::NegSum { x: a, y: d, bound } => v(*a).neg().sub(&v(*d)) <= *bound,
    }
}
