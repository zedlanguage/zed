//! Wave 7d regression and coverage tests for `AcyclicLinearSolver`, `DiffGraph`,
//! `UtvpiSolver`, and `injective` (`C3-01`, `A3-12`, `A3-29`, `A3-28`, `C3-17`,
//! `A3-13`, `A3-22`, `C3-16(3)`, `A3-30`).

use zed_num::{Int, Rat};

use zed_domains::{
    AcyclicLinearSolver, CatalogEntry, CmpOp, Congruence, DiffConstraint, DiffGraph, DiffSolution,
    DiffUnsatWitness, FiniteSet, InjectivityOutcome, IntDomain, Interval, KeyDomain, KeyExpr,
    LinearConstraint, LinearSolution, LinearTerm, PieceBranch, RefusalKind, UtvpiConstraint,
    UtvpiSolution, UtvpiSolver, VarId, WitnessVal, check_injective,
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
fn c3_01_and_a3_12_acyclic_linear_soundness_matrix() {
    // 1. Pendant-slack disguise of cyclic core MUST refuse CoupledDenseSystem!
    let mut s_slack = AcyclicLinearSolver::new(4);
    s_slack
        .add(lc(vec![term(0, 1), term(1, 1), term(2, 1)], CmpOp::Eq, 0))
        .unwrap();
    s_slack
        .add(lc(vec![term(0, 1), term(1, -1), term(3, 1)], CmpOp::Eq, 1))
        .unwrap();
    s_slack.add(lc(vec![term(2, 1)], CmpOp::Eq, 0)).unwrap();
    s_slack.add(lc(vec![term(3, 1)], CmpOp::Eq, 0)).unwrap();
    assert_eq!(
        s_slack.solve().unwrap_err().kind,
        RefusalKind::CoupledDenseSystem
    );

    // 2. Non-tree triangular equality component with bipartite 4-cycles alongside an
    //    unrelated inequality component succeeds with exact narrowed bounds (not CoupledDenseSystem).
    let mut s_split = AcyclicLinearSolver::with_bounds(vec![
        Interval::top(),
        Interval::top(),
        Interval::top(),
        Interval::top(),
        Interval::from_i64(0, 20),
        Interval::from_i64(2, 20),
    ]);
    s_split.add(lc(vec![term(0, 1)], CmpOp::Eq, 1)).unwrap();
    // Raw bipartite graph has 4-cycles: (r1-v0-r2-v1-r1) and (r2-v1-r3-v2-r2).
    s_split
        .add(lc(vec![term(0, 1), term(1, 1)], CmpOp::Eq, 3))
        .unwrap();
    s_split
        .add(lc(vec![term(0, 1), term(1, 1), term(2, 1)], CmpOp::Eq, 6))
        .unwrap();
    s_split
        .add(lc(vec![term(1, 1), term(2, 1), term(3, 1)], CmpOp::Eq, 9))
        .unwrap();
    s_split
        .add(lc(vec![term(4, 1), term(5, 1)], CmpOp::Le, 10))
        .unwrap();
    assert_eq!(
        s_split.solve(),
        Ok(LinearSolution::Narrowed {
            bounds: vec![
                Interval::singleton(Int::from(1)),
                Interval::singleton(Int::from(2)),
                Interval::singleton(Int::from(3)),
                Interval::singleton(Int::from(4)),
                Interval::from_i64(0, 8),
                Interval::from_i64(2, 10),
            ]
        })
    );

    // 2b. Contradictory non-tree triangular equality 4-cycle alongside an unrelated inequality -> Unsat.
    let mut s_split_unsat = AcyclicLinearSolver::new(5);
    s_split_unsat
        .add(lc(vec![term(0, 1)], CmpOp::Eq, 1))
        .unwrap();
    s_split_unsat
        .add(lc(vec![term(0, 1), term(1, 1)], CmpOp::Eq, 3))
        .unwrap();
    s_split_unsat
        .add(lc(vec![term(0, 1), term(1, 1), term(2, 1)], CmpOp::Eq, 6))
        .unwrap();
    s_split_unsat
        .add(lc(vec![term(0, 1), term(1, 2), term(2, 1)], CmpOp::Eq, 9))
        .unwrap();
    s_split_unsat
        .add(lc(vec![term(3, 1), term(4, 1)], CmpOp::Le, 10))
        .unwrap();
    assert_eq!(s_split_unsat.solve(), Ok(LinearSolution::Unsat));

    // 3. Row-level GCD contradiction (2x + 2y == 1 and rational 2/3 x + 2/3 y == 1/3) -> Unsat!
    let mut s_gcd = AcyclicLinearSolver::new(2);
    s_gcd
        .add(lc(vec![term(0, 2), term(1, 2)], CmpOp::Eq, 1))
        .unwrap();
    assert_eq!(s_gcd.solve(), Ok(LinearSolution::Unsat));

    let mut s_rat_gcd = AcyclicLinearSolver::new(2);
    s_rat_gcd
        .add(LinearConstraint::new(
            vec![
                LinearTerm {
                    var: VarId(0),
                    coeff: Rat::new(Int::from(2), Int::from(3)).unwrap(),
                },
                LinearTerm {
                    var: VarId(1),
                    coeff: Rat::new(Int::from(2), Int::from(3)).unwrap(),
                },
            ],
            CmpOp::Eq,
            Rat::new(Int::one(), Int::from(3)).unwrap(),
        ))
        .unwrap();
    assert_eq!(s_rat_gcd.solve(), Ok(LinearSolution::Unsat));

    // 4. Cross-row tree parity contradiction: 2*v0 - v1 == 0 ∧ 2*v2 - v1 == 1 -> Unsat!
    let mut s_tree_par = AcyclicLinearSolver::new(3);
    s_tree_par
        .add(lc(vec![term(0, 2), term(1, -1)], CmpOp::Eq, 0))
        .unwrap();
    s_tree_par
        .add(lc(vec![term(2, 2), term(1, -1)], CmpOp::Eq, 1))
        .unwrap();
    assert_eq!(s_tree_par.solve(), Ok(LinearSolution::Unsat));

    // 5. Congruence tightening on bounded tree: 2*v0 - v1 == 0 with v1 in [1, 3] => v1=2, v0=1!
    let mut s_cong_tight =
        AcyclicLinearSolver::with_bounds(vec![Interval::top(), Interval::from_i64(1, 3)]);
    s_cong_tight
        .add(lc(vec![term(0, 2), term(1, -1)], CmpOp::Eq, 0))
        .unwrap();
    assert_eq!(
        s_cong_tight.solve(),
        Ok(LinearSolution::Narrowed {
            bounds: vec![
                Interval::singleton(Int::one()),
                Interval::singleton(Int::from(2)),
            ]
        })
    );

    // 6. Multi-term congruence conflict: 4x + 6y + 9z == 11 with x,y,z in [0, 1] -> Unsat!
    let mut s_mod_box = AcyclicLinearSolver::with_bounds(vec![Interval::from_i64(0, 1); 3]);
    s_mod_box
        .add(lc(vec![term(0, 4), term(1, 6), term(2, 9)], CmpOp::Eq, 11))
        .unwrap();
    assert_eq!(s_mod_box.solve(), Ok(LinearSolution::Unsat));

    // 7. A3-12: Unary disequality order independence (`x != 0` followed by `x == 0` -> Unsat).
    let mut s_ne_first = AcyclicLinearSolver::new(1);
    s_ne_first.add(lc(vec![term(0, 1)], CmpOp::Ne, 0)).unwrap();
    s_ne_first.add(lc(vec![term(0, 1)], CmpOp::Eq, 0)).unwrap();
    assert_eq!(s_ne_first.solve(), Ok(LinearSolution::Unsat));

    let mut s_ne_trim = AcyclicLinearSolver::new(1);
    s_ne_trim.add(lc(vec![term(0, 1)], CmpOp::Ne, 0)).unwrap();
    s_ne_trim.add(lc(vec![term(0, 1)], CmpOp::Ge, 0)).unwrap();
    assert_eq!(
        s_ne_trim.solve(),
        Ok(LinearSolution::Narrowed {
            bounds: vec![Interval::at_least(Int::one())]
        })
    );

    // 8. A3-29: Wide equation x_0 + ... + x_63 == 1 with x_i in [0, 5] -> all x_i in [0, 1].
    let mut s_wide = AcyclicLinearSolver::with_bounds(vec![Interval::from_i64(0, 5); 64]);
    let wide_terms = (0..64).map(|i| term(i, 1)).collect();
    s_wide.add(lc(wide_terms, CmpOp::Eq, 1)).unwrap();
    assert_eq!(
        s_wide.solve(),
        Ok(LinearSolution::Narrowed {
            bounds: vec![Interval::from_i64(0, 1); 64]
        })
    );
}

#[test]
fn a3_28_and_c3_17_diff_bfct_and_utvpi_condensation_edges() {
    // 1. DiffGraph: G_{<=0} zero-weight sub-SCC merging inside a satisfiable mixed SCC.
    let mut g_zero_scc = DiffGraph::new(4);
    g_zero_scc
        .add(DiffConstraint::diff(VarId(1), VarId(0), Int::zero()))
        .unwrap();
    g_zero_scc
        .add(DiffConstraint::diff(VarId(0), VarId(1), Int::zero()))
        .unwrap();
    g_zero_scc
        .add(DiffConstraint::diff(VarId(2), VarId(1), Int::from(-1)))
        .unwrap();
    g_zero_scc
        .add(DiffConstraint::diff(VarId(3), VarId(2), Int::zero()))
        .unwrap();
    g_zero_scc
        .add(DiffConstraint::diff(VarId(0), VarId(3), Int::from(2)))
        .unwrap();
    g_zero_scc
        .add(DiffConstraint::diff(VarId(2), VarId(0), Int::from(-1)))
        .unwrap();
    assert!(matches!(g_zero_scc.solve(), Ok(DiffSolution::Sat { .. })));

    // 2. DiffGraph: BFCT subtree disassembly of depth >= 3 & exact cycle extraction.
    let mut g_deep = DiffGraph::new(6);
    // Positive-weighted edges forcing BFCT Phase 2 (no negative edge in any G_{<=0} SCC).
    for (from, to, w) in [
        (0, 1, 1),
        (1, 2, -2),
        (2, 3, 1),
        (3, 4, -2),
        (4, 5, 1),
        (5, 0, -2),
        (0, 3, 5),
        (3, 0, 5),
    ] {
        g_deep
            .add(DiffConstraint::diff(VarId(to), VarId(from), Int::from(w)))
            .unwrap();
    }
    let sol_deep = g_deep.solve().unwrap();
    assert!(
        matches!(
            sol_deep,
            DiffSolution::Unsat(DiffUnsatWitness::NegativeCycle {
                ref cycle,
                ref total_weight,
            }) if cycle.len() == 6 && *total_weight == Int::from(-3)
        ),
        "expected 6-node NegativeCycle, got {sol_deep:?}"
    );

    // 3. DiffGraph: satisfiable BFCT Phase 2 (mixed +1/-1 alternating with +2 return).
    let mut g_bfct_sat = DiffGraph::new(5);
    for (from, to, w) in [
        (0, 1, 1),
        (1, 2, -2),
        (2, 3, 1),
        (3, 4, -2),
        (4, 0, 4),
        (0, 2, 1),
        (2, 4, 1),
    ] {
        g_bfct_sat
            .add(DiffConstraint::diff(VarId(to), VarId(from), Int::from(w)))
            .unwrap();
    }
    assert!(matches!(g_bfct_sat.solve(), Ok(DiffSolution::Sat { .. })));

    // 4. UTVPI: zero-cost ring + single-chain mixed Sum+NegSum + same-0-rw-SCC cu == cv!
    let mut u_mix = UtvpiSolver::new(6);
    // Component A (vars 0..3): zero-cost ring with x_i + x_j <= 2 => all <= 1.
    u_mix
        .add(UtvpiConstraint::diff(VarId(0), VarId(1), Int::zero()))
        .unwrap();
    u_mix
        .add(UtvpiConstraint::diff(VarId(1), VarId(2), Int::zero()))
        .unwrap();
    u_mix
        .add(UtvpiConstraint::diff(VarId(2), VarId(0), Int::zero()))
        .unwrap();
    u_mix
        .add(UtvpiConstraint::sum(VarId(0), VarId(1), Int::from(2)))
        .unwrap();
    // Also add -x_0 - x_1 <= -2 forcing x_0 == x_1 == x_2 == 1 (triggers cu == cv!).
    u_mix
        .add(UtvpiConstraint::neg_sum(VarId(0), VarId(1), Int::from(-2)))
        .unwrap();
    // Component B (vars 3..6): chain with both Sum and NegSum tightening both ends!
    u_mix
        .add(UtvpiConstraint::diff(VarId(3), VarId(4), Int::one()))
        .unwrap();
    u_mix
        .add(UtvpiConstraint::diff(VarId(4), VarId(5), Int::one()))
        .unwrap();
    u_mix
        .add(UtvpiConstraint::sum(VarId(3), VarId(4), Int::from(5)))
        .unwrap();
    u_mix
        .add(UtvpiConstraint::neg_sum(VarId(4), VarId(5), Int::from(5)))
        .unwrap();
    let u_sol = u_mix.solve().unwrap();
    assert!(
        matches!(u_sol, UtvpiSolution::Sat { .. }),
        "expected Sat for mixed UTVPI components, got {u_sol:?}"
    );
    if let UtvpiSolution::Sat { bounds, model } = u_sol {
        assert_eq!(bounds[0], Interval::singleton(Int::one()));
        assert_eq!(bounds[1], Interval::singleton(Int::one()));
        assert_eq!(bounds[2], Interval::singleton(Int::one()));
        assert_eq!(model[0], Int::one());
        assert_eq!(bounds[3], Interval::at_most(Int::from(3)));
        assert_eq!(bounds[5], Interval::at_least(Int::from(-3)));
    }
}

#[test]
fn a3_13_a3_22_c3_16_3_and_a3_30_injective_fixes() {
    // A3-13: zero-coverage piecewise branch MUST refuse (never Proven(branch_count = 0))!
    let zero_cov = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![PieceBranch {
            domain: Interval::from_i64(2, 3),
            expr: KeyExpr::Coord(0),
        }],
    };
    let dom_01 = KeyDomain::Int(
        IntDomain::reduce(Interval::from_i64(0, 1), Congruence::top(), None).unwrap(),
    );
    assert!(matches!(
        check_injective(&zero_cov, &[dom_01]),
        InjectivityOutcome::Refused(_)
    ));

    // A3-13: partial coverage with interior gap [0, 3] U [5, 10] on [0, 10] MUST refuse!
    let gap_pw = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 3),
                expr: KeyExpr::Coord(0),
            },
            PieceBranch {
                domain: Interval::from_i64(5, 10),
                expr: KeyExpr::Coord(0),
            },
        ],
    };
    let dom_010 = KeyDomain::Int(
        IntDomain::reduce(Interval::from_i64(0, 10), Congruence::top(), None).unwrap(),
    );
    assert!(matches!(
        check_injective(&gap_pw, &[dom_010]),
        InjectivityOutcome::Refused(_)
    ));

    // A3-13: congruence-aligned branches [0, 4] U [6, 10] cover ALL of [0, 10] ∩ 2Z -> Proven!
    let even_dom = KeyDomain::Int(
        IntDomain::reduce(
            Interval::from_i64(0, 10),
            Congruence::new(Int::from(2), Int::zero()),
            None,
        )
        .unwrap(),
    );
    let even_pw = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 4),
                expr: KeyExpr::Coord(0),
            },
            PieceBranch {
                domain: Interval::from_i64(6, 10),
                expr: KeyExpr::Coord(0),
            },
        ],
    };
    assert!(matches!(
        check_injective(&even_pw, &[even_dom]),
        InjectivityOutcome::Proven(_)
    ));

    // A3-13: finite set coverage (complete -> Proven; missing one element -> Refused).
    let fs_dom = KeyDomain::Int(
        IntDomain::reduce(
            Interval::top(),
            Congruence::top(),
            Some(FiniteSet::from_elements([
                Int::zero(),
                Int::from(5),
                Int::from(10),
            ])),
        )
        .unwrap(),
    );
    let fs_complete = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 5),
                expr: KeyExpr::Coord(0),
            },
            PieceBranch {
                domain: Interval::from_i64(9, 10),
                expr: KeyExpr::Coord(0),
            },
        ],
    };
    assert!(matches!(
        check_injective(&fs_complete, std::slice::from_ref(&fs_dom)),
        InjectivityOutcome::Proven(_)
    ));
    let fs_missing = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![PieceBranch {
            domain: Interval::from_i64(0, 5),
            expr: KeyExpr::Coord(0),
        }],
    };
    assert!(matches!(
        check_injective(&fs_missing, &[fs_dom]),
        InjectivityOutcome::Refused(_)
    ));

    // A3-22: (x, y) -> x div -2 evaluates Euclidean quotient (`1 div_euclid -2 == 0`, `-1 div_euclid -2 == 1`).
    let div_neg2 = KeyExpr::Div {
        inner: Box::new(KeyExpr::Coord(0)),
        divisor: Int::from(-2),
    };
    let dom_pos = [
        KeyDomain::Int(IntDomain::singleton(Int::one())),
        KeyDomain::Int(
            IntDomain::reduce(Interval::from_i64(0, 1), Congruence::top(), None).unwrap(),
        ),
    ];
    let out_pos = check_injective(&div_neg2, &dom_pos);
    assert!(
        matches!(
            out_pos,
            InjectivityOutcome::Collision(ref col)
                if col.shared_output == WitnessVal::Int(Int::zero())
        ),
        "expected Collision with Euclidean quotient 0, got {out_pos:?}"
    );
    let dom_neg = [
        KeyDomain::Int(IntDomain::singleton(Int::from(-1))),
        KeyDomain::Int(
            IntDomain::reduce(Interval::from_i64(0, 1), Congruence::top(), None).unwrap(),
        ),
    ];
    let out_neg = check_injective(&div_neg2, &dom_neg);
    assert!(
        matches!(
            out_neg,
            InjectivityOutcome::Collision(ref col)
                if col.shared_output == WitnessVal::Int(Int::one())
        ),
        "expected Collision with Euclidean quotient 1, got {out_neg:?}"
    );

    // C3-16(3): singleton Coord in affine tuple stays FullColumnRankAffine (not non-linear residue).
    let affine_with_sing = KeyExpr::Tuple(vec![
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::from(-1))],
            offset: Int::zero(),
        },
        KeyExpr::Coord(2),
    ]);
    let dom_aff = [
        KeyDomain::Int(IntDomain::top()),
        KeyDomain::Int(IntDomain::top()),
        KeyDomain::Int(IntDomain::singleton(Int::from(42))),
    ];
    let out_aff = check_injective(&affine_with_sing, &dom_aff);
    assert!(
        matches!(
            out_aff,
            InjectivityOutcome::Proven(ref w) if w.entry == CatalogEntry::FullColumnRankAffine
        ),
        "expected Proven(FullColumnRankAffine), got {out_aff:?}"
    );

    // A3-30: duplicate non-injective Div/Mod inner is skipped cleanly on second occurrence.
    let dup_noninj = KeyExpr::Tuple(vec![
        KeyExpr::Div {
            inner: Box::new(KeyExpr::ConstInt(Int::from(4))),
            divisor: Int::from(2),
        },
        KeyExpr::Div {
            inner: Box::new(KeyExpr::ConstInt(Int::from(4))),
            divisor: Int::from(2),
        },
        KeyExpr::Mod {
            inner: Box::new(KeyExpr::ConstInt(Int::from(4))),
            modulus: Int::from(2),
        },
        KeyExpr::Div {
            inner: Box::new(KeyExpr::Coord(0)),
            divisor: Int::from(2),
        },
        KeyExpr::Mod {
            inner: Box::new(KeyExpr::Coord(0)),
            modulus: Int::from(2),
        },
    ]);
    assert!(matches!(
        check_injective(&dup_noninj, &[KeyDomain::Int(IntDomain::top())]),
        InjectivityOutcome::Proven(w) if w.entry == CatalogEntry::WideningResidue
    ));
}
