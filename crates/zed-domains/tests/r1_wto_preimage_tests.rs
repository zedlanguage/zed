//! Comprehensive unit tests for `R1-02a/wto-solver` (`WtoConfig` landmarks,
//! widening delay, narrowing toggle, `WtoCtxLattice`, nested SCCs) and
//! `R1-02b/preimage` (`UtvpiSolver` + `AcyclicLinearSolver` relational narrowing,
//! `Guard::Linear`, `guard_to_linear`, boundary/overflow/unsat/refusal cases).

#![forbid(unsafe_code)]

use zed_domains::{
    Bound, CmpOp, FiniteSet, FloatInterval64, Guard, IntDomain, Interval, LinearConstraint,
    LinearTerm, PreimageOutcome, RefusalKind, ScalarDomain, VarId, WtoConfig, WtoCtxLattice,
    guard_to_linear, guard_to_utvpi, narrow_guard, narrow_guards, solve_precomputed_wto_with_ctx,
    solve_wto, solve_wto_all_with_ctx, solve_wto_with_ctx,
};
use zed_ds::{DiGraphBuilder, NodeId, bourdoncle_wto_all};
use zed_num::{CanonF64, Int, Rat};

#[test]
fn wto_config_landmarks_and_widen_delay_drive_step_ascend_head() {
    // 0 (i=0) -> 1 (head) -> 2 (if i < 10 then i+1) -> 1, 1 -> 3 (exit: i >= 10)
    let mut b = DiGraphBuilder::with_nodes(4);
    b.add_edge(NodeId(0), NodeId(1));
    b.add_edge(NodeId(1), NodeId(2));
    b.add_edge(NodeId(2), NodeId(1));
    b.add_edge(NodeId(1), NodeId(3));
    let g = b.build();

    let cfg = WtoConfig::new()
        .with_landmarks(vec![
            Int::from(50),
            Int::from(10),
            Int::from(10),
            Int::zero(),
        ])
        .with_widen_delay(2)
        .with_narrowing(false);
    assert_eq!(
        cfg.landmarks(),
        &[Int::zero(), Int::from(10), Int::from(50)]
    );
    assert_eq!(cfg.widen_delay(), 2);
    assert!(!cfg.narrowing());

    // With narrowing DISABLED, snapping to landmark 10 in Phase 1 STILL recovers exact [0, 10]!
    let rep = solve_wto(
        &g,
        NodeId(0),
        cfg,
        |node, preds, states: &[Interval]| match node.0 {
            0 => Interval::singleton(Int::zero()),
            1 => {
                let mut acc = Interval::empty();
                for &p in preds {
                    acc = acc.join(&states[p.index()]);
                }
                acc
            }
            2 => states[1]
                .meet(&Interval::at_most(Int::from(9)))
                .add(&Interval::singleton(Int::one())),
            3 => states[1].meet(&Interval::at_least(Int::from(10))),
            _ => Interval::empty(),
        },
    )
    .unwrap();

    assert_eq!(rep.states[1], Interval::from_i64(0, 10));
    assert_eq!(rep.states[2], Interval::from_i64(1, 10));
    assert_eq!(rep.states[3], Interval::singleton(Int::from(10)));
    assert_eq!(rep.widenings, 1);
    assert_eq!(rep.narrowings, 0);

    // Without landmarks and narrowing disabled, widening jumps straight to [0, +inf].
    let no_lm = WtoConfig::new().with_narrowing(false);
    let rep_inf = solve_wto(
        &g,
        NodeId(0),
        no_lm,
        |node, preds, states: &[Interval]| match node.0 {
            0 => Interval::singleton(Int::zero()),
            1 => preds
                .iter()
                .fold(Interval::empty(), |acc, &p| acc.join(&states[p.index()])),
            2 => states[1]
                .meet(&Interval::at_most(Int::from(9)))
                .add(&Interval::singleton(Int::one())),
            3 => states[1].meet(&Interval::at_least(Int::from(10))),
            _ => Interval::empty(),
        },
    )
    .unwrap();
    assert_eq!(rep_inf.states[1], Interval::at_least(Int::zero()));
    assert_eq!(rep_inf.narrowings, 0);
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct CtxIv(Interval);

#[derive(Default)]
struct CtxRecorder {
    updates: Vec<(u32, Interval)>,
    widen_rounds: Vec<usize>,
}

impl WtoCtxLattice<CtxRecorder> for CtxIv {
    fn bottom(_ctx: &mut CtxRecorder) -> Self {
        Self(Interval::empty())
    }

    fn is_leq(&self, other: &Self, _ctx: &mut CtxRecorder) -> bool {
        self.0.is_subset_of(&other.0)
    }

    fn join(&self, other: &Self, _ctx: &mut CtxRecorder) -> Self {
        Self(self.0.join(&other.0))
    }

    fn widen_with(
        &self,
        next: &Self,
        landmarks: &[Int],
        widen_round: usize,
        ctx: &mut CtxRecorder,
    ) -> Self {
        ctx.widen_rounds.push(widen_round);
        Self(self.0.widen_with(&next.0, landmarks))
    }

    fn narrow(&self, next: &Self, _ctx: &mut CtxRecorder) -> Self {
        Self(self.0.narrow(&next.0))
    }

    fn on_update(node: NodeId, val: &Self, ctx: &mut CtxRecorder) {
        ctx.updates.push((node.0, val.0.clone()));
    }
}

#[test]
fn wto_ctx_lattice_nested_sccs_and_precomputed_wto() {
    // Nested loop: 0 -> 1 (outer head) -> 2 (inner head) -> 3 (inner body) -> 2, 2 -> 4 -> 1
    let mut b = DiGraphBuilder::with_nodes(5);
    b.add_edge(NodeId(0), NodeId(1));
    b.add_edge(NodeId(1), NodeId(2));
    b.add_edge(NodeId(2), NodeId(3));
    b.add_edge(NodeId(3), NodeId(2));
    b.add_edge(NodeId(2), NodeId(4));
    b.add_edge(NodeId(4), NodeId(1));
    let g = b.build();

    let cfg = WtoConfig::new()
        .with_landmarks(vec![Int::from(5), Int::from(10)])
        .with_widen_delay(1);

    let mut ctx = CtxRecorder::default();
    let rep = solve_wto_with_ctx::<CtxIv, _, _>(
        &g,
        NodeId(0),
        &mut ctx,
        &cfg,
        |node, preds, states, _| match node.0 {
            0 => CtxIv(Interval::singleton(Int::zero())),
            1 | 2 => CtxIv(
                preds
                    .iter()
                    .fold(Interval::empty(), |a, &p| a.join(&states[p.index()].0)),
            ),
            3 => CtxIv(
                states[2]
                    .0
                    .meet(&Interval::at_most(Int::from(4)))
                    .add(&Interval::singleton(Int::one())),
            ),
            4 => CtxIv(
                states[2]
                    .0
                    .meet(&Interval::at_most(Int::from(9)))
                    .add(&Interval::singleton(Int::one())),
            ),
            _ => CtxIv(Interval::empty()),
        },
    )
    .unwrap();
    assert_eq!(rep.states[1].0, Interval::from_i64(0, 10));
    assert_eq!(rep.states[2].0, Interval::from_i64(0, 10));
    assert!(!ctx.updates.is_empty());
    assert!(!ctx.widen_rounds.is_empty());

    // Also exercise solve_wto_all_with_ctx & solve_precomputed_wto_with_ctx + bad entry error.
    assert!(
        solve_wto_with_ctx::<CtxIv, _, _>(&g, NodeId(99), &mut ctx, &cfg, |_, _, _, _| {
            CtxIv(Interval::empty())
        })
        .is_err()
    );
    let mut ctx_all = CtxRecorder::default();
    let all_rep = solve_wto_all_with_ctx::<CtxIv, _, _>(&g, &mut ctx_all, &cfg, |n, _, _, _| {
        CtxIv(Interval::singleton(Int::from(i64::from(n.0))))
    });
    assert_eq!(all_rep.states[4].0, Interval::singleton(Int::from(4)));

    let wto = bourdoncle_wto_all(&g);
    let mut ctx_pre = CtxRecorder::default();
    let pre_rep = solve_precomputed_wto_with_ctx::<CtxIv, _, _>(
        &g,
        &wto,
        &mut ctx_pre,
        &cfg,
        |n, _, _, _| CtxIv(Interval::singleton(Int::from(i64::from(n.0)))),
    );
    assert_eq!(pre_rep.states, all_rep.states);
}

#[test]
fn preimage_utvpi_relational_cycles_diagonal_tightening_and_2sat() {
    // 1. Strict cycle x < y < z < x is UNSAT (missed by pairwise box projection alone!).
    let env3 = vec![ScalarDomain::int_interval(Interval::from_i64(0, 10)); 3];
    let cycle = [
        Guard::VarCmpVar {
            x: VarId(0),
            op: CmpOp::Lt,
            y: VarId(1),
        },
        Guard::VarCmpVar {
            x: VarId(1),
            op: CmpOp::Lt,
            y: VarId(2),
        },
        Guard::VarCmpVar {
            x: VarId(2),
            op: CmpOp::Lt,
            y: VarId(0),
        },
    ];
    assert_eq!(narrow_guards(&env3, &cycle), Ok(PreimageOutcome::Empty));

    // 2. Derived integer diagonal tightening: x + y <= 5 && x <= y => 2x <= 5 => x <= 2!
    let env2 = vec![ScalarDomain::int_interval(Interval::from_i64(0, 10)); 2];
    let diag = [
        Guard::AddCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Le,
            rhs: Int::from(5),
        },
        Guard::VarCmpVar {
            x: VarId(0),
            op: CmpOp::Le,
            y: VarId(1),
        },
    ];
    let res_diag = narrow_guards(&env2, &diag).unwrap();
    assert!(matches!(res_diag, PreimageOutcome::Narrowed(_)));
    if let PreimageOutcome::Narrowed(out) = res_diag {
        assert_eq!(out[0], ScalarDomain::int_interval(Interval::from_i64(0, 2)));
        assert_eq!(out[1], ScalarDomain::int_interval(Interval::from_i64(0, 5)));
    }

    // 3. Half-integral 2-SAT integer UNSAT: x + y == 1 && x == y => 2x == 1 => Empty!
    let odd_eq = [
        Guard::AddCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Eq,
            rhs: Int::one(),
        },
        Guard::VarCmpVar {
            x: VarId(0),
            op: CmpOp::Eq,
            y: VarId(1),
        },
    ];
    assert_eq!(narrow_guards(&env2, &odd_eq), Ok(PreimageOutcome::Empty));

    // 4. Reverse-ordered chain propagates globally regardless of guard ordering.
    let rev_chain = [
        Guard::SubCmpConst {
            x: VarId(1),
            y: VarId(2),
            op: CmpOp::Eq,
            rhs: Int::from(3),
        },
        Guard::AddCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Eq,
            rhs: Int::from(10),
        },
        Guard::VarCmpConst {
            var: VarId(0),
            op: CmpOp::Eq,
            rhs: Int::from(3),
        },
    ];
    let res_rev = narrow_guards(&env3, &rev_chain).unwrap();
    assert!(matches!(res_rev, PreimageOutcome::Narrowed(_)));
    if let PreimageOutcome::Narrowed(rev_out) = res_rev {
        assert_eq!(
            rev_out[0],
            ScalarDomain::Int(IntDomain::singleton(Int::from(3)))
        );
        assert_eq!(
            rev_out[1],
            ScalarDomain::Int(IntDomain::singleton(Int::from(7)))
        );
        assert_eq!(
            rev_out[2],
            ScalarDomain::Int(IntDomain::singleton(Int::from(4)))
        );
    }

    // 4b. Inconsistent equality cycle & bidirectional interval tree propagate cleanly.
    let bad_eq_cycle = [
        Guard::SubCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Eq,
            rhs: Int::from(2),
        },
        Guard::SubCmpConst {
            x: VarId(1),
            y: VarId(2),
            op: CmpOp::Eq,
            rhs: Int::from(3),
        },
        Guard::SubCmpConst {
            x: VarId(0),
            y: VarId(2),
            op: CmpOp::Eq,
            rhs: Int::from(4),
        },
    ];
    assert_eq!(
        narrow_guards(&env3, &bad_eq_cycle),
        Ok(PreimageOutcome::Empty)
    );
    let bidir_tree = [
        Guard::AddCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Ge,
            rhs: Int::from(9),
        },
        Guard::AddCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Le,
            rhs: Int::from(10),
        },
        Guard::SubCmpConst {
            x: VarId(1),
            y: VarId(2),
            op: CmpOp::Ge,
            rhs: Int::from(2),
        },
        Guard::SubCmpConst {
            x: VarId(1),
            y: VarId(2),
            op: CmpOp::Le,
            rhs: Int::from(3),
        },
        Guard::VarCmpConst {
            var: VarId(0),
            op: CmpOp::Eq,
            rhs: Int::from(3),
        },
    ];
    let res_tree = narrow_guards(&env3, &bidir_tree).unwrap();
    assert!(matches!(res_tree, PreimageOutcome::Narrowed(_)));
    if let PreimageOutcome::Narrowed(tree_out) = res_tree {
        assert_eq!(
            tree_out[1],
            ScalarDomain::int_interval(Interval::from_i64(6, 7))
        );
        assert_eq!(
            tree_out[2],
            ScalarDomain::int_interval(Interval::from_i64(3, 5))
        );
    }

    // 5. Post-relational disequality & congruence re-validation catches contradictions.
    let ne_conflict = [
        Guard::VarCmpVar {
            x: VarId(0),
            op: CmpOp::Ne,
            y: VarId(1),
        },
        Guard::AddCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Eq,
            rhs: Int::from(10),
        },
        Guard::SubCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Eq,
            rhs: Int::zero(),
        },
    ];
    assert_eq!(
        narrow_guards(&env2, &ne_conflict),
        Ok(PreimageOutcome::Empty)
    );

    let cong_conflict = [
        Guard::ModEq {
            x: VarId(0),
            modulus: Int::from(2),
            rem: Int::zero(),
        },
        Guard::AddCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Eq,
            rhs: Int::from(10),
        },
        Guard::SubCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Eq,
            rhs: Int::zero(),
        },
    ];
    assert_eq!(
        narrow_guards(&env2, &cong_conflict),
        Ok(PreimageOutcome::Empty)
    );
}

#[test]
fn preimage_acyclic_linear_mixed_utvpi_refusals_and_conversions() {
    let term = |v: u32, c: i64| LinearTerm {
        var: VarId(v),
        coeff: Rat::from_int(Int::from(c)),
    };

    // 1. Mixed AcyclicLinear + UTVPI alternating tightening:
    //    2*x + 3*y == 13, y + z == 7, x == 2 => y == 3, z == 4!
    let env3 = vec![ScalarDomain::int_interval(Interval::from_i64(0, 20)); 3];
    let mixed = [
        Guard::Linear(LinearConstraint::new(
            vec![term(0, 2), term(1, 3)],
            CmpOp::Eq,
            Rat::from_int(Int::from(13)),
        )),
        Guard::AddCmpConst {
            x: VarId(1),
            y: VarId(2),
            op: CmpOp::Eq,
            rhs: Int::from(7),
        },
        Guard::VarCmpConst {
            var: VarId(0),
            op: CmpOp::Eq,
            rhs: Int::from(2),
        },
    ];
    let res_mixed = narrow_guards(&env3, &mixed).unwrap();
    assert!(matches!(res_mixed, PreimageOutcome::Narrowed(_)));
    if let PreimageOutcome::Narrowed(out) = res_mixed {
        assert_eq!(
            out[0],
            ScalarDomain::Int(IntDomain::singleton(Int::from(2)))
        );
        assert_eq!(
            out[1],
            ScalarDomain::Int(IntDomain::singleton(Int::from(3)))
        );
        assert_eq!(
            out[2],
            ScalarDomain::Int(IntDomain::singleton(Int::from(4)))
        );
    }

    // 2. Three-variable acyclic linear constraint narrows remaining variable from Top.
    let g3 = Guard::Linear(LinearConstraint::new(
        vec![term(0, 1), term(1, 2), term(2, 1)],
        CmpOp::Eq,
        Rat::from_int(Int::from(15)),
    ));
    let env_top = vec![
        ScalarDomain::Int(IntDomain::singleton(Int::from(3))),
        ScalarDomain::Int(IntDomain::singleton(Int::from(4))),
        ScalarDomain::Top,
    ];
    let res3 = narrow_guard(&env_top, &g3).unwrap();
    assert!(matches!(res3, PreimageOutcome::Narrowed(_)));
    if let PreimageOutcome::Narrowed(out3) = res3 {
        assert_eq!(
            out3[2],
            ScalarDomain::Int(IntDomain::singleton(Int::from(4)))
        );
    }

    // 3. GCD integer infeasibility 2*x + 2*y == 5 => Empty.
    let gcd_unsat = Guard::Linear(LinearConstraint::new(
        vec![term(0, 2), term(1, 2)],
        CmpOp::Eq,
        Rat::from_int(Int::from(5)),
    ));
    assert_eq!(narrow_guard(&env3, &gcd_unsat), Ok(PreimageOutcome::Empty));

    // 4. Coupled dense non-UTVPI cyclic linear system fails closed with CoupledDenseSystem!
    let coupled = [
        Guard::Linear(LinearConstraint::new(
            vec![term(0, 2), term(1, 1)],
            CmpOp::Eq,
            Rat::from_int(Int::from(5)),
        )),
        Guard::Linear(LinearConstraint::new(
            vec![term(0, 1), term(1, 2)],
            CmpOp::Eq,
            Rat::from_int(Int::from(4)),
        )),
    ];
    assert_eq!(
        narrow_guards(&env3, &coupled).unwrap_err().kind,
        RefusalKind::CoupledDenseSystem
    );

    // 5. Validation errors: out-of-bounds var and zero-coeff LinearTerm.
    let oob = Guard::Linear(LinearConstraint::new(
        vec![term(99, 1)],
        CmpOp::Le,
        Rat::zero(),
    ));
    assert_eq!(
        narrow_guard(&env3, &oob).unwrap_err().kind,
        RefusalKind::VarOutOfBounds
    );
    let zero_c = Guard::Linear(LinearConstraint {
        terms: vec![LinearTerm {
            var: VarId(0),
            coeff: Rat::zero(),
        }],
        op: CmpOp::Le,
        rhs: Rat::zero(),
    });
    assert_eq!(
        narrow_guard(&env3, &zero_c).unwrap_err().kind,
        RefusalKind::InvalidConstraint
    );

    // 6. Unit Guard::Linear translates to UTVPI and guard_to_linear covers all Guard variants.
    for lc in [
        LinearConstraint::new(vec![term(0, 1)], CmpOp::Le, Rat::from_int(Int::from(5))),
        LinearConstraint::new(vec![term(0, -1)], CmpOp::Le, Rat::from_int(Int::from(-2))),
        LinearConstraint::new(
            vec![term(0, 1), term(1, 1)],
            CmpOp::Le,
            Rat::from_int(Int::from(5)),
        ),
        LinearConstraint::new(
            vec![term(0, -1), term(1, -1)],
            CmpOp::Le,
            Rat::from_int(Int::from(-3)),
        ),
        LinearConstraint::new(
            vec![term(0, 1), term(1, -1)],
            CmpOp::Le,
            Rat::from_int(Int::from(2)),
        ),
        LinearConstraint::new(
            vec![term(0, -1), term(1, 1)],
            CmpOp::Le,
            Rat::from_int(Int::from(2)),
        ),
    ] {
        assert!(!guard_to_utvpi(&Guard::Linear(lc)).is_empty());
    }
    assert!(guard_to_utvpi(&g3).is_empty());
    assert!(guard_to_linear(&g3).is_some());
    assert!(
        guard_to_linear(&Guard::ModEq {
            x: VarId(0),
            modulus: Int::from(2),
            rem: Int::zero(),
        })
        .is_none()
    );
    assert!(
        guard_to_linear(&Guard::ScaleCmpConst {
            coeff: Int::from(3),
            x: VarId(0),
            op: CmpOp::Ge,
            rhs: Int::from(6),
        })
        .is_some()
    );
    assert!(
        guard_to_linear(&Guard::VarCmpConst {
            var: VarId(0),
            op: CmpOp::Le,
            rhs: Int::from(9),
        })
        .is_some()
    );

    // 7. Float carriers stay untouched by integer relational solvers, and FiniteSet narrows cleanly.
    let f_env = vec![ScalarDomain::float64(FloatInterval64::singleton(CanonF64::new(1.5))); 2];
    assert!(matches!(
        narrow_guard(&f_env, &gcd_unsat),
        Ok(PreimageOutcome::Narrowed(_))
    ));
    let fs_env = vec![
        ScalarDomain::int_set(FiniteSet::from_elements([
            Int::from(2),
            Int::from(4),
            Int::from(6),
        ])),
        ScalarDomain::int_interval(Interval::from_i64(0, 10)),
    ];
    let fs_guards = [
        Guard::AddCmpConst {
            x: VarId(0),
            y: VarId(1),
            op: CmpOp::Eq,
            rhs: Int::from(7),
        },
        Guard::VarCmpVar {
            x: VarId(0),
            op: CmpOp::Ge,
            y: VarId(1),
        },
    ];
    let res_fs = narrow_guards(&fs_env, &fs_guards).unwrap();
    assert!(matches!(res_fs, PreimageOutcome::Narrowed(_)));
    if let PreimageOutcome::Narrowed(fs_out) = res_fs {
        assert!(!fs_out[0].is_bottom());
        if let ScalarDomain::Int(d0) = &fs_out[0] {
            assert_eq!(d0.interval().lo(), Some(&Bound::Finite(Int::from(4))));
        }
    }
}
