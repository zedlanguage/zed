//! Comprehensive unit tests for R1-02b `DomainRefusal`, canonical constraint IR,
//! sparse `DiffGraph`, and doubled-variable `UtvpiSolver`.

use zed_num::{Int, Rat};

use zed_domains::{
    CmpOp, DiffConstraint, DiffGraph, DiffSolution, DomainRefusal, Interval, LinearConstraint,
    LinearTerm, RefusalKind, UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId,
};

#[test]
fn refusal_and_constraint_ir_basics() {
    let r1 = DomainRefusal::non_linear("x * y <= 10");
    let r2 = DomainRefusal::coupled_dense_system("dense scc");
    let r3 = DomainRefusal::modulus_overflow(64);
    let r4 = DomainRefusal::unbounded_split("odd cycle");
    let r5 = DomainRefusal::var_out_of_bounds(5, 3);
    let r6 = DomainRefusal::invalid_constraint("bad");
    assert_eq!(r1.kind, RefusalKind::NonLinearTerm);
    assert_eq!(r2.kind, RefusalKind::CoupledDenseSystem);
    assert_eq!(r3.kind, RefusalKind::ModulusOverflow);
    assert_eq!(r4.kind, RefusalKind::UnboundedSplit);
    assert_eq!(r5.kind, RefusalKind::VarOutOfBounds);
    assert_eq!(r6.kind, RefusalKind::InvalidConstraint);
    assert!(r1.to_string().contains("hint:"));
    assert_eq!(VarId(3).to_string(), "v3");

    for op in [
        CmpOp::Lt,
        CmpOp::Le,
        CmpOp::Eq,
        CmpOp::Ne,
        CmpOp::Ge,
        CmpOp::Gt,
    ] {
        assert_eq!(op.flip().flip(), op);
        assert_eq!(op.negate().negate(), op);
    }

    // LinearConstraint canonicalization merges duplicate vars and drops zeros.
    let lc = LinearConstraint::new(
        vec![
            LinearTerm {
                var: VarId(2),
                coeff: Rat::from_int(Int::from(3)),
            },
            LinearTerm {
                var: VarId(0),
                coeff: Rat::from_int(Int::from(2)),
            },
            LinearTerm {
                var: VarId(2),
                coeff: Rat::from_int(Int::from(-3)),
            },
            LinearTerm {
                var: VarId(0),
                coeff: Rat::from_int(Int::from(5)),
            },
        ],
        CmpOp::Le,
        Rat::from_int(Int::from(14)),
    );
    assert_eq!(lc.terms.len(), 1);
    assert_eq!(lc.terms[0].var, VarId(0));
    assert_eq!(lc.terms[0].coeff, Rat::from_int(Int::from(7)));
}

#[test]
fn diff_graph_acyclic_simple_cycle_dijkstra_unsat_and_refusal() {
    // 1. Acyclic chain with unary bounds + parallel duplicate edges (order-independent).
    let mut g = DiffGraph::new(3);
    assert_eq!(g.var_count(), 3);
    g.add(DiffConstraint::lower(VarId(0), Int::from(2)))
        .unwrap();
    g.add(DiffConstraint::upper(VarId(0), Int::from(5)))
        .unwrap();
    g.add(DiffConstraint::diff(VarId(1), VarId(0), Int::from(10)))
        .unwrap();
    g.add(DiffConstraint::diff(VarId(1), VarId(0), Int::from(3)))
        .unwrap(); // tighter parallel edge
    g.add(DiffConstraint::diff(VarId(0), VarId(1), Int::from(-1)))
        .unwrap(); // v1 >= v0 + 1 (simple cycle!)
    g.add(DiffConstraint::diff(VarId(2), VarId(1), Int::from(4)))
        .unwrap();
    g.add(DiffConstraint::diff(VarId(0), VarId(0), Int::from(0)))
        .unwrap(); // redundant self-loop

    let sol = g.solve().unwrap();
    assert!(matches!(sol, DiffSolution::Sat { .. }));
    if let DiffSolution::Sat { bounds, model } = sol {
        assert_eq!(bounds[0], Interval::from_i64(2, 5));
        assert_eq!(bounds[1], Interval::from_i64(3, 8));
        assert_eq!(bounds[2], Interval::at_most(Int::from(12)));
        assert!(model[0] >= Int::from(2) && model[0] <= Int::from(5));
        assert!(model[1].sub(&model[0]) <= Int::from(3));
        assert!(model[0].sub(&model[1]) <= Int::from(-1));
        assert!(model[2].sub(&model[1]) <= Int::from(4));
    }

    // 2. Negative self-loop => UNSAT.
    let mut g_self = DiffGraph::new(1);
    g_self
        .add(DiffConstraint::diff(VarId(0), VarId(0), Int::from(-1)))
        .unwrap();
    assert_eq!(g_self.solve(), Ok(DiffSolution::Unsat));

    // 3. Negative simple cycle => UNSAT.
    let mut g_neg_cyc = DiffGraph::new(3);
    g_neg_cyc
        .add(DiffConstraint::diff(VarId(1), VarId(0), Int::from(1)))
        .unwrap();
    g_neg_cyc
        .add(DiffConstraint::diff(VarId(2), VarId(1), Int::from(1)))
        .unwrap();
    g_neg_cyc
        .add(DiffConstraint::diff(VarId(0), VarId(2), Int::from(-3)))
        .unwrap();
    assert_eq!(g_neg_cyc.solve(), Ok(DiffSolution::Unsat));

    // 4. Dense non-negative-weight SCC (solved exactly via Dijkstra in O((V+E) log V)).
    let mut g_dijk = DiffGraph::new(3);
    g_dijk
        .add(DiffConstraint::upper(VarId(0), Int::from(10)))
        .unwrap();
    g_dijk
        .add(DiffConstraint::lower(VarId(0), Int::from(0)))
        .unwrap();
    g_dijk
        .add(DiffConstraint::diff(VarId(1), VarId(0), Int::from(2)))
        .unwrap();
    g_dijk
        .add(DiffConstraint::diff(VarId(2), VarId(1), Int::from(3)))
        .unwrap();
    g_dijk
        .add(DiffConstraint::diff(VarId(0), VarId(2), Int::from(1)))
        .unwrap();
    g_dijk
        .add(DiffConstraint::diff(VarId(2), VarId(0), Int::from(10)))
        .unwrap();
    g_dijk
        .add(DiffConstraint::diff(VarId(0), VarId(1), Int::from(4)))
        .unwrap();
    let dsol = g_dijk.solve().unwrap();
    assert!(matches!(dsol, DiffSolution::Sat { .. }));
    if let DiffSolution::Sat { bounds: db, .. } = dsol {
        assert_eq!(db[2], Interval::from_i64(-1, 15));
    }

    // 5. Dense multi-cycle negative-weight SCC => deterministic CoupledDenseSystem refusal!
    let mut g_refuse = DiffGraph::new(3);
    g_refuse
        .add(DiffConstraint::diff(VarId(1), VarId(0), Int::from(-1)))
        .unwrap();
    g_refuse
        .add(DiffConstraint::diff(VarId(2), VarId(1), Int::from(2)))
        .unwrap();
    g_refuse
        .add(DiffConstraint::diff(VarId(0), VarId(2), Int::from(1)))
        .unwrap();
    g_refuse
        .add(DiffConstraint::diff(VarId(0), VarId(1), Int::from(3)))
        .unwrap();
    assert_eq!(
        g_refuse.solve().unwrap_err().kind,
        RefusalKind::CoupledDenseSystem
    );

    // 6. Out-of-bounds variable check.
    let mut g_oob = DiffGraph::new(2);
    assert_eq!(
        g_oob
            .add(DiffConstraint::upper(VarId(2), Int::zero()))
            .unwrap_err()
            .kind,
        RefusalKind::VarOutOfBounds
    );
}

#[test]
fn utvpi_exact_integer_tightening_models_and_odd_cycle_soundness() {
    // 1. Self-tightening 2x <= 5 => x <= 2, -2x <= -3 => x >= 2 => exact x = 2; x + y <= 7, x - y <= 1.
    let mut u = UtvpiSolver::new(2);
    assert_eq!(u.var_count(), 2);
    u.add(UtvpiConstraint::sum(VarId(0), VarId(0), Int::from(5)))
        .unwrap();
    u.add(UtvpiConstraint::neg_sum(VarId(0), VarId(0), Int::from(-3)))
        .unwrap();
    u.add(UtvpiConstraint::sum(VarId(1), VarId(0), Int::from(7)))
        .unwrap(); // canonicalizes (0, 1)
    u.add(UtvpiConstraint::diff(VarId(0), VarId(1), Int::from(1)))
        .unwrap();
    u.add(UtvpiConstraint::neg_sum(VarId(1), VarId(0), Int::from(-5)))
        .unwrap(); // x + y >= 5
    u.add(UtvpiConstraint::lower(VarId(1), Int::from(0)))
        .unwrap();
    u.add(UtvpiConstraint::upper(VarId(1), Int::from(10)))
        .unwrap();

    let usol = u.solve().unwrap();
    assert!(matches!(usol, UtvpiSolution::Sat { .. }));
    if let UtvpiSolution::Sat { bounds, model } = usol {
        assert_eq!(bounds[0], Interval::singleton(Int::from(2)));
        assert_eq!(bounds[1], Interval::from_i64(3, 5));
        assert_eq!(model[0], Int::from(2));
        assert!(model[1] >= Int::from(3) && model[1] <= Int::from(5));
    }

    // 2. Integer-empty self tightening: 2x <= 3 (x <= 1) and -2x <= -4 (x >= 2) => UNSAT.
    let mut u_unsat = UtvpiSolver::new(1);
    u_unsat
        .add(UtvpiConstraint::sum(VarId(0), VarId(0), Int::from(3)))
        .unwrap();
    u_unsat
        .add(UtvpiConstraint::neg_sum(VarId(0), VarId(0), Int::from(-4)))
        .unwrap();
    assert_eq!(u_unsat.solve(), Ok(UtvpiSolution::Unsat));

    // 3. Odd-parity half-integral system (x = y = 0.5): must NEVER return false Sat!
    let mut u_odd = UtvpiSolver::new(2);
    u_odd
        .add(UtvpiConstraint::sum(VarId(0), VarId(1), Int::from(1)))
        .unwrap();
    u_odd
        .add(UtvpiConstraint::neg_sum(VarId(0), VarId(1), Int::from(-1)))
        .unwrap();
    u_odd
        .add(UtvpiConstraint::diff(VarId(0), VarId(1), Int::zero()))
        .unwrap();
    u_odd
        .add(UtvpiConstraint::diff(VarId(1), VarId(0), Int::zero()))
        .unwrap();
    let odd_res = u_odd.solve();
    assert!(
        !matches!(odd_res, Ok(UtvpiSolution::Sat { .. })),
        "half-integral system has no integer solution"
    );
    if let Err(refusal) = odd_res {
        assert!(matches!(
            refusal.kind,
            RefusalKind::CoupledDenseSystem | RefusalKind::UnboundedSplit
        ));
    }

    // 4. Out-of-bounds check.
    assert_eq!(
        u_unsat
            .add(UtvpiConstraint::upper(VarId(1), Int::zero()))
            .unwrap_err()
            .kind,
        RefusalKind::VarOutOfBounds
    );
}
