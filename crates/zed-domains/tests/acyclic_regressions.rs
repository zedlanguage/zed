//! Regression tests for `AcyclicLinearSolver` unified `eq ∪ ineq` cycle
//! detection, order-independent tree propagation, branching equality trees,
//! and alternating `eq`/`ineq` chains.

use zed_num::{Int, Rat};

use zed_domains::{
    AcyclicLinearSolver, CmpOp, Interval, LinearConstraint, LinearSolution, LinearTerm,
    RefusalKind, VarId,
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
fn acyclic_linear_unified_cycles_reordered_chains_branching_and_alternating() {
    // 1. Coupled eq ∪ ineq cycle: x + y == 1 && x + y <= 0 MUST refuse (CoupledDenseSystem).
    let mut s_coupled = AcyclicLinearSolver::new(2);
    s_coupled
        .add(lc(vec![term(0, 1), term(1, 1)], CmpOp::Eq, 1))
        .unwrap();
    s_coupled
        .add(lc(vec![term(0, 1), term(1, 1)], CmpOp::Le, 0))
        .unwrap();
    assert_eq!(
        s_coupled.solve().unwrap_err().kind,
        RefusalKind::CoupledDenseSystem
    );

    // 2. Reordered 3-edge inequality chain: v0 == 0, [v2-v1<=1, v3-v2<=1, v1-v0<=1] => v3 <= 3.
    let mut s_reord = AcyclicLinearSolver::new(4);
    s_reord.add(lc(vec![term(0, 1)], CmpOp::Eq, 0)).unwrap();
    s_reord
        .add(lc(vec![term(2, 1), term(1, -1)], CmpOp::Le, 1))
        .unwrap();
    s_reord
        .add(lc(vec![term(3, 1), term(2, -1)], CmpOp::Le, 1))
        .unwrap();
    s_reord
        .add(lc(vec![term(1, 1), term(0, -1)], CmpOp::Le, 1))
        .unwrap();
    assert_eq!(
        s_reord.solve(),
        Ok(LinearSolution::Narrowed {
            bounds: vec![
                Interval::singleton(Int::zero()),
                Interval::at_most(Int::from(1)),
                Interval::at_most(Int::from(2)),
                Interval::at_most(Int::from(3)),
            ]
        })
    );

    // 3. Branching pure-eq tree: v1-v0==1, v2-v1==1, v3-v2==1, v2+v4==107, unary v3==8
    //    must tighten ALL 5 variables (v0=5, v1=6, v2=7, v3=8, v4=100).
    let mut s_branch = AcyclicLinearSolver::new(5);
    s_branch
        .add(lc(vec![term(1, 1), term(0, -1)], CmpOp::Eq, 1))
        .unwrap();
    s_branch
        .add(lc(vec![term(2, 1), term(1, -1)], CmpOp::Eq, 1))
        .unwrap();
    s_branch
        .add(lc(vec![term(3, 1), term(2, -1)], CmpOp::Eq, 1))
        .unwrap();
    s_branch
        .add(lc(vec![term(2, 1), term(4, 1)], CmpOp::Eq, 107))
        .unwrap();
    s_branch.add(lc(vec![term(3, 1)], CmpOp::Eq, 8)).unwrap();
    assert_eq!(
        s_branch.solve(),
        Ok(LinearSolution::Narrowed {
            bounds: vec![
                Interval::singleton(Int::from(5)),
                Interval::singleton(Int::from(6)),
                Interval::singleton(Int::from(7)),
                Interval::singleton(Int::from(8)),
                Interval::singleton(Int::from(100)),
            ]
        })
    );

    // 4. Alternating eq/ineq chain: v0==5, v1-v0==1, v2+v1<=10000, v3-v2==1, v4-v3<=10
    //    must propagate bounds all the way through v3 and v4!
    let mut s_alt = AcyclicLinearSolver::new(5);
    s_alt.add(lc(vec![term(0, 1)], CmpOp::Eq, 5)).unwrap();
    s_alt
        .add(lc(vec![term(1, 1), term(0, -1)], CmpOp::Eq, 1))
        .unwrap();
    s_alt
        .add(lc(vec![term(2, 1), term(1, 1)], CmpOp::Le, 10_000))
        .unwrap();
    s_alt
        .add(lc(vec![term(3, 1), term(2, -1)], CmpOp::Eq, 1))
        .unwrap();
    s_alt
        .add(lc(vec![term(4, 1), term(3, -1)], CmpOp::Le, 10))
        .unwrap();
    assert_eq!(
        s_alt.solve(),
        Ok(LinearSolution::Narrowed {
            bounds: vec![
                Interval::singleton(Int::from(5)),
                Interval::singleton(Int::from(6)),
                Interval::at_most(Int::from(9_994)),
                Interval::at_most(Int::from(9_995)),
                Interval::at_most(Int::from(10_005)),
            ]
        })
    );
}
