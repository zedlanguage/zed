//! Pre-`v0.0.1` adversarial soundness and polynomial-time regression tests
//! for `zed-domains`.

#![forbid(unsafe_code)]

use zed_domains::acyclic_lin::{AcyclicLinearSolver, LinearSolution};
use zed_domains::congruence::Congruence;
use zed_domains::constraint::{
    CmpOp, DiffConstraint, LinearConstraint, LinearTerm, UtvpiConstraint, VarId,
};
use zed_domains::diff_graph::{DiffGraph, DiffSolution};
use zed_domains::float_interval::FloatInterval;
use zed_domains::interval::Interval;
use zed_domains::product::IntDomain;
use zed_domains::utvpi::{UtvpiSolution, UtvpiSolver};
use zed_num::{CanonF64, Int, Rat};

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[test]
fn integer_interval_and_product_narrowing_soundness() {
    let a = Interval::from_i64(-5, 7);
    let b = Interval::from_i64(-3, 4);
    let sum = a.add(&b);
    let diff = a.sub(&b);
    let prod = a.mul(&b);
    let band = a.bit_and(&b);
    let bor = a.bit_or(&b);
    let bxor = a.bit_xor(&b);

    for x in -5..=7_i64 {
        for y in -3..=4_i64 {
            assert!(sum.contains(&Int::from(x + y)));
            assert!(diff.contains(&Int::from(x - y)));
            assert!(prod.contains(&Int::from(x * y)));
            assert!(band.contains(&Int::from(x & y)));
            assert!(bor.contains(&Int::from(x | y)));
            assert!(bxor.contains(&Int::from(x ^ y)));
        }
    }

    // Division straddling zero must remain sound (encloses all non-zero quotients).
    let quot = a.div_euclid(&b);
    for x in -5..=7_i64 {
        for y in -3..=4_i64 {
            if y != 0 {
                assert!(quot.contains(&Int::from(x.div_euclid(y))));
            }
        }
    }

    // IntDomain::narrow has strictly finite descending chain height.
    let mut cur = IntDomain::top();
    let target = IntDomain::reduce(
        Interval::from_i64(0, 10),
        Congruence::new(Int::from(2), Int::zero()),
        None,
    )
    .unwrap_or_else(IntDomain::top);
    let mut steps = 0usize;
    loop {
        let next = cur.narrow(&target);
        steps += 1;
        let Some(next) = next else { break };
        if next == cur {
            break;
        }
        cur = next;
        assert!(
            steps <= 8,
            "IntDomain::narrow must stabilize in finite steps"
        );
    }
    assert_eq!(cur, target);
}

#[test]
fn float_interval_outward_rounding_nan_and_zero_straddle() {
    let a = FloatInterval::singleton(CanonF64::new(1.0));
    let b = FloatInterval::singleton(CanonF64::new(3.0));
    let third = a.div(&b);
    assert!(third.contains(CanonF64::new(1.0 / 3.0)));
    assert!(!third.may_nan());

    // Division by interval straddling zero must allow ±Inf and NaN when numerator includes 0.
    let zero_num = FloatInterval::closed(CanonF64::new(-1.0), CanonF64::new(1.0), false);
    let zero_den = FloatInterval::closed(CanonF64::new(-1.0), CanonF64::new(1.0), false);
    let straddle = zero_num.div(&zero_den);
    assert!(straddle.may_nan());
    assert!(straddle.contains(CanonF64::new(f64::INFINITY)));
    assert!(straddle.contains(CanonF64::new(f64::NEG_INFINITY)));

    // Subnormal values are preserved inside intervals.
    let sub = FloatInterval::singleton(CanonF64::new(f64::MIN_POSITIVE / 2.0));
    assert!(sub.contains(CanonF64::new(f64::MIN_POSITIVE / 2.0)));
}

#[test]
fn diff_graph_utvpi_and_acyclic_linear_soundness_and_negative_controls() -> TestRes {
    let v0 = VarId(0);
    let v1 = VarId(1);

    // 1. DiffGraph: negative cycle detection (x0 - x1 <= -1 and x1 - x0 <= 0 -> UNSAT).
    let mut dg_unsat = DiffGraph::new(2);
    dg_unsat.add(DiffConstraint::Diff {
        to: v0,
        from: v1,
        bound: Int::from(-1),
    })?;
    dg_unsat.add(DiffConstraint::Diff {
        to: v1,
        from: v0,
        bound: Int::from(0),
    })?;
    assert!(matches!(dg_unsat.solve()?, DiffSolution::Unsat(_)));

    // Negative control: consistent diff system with duplicate parallel edges -> SAT.
    let mut dg_sat = DiffGraph::new(2);
    dg_sat.add(DiffConstraint::Diff {
        to: v0,
        from: v1,
        bound: Int::from(5),
    })?;
    dg_sat.add(DiffConstraint::Diff {
        to: v0,
        from: v1,
        bound: Int::from(3),
    })?;
    dg_sat.add(DiffConstraint::Diff {
        to: v1,
        from: v0,
        bound: Int::from(-2),
    })?;
    assert!(matches!(dg_sat.solve()?, DiffSolution::Sat { .. }));

    // 2. UTVPI: integer-infeasible but rationally feasible system: 2*x <= 1 and -2*x <= -1.
    let mut u_unsat = UtvpiSolver::new(1);
    u_unsat.add(UtvpiConstraint::sum(v0, v0, Int::from(1)))?;
    u_unsat.add(UtvpiConstraint::neg_sum(v0, v0, Int::from(-1)))?;
    assert!(matches!(u_unsat.solve()?, UtvpiSolution::Unsat));

    // Negative control: 2*x <= 2 and -2*x <= -2 has integer solution x = 1.
    let mut u_sat = UtvpiSolver::new(1);
    u_sat.add(UtvpiConstraint::sum(v0, v0, Int::from(2)))?;
    u_sat.add(UtvpiConstraint::neg_sum(v0, v0, Int::from(-2)))?;
    assert!(matches!(u_sat.solve()?, UtvpiSolution::Sat { .. }));

    // 3. Acyclic linear congruence with negative coefficients: -6*x + 9*y == 3 -> SAT.
    let mut lin_sat = AcyclicLinearSolver::new(2);
    lin_sat.add(LinearConstraint::new(
        vec![
            LinearTerm {
                var: v0,
                coeff: Rat::from_int(Int::from(-6)),
            },
            LinearTerm {
                var: v1,
                coeff: Rat::from_int(Int::from(9)),
            },
        ],
        CmpOp::Eq,
        Rat::from_int(Int::from(3)),
    ))?;
    assert!(matches!(lin_sat.solve()?, LinearSolution::Narrowed { .. }));

    // Negative control: -6*x + 9*y == 4 (gcd=3 does not divide 4 -> UNSAT).
    let mut lin_unsat = AcyclicLinearSolver::new(2);
    lin_unsat.add(LinearConstraint::new(
        vec![
            LinearTerm {
                var: v0,
                coeff: Rat::from_int(Int::from(-6)),
            },
            LinearTerm {
                var: v1,
                coeff: Rat::from_int(Int::from(9)),
            },
        ],
        CmpOp::Eq,
        Rat::from_int(Int::from(4)),
    ))?;
    assert!(matches!(lin_unsat.solve()?, LinearSolution::Unsat));
    Ok(())
}
