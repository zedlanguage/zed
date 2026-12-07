//! Pins the documented sound-narrowing contract of [`AcyclicLinearSolver`]:
//! `Unsat` is exact over `ℤ^n`, whereas `Narrowed` does not guarantee integer
//! feasibility because deciding integer feasibility of even a single acyclic
//! linear equation is subset-sum hard.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_domains::{
    AcyclicLinearSolver, CmpOp, Interval, LinearConstraint, LinearSolution, LinearTerm, VarId,
};
use zed_num::{Int, Rat};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn acyclic_linear_subset_sum_infeasible_returns_sound_narrowed() -> TestRes {
    // Single acyclic equation 3a + 5b + 7c + 11d == 13 over {0, 1}^4:
    // - Exhaustive check proves zero integer solutions in [0, 1]^4.
    // - Pairwise coprime primes {3, 5, 7, 11} prevent per-variable GCD/congruence
    //   elimination, and interval bounds stay [0, 1] for every variable, so sound
    //   narrowing returns Narrowed (not Unsat).
    let coeffs = [3i64, 5, 7, 11];
    for mask in 0u32..16 {
        let mut sum = 0i64;
        for (i, &c) in coeffs.iter().enumerate() {
            if ((mask >> i) & 1) == 1 {
                sum += c;
            }
        }
        assert_ne!(sum, 13, "subset mask {mask:#b} must not sum to 13");
    }

    let mut solver = AcyclicLinearSolver::with_bounds(vec![Interval::from_i64(0, 1); 4]);
    let terms = coeffs
        .iter()
        .enumerate()
        .map(|(i, &c)| LinearTerm {
            var: VarId(i as u32),
            coeff: Rat::from_int(Int::from(c)),
        })
        .collect();
    solver.add(LinearConstraint::new(
        terms,
        CmpOp::Eq,
        Rat::from_int(Int::from(13)),
    ))?;

    assert_eq!(
        solver.solve()?,
        LinearSolution::Narrowed {
            bounds: vec![Interval::from_i64(0, 1); 4],
        }
    );
    Ok(())
}
