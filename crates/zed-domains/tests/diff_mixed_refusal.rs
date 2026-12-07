//! Regression tests proving `DiffGraph` deterministically refuses unresolved
//! mixed-sign multi-cycle SCCs with [`RefusalKind::CoupledDenseSystem`] in
//! strictly `O(|C| + |E_C|)` while still solving `G_{<=0}` negative cycles and
//! Phase-1-resolved mixed SCCs exactly.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_domains::{DiffConstraint, DiffGraph, DiffSolution, DiffUnsatWitness, RefusalKind, VarId};
use zed_num::Int;

type TestRes = Result<(), Box<dyn Error>>;

fn build_alternating_ring_with_chord(n: usize) -> Result<DiffGraph, Box<dyn Error>> {
    let mut g = DiffGraph::new(n);
    for i in 0..(n - 1) {
        let w = if i % 2 == 0 {
            Int::one()
        } else {
            Int::from(-2)
        };
        g.add(DiffConstraint::diff(
            VarId((i + 1) as u32),
            VarId(i as u32),
            w,
        ))?;
    }
    g.add(DiffConstraint::diff(
        VarId(0),
        VarId((n - 1) as u32),
        Int::zero(),
    ))?;
    g.add(DiffConstraint::diff(
        VarId((n / 2) as u32),
        VarId(0),
        Int::from(5),
    ))?;
    Ok(g)
}

#[test]
fn diff_mixed_sign_scc_refuses_coupled_dense_system() -> TestRes {
    for n in [6usize, 8, 16] {
        let g = build_alternating_ring_with_chord(n)?;
        let res = g.solve();
        assert!(
            matches!(
                res,
                Err(ref refusal) if refusal.kind == RefusalKind::CoupledDenseSystem
            ),
            "n={n}: expected CoupledDenseSystem refusal, got {res:?}"
        );
    }
    Ok(())
}

#[test]
fn diff_phase1_non_positive_cycle_and_resolved_mixed_scc_remain_exact() -> TestRes {
    // Non-positive-subgraph negative cycle with positive chord -> exact NegativeCycle.
    let mut g_unsat = DiffGraph::new(4);
    for (from, to, w) in [(0, 1, -1), (1, 2, 0), (2, 3, -1), (3, 0, 0), (0, 2, 4)] {
        g_unsat.add(DiffConstraint::diff(VarId(to), VarId(from), Int::from(w)))?;
    }
    let sol_unsat = g_unsat.solve()?;
    assert!(matches!(
        sol_unsat,
        DiffSolution::Unsat(DiffUnsatWitness::NegativeCycle {
            ref cycle,
            ref total_weight,
        }) if cycle.len() == 4 && *total_weight == Int::from(-2)
    ));

    // Sparse mixed SCC whose positive edges remain satisfied after Phase 1 -> exact Sat.
    let mut g_sat = DiffGraph::new(3);
    for (from, to, w) in [(0, 1, -1), (1, 2, 2), (2, 0, 1), (1, 0, 3)] {
        g_sat.add(DiffConstraint::diff(VarId(to), VarId(from), Int::from(w)))?;
    }
    let sol_sat = g_sat.solve()?;
    assert!(matches!(sol_sat, DiffSolution::Sat { .. }));
    if let DiffSolution::Sat { model, .. } = sol_sat {
        assert!(model[1].sub(&model[0]) <= Int::from(-1));
        assert!(model[2].sub(&model[1]) <= Int::from(2));
        assert!(model[0].sub(&model[2]) <= Int::one());
        assert!(model[0].sub(&model[1]) <= Int::from(3));
    }
    Ok(())
}
