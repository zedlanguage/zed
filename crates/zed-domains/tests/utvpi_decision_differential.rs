//! Seeded differential decision oracle for [`UtvpiSolver`] (`2,000` systems over
//! `3` variables checked against brute-force enumeration of all `9^3 = 729` box
//! integer points) plus explicit precision contract test for `O((V + E) log V)`
//! diagonal tightening.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_domains::{Interval, UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId};
use zed_num::Int;

type TestRes = Result<(), Box<dyn Error>>;

fn lcg(seed: &mut u64) -> u64 {
    *seed = seed
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    *seed
}

fn rand_bound(seed: &mut u64) -> Int {
    let raw = (lcg(seed) >> 32) % 7;
    Int::from((raw as i64) - 3)
}

fn gen_constraint(seed: &mut u64) -> UtvpiConstraint {
    let kind = (lcg(seed) >> 32) % 5;
    let a = VarId(((lcg(seed) >> 32) % 3) as u32);
    let b = VarId(((lcg(seed) >> 32) % 3) as u32);
    let c = rand_bound(seed);
    match kind {
        0 => UtvpiConstraint::diff(a, b, c),
        1 => UtvpiConstraint::sum(a, b, c),
        2 => UtvpiConstraint::neg_sum(a, b, c),
        3 => UtvpiConstraint::upper(a, c),
        _ => UtvpiConstraint::lower(a, c),
    }
}

fn check_system(idx: usize, constraints: &[UtvpiConstraint]) -> TestRes {
    let mut solver = UtvpiSolver::new(3);
    for c in constraints {
        solver.add(c.clone())?;
    }
    let sol = solver.solve()?;

    let mut sat_points: Vec<[Int; 3]> = Vec::new();
    for x0 in -4..=4i64 {
        for x1 in -4..=4i64 {
            for x2 in -4..=4i64 {
                let pt = [Int::from(x0), Int::from(x1), Int::from(x2)];
                if constraints.iter().all(|c| c.satisfied_by(&pt)) {
                    sat_points.push(pt);
                }
            }
        }
    }

    match sol {
        UtvpiSolution::Unsat => {
            assert!(
                sat_points.is_empty(),
                "system {idx}: solver returned Unsat but {} points satisfy {constraints:?}",
                sat_points.len()
            );
        }
        UtvpiSolution::Sat { bounds, model } => {
            assert!(
                !sat_points.is_empty(),
                "system {idx}: solver returned Sat({model:?}) but brute force found 0 points"
            );
            assert_eq!(bounds.len(), 3);
            assert_eq!(model.len(), 3);
            assert!(
                constraints.iter().all(|c| c.satisfied_by(&model)),
                "system {idx}: returned model {model:?} violates {constraints:?}"
            );
            for pt in &sat_points {
                for (dim, val) in pt.iter().enumerate() {
                    assert!(
                        bounds[dim].contains(val),
                        "system {idx}: valid point {pt:?} outside bound[{dim}]={:?}",
                        bounds[dim]
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn utvpi_decision_matches_brute_force_over_2000_seeded_systems() -> TestRes {
    let mut seed = 0x5EEDu64;
    for idx in 0..2_000 {
        let count = 1 + ((lcg(&mut seed) >> 32) % 5) as usize;
        let mut cs: Vec<UtvpiConstraint> = Vec::with_capacity(6 + count);
        for v in 0..3u32 {
            cs.push(UtvpiConstraint::lower(VarId(v), Int::from(-4)));
            cs.push(UtvpiConstraint::upper(VarId(v), Int::from(4)));
        }
        for _ in 0..count {
            cs.push(gen_constraint(&mut seed));
        }
        check_system(idx, &cs)?;
    }
    Ok(())
}

#[test]
fn utvpi_positive_depth_chain_skips_multi_hop_diagonal_search_contract() -> TestRes {
    // Contract test: multi-hop positive-weight chain x1 - x0 <= 1, x2 - x1 <= 1,
    // x0 + x2 <= 10 has no zero-reduced-weight SCC merging x- and x+, so diagonal
    // tightening is intentionally omitted to guarantee O((V + E) log V) complexity.
    let mut solver = UtvpiSolver::new(3);
    let cs = [
        UtvpiConstraint::diff(VarId(1), VarId(0), Int::one()),
        UtvpiConstraint::diff(VarId(2), VarId(1), Int::one()),
        UtvpiConstraint::sum(VarId(0), VarId(2), Int::from(10)),
    ];
    for c in &cs {
        solver.add(c.clone())?;
    }
    let sol = solver.solve()?;
    assert!(matches!(sol, UtvpiSolution::Sat { .. }));
    if let UtvpiSolution::Sat { bounds, model } = sol {
        assert_eq!(
            bounds,
            vec![Interval::top(), Interval::top(), Interval::top()]
        );
        assert!(cs.iter().all(|c| c.satisfied_by(&model)));
    }
    Ok(())
}

#[test]
fn utvpi_zero_cost_ring_direct_condensed_cross_tightening_and_recheck() -> TestRes {
    // Upper direction (`for_upper = true`): 4-node 0-cost ring + non-adjacent
    // diagonal Sum(0, 2, 2) (not caught by same-pair pre-tightening) => all <= 1
    // via direct condensed cross lookup + diff2 Sat re-solve.
    let mut u_hi = UtvpiSolver::new(4);
    for (x, y) in [(0, 1), (1, 2), (2, 3), (3, 0)] {
        u_hi.add(UtvpiConstraint::diff(VarId(x), VarId(y), Int::zero()))?;
    }
    u_hi.add(UtvpiConstraint::sum(VarId(0), VarId(2), Int::from(2)))?;
    let sol_hi = u_hi.solve()?;
    assert!(matches!(sol_hi, UtvpiSolution::Sat { .. }));
    if let UtvpiSolution::Sat { bounds, model } = sol_hi {
        assert_eq!(bounds, vec![Interval::at_most(Int::one()); 4]);
        assert!(model.iter().all(|v| *v <= Int::one()));
    }

    // Lower direction (`for_upper = false`): 4-node 0-cost ring + non-adjacent
    // NegSum(0, 2, -2) => all >= 1 via direct condensed cross lookup.
    let mut u_lo = UtvpiSolver::new(4);
    for (x, y) in [(0, 1), (1, 2), (2, 3), (3, 0)] {
        u_lo.add(UtvpiConstraint::diff(VarId(x), VarId(y), Int::zero()))?;
    }
    u_lo.add(UtvpiConstraint::neg_sum(VarId(0), VarId(2), Int::from(-2)))?;
    let sol_lo = u_lo.solve()?;
    assert!(matches!(sol_lo, UtvpiSolution::Sat { .. }));
    if let UtvpiSolution::Sat { bounds, model } = sol_lo {
        assert_eq!(bounds, vec![Interval::at_least(Int::one()); 4]);
        assert!(model.iter().all(|v| *v >= Int::one()));
    }

    // Two disjoint 4-node 0-cost rings bridged by x_4 <= x_0:
    // - Ring 0..4 with Sum(0, 2, 3) is continuously Sat at 3/2, integer-tightened to <= 1.
    // - Ring 4..8 with NegSum(4, 6, -3) is continuously Sat at 3/2, integer-tightened to >= 2.
    // Neither ring's bounds are individually empty, so diff2 re-solve detects Unsat via x_4 <= x_0!
    let mut u_diff2_unsat = UtvpiSolver::new(8);
    for (x, y) in [(0, 1), (1, 2), (2, 3), (3, 0)] {
        u_diff2_unsat.add(UtvpiConstraint::diff(VarId(x), VarId(y), Int::zero()))?;
    }
    u_diff2_unsat.add(UtvpiConstraint::sum(VarId(0), VarId(2), Int::from(3)))?;
    for (x, y) in [(4, 5), (5, 6), (6, 7), (7, 4)] {
        u_diff2_unsat.add(UtvpiConstraint::diff(VarId(x), VarId(y), Int::zero()))?;
    }
    u_diff2_unsat.add(UtvpiConstraint::neg_sum(VarId(4), VarId(6), Int::from(-3)))?;
    u_diff2_unsat.add(UtvpiConstraint::diff(VarId(4), VarId(0), Int::zero()))?;
    assert_eq!(u_diff2_unsat.solve()?, UtvpiSolution::Unsat);
    Ok(())
}
