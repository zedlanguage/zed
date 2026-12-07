//! Hardened 1x-vs-8x PMU scaling benchmarks for Wave 7d adversarial solver
//! families (`A3-25`, `A3-28`, `A3-29`, `C3-13`, `C3-17`):
//! - Growing single mixed-weight `DiffGraph` SCC (satisfiable bidirectional ladder).
//! - Growing single mixed-weight `DiffGraph` SCC (negative-cycle-plus-chord).
//! - Growing single mixed-weight `DiffGraph` SCC (BFCT interleaved `+1/-2` cycle).
//! - Growing `UtvpiSolver` zero-cost ring with all-pairs `Sum` crossings.
//! - Growing `UtvpiSolver` single-chain mixed `Sum + NegSum` diagonal closure.
//! - Growing `AcyclicLinearSolver` single wide equation `x_0 + ... + x_{n-1} == 1`.

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_domains::{
    AcyclicLinearSolver, CmpOp, DiffConstraint, DiffGraph, DiffSolution, DiffUnsatWitness,
    Interval, LinearConstraint, LinearSolution, LinearTerm, RefusalKind, UtvpiConstraint,
    UtvpiSolution, UtvpiSolver, VarId,
};
use zed_num::{Int, Rat};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(report: &ScalingReport) {
    eprintln!(
        "[scale] {}: work={:.2}x ({} -> {}), bytes={:?}",
        report.name, report.work_ratio, report.work_small, report.work_large, report.bytes_ratio
    );
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x fell below linear minimum 4.0x",
        report.name,
        report.work_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} CountingAllocator must observe heap allocations",
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} heap bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
}

#[test]
fn wave7d_adversarial_o_n_log_n_scaling_suite() {
    // 1. Satisfiable growing single mixed-weight SCC: bidirectional ladder (+1 / -1) + slack chords.
    let sat_rep = check_scaling(
        "diff_growing_single_mixed_scc_sat",
        256,
        3,
        |n| {
            let mut g = DiffGraph::new(n);
            g.add(DiffConstraint::lower(VarId(0), Int::zero())).unwrap();
            g.add(DiffConstraint::upper(VarId(0), Int::zero())).unwrap();
            for i in 0..(n - 1) {
                let u = VarId(i as u32);
                let v = VarId((i + 1) as u32);
                g.add(DiffConstraint::diff(v, u, Int::one())).unwrap();
                g.add(DiffConstraint::diff(u, v, Int::from(-1))).unwrap();
            }
            let half = n / 2;
            g.add(DiffConstraint::diff(
                VarId(half as u32),
                VarId(0),
                Int::from(half as i64 + 1),
            ))
            .unwrap();
            (g, n)
        },
        |(g, n)| {
            let sol = g.solve().unwrap();
            assert!(
                matches!(
                    sol,
                    DiffSolution::Sat { ref model, .. }
                        if model[0] == Int::zero() && model[*n - 1] == Int::from((*n - 1) as i64)
                ),
                "expected Sat ladder, got {sol:?}"
            );
            black_box(sol)
        },
    )
    .unwrap();
    assert_scaling(&sat_rep);

    // 2. A3-28 negative-cycle-plus-chord: n-vertex zero ring, one -1 edge, zero chord 0 -> n/2.
    let chord_rep = check_scaling(
        "diff_growing_single_scc_neg_cycle_chord",
        256,
        3,
        |n| {
            let mut g = DiffGraph::new(n);
            for i in 0..(n - 1) {
                g.add(DiffConstraint::diff(
                    VarId((i + 1) as u32),
                    VarId(i as u32),
                    Int::zero(),
                ))
                .unwrap();
            }
            g.add(DiffConstraint::diff(
                VarId(0),
                VarId((n - 1) as u32),
                Int::from(-1),
            ))
            .unwrap();
            g.add(DiffConstraint::diff(
                VarId((n / 2) as u32),
                VarId(0),
                Int::zero(),
            ))
            .unwrap();
            (g, n)
        },
        |(g, n)| {
            let sol = g.solve().unwrap();
            assert!(
                matches!(
                    sol,
                    DiffSolution::Unsat(DiffUnsatWitness::NegativeCycle {
                        ref cycle,
                        ref total_weight,
                    }) if *total_weight == Int::from(-1) && cycle.len() >= 2 && cycle.len() <= *n
                ),
                "expected NegativeCycle, got {sol:?}"
            );
            black_box(sol)
        },
    )
    .unwrap();
    assert_scaling(&chord_rep);

    // 3. Mixed-sign alternating +1 / -2 ring + chord: O(|C| + |E_C|) deterministic
    //    CoupledDenseSystem refusal (never enters Θ(|C|·|E_C|) BFCT relaxation).
    let bfct_rep = check_scaling(
        "diff_growing_single_scc_mixed_refusal",
        256,
        3,
        |n| {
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
                ))
                .unwrap();
            }
            g.add(DiffConstraint::diff(
                VarId(0),
                VarId((n - 1) as u32),
                Int::zero(),
            ))
            .unwrap();
            g.add(DiffConstraint::diff(
                VarId((n / 2) as u32),
                VarId(0),
                Int::from(5),
            ))
            .unwrap();
            (g, n)
        },
        |(g, _)| {
            let res = g.solve();
            assert!(matches!(
                res,
                Err(ref refusal) if refusal.kind == RefusalKind::CoupledDenseSystem
            ));
            black_box(res)
        },
    )
    .unwrap();
    assert_scaling(&bfct_rep);

    // 4. A3-28: UTVPI zero-cost ring x_i - x_{i+1} <= 0 + x_i + x_{i+2} <= 2.
    let ring_rep = check_scaling(
        "utvpi_zero_cost_ring_all_sum",
        256,
        3,
        |n| {
            let mut u = UtvpiSolver::new(n);
            for i in 0..n {
                let next = (i + 1) % n;
                let hop2 = (i + 2) % n;
                u.add(UtvpiConstraint::diff(
                    VarId(i as u32),
                    VarId(next as u32),
                    Int::zero(),
                ))
                .unwrap();
                u.add(UtvpiConstraint::sum(
                    VarId(i as u32),
                    VarId(hop2 as u32),
                    Int::from(2),
                ))
                .unwrap();
            }
            (u, n)
        },
        |(u, n)| {
            let sol = u.solve().unwrap();
            assert!(
                matches!(
                    sol,
                    UtvpiSolution::Sat { ref bounds, .. }
                        if bounds.len() == *n
                            && bounds[0] == Interval::at_most(Int::one())
                            && bounds[*n - 1] == Interval::at_most(Int::one())
                ),
                "zero-cost ring must be Sat, got {sol:?}"
            );
            black_box(sol)
        },
    )
    .unwrap();
    assert_scaling(&ring_rep);

    // 2. C3-17: UTVPI single chain with BOTH Sum and NegSum crossings.
    let chain_rep = check_scaling(
        "utvpi_single_chain_mixed_sum_negsum",
        256,
        3,
        |n| {
            let mut u = UtvpiSolver::new(n);
            for i in 0..(n - 1) {
                u.add(UtvpiConstraint::diff(
                    VarId(i as u32),
                    VarId((i + 1) as u32),
                    Int::one(),
                ))
                .unwrap();
            }
            u.add(UtvpiConstraint::sum(VarId(0), VarId(1), Int::from(10)))
                .unwrap();
            u.add(UtvpiConstraint::neg_sum(
                VarId((n - 2) as u32),
                VarId((n - 1) as u32),
                Int::from(10),
            ))
            .unwrap();
            (u, n)
        },
        |(u, n)| {
            let sol = u.solve().unwrap();
            assert!(matches!(sol, UtvpiSolution::Sat { ref bounds, .. } if bounds.len() == *n));
            black_box(sol)
        },
    )
    .unwrap();
    assert_scaling(&chain_rep);

    // 3. A3-29: AcyclicLinearSolver single wide equation x_0 + ... + x_{n-1} == 1.
    let wide_rep = check_scaling(
        "acyclic_linear_wide_sum_equation",
        256,
        3,
        |n| {
            let mut s = AcyclicLinearSolver::with_bounds(vec![Interval::from_i64(0, 10); n]);
            let terms = (0..n)
                .map(|i| LinearTerm {
                    var: VarId(i as u32),
                    coeff: Rat::one(),
                })
                .collect();
            s.add(LinearConstraint::new(terms, CmpOp::Eq, Rat::one()))
                .unwrap();
            (s, n)
        },
        |(s, n)| {
            let sol = s.solve().unwrap();
            assert!(
                matches!(
                    sol,
                    LinearSolution::Narrowed { ref bounds }
                        if bounds.len() == *n
                            && bounds[0] == Interval::from_i64(0, 1)
                            && bounds[*n - 1] == Interval::from_i64(0, 1)
                ),
                "wide sum must return Narrowed, got {sol:?}"
            );
            black_box(sol)
        },
    )
    .unwrap();
    assert_scaling(&wide_rep);
    assert_quadratic_negative_control();
}

fn assert_quadratic_negative_control() {
    let res = check_scaling(
        "wave7d_quadratic_negative_control",
        128,
        2,
        |n| (0..n).map(|i| i as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail WorkLimitExceeded, got {res:?}"
    );
}
