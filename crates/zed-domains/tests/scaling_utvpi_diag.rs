//! Adversarial `O(n log n)` 1x-vs-8x scaling benchmarks for UTVPI diagonal
//! tightening (Family A: skip-sum chain; Family B: many small WCCs), `O(log L)`
//! zero-allocation landmark widening, and `3/3` negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_domains::{
    Interval, UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId, WtoConfig, solve_wto,
};
use zed_ds::{DiGraphBuilder, NodeId};
use zed_num::Int;

type TestRes = Result<(), Box<dyn Error>>;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn build_family_a(n: usize) -> UtvpiSolver {
    let mut s = UtvpiSolver::new(n);
    for i in 0..(n - 1) {
        let _ = s.add(UtvpiConstraint::diff(
            VarId((i + 1) as u32),
            VarId(i as u32),
            Int::one(),
        ));
    }
    for i in (0..(n - 2)).step_by(2) {
        let _ = s.add(UtvpiConstraint::sum(
            VarId(i as u32),
            VarId((i + 2) as u32),
            Int::from(n as i64),
        ));
    }
    s
}

fn build_family_b(n: usize) -> UtvpiSolver {
    let blocks = n / 6;
    let mut s = UtvpiSolver::new(blocks * 6);
    for b in 0..blocks {
        let base = (b * 6) as u32;
        for j in 0..5u32 {
            let _ = s.add(UtvpiConstraint::diff(
                VarId(base + j + 1),
                VarId(base + j),
                Int::one(),
            ));
        }
        let _ = s.add(UtvpiConstraint::sum(
            VarId(base),
            VarId(base + 5),
            Int::from(100),
        ));
    }
    s
}

fn assert_linear_scaling(report: &ScalingReport) {
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x fell below 4.0x",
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
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x",
        report.name, PREFERRED_RATIO
    );
}

#[test]
fn utvpi_adversarial_diag_and_landmark_widen_scaling_suite() -> TestRes {
    // 1. Family A: n-variable skip-sum chain (was ~68.4x O(n^2) at HEAD, now <= 9.0x).
    let rep_a = check_scaling_allocating("utvpi_diag_chain_skip", 256, 3, build_family_a, |s| {
        let res = s.solve();
        assert!(matches!(res, Ok(UtvpiSolution::Sat { .. })));
        black_box(res)
    })?;
    assert_linear_scaling(&rep_a);

    // 2. Family B: n/6 small WCC blocks (was ~33.3x O(#WCC * V) at HEAD, now <= 9.0x).
    let rep_b = check_scaling_allocating("utvpi_many_small_wcc", 1_536, 3, build_family_b, |s| {
        let res = s.solve();
        assert!(matches!(res, Ok(UtvpiSolution::Sat { .. })));
        black_box(res)
    })?;
    assert_linear_scaling(&rep_b);

    // 3. O(log L) zero-allocation landmark widening over sorted table L = 1_024 -> 8_192.
    let rep_lm = bench_landmark_widen()?;

    // 4. Single n-node loop synchronous WTO narrowing (n = 256 -> 2_048):
    //    proves frontier-driven double-buffered narrowing scales O(|C| + |E_C|).
    let rep_wto = bench_wto_single_long_loop()?;
    assert_linear_scaling(&rep_wto);

    eprintln!(
        "UTVPI_DIAG_SCALING: family_a={:.2}x (bytes={:?}) family_b={:.2}x (bytes={:?}) landmark_widen={:.2}x (bytes={:?}) wto_long_loop={:.2}x (bytes={:?})",
        rep_a.work_ratio,
        rep_a.bytes_ratio,
        rep_b.work_ratio,
        rep_b.bytes_ratio,
        rep_lm.work_ratio,
        rep_lm.bytes_ratio,
        rep_wto.work_ratio,
        rep_wto.bytes_ratio,
    );

    assert_negative_controls()?;
    Ok(())
}

fn bench_landmark_widen() -> Result<ScalingReport, Box<dyn Error>> {
    let rep_lm = check_scaling(
        "interval_widen_with_landmarks_log_n",
        1_024,
        3,
        |n| {
            let landmarks: Vec<Int> = (0..n).map(|i| Int::from((i as i64) * 4 - 2_000)).collect();
            let base = Interval::from_i64(0, 10);
            let grown = Interval::from_i64(-150, 1_500);
            (landmarks, base, grown)
        },
        |(landmarks, base, grown)| {
            let mut hits = 0u64;
            for _ in 0..512 {
                let w = base.widen_with(black_box(grown), landmarks);
                if w.hi().is_some() {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    assert!(
        rep_lm
            .assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })
            .is_ok(),
        "landmark widen work ratio {:.2}x exceeded 2.0x",
        rep_lm.work_ratio
    );
    assert!(
        rep_lm.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "landmark widen must allocate 0 heap bytes, got {:?}",
        rep_lm.bytes_ratio
    );
    Ok(rep_lm)
}

fn bench_wto_single_long_loop() -> Result<ScalingReport, Box<dyn Error>> {
    let rep_wto = check_scaling_allocating(
        "wto_single_long_loop_synchronous_narrowing",
        256,
        3,
        |n| {
            let mut b = DiGraphBuilder::with_nodes(n + 1);
            b.add_edge(NodeId(0), NodeId(1));
            for i in 1..n {
                b.add_edge(NodeId(i as u32), NodeId((i + 1) as u32));
            }
            b.add_edge(NodeId(n as u32), NodeId(1));
            (b.build(), n)
        },
        |(g, n)| {
            let last = *n as u32;
            let res = solve_wto(
                g,
                NodeId(0),
                WtoConfig::default(),
                |node, preds, states: &[Interval]| {
                    if node.0 == 0 {
                        Interval::singleton(Int::zero())
                    } else if node.0 == 1 {
                        let mut acc = Interval::empty();
                        for &p in preds {
                            acc = acc.join(&states[p.index()]);
                        }
                        acc
                    } else if node.0 == last {
                        states[node.index() - 1]
                            .meet(&Interval::at_most(Int::from(9)))
                            .add(&Interval::singleton(Int::one()))
                    } else {
                        states[node.index() - 1].clone()
                    }
                },
            );
            assert!(res.is_ok());
            if let Ok(ref rep) = res {
                assert_eq!(rep.states[1], Interval::from_i64(0, 10));
                assert_eq!(rep.states[*n - 1], Interval::from_i64(0, 10));
                assert_eq!(rep.states[*n], Interval::from_i64(1, 10));
            }
            black_box(res)
        },
    )?;
    Ok(rep_wto)
}

fn assert_negative_controls() -> TestRes {
    // Negative control 1: O(n^2) quadratic loop rejected with WorkLimitExceeded.
    let quad = check_scaling(
        "utvpi_diag_neg_quadratic",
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
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // Negative control 2: ExpectZero rejects an allocating closure.
    let alloc_rep = check_scaling(
        "utvpi_diag_neg_expect_zero",
        128,
        2,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    // Negative control 3: Linear { min_ratio: 4.0 } rejects constant-work closure.
    let const_rep = check_scaling(
        "utvpi_diag_neg_constant_work",
        128,
        2,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..256u64 {
                acc = acc.wrapping_add(i ^ (n as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(
        const_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    Ok(())
}
