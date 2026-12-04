//! Pinned hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `R5-03/ddg-rt-wave` (`design/03-04 §4.2`, `design/03-05 §§5.2–5.3`).
//!
//! Enforces:
//! - `ddg_hyperplane_3d_build_512_to_4096`: `O(V)` (`<= 9.0x` work & bytes, `MustAllocate`)
//!   building occupied-only 3D skewed hyperplane slices (`n = [2, -1, 1]`),
//! - `ddg_hyperplane_3d_exec_zero_alloc_512_to_4096`: `O(V)` (`<= 9.0x` work, strictly
//!   `0 -> 0` B `ExpectZero`) traversing all 3D wavefront slices on pre-allocated workspace,
//! - `ddg_hyperplane_3d_sparse_radix_512_to_4096`: `O(V)` (`<= 9.0x` work & bytes,
//!   `MustAllocate`) on huge sparse normal `[1_000_003, -7, 13]` (zero empty-hyperplane scan),
//! - `ddg_scoped_naiad_validate_and_step_512_to_4096`: `O(V + E)` (`<= 9.0x` work & bytes,
//!   `MustAllocate`) validating `EnterScope`/`LeaveScope` cycles and stepping frontiers,
//! - `ddg_nested_fix_witnessed_deltas_256_to_2048`: `O(N)` (`<= 9.0x` work & bytes,
//!   `MustAllocate`) executing witness-verified [`NestedFixRunner`] outer waves,
//! - Explicit negative controls proving quadratic `O(n^2)` work and unexpected allocations
//!   under `ExpectZero` both fail cleanly.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::dbsp::{
    DbspError, FixConfig, FixTerminationWitness, FrontierAntichain, NestedFixRunner,
    ScopedEdgeSummary, ScopedPathGraph, WaveStamp,
};
use zed_rt::wavefront::{
    CellOutcome, HyperplanePlan, HyperplaneWorkspace, plan_wavefront_hyperplane,
};
use zed_rt::{ZBatch, ZEntry};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

const VALID_DIGEST: [u8; 32] = [0x5A; 32];

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[ddg_rt_wave_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    min_work: f64,
    max_work: f64,
    max_bytes: f64,
) -> TestResult {
    log_report(rep);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

/// Builds a valid multi-scope streaming graph with `blocks` independent nested
/// `depth 0 -> 1 -> 2 -> 1 -> 0` modules (`6 * blocks` nodes, `8 * blocks` edges).
fn build_scoped_pipeline(blocks: usize) -> Result<ScopedPathGraph, DbspError> {
    let mut depths = Vec::with_capacity(blocks * 6);
    for _ in 0..blocks {
        depths.extend_from_slice(&[0, 1, 2, 2, 1, 0]);
    }
    let mut g = ScopedPathGraph::new(depths);
    for b in 0..blocks {
        let base = b * 6;
        g.add_edge(base, base + 1, ScopedEdgeSummary::EnterScope)?;
        g.add_edge(base + 1, base + 2, ScopedEdgeSummary::EnterScope)?;
        g.add_edge(
            base + 2,
            base + 3,
            ScopedEdgeSummary::Advance {
                scope_level: 2,
                delta: 1,
            },
        )?;
        g.add_edge(base + 3, base + 2, ScopedEdgeSummary::Zero)?;
        g.add_edge(base + 3, base + 4, ScopedEdgeSummary::LeaveScope)?;
        g.add_edge(
            base + 4,
            base + 1,
            ScopedEdgeSummary::Advance {
                scope_level: 1,
                delta: 1,
            },
        )?;
        g.add_edge(base + 4, base + 5, ScopedEdgeSummary::LeaveScope)?;
        g.add_edge(
            base + 5,
            base,
            ScopedEdgeSummary::Advance {
                scope_level: 0,
                delta: 1,
            },
        )?;
    }
    Ok(g)
}

#[test]
fn ddg_rt_wave_hardware_pmu_scaling_suite() -> TestResult {
    // 1. 3D skewed hyperplane plan build (8x8x8 = 512 -> 8x8x64 = 4_096 points, n = [2, -1, 1]).
    let sched_3d = plan_wavefront_hyperplane(&[2, -1, 1], &[&[1, 1, 0], &[0, -1, 0], &[0, 0, 1]])?;
    let r_build = check_scaling_fresh(
        "ddg_hyperplane_3d_build_512_to_4096",
        8,
        3,
        |z_len| [8usize, 8, z_len],
        |dims| {
            let plan = HyperplanePlan::build(&dims, &sched_3d).ok();
            assert!(plan.is_some());
            black_box(plan)
        },
    )?;
    assert_linear(
        &r_build,
        BytesExpectation::MustAllocate,
        5.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. 3D skewed hyperplane execution on pre-allocated workspace: strictly 0 -> 0 B ExpectZero!
    let r_exec = check_scaling_fresh(
        "ddg_hyperplane_3d_exec_zero_alloc_512_to_4096",
        8,
        3,
        |z_len| {
            let dims = [8usize, 8, z_len];
            let plan = HyperplanePlan::build(&dims, &sched_3d).ok();
            assert!(plan.is_some());
            let ws = plan.as_ref().map_or_else(
                || HyperplaneWorkspace::<i64>::new(0),
                HyperplaneWorkspace::for_plan,
            );
            let vol = plan.as_ref().map_or(0, HyperplanePlan::volume);
            let grid = vec![0i64; vol];
            (dims, plan, ws, grid)
        },
        |(dims, plan, mut ws, mut grid)| {
            let stride_x = dims[1] * dims[2];
            let stride_y = dims[2];
            if let Some(ref p) = plan {
                let res = p.execute_coords_with_workspace(None, &mut grid, &mut ws, &|c, _, g| {
                    let (x, y, z) = (c[0], c[1], c[2]);
                    let mut acc = (x as i64) + (y as i64) + (z as i64) + 1;
                    if x >= 1 && y >= 1 {
                        acc = acc.wrapping_add(g[(x - 1) * stride_x + (y - 1) * stride_y + z]);
                    }
                    if y + 1 < dims[1] {
                        acc = acc.wrapping_add(g[x * stride_x + (y + 1) * stride_y + z]);
                    }
                    if z >= 1 {
                        acc = acc.wrapping_add(g[x * stride_x + y * stride_y + (z - 1)]);
                    }
                    CellOutcome::Ok(acc)
                });
                assert!(res.is_ok());
            }
            let last = grid.last().copied().unwrap_or(0);
            black_box((last, plan, ws, grid))
        },
    )?;
    assert_linear(
        &r_exec,
        BytesExpectation::ExpectZero,
        5.0,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 3. Sparse huge-normal 3D hyperplane build (n = [1_000_003, -7, 13], LSD radix path,
    //    zero empty-hyperplane scans despite wave span > 7_000_000!).
    let sched_sparse = plan_wavefront_hyperplane(&[1_000_003, -7, 13], &[&[1, 0, 0], &[0, 0, 1]])?;
    let r_sparse = check_scaling_fresh(
        "ddg_hyperplane_3d_sparse_radix_512_to_4096",
        8,
        3,
        |z_len| [8usize, 8, z_len],
        |dims| {
            let plan = HyperplanePlan::build(&dims, &sched_sparse).ok();
            assert!(plan.is_some());
            black_box(plan)
        },
    )?;
    assert_linear(
        &r_sparse,
        BytesExpectation::MustAllocate,
        5.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. Scoped EnterScope/LeaveScope PathGraph validation + frontier epoch stepping (512 -> 4096).
    let r_scoped = check_scaling_fresh(
        "ddg_scoped_naiad_validate_and_step_512_to_4096",
        128,
        3,
        |blocks| {
            let graph = build_scoped_pipeline(blocks).ok();
            assert!(graph.is_some());
            let frontier = FrontierAntichain::new();
            let epochs = blocks * 4;
            (graph, frontier, epochs)
        },
        |(graph, mut frontier, epochs)| {
            if let Some(ref g) = graph {
                assert!(g.validate_cycles().is_ok());
            }
            let mut completed = 0usize;
            for ep in 0..epochs as u64 {
                let s0 = WaveStamp::root(ep);
                if let Ok(s1) = ScopedEdgeSummary::EnterScope.apply(&s0)
                    && let Ok(s2) = (ScopedEdgeSummary::Advance {
                        scope_level: 1,
                        delta: 1,
                    })
                    .apply(&s1)
                    && let Ok(s3) = ScopedEdgeSummary::LeaveScope.apply(&s2)
                {
                    assert!(frontier.add_inflight(s1.clone()).is_ok());
                    assert!(frontier.complete_inflight(&s1).is_ok());
                    if frontier.is_complete_lex(&s3) {
                        completed += 1;
                    }
                }
            }
            assert_eq!(completed, epochs);
            black_box((completed, graph, frontier))
        },
    )?;
    assert_linear(
        &r_scoped,
        BytesExpectation::MustAllocate,
        5.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 5. Witness-checked NestedFixRunner over N = 256 -> 2_048 outer waves (disjoint 3-node cycles).
    let r_fix = check_scaling_fresh(
        "ddg_nested_fix_witnessed_deltas_256_to_2048",
        256,
        3,
        |n| {
            let witness = FixTerminationWitness::FiniteLattice {
                max_height: 8,
                monotone_proved: true,
                cert_digest: VALID_DIGEST,
            };
            let runner = FixConfig::with_witness(16, witness)
                .and_then(NestedFixRunner::<i64, ()>::new_verified)
                .ok();
            assert!(runner.is_some());
            let deltas: Vec<ZBatch<i64, ()>> = (0..n as i64)
                .map(|i| {
                    let key = (i % 64) * 3;
                    let w = if (i / 64) % 2 == 0 { 1 } else { -1 };
                    ZBatch::singleton(key, (), w)
                })
                .collect();
            (runner, deltas)
        },
        |(mut runner, deltas)| {
            let mut net_len = 0usize;
            if let Some(ref mut r) = runner {
                for (wave, delta) in deltas.iter().enumerate() {
                    let res = r.step_wave(WaveStamp::root(wave as u64), delta, |_, _, d| {
                        let next = d.entries().iter().map(|e| {
                            let base = (e.key / 3) * 3;
                            let next_k = base + ((e.key - base + 1) % 3);
                            ZEntry::new(next_k, (), e.weight)
                        });
                        Ok(ZBatch::from_unsorted(next)?)
                    });
                    assert!(res.is_ok());
                    if let Ok(out) = res {
                        net_len = net_len.wrapping_add(out.delta_out.len());
                    }
                }
            }
            black_box((net_len, runner, deltas))
        },
    )?;
    assert_linear(
        &r_fix,
        BytesExpectation::MustAllocate,
        5.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 6. Negative control A: unexpected allocation MUST fail ExpectZero.
    let neg_alloc = check_scaling(
        "ddg_rt_wave_neg_control_expect_zero",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 7. Negative control B: O(n^2) loop MUST fail < 10.5x linear work cap.
    let neg_quad = check_scaling(
        "ddg_rt_wave_neg_control_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[ddg_rt_wave_scaling] quadratic negative control rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}
