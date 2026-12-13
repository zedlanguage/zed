//! Hardware-PMU `1x -> 8x` dual-metric scaling for `ZedPL/zedc#7` transactional
//! multi-output plan handles and `ZedPL/zedc#8` simultaneous seed + edge `nested_fix`.
//!
//! Enforces (retired instructions **and** allocated bytes):
//! - `issue7_plan_commit_burst_sublinear_2048_to_16384`: a fixed 16-wave prepare/commit
//!   burst against an `8x`-larger retained state stays `O(|Δ| log n)` (`<= 2.0x`, `MustAllocate`),
//! - `issue7_plan_rollback_burst_sublinear_2048_to_16384`: same for prepare/rollback,
//!   proving rollback never clones state (`<= 2.0x`, `MustAllocate`),
//! - `issue7_plan_churn_waves_linear_256_to_2048`: `n` insert/retract waves with bounded
//!   state stay `O(n)` (`<= 9.0x`, `MustAllocate`),
//! - `issue7_plan_empty_waves_linear_256_to_2048`: `n` empty epochs on a size-`n` state are
//!   `O(n)` work with strictly zero allocation (`<= 9.0x`, `ExpectZero`),
//! - `issue8_reach_burst_sublinear_2048_to_16384`: a fixed 16-wave simultaneous `ΔS + ΔE`
//!   burst against `8x` more graph components (`<= 2.0x`, `MustAllocate`),
//! - `issue8_reach_churn_waves_linear_256_to_2048`: `n` simultaneous `ΔS + ΔE` acceptance
//!   waves with bounded state (`<= 9.0x`, `MustAllocate`),
//! - `issue8_reach_empty_waves_linear_256_to_2048`: `n` empty `ΔS = ΔE = 0` waves
//!   (`<= 9.0x`, `ExpectZero`),
//! - negative controls proving the hard cap, the sublinear cap, `ExpectZero`,
//!   `MustAllocate`, and the linear minimum all fail on deliberately broken workloads.
//!
//! Every measured closure performs zero setup/teardown: inputs are prebuilt by `setup`.

#![forbid(unsafe_code)]

#[path = "dbsp_issue_oracle/mod.rs"]
pub mod oracle;

use std::error::Error;

use oracle::zb;
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_rt::dbsp::{
    CompiledDbspPlan, DbspPlanBuilder, DbspPlanHandle, FixTerminationWitness, JoinColumn,
    JoinProjection, MutableReach, PlanOp,
};
use zed_rt::{DbspError, FixConfig, WaveStamp, ZBatch, ZEntry};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;
type Batch = ZBatch<i64, i64>;

const SUBLINEAR_MAX: f64 = 2.0;
const BURST: usize = 16;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[dbsp_issue_7_8_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn assert_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestResult {
    log_report(rep);
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO, "{} bytes {br:.2}x", rep.name);
    }
    Ok(())
}

fn assert_sublinear(rep: &ScalingReport) -> TestResult {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: SUBLINEAR_MAX,
    })?;
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= SUBLINEAR_MAX, "{} bytes {br:.2}x", rep.name);
    }
    Ok(())
}

fn plan() -> Result<CompiledDbspPlan, DbspError> {
    let mut b = DbspPlanBuilder::new();
    let l = b.input("L")?;
    let r = b.input("R")?;
    let proj = JoinProjection {
        key: JoinColumn::Const(7),
        val: JoinColumn::Key,
    };
    let w = b.push(PlanOp::Join {
        left: l,
        right: r,
        proj,
    })?;
    let p = b.push(PlanOp::Map {
        src: w,
        tag: 2,
        param: 0,
    })?;
    let a = b.push(PlanOp::Distinct { src: p })?;
    let d = b.push(PlanOp::Delay { src: w, depth: 1 })?;
    let _ = b.output("witness", w)?;
    let _ = b.output("answer", a)?;
    let _ = b.output("delayed", d)?;
    b.build()
}

/// Plan handle whose retained arrangements hold `n` keys (built in one epoch).
fn committed_handle(n: usize) -> Option<DbspPlanHandle> {
    let mut h = plan().ok()?.instantiate().ok()?;
    let all = ZBatch::from_canonical_checked((0..n as i64).map(|k| ZEntry::new(k, 0, 1)).collect())
        .ok()?;
    let _ = h.step(&[all.clone(), all]).ok()?;
    let _ = h.step(&[Batch::empty(), Batch::empty()]).ok()?;
    Some(h)
}

/// `BURST` unit waves touching fresh keys above the retained state.
fn burst_waves() -> Vec<[Batch; 2]> {
    (0..BURST as i64)
        .map(|j| {
            let k = 1_000_000 + j;
            [zb(&[(k, 0, 1), (j * 97, 0, -1)]), zb(&[(k, 0, 1)])]
        })
        .collect()
}

/// `n` waves alternately inserting and retracting one key (bounded state).
fn churn_waves(n: usize) -> Vec<[Batch; 2]> {
    (0..n as i64)
        .map(|i| {
            let w = if i % 2 == 0 { 1 } else { -1 };
            [zb(&[(5_000, 0, w)]), zb(&[(5_000, 0, w)])]
        })
        .collect()
}

fn run_commit_waves(h: &mut DbspPlanHandle, waves: &[[Batch; 2]]) -> usize {
    let mut published = 0usize;
    for wave in waves {
        if let Ok(out) = h.step(black_box(wave)) {
            published += out.iter().map(ZBatch::len).sum::<usize>();
        }
    }
    published
}

fn run_rollback_waves(h: &mut DbspPlanHandle, waves: &[[Batch; 2]]) -> usize {
    let mut staged = 0usize;
    for wave in waves {
        if h.stage(black_box(wave)).is_ok()
            && let Ok(out) = h.prepare()
        {
            staged += out.iter().map(ZBatch::len).sum::<usize>();
        }
        h.rollback();
    }
    staged
}

#[test]
fn issue7_plan_handle_burst_churn_and_empty_wave_scaling() -> TestResult {
    let commit = check_scaling_fresh(
        "issue7_plan_commit_burst_sublinear_2048_to_16384",
        2_048,
        3,
        |n| (committed_handle(n), burst_waves()),
        |(mut h, waves)| {
            let out = h.as_mut().map_or(0, |h| run_commit_waves(h, &waves));
            black_box((out, h, waves))
        },
    )?;
    assert_sublinear(&commit)?;

    let rollback = check_scaling_fresh(
        "issue7_plan_rollback_burst_sublinear_2048_to_16384",
        2_048,
        3,
        |n| (committed_handle(n), burst_waves()),
        |(mut h, waves)| {
            let out = h.as_mut().map_or(0, |h| run_rollback_waves(h, &waves));
            black_box((out, h, waves))
        },
    )?;
    assert_sublinear(&rollback)?;

    let churn = check_scaling_fresh(
        "issue7_plan_churn_waves_linear_256_to_2048",
        256,
        3,
        |n| (committed_handle(64), churn_waves(n)),
        |(mut h, waves)| {
            let out = h.as_mut().map_or(0, |h| run_commit_waves(h, &waves));
            black_box((out, h, waves))
        },
    )?;
    assert_linear(&churn, BytesExpectation::MustAllocate)?;

    let empty = check_scaling_fresh(
        "issue7_plan_empty_waves_linear_256_to_2048",
        256,
        3,
        |n| (committed_handle(n), n, [Batch::empty(), Batch::empty()]),
        |(mut h, n, inputs)| {
            let mut ok = 0usize;
            if let Some(h) = h.as_mut() {
                for _ in 0..n {
                    ok += usize::from(h.step(black_box(&inputs)).is_ok());
                }
            }
            black_box((ok, h, inputs))
        },
    )?;
    assert_linear(&empty, BytesExpectation::ExpectZero)?;
    Ok(())
}

fn fuel(n: usize) -> Result<FixConfig, DbspError> {
    FixConfig::with_witness(n, FixTerminationWitness::ExplicitFuel { fuel: n })
}

/// Issue #8 acceptance sequence plus a cleanup wave on component `c` (nodes `4c..4c+4`),
/// returning the graph to empty so the sequence can repeat with bounded state.
fn component_cycle(c: i64) -> [(Batch, Batch); 5] {
    let (s, a, b, t) = (4 * c, 4 * c + 1, 4 * c + 2, 4 * c + 3);
    [
        (zb(&[(s, 0, 1)]), zb(&[(s, a, 1), (a, b, 1), (b, a, 1)])),
        (zb(&[]), zb(&[(s, a, -1)])),
        (zb(&[]), zb(&[(s, a, 1)])),
        (zb(&[(s, 0, -1), (t, 0, 1)]), zb(&[(s, a, -1), (t, b, 1)])),
        (zb(&[(t, 0, -1)]), zb(&[(t, b, -1), (a, b, -1), (b, a, -1)])),
    ]
}

/// Reach runner over `components` disjoint components left in their step-4 state.
fn built_reach(components: usize) -> Option<MutableReach<i64, i64>> {
    let mut r = MutableReach::new(&ZBatch::empty(), fuel(64).ok()?).ok()?;
    let mut seeds = Vec::new();
    let mut edges = Vec::new();
    for c in 0..components as i64 {
        let (a, b, t) = (4 * c + 1, 4 * c + 2, 4 * c + 3);
        seeds.push(ZEntry::new(t, 0, 1));
        edges.extend([
            ZEntry::new(a, b, 1),
            ZEntry::new(b, a, 1),
            ZEntry::new(t, b, 1),
        ]);
    }
    let (ds, de) = (
        ZBatch::from_unsorted(seeds).ok()?,
        ZBatch::from_unsorted(edges).ok()?,
    );
    r.step(WaveStamp::root(0), &ds, &de).ok()?;
    Some(r)
}

fn run_reach_waves(r: &mut MutableReach<i64, i64>, waves: &[(Batch, Batch)], base: u64) -> usize {
    let mut moved = 0usize;
    for (i, (ds, de)) in waves.iter().enumerate() {
        let stamp = WaveStamp::root(base + i as u64);
        if let Ok(o) = r.step(stamp, black_box(ds), black_box(de)) {
            moved += o.delta_out.len();
        }
    }
    moved
}

#[test]
fn issue8_nested_fix_simultaneous_edge_seed_scaling() -> TestResult {
    let burst = check_scaling_fresh(
        "issue8_reach_burst_sublinear_2048_to_16384",
        2_048,
        3,
        |n| {
            let fresh = 1_000_000;
            let waves: Vec<(Batch, Batch)> =
                (0..4).flat_map(|j| component_cycle(fresh + j)).collect();
            (built_reach(n / 4), waves[..BURST].to_vec())
        },
        |(mut r, waves)| {
            let out = r.as_mut().map_or(0, |r| run_reach_waves(r, &waves, 1));
            black_box((out, r, waves))
        },
    )?;
    assert_sublinear(&burst)?;

    let churn = check_scaling_fresh(
        "issue8_reach_churn_waves_linear_256_to_2048",
        256,
        3,
        |n| {
            let waves: Vec<(Batch, Batch)> =
                component_cycle(9_000).into_iter().cycle().take(n).collect();
            (built_reach(16), waves)
        },
        |(mut r, waves)| {
            let out = r.as_mut().map_or(0, |r| run_reach_waves(r, &waves, 1));
            black_box((out, r, waves))
        },
    )?;
    assert_linear(&churn, BytesExpectation::MustAllocate)?;

    let empty = check_scaling_fresh(
        "issue8_reach_empty_waves_linear_256_to_2048",
        256,
        3,
        |n| {
            (
                built_reach(n / 4),
                vec![(Batch::empty(), Batch::empty()); n],
            )
        },
        |(mut r, waves)| {
            let out = r.as_mut().map_or(0, |r| run_reach_waves(r, &waves, 1));
            black_box((out, r, waves))
        },
    )?;
    assert_linear(&empty, BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn issue7_issue8_negative_controls_prove_every_check_can_fail() -> TestResult {
    // Hard cap: materializing the whole state on every wave is quadratic.
    let quadratic = check_scaling_fresh(
        "issue7_neg_whole_state_clone_per_wave",
        128,
        1,
        |n| (committed_handle(n), n),
        |(h, n)| {
            let mut total = 0usize;
            if let Some(h) = h.as_ref() {
                for _ in 0..n {
                    total += black_box(h.snapshot_state()).batches.len();
                }
            }
            black_box((total, h))
        },
    );
    assert!(matches!(
        quadratic,
        Err(BenchError::WorkLimitExceeded { .. } | BenchError::BytesLimitExceeded { .. })
    ));
    // Sublinear cap: one whole-state clone per burst wave is O(n) per wave.
    let cloning = check_scaling_fresh(
        "issue7_neg_sublinear_with_state_clone",
        2_048,
        1,
        |n| (committed_handle(n), burst_waves()),
        |(mut h, waves)| {
            let mut total = 0usize;
            if let Some(h) = h.as_mut() {
                for wave in &waves {
                    total += black_box(h.snapshot_state()).batches.len();
                    let _ = h.step(wave);
                }
            }
            black_box((total, h))
        },
    )?;
    let sub = WorkExpectation::Sublinear {
        max_ratio: SUBLINEAR_MAX,
    };
    assert!(cloning.assert_work(sub).is_err());
    // ExpectZero MUST fail on allocating (non-empty) churn waves.
    let alloc = check_scaling_fresh(
        "issue8_neg_expect_zero_on_real_waves",
        64,
        1,
        |n| {
            let waves: Vec<(Batch, Batch)> =
                component_cycle(77).into_iter().cycle().take(n).collect();
            (built_reach(4), waves)
        },
        |(mut r, waves)| {
            let out = r.as_mut().map_or(0, |r| run_reach_waves(r, &waves, 1));
            black_box((out, r, waves))
        },
    )?;
    assert!(alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    // MustAllocate MUST fail on the zero-allocation empty-epoch workload.
    let zero = check_scaling_fresh(
        "issue7_neg_must_allocate_on_empty_epochs",
        64,
        1,
        |n| (committed_handle(4), n, [Batch::empty(), Batch::empty()]),
        |(mut h, n, inputs)| {
            if let Some(h) = h.as_mut() {
                for _ in 0..n {
                    let _ = h.step(&inputs);
                }
            }
            black_box((h, inputs))
        },
    )?;
    assert!(zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    // Linear minimum MUST fail on constant (size-independent) work.
    let constant = check_scaling_fresh(
        "issue7_neg_linear_min_on_constant_work",
        64,
        1,
        |_| (committed_handle(4), [zb(&[(9, 0, 1)]), zb(&[(9, 0, 1)])]),
        |(mut h, inputs)| {
            let n = h
                .as_mut()
                .map_or(0, |h| run_commit_waves(h, std::slice::from_ref(&inputs)));
            black_box((n, h))
        },
    )?;
    let lin = WorkExpectation::Linear { min_ratio: 5.0 };
    assert!(constant.assert_work(lin).is_err());
    Ok(())
}
