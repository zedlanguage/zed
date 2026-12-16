//! Hardware-PMU `1x -> 8x` scaling proofs for hardened Rezono DBSP reactive
//! incrementalization (`TODO.md §1.3`):
//! - `dbsp_3way_altneu_join_delta_sublinear_2048_to_16384`: a fixed 16-wave
//!   simultaneous insert/update/retract burst on a 3-way `AltNeu` join
//!   `((A ⋈ B) ⋈ C)` against `8x` larger retained state stays `O(|Δ| log |state|)`
//!   (`<= 2.0x` retired instructions & allocated bytes, `MustAllocate`), proving
//!   delta step cost scales with `|Δ|` and NOT `|state|`,
//! - `dbsp_cse_shared_plan_delta_sublinear_2048_to_16384`: a fixed 16-wave burst
//!   on a CSE-deduplicated multi-join plan (sharing 3 canonical arrangements
//!   across duplicate `Filter`/`Map`/`Join`/`Distinct` branches) against `8x`
//!   larger retained state stays `<= 2.0x` work & bytes (`MustAllocate`),
//! - `dbsp_hardening_neg_control_full_recompute_rejects_sublinear`: fail-closed
//!   negative control proving an `O(|state|)` full-state scan per wave fails
//!   `WorkExpectation::Sublinear { max_ratio: 2.0 }`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling_fresh,
};
use zed_rt::abi_dbsp_ops::{FILTER_KEY_GE, MAP_ADD_VAL};
use zed_rt::dbsp::{
    CompiledDbspPlan, DbspError, DbspPlanBuilder, DbspPlanHandle, JoinColumn, JoinProjection,
    PlanOp,
};
use zed_rt::{ZBatch, ZEntry};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;
type Batch = ZBatch<i64, i64>;

const SUBLINEAR_MAX: f64 = 2.0;
const BURST: usize = 16;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[dbsp_hardening_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn build_3way_join_plan() -> Result<CompiledDbspPlan, DbspError> {
    let proj_ab = JoinProjection {
        key: JoinColumn::Key,
        val: JoinColumn::Left,
    };
    let proj_abc = JoinProjection {
        key: JoinColumn::Key,
        val: JoinColumn::Right,
    };
    let mut b = DbspPlanBuilder::new();
    let a = b.input("A")?;
    let bl = b.input("B")?;
    let c = b.input("C")?;
    let j_ab = b.push(PlanOp::Join {
        left: a,
        right: bl,
        proj: proj_ab,
    })?;
    let j_abc = b.push(PlanOp::Join {
        left: j_ab,
        right: c,
        proj: proj_abc,
    })?;
    let _ = b.output("join3", j_abc)?;
    b.build()
}

fn build_cse_shared_plan() -> Result<CompiledDbspPlan, DbspError> {
    let proj = JoinProjection {
        key: JoinColumn::Key,
        val: JoinColumn::Right,
    };
    let mut b = DbspPlanBuilder::new();
    let a = b.input("A")?;
    let bl = b.input("B")?;
    let c = b.input("C")?;
    let f1 = b.push(PlanOp::Filter {
        src: a,
        tag: FILTER_KEY_GE,
        param: 0,
    })?;
    let f2 = b.push(PlanOp::Filter {
        src: a,
        tag: FILTER_KEY_GE,
        param: 0,
    })?;
    let m1 = b.push(PlanOp::Map {
        src: f1,
        tag: MAP_ADD_VAL,
        param: 1,
    })?;
    let m2 = b.push(PlanOp::Map {
        src: f2,
        tag: MAP_ADD_VAL,
        param: 1,
    })?;
    let j1 = b.push(PlanOp::Join {
        left: m1,
        right: bl,
        proj,
    })?;
    let j2 = b.push(PlanOp::Join {
        left: m2,
        right: bl,
        proj,
    })?;
    let j3 = b.push(PlanOp::Join {
        left: m2,
        right: c,
        proj,
    })?;
    let d1 = b.push(PlanOp::Distinct { src: j1 })?;
    let d2 = b.push(PlanOp::Distinct { src: j2 })?;
    let _ = b.output("o1", d1)?;
    let _ = b.output("o2", d2)?;
    let _ = b.output("o3", j3)?;
    let plan = b.build()?;
    assert_eq!(plan.arrangement_count(), 3);
    Ok(plan)
}

fn warm_handle(plan: CompiledDbspPlan, n: usize) -> Option<DbspPlanHandle> {
    let mut h = plan.instantiate().ok()?;
    let all = ZBatch::from_canonical_checked((0..n as i64).map(|k| ZEntry::new(k, 1, 1)).collect())
        .ok()?;
    let _ = h.step(&[all.clone(), all.clone(), all]).ok()?;
    Some(h)
}

fn burst_waves_3() -> Vec<[Batch; 3]> {
    (0..BURST as i64)
        .map(|j| {
            let fresh = 1_000_000 + j;
            let retract = j * 31;
            let da =
                ZBatch::from_unsorted(vec![ZEntry::new(fresh, 1, 1), ZEntry::new(retract, 1, -1)])
                    .unwrap_or_else(|_| Batch::empty());
            let db = ZBatch::singleton(fresh, 1, 1);
            let dc = ZBatch::singleton(fresh, 1, 1);
            [da, db, dc]
        })
        .collect()
}

fn run_waves(h: &mut DbspPlanHandle, waves: &[[Batch; 3]]) -> usize {
    let mut acc = 0usize;
    for w in waves {
        if let Ok(outs) = h.step(black_box(w)) {
            acc += outs.iter().map(ZBatch::len).sum::<usize>();
        }
    }
    acc
}

#[test]
fn dbsp_3way_altneu_and_cse_delta_scaling_suite() -> TestResult {
    let r_3way = check_scaling_fresh(
        "dbsp_3way_altneu_join_delta_sublinear_2048_to_16384",
        2_048,
        3,
        |n| {
            let plan = build_3way_join_plan().ok();
            (plan.and_then(|p| warm_handle(p, n)), burst_waves_3())
        },
        |(mut h, waves)| {
            let out = h.as_mut().map_or(0, |h| run_waves(h, &waves));
            black_box((out, h, waves))
        },
    )?;
    assert_sublinear(&r_3way)?;

    let r_cse = check_scaling_fresh(
        "dbsp_cse_shared_plan_delta_sublinear_2048_to_16384",
        2_048,
        3,
        |n| {
            let plan = build_cse_shared_plan().ok();
            (plan.and_then(|p| warm_handle(p, n)), burst_waves_3())
        },
        |(mut h, waves)| {
            let out = h.as_mut().map_or(0, |h| run_waves(h, &waves));
            black_box((out, h, waves))
        },
    )?;
    assert_sublinear(&r_cse)?;

    // Fail-closed negative control: O(|state|) full snapshot materialization per wave
    // MUST fail Sublinear(<= 2.0x).
    let neg = check_scaling_fresh(
        "dbsp_hardening_neg_control_full_recompute",
        2_048,
        1,
        |n| {
            let plan = build_3way_join_plan().ok();
            (plan.and_then(|p| warm_handle(p, n)), burst_waves_3())
        },
        |(mut h, waves)| {
            let mut total = 0usize;
            if let Some(h) = h.as_mut() {
                for w in &waves {
                    total += black_box(h.snapshot_state()).batches.len();
                    let _ = h.step(w);
                }
            }
            black_box((total, h, waves))
        },
    )?;
    log_report(&neg);
    assert!(
        neg.assert_work(WorkExpectation::Sublinear {
            max_ratio: SUBLINEAR_MAX,
        })
        .is_err(),
        "O(|state|) full recompute negative control must fail Sublinear(<= 2.0x)"
    );
    Ok(())
}
