#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling verification and negative controls
//! for universal Perceus resource lifecycles and `WriteIdempotencyPolicy`.

use std::error::Error;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_rt::{ResourceRegistry, ResourceSpec, WriteIdempotencyPolicy};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct BenchRes {
    counter: Arc<AtomicU64>,
}

struct BenchResSpec;

impl ResourceSpec<BenchRes, Arc<AtomicU64>, ()> for BenchResSpec {
    const TYPE_NAME: &'static str = "BenchRes";

    fn init(counter: Arc<AtomicU64>) -> Result<BenchRes, ()> {
        Ok(BenchRes { counter })
    }

    fn close(resource: BenchRes) {
        resource.counter.fetch_add(1, Ordering::Relaxed);
    }
}

fn log_rep(rep: &ScalingReport) {
    println!(
        "[r9_perceus_resources_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

#[test]
fn r9_perceus_resource_chain_linear_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "r9_res_chain_acquire_drop_1024_to_8192",
        1024,
        7,
        |n| (n, Arc::new(AtomicU64::new(0))),
        |(n, closed_ctr)| -> Result<u64, String> {
            closed_ctr.store(0, Ordering::Relaxed);
            let reg = ResourceRegistry::new();
            let mut tip = reg
                .acquire::<BenchRes, _, _, BenchResSpec>(Arc::clone(closed_ctr))
                .map_err(|()| "init".to_owned())?;
            for _ in 1..*n {
                let next = reg
                    .acquire_with_deps::<BenchRes, _, _, BenchResSpec>(
                        Arc::clone(closed_ctr),
                        vec![tip.erase()],
                    )
                    .map_err(|()| "init".to_owned())?;
                drop(tip);
                tip = next;
            }
            drop(tip);
            assert!(reg.is_conserved(), "resource leak detected");
            let total = closed_ctr.load(Ordering::Relaxed);
            assert_eq!(total, *n as u64);
            Ok(black_box(total))
        },
    )?;
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
        if let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "bytes {:.2}x > {PREFERRED_RATIO:.2}x",
                br
            );
        }
    }
    Ok(())
}

#[test]
fn r9_perceus_close_once_and_policy_o1_expect_zero_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "r9_res_close_once_is_closed_o1_256_to_2048",
        256,
        9,
        |n| {
            let ctr = Arc::new(AtomicU64::new(0));
            let reg = ResourceRegistry::new();
            let mut handles = Vec::with_capacity(n);
            for _ in 0..n {
                if let Ok(h) = reg.acquire::<BenchRes, _, _, BenchResSpec>(Arc::clone(&ctr)) {
                    let _ = h.close();
                    handles.push(h);
                }
            }
            assert_eq!(handles.len(), n);
            handles
        },
        |handles| {
            let idx = black_box(handles.len() - 1);
            let h = black_box(&handles[idx]);
            let mut acc = 0u64;
            for _ in 0..128 {
                let cur = black_box(h);
                let closed = u64::from(cur.is_closed());
                let noop = u64::from(!cur.close());
                let idemp = black_box(WriteIdempotencyPolicy::IDEMPOTENT_WRITE);
                let non_idemp = black_box(WriteIdempotencyPolicy::NON_IDEMPOTENT_WRITE);
                let ok = u64::from(idemp.allows_retry_or_hedge());
                let bad = u64::from(!non_idemp.allows_retry_or_hedge());
                acc = acc.wrapping_add(closed + noop + ok + bad);
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn r9_perceus_resources_negative_controls() -> TestRes {
    let quad = check_scaling(
        "r9_res_neg_quad",
        64,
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "r9_res_neg_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r9_res_neg_sublinear",
        1024,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 1u64;
            for &x in xs {
                acc = acc.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(x);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
