//! Hardware-PMU `1x -> 8x` scaling and zero-allocation verification for the
//! GitHub Issue #6 parallel-fold and heartbeat work-quantum overhaul.

use std::cell::RefCell;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, WorkMetric,
    assert_bytes_ratio, assert_work_expectation, check_scaling, check_scaling_with_threads,
    measure_with_threads,
};
use zed_rt::abi::zed_rt_par_fold_seq_canonical;
use zed_rt::{
    HeartbeatConfig, HeartbeatScheduler, RtContext, Word, par_fold_carrier, par_fold_map,
    par_fold_op, par_fold_policy,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const EMPTY_ATOM: u32 = 41;
const TYPE_ERR_ATOM: u32 = 42;

fn mk_flags(policy: u8, carrier: u8, workers: u32) -> u32 {
    (u32::from(policy) << 4) | (u32::from(carrier) << 6) | ((workers & 0x1FF) << 16)
}

#[expect(unsafe_code, reason = "C-ABI test wrapper")]
fn call_seq(ctx: &mut RtContext, coll: Word, op: u8, flags: u32) -> Word {
    // SAFETY: `ctx` is exclusively borrowed and `coll` belongs to `ctx.heap`.
    unsafe { zed_rt_par_fold_seq_canonical(ctx, coll, op, flags, EMPTY_ATOM, TYPE_ERR_ATOM) }
}

#[test]
#[expect(unsafe_code, reason = "RtHeap raw Word PVec allocation in setup")]
fn issue6_pmu_scaling_and_zero_alloc_suite() -> Result<(), Box<dyn std::error::Error>> {
    // 1. Default Timed 4-worker 100k par_fold_map: 0 heap bytes & O(P) bounded promotions!
    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4))?;
    let big: Vec<i64> = (1..=100_000i64).collect();
    let (got, cold) =
        measure_with_threads(|| par_fold_map(&sched, &big, 0i64, &|&x| x, &|a, b| a + b))?;
    assert_eq!(got, 100_000i64 * 100_001 / 2);
    assert_eq!(
        cold.bytes, 0,
        "100k default-timed par_fold must allocate 0 heap bytes, got {}",
        cold.bytes
    );
    let st_cold = sched.stats();
    assert!(
        (1..=64).contains(&st_cold.promoted_tasks),
        "expected O(P) bounded promotions in 1..=64, got {}",
        st_cold.promoted_tasks
    );

    // 2. Default Timed 4-worker par_fold_map 1x -> 8x (16_384 -> 131_072):
    //    ExpectZero heap bytes & <= 9.0x RetiredInstructions!
    let before = sched.stats().promoted_tasks;
    let r_timed = check_scaling_with_threads(
        "issue6_timed_4w_par_fold_16k_to_128k",
        16_384,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |data| {
            par_fold_map(&sched, data, 0i64, &|&x| x.wrapping_mul(3) ^ 7, &|a, b| {
                a.wrapping_add(b)
            })
        },
    )?;
    let promoted = sched.stats().promoted_tasks - before;
    sched.shutdown();
    println!(
        "[issue6_scaling] timed 4w: {:?} work={:.2}x ({}->{}) bytes={}->{} promoted={promoted}",
        r_timed.metric,
        r_timed.work_ratio,
        r_timed.work_small,
        r_timed.work_large,
        r_timed.bytes_small,
        r_timed.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r_timed.metric, WorkMetric::RetiredInstructions);
    }
    assert_bytes_ratio(&r_timed, BytesExpectation::ExpectZero)?;
    assert_work_expectation(&r_timed, WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(r_timed.work_ratio <= PREFERRED_RATIO);
    assert!(
        (1..=256).contains(&promoted),
        "unexpected promoted={promoted}"
    );

    // 3. Zero-copy PVecRoot C-ABI fold 1x -> 8x (4_096 -> 32_768):
    //    <= 9.0x RetiredInstructions AND <= 32 KiB leaf headers (NOT 512 KiB full copy!).
    let f_w1 = mk_flags(par_fold_policy::CANONICAL_TREE, par_fold_carrier::AUTO, 1);
    let r_pv = check_scaling(
        "issue6_pvec_zerocopy_cabi_4k_to_32k",
        4_096,
        3,
        |n| {
            let mut c = RtContext::default();
            let words: Vec<Word> = (1..=n as i64).map(Word::int).collect();
            // SAFETY: `words` contains scalar integers only.
            let pv = unsafe { c.heap.alloc_pvec(&words) }.unwrap();
            let _ = call_seq(&mut c, pv, par_fold_op::ADD, f_w1);
            RefCell::new((c, pv))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (c, pv) = &mut *guard;
            let pv_w = *pv;
            black_box(
                call_seq(c, pv_w, par_fold_op::ADD, f_w1)
                    .as_int()
                    .unwrap_or(0),
            )
        },
    )?;
    println!(
        "[issue6_scaling] pvec zerocopy: {:?} work={:.2}x ({}->{}) bytes={}->{}",
        r_pv.metric,
        r_pv.work_ratio,
        r_pv.work_small,
        r_pv.work_large,
        r_pv.bytes_small,
        r_pv.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r_pv.metric, WorkMetric::RetiredInstructions);
    }
    assert_bytes_ratio(&r_pv, BytesExpectation::MustAllocate)?;
    assert_work_expectation(&r_pv, WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(r_pv.work_ratio <= PREFERRED_RATIO);
    assert!(
        r_pv.bytes_large <= 32_768,
        "zero-copy PVec 32k fold must allocate <= 32 KiB leaf headers (NOT 512 KiB copy!), got {}",
        r_pv.bytes_large
    );
    assert!(r_pv.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));

    // 4. Negative control: O(n^2) MUST fail WorkLimitExceeded!
    let neg = check_scaling(
        "issue6_quadratic_negative_control",
        256,
        2,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0i64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a ^ b));
                }
            }
            acc
        },
    );
    assert!(matches!(neg, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
