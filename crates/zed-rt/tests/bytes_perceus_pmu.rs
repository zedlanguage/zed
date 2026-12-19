//! Core-0 Hardware-PMU `1x -> 8x` Scaling & Speedup Suite (§6.0 UMP-8):
//! - Proves Perceus `rc == 1` amortized `2x` growth in `bytes_concat_inner` scales `O(N)`
//!   (`<= 9.0x` retired instructions & heap bytes) with `>= 5x` speedup at `N = 2048` vs
//!   persistent COW (`rc >= 2`, `O(N^2)` copy-every-step).
//! - Proves `bytes_with_cap` + `bytes_push_{byte,u32_le,u64_le}` scale `O(N)` and
//!   `bytes_get_{u32_le,u64_le}` scale `O(1)` (`<= 1.5x`, `0 B` heap allocation).
//! - Verifies all 3 fail-closed negative controls (`WorkLimitExceeded`,
//!   `UnexpectedAllocation`, `UnexpectedZeroBytes`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, WorkMetric,
    black_box, check_scaling, measure_with_threads,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn ump8_core0_pmu_bytes_concat_linear_scaling_and_speedup() -> TestRes {
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let chunk = ctx.borrow_mut().heap.alloc_bytes_owned(&[1u8; 16])?;
    let small: usize = 256;

    // 1. Perceus rc==1 unique `acc' = acc ++ chunk` (`N = 256 -> 2048`): O(N) (<= 9.0x).
    let fast_rep = check_scaling(
        "ump8_rt_concat_unique_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let mut c = ctx.borrow_mut();
            let mut acc = c
                .heap
                .alloc_bytes_owned(&[])
                .unwrap_or_else(|_| OwnedWord::unit());
            for _ in 0..n {
                if let Ok(next) = c.heap.bytes_concat_owned(&acc, &chunk) {
                    let _ = c.heap.release(acc);
                    acc = next;
                }
            }
            let v = c.heap.bytes_get_u32_le_owned(&acc, 0).unwrap_or(0);
            let _ = c.heap.release(acc);
            black_box(v)
        },
    )?;

    // 2. Old O(N^2) copy-every-step baseline via persistent shared snapshot (`rc == 2`).
    let slow_err = check_scaling(
        "ump8_rt_concat_cow_quadratic_baseline",
        small,
        3,
        |n| n,
        |&n| {
            let mut c = ctx.borrow_mut();
            let mut acc = c
                .heap
                .alloc_bytes_owned(&[])
                .unwrap_or_else(|_| OwnedWord::unit());
            let mut snapshots: Vec<OwnedWord> = Vec::with_capacity(n);
            for _ in 0..n {
                if let Ok(next) = c.heap.bytes_concat_owned(&acc, &chunk) {
                    snapshots.push(acc);
                    acc = next;
                }
            }
            for snap in snapshots {
                let _ = c.heap.release(snap);
            }
            let v = c.heap.bytes_get_u32_le_owned(&acc, 0).unwrap_or(0);
            let _ = c.heap.release(acc);
            black_box(v)
        },
    );
    assert!(
        matches!(
            slow_err,
            Err(BenchError::WorkLimitExceeded { .. } | BenchError::BytesLimitExceeded { .. })
        ),
        "expected O(N^2) COW baseline to exceed scaling limits, got {slow_err:?}"
    );
    let (_, fast_sample) = measure_with_threads(|| {
        let mut c = ctx.borrow_mut();
        let mut acc = c
            .heap
            .alloc_bytes_owned(&[])
            .unwrap_or_else(|_| OwnedWord::unit());
        for _ in 0..(small * 8) {
            if let Ok(next) = c.heap.bytes_concat_owned(&acc, &chunk) {
                let _ = c.heap.release(acc);
                acc = next;
            }
        }
        let v = c.heap.bytes_get_u32_le_owned(&acc, 0).unwrap_or(0);
        let _ = c.heap.release(acc);
        black_box(v)
    })?;
    assert_eq!(fast_sample.metric, WorkMetric::RetiredInstructions);
    let (_, slow_sample) = measure_with_threads(|| {
        let mut c = ctx.borrow_mut();
        let mut acc = c
            .heap
            .alloc_bytes_owned(&[])
            .unwrap_or_else(|_| OwnedWord::unit());
        let mut snapshots: Vec<OwnedWord> = Vec::with_capacity(small * 8);
        for _ in 0..(small * 8) {
            if let Ok(next) = c.heap.bytes_concat_owned(&acc, &chunk) {
                snapshots.push(acc);
                acc = next;
            }
        }
        let v = c.heap.bytes_get_u32_le_owned(&acc, 0).unwrap_or(0);
        for snap in snapshots {
            let _ = c.heap.release(snap);
        }
        let _ = c.heap.release(acc);
        black_box(v)
    })?;
    assert_eq!(slow_sample.metric, WorkMetric::RetiredInstructions);
    let work_speedup = slow_sample.work as f64 / fast_rep.work_large.max(1) as f64;
    let wall_speedup = slow_sample.nanos as f64 / fast_sample.nanos.max(1) as f64;
    let bytes_saved = slow_sample.bytes as f64 / fast_rep.bytes_large.max(1) as f64;
    eprintln!(
        concat!(
            "[ump8-concat@2048] metric={:?} unique_work={}->{} ({:.2}x) ",
            "bytes={}->{} ({:.2}x) cow_o_n2_work={} cow_o_n2_bytes={} ",
            "work_speedup={:.2}x wall_speedup={:.2}x (fast={}ns slow={}ns) ",
            "bytes_reduction={:.1}x",
        ),
        fast_rep.metric,
        fast_rep.work_small,
        fast_rep.work_large,
        fast_rep.work_ratio,
        fast_rep.bytes_small,
        fast_rep.bytes_large,
        fast_rep.bytes_ratio.unwrap_or(0.0),
        slow_sample.work,
        slow_sample.bytes,
        work_speedup,
        wall_speedup,
        fast_sample.nanos,
        slow_sample.nanos,
        bytes_saved,
    );
    fast_rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        fast_rep.work_ratio <= PREFERRED_RATIO,
        "expected <= {PREFERRED_RATIO}x work, got {:.2}x",
        fast_rep.work_ratio
    );
    fast_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        fast_rep.bytes_ratio.unwrap_or(0.0) <= PREFERRED_RATIO,
        "expected <= {PREFERRED_RATIO}x bytes, got {:.2}x",
        fast_rep.bytes_ratio.unwrap_or(0.0)
    );
    assert!(
        wall_speedup >= 5.0,
        "expected >= 5.0x wall speedup at N=2048 vs O(N^2), got {wall_speedup:.2}x"
    );

    ctx.borrow_mut().heap.release(chunk)?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    Ok(())
}

#[test]
fn ump8_core0_pmu_le_push_get_and_negative_controls() -> TestRes {
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let small: usize = 256;

    // 1. Pre-reserved `bytes_with_cap` + `bytes_push_{byte,u32_le,u64_le}`: O(N) & 1x alloc.
    let push_pre = check_scaling(
        "ump8_bytes_push_le_prereserved_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let mut c = ctx.borrow_mut();
            let mut b = c
                .heap
                .bytes_with_cap_owned(n * 13)
                .unwrap_or_else(|_| OwnedWord::unit());
            for i in 0..n {
                b = c
                    .heap
                    .bytes_push_byte_owned(b, (i & 0xFF) as u8)
                    .unwrap_or_else(|_| OwnedWord::unit());
                b = c
                    .heap
                    .bytes_push_u32_le_owned(b, i as u32)
                    .unwrap_or_else(|_| OwnedWord::unit());
                b = c
                    .heap
                    .bytes_push_u64_le_owned(b, (i as u64).wrapping_mul(0x9E37_79B9))
                    .unwrap_or_else(|_| OwnedWord::unit());
            }
            let out = c
                .heap
                .bytes_get_u64_le_owned(&b, (n - 1) * 13 + 5)
                .unwrap_or(0);
            let _ = c.heap.release(b);
            black_box(out)
        },
    )?;
    eprintln!(
        "[ump8-push-pre] metric={:?} work={}->{} ({:.2}x) bytes={}->{} ({:.2}x)",
        push_pre.metric,
        push_pre.work_small,
        push_pre.work_large,
        push_pre.work_ratio,
        push_pre.bytes_small,
        push_pre.bytes_large,
        push_pre.bytes_ratio.unwrap_or(0.0),
    );
    push_pre.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(push_pre.work_ratio <= PREFERRED_RATIO);
    push_pre.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(push_pre.bytes_ratio.unwrap_or(0.0) <= PREFERRED_RATIO);

    // 2. `bytes_get_u32_le` + `bytes_get_u64_le` O(1) random reads (0 B alloc).
    let get_rep = check_scaling(
        "ump8_bytes_get_le_o1_1x_to_8x",
        small,
        3,
        |n| {
            let data: Vec<u8> = (0..(n * 8)).map(|i| (i & 0xFF) as u8).collect();
            let buf = ctx
                .borrow_mut()
                .heap
                .alloc_bytes_owned(&data)
                .unwrap_or_else(|_| OwnedWord::unit());
            (n, buf)
        },
        |(n, buf)| {
            let c = ctx.borrow();
            let mut acc = 0u64;
            let off = (*n - 1) * 8;
            for _ in 0..256usize {
                let a = c.heap.bytes_get_u32_le_owned(buf, off).unwrap_or(0);
                let b = c.heap.bytes_get_u64_le_owned(buf, off).unwrap_or(0);
                acc = acc.wrapping_add(u64::from(a)).wrapping_add(b);
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[ump8-get-le] metric={:?} work={}->{} ({:.2}x) bytes={}->{}",
        get_rep.metric,
        get_rep.work_small,
        get_rep.work_large,
        get_rep.work_ratio,
        get_rep.bytes_small,
        get_rep.bytes_large,
    );
    get_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    get_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    drop(ctx);

    // 3. All 3 fail-closed negative controls (LCG in neg_sub prevents LLVM O(1) folding).
    let neg_work = check_scaling(
        "ump8_neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                for j in 0..n {
                    s = s
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(((i ^ j) as u64) | 1);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "ump8_neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_zero = check_scaling(
        "ump8_neg_ctrl_unexpected_zero_bytes",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        neg_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
