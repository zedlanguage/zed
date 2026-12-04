//! Hardware-PMU `1x -> 8x` scaling benchmark verifying that wide partial slices
//! (`1..=n/2`) of regular dense radix-32 `PVec`s scale in true `O(log n)` work
//! and heap bytes (`<= 2.0x` across `n = 4,096 -> 32,768`), paired with a
//! negative control proving an `O(k)` copying slice fails the `<= 2.0x` bound.
//!
//! All fixture setup and teardown happen strictly outside the metered closures.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation,
    check_scaling_fresh,
};
use zed_rt::{RtError, RtHeap, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct WideSliceFixture {
    heap: RtHeap,
    base: Word,
    items: Vec<Word>,
    n: usize,
    produced: Vec<Word>,
}

impl Drop for WideSliceFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture releases own RtHeap Words strictly post-PMU"
    )]
    fn drop(&mut self) {
        // SAFETY: Every Word stored in this fixture belongs exclusively to `self.heap`.
        unsafe {
            for w in self.produced.drain(..) {
                assert_eq!(self.heap.dec_rc(w), Ok(()));
            }
            if !self.base.is_unit() {
                assert_eq!(self.heap.dec_rc(self.base), Ok(()));
            }
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

#[expect(
    unsafe_code,
    reason = "benchmark fixture builds dense PVec on local RtHeap"
)]
fn setup_wide_slice_fixture(n: usize, iters: usize) -> Result<WideSliceFixture, RtError> {
    let mut heap = RtHeap::new();
    let items: Vec<Word> = (0..n as i64).map(Word::int).collect();
    // SAFETY: `items` contains inline scalar integers.
    let base = unsafe { heap.alloc_pvec(&items)? };
    Ok(WideSliceFixture {
        heap,
        base,
        items,
        n,
        produced: Vec::with_capacity(iters),
    })
}

fn log_report(report: &ScalingReport) {
    eprintln!(
        "[r3_r3_t2_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
}

#[test]
#[expect(
    unsafe_code,
    reason = "test benchmarks unsafe raw-Word RtHeap PVec wide slicing APIs"
)]
fn wide_dense_pvec_slice_scales_logarithmically_with_copy_negative_control()
-> Result<(), Box<dyn Error>> {
    const ITERS: usize = 64;

    // 1. Positive benchmark: dense radix-32 `PVec` wide slice `1..=n/2` (`n = 4_096 -> 32_768`)
    //    MUST stay <= 2.0x in BOTH hardware-PMU retired instructions AND heap bytes!
    let report = check_scaling_fresh(
        "rt_pvec_wide_dense_slice_1_to_half_n_log_n",
        4_096,
        3,
        |n| setup_wide_slice_fixture(n, ITERS).expect("setup_wide_slice_fixture"),
        |mut fx| {
            let start = 1u64;
            let end = (fx.n / 2 + 1) as u64;
            let expected_len = end - start;
            let mut acc = 0i64;
            // SAFETY: `fx.base` is a live dense PVec owned by `fx.heap`.
            unsafe {
                for _ in 0..ITERS {
                    let sl = fx
                        .heap
                        .pvec_slice(fx.base, start, end)
                        .expect("pvec_slice wide");
                    assert_eq!(fx.heap.pvec_len(sl).expect("pvec_len"), expected_len);
                    let first = fx.heap.pvec_get(sl, 0).expect("first");
                    let last = fx.heap.pvec_get(sl, expected_len - 1).expect("last");
                    acc = acc
                        .wrapping_add(first.as_int().unwrap_or(0))
                        .wrapping_add(last.as_int().unwrap_or(0));
                    fx.produced.push(sl);
                }
            }
            (fx, black_box(acc))
        },
    )?;
    log_report(&report);
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= 2.0,
        "wide dense PVec slice exceeded 2.0x work: {:.2}x",
        report.work_ratio
    );
    let br = report
        .bytes_ratio
        .expect("CountingAllocator must report non-zero allocation ratio");
    assert!(
        br <= 2.0,
        "wide dense PVec slice exceeded 2.0x heap bytes: {br:.2}x"
    );

    // 2. Negative control: an `O(k)` copying slice (`alloc_pvec(&items[1..=n/2])`) across
    //    the exact same `n = 4_096 -> 32_768` window MUST fail the `<= 2.0x` logarithmic bound!
    let neg_report = check_scaling_fresh(
        "rt_pvec_wide_copy_slice_negative_control",
        4_096,
        3,
        |n| setup_wide_slice_fixture(n, 4).expect("setup_wide_slice_fixture"),
        |mut fx| {
            let start = 1usize;
            let end = fx.n / 2 + 1;
            let mut acc = 0u64;
            // SAFETY: `fx.items` contains inline scalar integers.
            unsafe {
                for _ in 0..4 {
                    let copied = fx
                        .heap
                        .alloc_pvec(&fx.items[start..end])
                        .expect("alloc_pvec copy");
                    acc = acc.wrapping_add(fx.heap.pvec_len(copied).expect("len"));
                    fx.produced.push(copied);
                }
            }
            (fx, black_box(acc))
        },
    )?;
    log_report(&neg_report);
    let neg_work = neg_report.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 });
    assert!(
        matches!(neg_work, Err(BenchError::SublinearLimitExceeded { .. })),
        "expected O(k) copying slice negative control to fail <= 2.0x bound, got {neg_work:?}"
    );
    let neg_br = neg_report
        .bytes_ratio
        .expect("CountingAllocator must report bytes ratio on copy negative control");
    assert!(
        neg_br > 4.0,
        "expected O(k) copying slice bytes ratio > 4.0x, got {neg_br:.2}x"
    );
    Ok(())
}
