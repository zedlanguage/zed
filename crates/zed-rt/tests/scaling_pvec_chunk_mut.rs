//! Hardware-PMU & heap-allocation `1x -> 8x` scaling benchmarks for
//! `PVEC_MODE_CHUNK_TREE` Perceus in-place `push` and `set` (`design/03-04 §4.5`).
//!
//! Fixtures are built strictly outside measured closures and returned by value so
//! `Drop` / `dec_rc` teardown runs strictly after PMU and allocator counters stop.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::{RtError, RtHeap, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SUBLINEAR_MAX: f64 = 2.0;

struct ChunkVecFixture {
    heap: RtHeap,
    root: Word,
    size: usize,
}

impl Drop for ChunkVecFixture {
    #[expect(unsafe_code, reason = "fixture teardown outside timed closure")]
    fn drop(&mut self) {
        // SAFETY: `self.root` belongs exclusively to `self.heap`.
        unsafe {
            assert_eq!(self.heap.dec_rc(self.root), Ok(()));
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

#[expect(unsafe_code, reason = "fixture setup outside timed closure")]
fn setup_chunk_fixture(total: usize, start: u64, end: u64) -> Result<ChunkVecFixture, RtError> {
    let mut heap = RtHeap::new();
    let items: Vec<Word> = (0..total as i64).map(Word::int).collect();
    // SAFETY: `items` are immediate integer Words allocated in local `heap`.
    unsafe {
        let base = heap.alloc_pvec(&items)?;
        let sliced = heap.pvec_slice(base, start, end)?;
        heap.dec_rc(base)?;
        let len = heap.pvec_len(sliced)? as usize;
        Ok(ChunkVecFixture {
            heap,
            root: sliced,
            size: len,
        })
    }
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[scaling_pvec_chunk_mut] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
#[expect(unsafe_code, reason = "measured closure exercises raw-Word pvec_push")]
fn rt_pvec_chunk_push_after_slice_scaling() -> TestRes {
    let rep = check_scaling_fresh(
        "rt_pvec_chunk_push_after_slice",
        2_048,
        3,
        |n| {
            let fx = setup_chunk_fixture(100, 1, 99);
            (fx, n)
        },
        |(fx_res, n)| -> Result<ChunkVecFixture, RtError> {
            let mut fx = fx_res?;
            // SAFETY: `fx.root` belongs exclusively to `fx.heap`.
            unsafe {
                for i in 0..n as i64 {
                    fx.root = fx.heap.pvec_push(fx.root, Word::int(i))?;
                }
            }
            Ok(black_box(fx))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO, "bytes ratio {br:.2}x > 9.0x");
    }
    // 16,384 pushes with in-place leaf fills & radix-32 growth MUST stay well below 64 B/push.
    assert!(
        rep.bytes_large <= 16_384 * 64,
        "chunk push allocated {} B for 16384 pushes (> 64 B/push)",
        rep.bytes_large
    );
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "measured closure exercises raw-Word pvec_set")]
fn rt_pvec_chunk_unique_set_by_size_scaling() -> TestRes {
    let rep = check_scaling_fresh(
        "rt_pvec_chunk_unique_set_by_size",
        2_048,
        3,
        |n| setup_chunk_fixture(n, 32, (n - 32) as u64),
        |fx_res| -> Result<ChunkVecFixture, RtError> {
            let mut fx = fx_res?;
            // SAFETY: `fx.root` belongs exclusively to `fx.heap`.
            unsafe {
                for i in 0..4_000usize {
                    let idx = ((i.wrapping_mul(131)) % fx.size) as u64;
                    fx.root = fx.heap.pvec_set(fx.root, idx, Word::int(i as i64))?;
                }
            }
            Ok(black_box(fx))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: SUBLINEAR_MAX,
    })?;
    Ok(())
}

#[test]
fn rt_pvec_chunk_scaling_negative_controls() -> TestRes {
    // Negative control A: linear scan MUST fail Sublinear(<= 2.0x).
    let neg_sub = check_scaling(
        "chunk_neg_linear_for_sublinear",
        512,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| black_box(xs.iter().copied().fold(0i64, i64::wrapping_add)),
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear {
            max_ratio: SUBLINEAR_MAX,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // Negative control B: allocating closure MUST fail ExpectZero.
    let neg_alloc = check_scaling(
        "chunk_neg_alloc_for_expect_zero",
        64,
        3,
        |n| n,
        |&n| black_box(vec![7u64; n]),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // Negative control C: O(n^2) loop MUST fail < 10.5x hard cap.
    let neg_quad = check_scaling(
        "chunk_neg_quadratic_hard_cap",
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
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 20.0
    ));
    Ok(())
}
