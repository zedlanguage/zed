//! Hardware-PMU & heap-allocation `1x -> 8x` scaling benchmarks for lazy-flat
//! `pvec_push` / `pvec_set` Perceus RC paths audited in RT-1, plus negative controls.
//!
//! Fixtures are constructed strictly outside measured closures and returned by value so
//! `Drop` / `dec_rc` teardown runs strictly after PMU and allocator counters stop.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_rt::{RtError, RtHeap, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SUBLINEAR_MAX: f64 = 1.5;

struct LazyFlatFixture {
    heap: RtHeap,
    root: Word,
}

impl Drop for LazyFlatFixture {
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
fn setup_lazy_flat(n: usize) -> Result<LazyFlatFixture, RtError> {
    let mut heap = RtHeap::new();
    let items: Vec<Word> = (0..n as i64).map(Word::int).collect();
    // SAFETY: `items` are immediate integer Words allocated in local `heap`.
    unsafe {
        let root = heap.alloc_pvec(&items)?;
        Ok(LazyFlatFixture { heap, root })
    }
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[audit_l5_rt_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
fn rt1_lazy_flat_push_linear_scaling() -> TestRes {
    let rep = check_scaling_fresh(
        "rt1_lazy_flat_push_linear",
        2_048,
        3,
        |n| (setup_lazy_flat(64), n),
        |(fx_res, n)| -> Result<LazyFlatFixture, RtError> {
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
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "measured closure exercises in-place pvec_set")]
fn rt1_lazy_flat_unique_set_zero_alloc_o1_scaling() -> TestRes {
    let rep = check_scaling_fresh(
        "rt1_lazy_flat_unique_set_o1",
        2_048,
        3,
        setup_lazy_flat,
        |fx_res| -> Result<LazyFlatFixture, RtError> {
            let mut fx = fx_res?;
            // SAFETY: `fx.root` is uniquely owned (`rc == 1`) in `fx.heap`.
            unsafe {
                for step in 0..1_024_u64 {
                    let idx = step % 64;
                    fx.root = fx.heap.pvec_set(fx.root, idx, Word::int(step as i64))?;
                }
            }
            Ok(black_box(fx))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= SUBLINEAR_MAX,
        "unique lazy-flat set should be O(1), got {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn rt1_scaling_negative_controls_prove_checks_can_fail() -> TestRes {
    // Negative control 1: quadratic O(n^2) work (~64x) must be rejected by `check_scaling_fresh`.
    let quad_res = check_scaling_fresh(
        "neg_ctrl_quadratic",
        128,
        3,
        |n| n,
        |n| -> Result<u64, RtError> {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(black_box(j)));
                }
            }
            Ok(black_box(acc))
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "negative control failed: expected WorkLimitExceeded, got {quad_res:?}"
    );

    // Negative control 2: zero-allocation linear loop must fail `BytesExpectation::MustAllocate`.
    let zero_alloc = check_scaling_fresh(
        "neg_ctrl_zero_alloc",
        1_024,
        3,
        |n| n,
        |n| -> Result<u64, RtError> {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                acc = acc.wrapping_add(black_box(i));
            }
            Ok(black_box(acc))
        },
    )?;
    log_report(&zero_alloc);
    assert!(
        zero_alloc
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "negative control failed: zero-alloc workload passed MustAllocate check"
    );
    Ok(())
}
