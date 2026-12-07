//! Hardware-PMU & heap-allocation `1x -> 8x` scaling benchmarks proving `O(1)`
//! bounded-quantum root drop (`<= 1.5x`, `0 -> 0 B`) and `O(n)` heartbeat drain
//! (`<= 9.0x`, `0 -> 0 B`) on [`RtHeap`] with wired [`RetireQueue`]
//! (`design/05-01 §2.9(2)`).

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::{RtError, RtHeap, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const CONSTANT_MAX: f64 = 1.5;

struct RetireFixture {
    heap: RtHeap,
    root: Option<Word>,
}

impl Drop for RetireFixture {
    #[expect(unsafe_code, reason = "fixture teardown outside timed closure")]
    fn drop(&mut self) {
        // SAFETY: Any live root belongs exclusively to `self.heap`.
        unsafe {
            if let Some(w) = self.root.take() {
                assert_eq!(self.heap.dec_rc(w), Ok(()));
            }
        }
        assert!(self.heap.retire_drain_all().is_ok());
        assert_eq!(self.heap.retire_pending(), 0);
        assert_eq!(self.heap.live_objects(), 0);
    }
}

#[expect(unsafe_code, reason = "fixture setup outside timed closure")]
fn setup_chain_fixture(n: usize, quantum: usize, pre_drop: bool) -> Result<RetireFixture, RtError> {
    let mut heap = RtHeap::new();
    heap.set_retire_quantum(quantum);
    let total_nodes = if pre_drop { n + quantum } else { n };
    // SAFETY: All allocated Words belong exclusively to `heap`.
    unsafe {
        let mut cur = heap.alloc_tuple(&[Word::int(0), Word::unit()])?;
        for i in 1..total_nodes {
            let next = heap.alloc_tuple(&[Word::int(i as i64), cur])?;
            heap.dec_rc(cur)?;
            cur = next;
        }
        if pre_drop {
            heap.dec_rc(cur)?;
            return Ok(RetireFixture { heap, root: None });
        }
        Ok(RetireFixture {
            heap,
            root: Some(cur),
        })
    }
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[retire_wiring_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
#[expect(unsafe_code, reason = "measured closure invokes raw-Word dec_rc")]
fn retire_wiring_release_root_bounded_quantum_o1() -> TestRes {
    let rep = check_scaling_fresh(
        "retire_wiring_release_root_bounded_quantum",
        1_024,
        3,
        |n| setup_chain_fixture(n, 64, false),
        |fx_res| -> Result<RetireFixture, RtError> {
            let mut fx = fx_res?;
            if let Some(root) = fx.root.take() {
                // SAFETY: `root` belongs exclusively to `fx.heap`.
                unsafe {
                    fx.heap.dec_rc(root)?;
                }
            }
            Ok(black_box(fx))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: CONSTANT_MAX,
    })?;
    Ok(())
}

#[test]
fn retire_wiring_heartbeat_full_drain_linear() -> TestRes {
    let rep = check_scaling_fresh(
        "retire_wiring_heartbeat_full_drain_linear",
        1_024,
        3,
        |n| setup_chain_fixture(n, 64, true),
        |fx_res| -> Result<RetireFixture, RtError> {
            let mut fx = fx_res?;
            while fx.heap.retire_pending() > 0 {
                let _ = fx.heap.retire_heartbeat_step(None, true, 64)?;
            }
            Ok(black_box(fx))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "negative control runs eager dec_rc")]
fn retire_wiring_negative_controls() -> TestRes {
    // Domain negative control: eager drop (`quantum = 0`) of the exact same 1024 -> 8192
    // tuple chain is O(n) and MUST FAIL Constant(<= 1.5x).
    let eager = check_scaling_fresh(
        "retire_wiring_neg_eager_drop_fails_o1",
        1_024,
        3,
        |n| setup_chain_fixture(n, 0, false),
        |fx_res| -> Result<RetireFixture, RtError> {
            let mut fx = fx_res?;
            if let Some(root) = fx.root.take() {
                // SAFETY: `root` belongs exclusively to `fx.heap`.
                unsafe {
                    fx.heap.dec_rc(root)?;
                }
            }
            Ok(black_box(fx))
        },
    )?;
    log_report(&eager);
    assert!(matches!(
        eager.assert_work(WorkExpectation::Sublinear {
            max_ratio: CONSTANT_MAX,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // Allocator negative control: allocating closure MUST fail ExpectZero.
    let neg_alloc = check_scaling(
        "retire_wiring_neg_alloc_for_expect_zero",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
