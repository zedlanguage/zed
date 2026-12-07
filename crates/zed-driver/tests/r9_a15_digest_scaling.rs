//! Hardware-PMU `1x -> 8x` scaling verification for `P15 P0-1`:
//! `compute_word_digest` on heap closures with `k = 64 -> 512` captures scales strictly
//! linearly `O(k)` (`<= 9.0x` work & bytes, `MustAllocate`, `live_objects() == 0`), plus
//! negative controls proving `WorkBelowMinimum`, `WorkLimitExceeded`, and `UnexpectedAllocation`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_driver::live_patch::compute_word_digest;
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct ClosureFixture {
    rt: RtContext,
    closure: Option<OwnedWord>,
}

impl Drop for ClosureFixture {
    fn drop(&mut self) {
        if let Some(c) = self.closure.take() {
            let _ = self.rt.heap.release(c);
        }
        assert_eq!(self.rt.heap.live_objects(), 0, "ClosureFixture leaked heap");
    }
}

fn build_closure_fixture(k: usize) -> ClosureFixture {
    let mut rt = RtContext::default();
    let caps: Vec<OwnedWord> = (0..k as i64).map(OwnedWord::int).collect();
    let refs: Vec<&OwnedWord> = caps.iter().collect();
    let closure = rt.heap.alloc_closure_owned(0xCAFE_BABE, 2, &refs).ok();
    assert!(closure.is_some(), "alloc_closure_owned failed for k={k}");
    ClosureFixture { rt, closure }
}

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_a15_digest_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
fn r9_a15_p0_1_closure_digest_linear_64_to_512() -> BenchRes {
    let rep = check_scaling(
        "r9_a15_closure_digest_linear_64_to_512",
        64,
        8,
        build_closure_fixture,
        |fx| {
            let mut acc = 0u64;
            if let Some(ref cl) = fx.closure {
                for _ in 0..16 {
                    let d = compute_word_digest(&fx.rt.heap, cl);
                    assert!(d.is_ok(), "compute_word_digest failed: {d:?}");
                    if let Ok(dig) = d {
                        acc ^= u64::from(dig.as_bytes()[0]);
                    }
                }
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO && !rep.above_preferred);
    assert!(rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));
    Ok(())
}

#[test]
fn r9_a15_p0_1_closure_digest_negative_controls() -> BenchRes {
    let neg_const = check_scaling(
        "neg_ctrl_o1_stub_digest",
        64,
        8,
        build_closure_fixture,
        |fx| {
            let mut acc = 0u64;
            for _ in 0..16 {
                acc = acc.wrapping_add(u64::from(fx.closure.is_some()));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        neg_const.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));

    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_digest",
        64,
        6,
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
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_digest",
        64,
        6,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
