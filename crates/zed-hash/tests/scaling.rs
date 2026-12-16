//! `O(n log n)` 1x-vs-8x scaling tests for `zed-hash` measuring both retired
//! CPU instructions and allocated heap bytes via `zed-benchkit`.
//!
//! Because [`CountingAllocator`] tracks process-wide heap bytes, all scaling
//! benchmarks execute sequentially from one test entry point so concurrent test
//! threads cannot contaminate allocation counts.

use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_hash::{DetHasher, Digest, Domain, FxHashMap, Hasher, SplitMix64};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_linear_scaling(report: &ScalingReport, expect_heap_allocs: bool) {
    println!(
        "{}: metric={:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO,
        "{} work scaling exceeded limit: {:.2}x ({:?}: {} -> {})",
        report.name,
        report.work_ratio,
        report.metric,
        report.work_small,
        report.work_large
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work scaling exceeded preferred 9.0x target: {:.2}x",
        report.name,
        report.work_ratio
    );
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work did not scale linearly (possible DCE): {report:?}",
        report.name
    );
    if expect_heap_allocs {
        assert!(
            report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
            "{} expected CountingAllocator to observe positive heap allocations at both sizes",
            report.name
        );
        if let Some(br) = report.bytes_ratio {
            assert!(
                br < HARD_LIMIT_RATIO,
                "{} byte scaling exceeded limit: {:.2}x ({} -> {})",
                report.name,
                br,
                report.bytes_small,
                report.bytes_large
            );
            assert!(
                br <= PREFERRED_RATIO,
                "{} byte scaling exceeded preferred 9.0x target: {:.2}x",
                report.name,
                br
            );
        }
    } else {
        assert!(
            report.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
            "{} unexpectedly allocated bytes on heap: {report:?}",
            report.name
        );
    }
}

fn bench_framed_digest_batch() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_hash_framed_digest_batch",
        512,
        3,
        |n| {
            let mut rng = SplitMix64::new(0x5eed_1234);
            (0..n)
                .map(|i| {
                    let val = rng.next_u64();
                    let text = format!("node_{:08x}", rng.next_u32());
                    (i as u64, val as i64, text)
                })
                .collect::<Vec<_>>()
        },
        |records| {
            let mut digests = Vec::new();
            let mut prev = Digest::ZERO;
            for (idx, signed, label) in records {
                let mut h = Hasher::new(Domain::Zir);
                h.write_tag(1);
                h.write_u64(*idx);
                h.write_i64(*signed);
                h.write_str(label);
                h.write_digest(prev);
                prev = h.finish();
                digests.push(prev);
            }
            black_box(digests);
        },
    )?;
    assert_linear_scaling(&report, true);
    Ok(())
}

fn bench_framed_slice_streaming() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_hash_slice_streaming",
        2_048,
        3,
        |n| {
            let mut rng = SplitMix64::new(0xabcd_9876);
            (0..n).map(|_| rng.next_u64()).collect::<Vec<_>>()
        },
        |values| {
            let mut h = Hasher::new(Domain::KernelTerm);
            h.write_slice(values, |hasher, &v| hasher.write_u64(v));
            black_box(h.finish());
        },
    )?;
    assert_linear_scaling(&report, false);
    Ok(())
}

fn bench_det_hasher_and_fx_map() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_hash_det_and_fx_map",
        1_024,
        3,
        |n| {
            let mut rng = SplitMix64::new(0x0102_0304);
            (0..n)
                .map(|i| (format!("key_{:08x}", rng.next_u32()), i as u32))
                .collect::<Vec<_>>()
        },
        |entries| {
            let mut map: FxHashMap<u64, u32> = FxHashMap::default();
            for (key, val) in entries {
                let h = DetHasher::hash_one(key.as_str());
                map.insert(h, *val);
            }
            let mut sum = 0u64;
            for (key, _) in entries {
                let h = DetHasher::hash_one(key.as_str());
                if let Some(&v) = map.get(&h) {
                    sum = sum.wrapping_add(u64::from(v));
                }
            }
            black_box((map, sum));
        },
    )?;
    assert_linear_scaling(&report, true);
    Ok(())
}

#[test]
fn zed_hash_scaling_suite() -> Result<(), BenchError> {
    bench_framed_digest_batch()?;
    bench_framed_slice_streaming()?;
    bench_det_hasher_and_fx_map()?;
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    use zed_benchkit::{BenchError, BytesExpectation, black_box, check_scaling};
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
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
        "neg_ctrl_alloc",
        64,
        2,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
