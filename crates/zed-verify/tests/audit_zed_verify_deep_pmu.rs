//! Hardware-PMU `1x -> 8x` scaling verification for core `crates/zed-verify`
//! tiny-TCB primitives (`shrink_int_halving` `O(log |v|)` zero-alloc,
//! `shrink_collection_halving` `O(n)` halving, `decode_verify_cert` +
//! `validate_verify_cert` `O(n)`, and fail-closed quadratic + unexpected-allocation
//! negative controls).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-verify --test audit_zed_verify_deep_pmu --all-features -- --test-threads=1`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_hash::Digest;
use zed_num::Int;
use zed_verify::discharge::{shrink_collection_halving, shrink_int_halving};
use zed_verify::{
    AlgebraLawId, RewriteStep, StepJustification, VerifyCert, decode_verify_cert,
    encode_verify_cert, validate_verify_cert,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;
const LOG_HARD_LIMIT: f64 = 2.0;

fn assert_linear_report(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x exceeds hard cap {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work_ratio {:.2}x > preferred {PREFERRED_RATIO:.2}x (within hard cap)",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!(
            "{label}: bytes_ratio {br:.2}x exceeds hard cap {HARD_LIMIT_RATIO:.2}x"
        )
        .into());
    }
    Ok(())
}

fn build_verify_cert_chain(n_steps: usize) -> VerifyCert {
    let mut prev = Digest::from_bytes([1u8; Digest::LEN]);
    let mut steps = Vec::with_capacity(n_steps);
    for i in 0..n_steps {
        let mut next_bytes = [0u8; Digest::LEN];
        let v = (i as u64).wrapping_add(2);
        next_bytes[..8].copy_from_slice(&v.to_le_bytes());
        let after = Digest::from_bytes(next_bytes);
        steps.push(RewriteStep {
            before: prev,
            after,
            matched: vec![i as u32],
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        });
        prev = after;
    }
    VerifyCert {
        initial: Digest::from_bytes([1u8; Digest::LEN]),
        final_addr: prev,
        steps,
    }
}

#[test]
fn pmu_shrink_int_halving_logarithmic_1x_to_8x() -> BenchRes {
    // 1M -> 8M inline-Int halving: O(log |v|) steps (~20 vs ~23), zero heap allocation.
    let rep = check_scaling(
        "shrink_int_halving_1M_to_8M",
        1_000_000,
        RUNS,
        |n| {
            let init = Int::from(n as i64);
            let thresh = Int::from((n / 8 + 7) as i64);
            (init, thresh)
        },
        |(init, thresh)| {
            let (v, steps) = shrink_int_halving(init, |c| c >= thresh);
            black_box((v, steps))
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: LOG_HARD_LIMIT,
    })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[bench] shrink_int_halving_1M_to_8M: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    Ok(())
}

#[test]
fn pmu_shrink_collection_halving_linear_4096_to_32768() -> BenchRes {
    let rep = check_scaling(
        "shrink_collection_halving_4096_to_32768",
        4096,
        RUNS,
        |n| {
            let xs: Vec<u32> = (0u32..n as u32).collect();
            let target = (n as u32 * 3) / 5;
            (xs, target)
        },
        |(xs, target)| {
            let (v, steps) = shrink_collection_halving(xs, |slice| slice.contains(target));
            black_box((v, steps))
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("shrink_collection_halving_4096_to_32768", &rep)
}

#[test]
fn pmu_verify_cert_codec_and_validate_linear_64_to_512() -> BenchRes {
    let rep = check_scaling(
        "verify_cert_decode_validate_64_to_512",
        64,
        RUNS,
        |n| {
            let cert = build_verify_cert_chain(n);
            encode_verify_cert(&cert)
        },
        |bytes| {
            let decoded = decode_verify_cert(black_box(bytes));
            let ok = decoded.as_ref().map(validate_verify_cert).is_ok();
            black_box((decoded, ok))
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("verify_cert_decode_validate_64_to_512", &rep)
}

#[test]
fn pmu_negative_controls_fail_closed() -> BenchRes {
    // Negative control 1: deliberate O(n^2) loop must fail check_scaling with WorkLimitExceeded.
    let quad_res = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        RUNS,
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
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail with WorkLimitExceeded, got {quad_res:?}"
    );

    // Negative control 2: unexpected heap allocation must fail BytesExpectation::ExpectZero.
    let alloc_rep = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        64,
        RUNS,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    let alloc_check = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_check, Err(BenchError::UnexpectedAllocation { .. })),
        "expected allocation negative control to fail with UnexpectedAllocation, got {alloc_check:?}"
    );
    Ok(())
}
