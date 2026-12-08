//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `zed_stage::decides` (`R7-03b/theories`):
//! 1. `O(N)` post-`mix` metered `@decides` reflection (`NormalizedPolyEq`, `64 -> 512`).
//! 2. `O(N)` `verify_chain_in_proof_kernel` (`128 -> 1,024` steps).
//! 3. `O(N)` `MonoidFlatten` + `ProofKernel::verify` (`64 -> 512` goals).
//! 4. `O(N)` `CommMonoidSort` + `ProofKernel::verify` (`64 -> 512` 8-leaf reverse-ordered AC goals).
//! 5. `O(1)` zero-alloc `ProofArtifactCache` lookup across provider swap (`512 -> 4,096`).
//! 6. Quadratic `O(n^2)` (including AC re-run negative control), `ExpectZero`, and `Sublinear` controls.

#![forbid(unsafe_code)]

#[path = "r7_decides_scaling/fixtures.rs"]
mod fixtures;

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_stage::decides::verify_chain_in_proof_kernel;

use self::fixtures::{
    build_cache_swap_fixture, build_comm_batch_fixture, build_kernel_chain_fixture,
    build_monoid_batch_fixture, build_poly_fixture, run_batch, run_one,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[{}] work={:.2}x ({} -> {} {:?}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.metric,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.1}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {br:.2}x > {PREFERRED_RATIO:.1}x",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn r7_decides_pmu_scaling_and_negative_controls() -> BenchRes {
    let r_poly = check_scaling(
        "decides_poly_reflect_64_to_512",
        64,
        3,
        build_poly_fixture,
        |p| {
            assert!(p.is_some());
            black_box(p.as_ref().map_or(0, run_batch))
        },
    )?;
    assert_linear(&r_poly)?;

    let r_chain = check_scaling(
        "decides_kernel_chain_verify_128_to_1024",
        128,
        3,
        build_kernel_chain_fixture,
        |prep| {
            let fx = prep.as_ref()?;
            let thm = verify_chain_in_proof_kernel(
                &fx.law_ctx,
                &fx.deriv,
                &fx.law_ids,
                &fx.empty_refl,
                None,
            );
            assert!(thm.is_ok());
            black_box(thm.ok())
        },
    )?;
    assert_linear(&r_chain)?;

    let r_mon = check_scaling(
        "decides_monoid_flatten_64_to_512",
        64,
        3,
        build_monoid_batch_fixture,
        |p| {
            assert!(p.is_some());
            black_box(p.as_ref().map_or(0, run_batch))
        },
    )?;
    assert_linear(&r_mon)?;

    let r_o1 = check_scaling(
        "decides_provider_swap_cache_o1_zero_alloc_512_to_4096",
        512,
        3,
        build_cache_swap_fixture,
        |prep| {
            let mut hits = 0usize;
            if let Some(ref fx) = *prep {
                let n = fx.swapped_key_digests.len();
                for q in 0..2_048usize {
                    let kd = fx.swapped_key_digests[(q * 19) % n];
                    hits += usize::from(fx.cache.lookup_by_key_digest(black_box(kd)).is_some());
                }
            }
            assert_eq!(hits, 2_048);
            black_box(hits)
        },
    )?;
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(r_chain.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(
        r_chain
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}

#[test]
fn decides_comm_monoid_sort_64_to_512() -> BenchRes {
    let r_ac = check_scaling(
        "decides_comm_monoid_sort_64_to_512",
        64,
        3,
        build_comm_batch_fixture,
        |prep| {
            assert!(prep.is_some());
            black_box(prep.as_ref().map_or(0, run_batch))
        },
    )?;
    assert_linear(&r_ac)?;

    let quad = check_scaling(
        "decides_comm_monoid_sort_neg_quadratic",
        8,
        2,
        build_comm_batch_fixture,
        |prep| {
            let mut total = 0usize;
            if let Some(ref fx) = *prep {
                for i in 0..fx.goals.len() {
                    for (goal, gd) in &fx.goals[..=i] {
                        run_one(fx, goal, *gd);
                        total += 1;
                    }
                }
            }
            black_box(total)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
