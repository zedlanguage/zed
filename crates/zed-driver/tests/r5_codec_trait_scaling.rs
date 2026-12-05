//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R5-01b/codec-trait` prelude
//! scanning and demand-driven linking in `zed-driver`:
//! 1. `O(|source|)` `might_reference_embedded_prelude` fast scan with `codec.zed`
//!    registered (`256 -> 2,048` functions, `<= 9.0x` RetiredInstructions, `0 -> 0 B`
//!    `BytesExpectation::ExpectZero`),
//! 2. `O(|source|)` `prepare_source_with_prelude` demand-driven codec linking
//!    (`1,024 -> 8,192` functions, `<= 9.0x` RetiredInstructions & heap bytes, `MustAllocate`,
//!    proving zero quadratic prelude re-parsing while dominating fixed prelude setup),
//! 3. Explicit quadratic (`WorkLimitExceeded`) and `ExpectZero` (`UnexpectedAllocation`)
//!    negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_driver::{might_reference_embedded_prelude, prepare_source_with_prelude};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r5_codec_trait_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
fn prelude_codec_scan_and_linking_scale_linearly_with_negative_controls() -> TestRes {
    // 1. Zero-allocation `O(|source|)` fast-path prelude scan (`256 -> 2,048` fns, `0 -> 0 B`).
    let scan_rep = check_scaling(
        "zed_driver_might_reference_prelude_with_codec_256_to_2048",
        256,
        5,
        |n| {
            let mut src = String::with_capacity(n * 48);
            for i in 0..n {
                let _ = writeln!(src, "fn_{i}(x: int, y: int) -> int = x + y + {i};");
            }
            src
        },
        |src| {
            let hit = might_reference_embedded_prelude(src);
            assert!(!hit, "non-prelude source must stay on fast path");
            black_box(hit)
        },
    )?;
    log_report(&scan_rep);
    scan_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    scan_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        scan_rep.work_ratio <= PREFERRED_RATIO,
        "prelude fast scan work {:.2}x > {PREFERRED_RATIO:.1}x",
        scan_rep.work_ratio
    );

    // 2. Demand-driven `prepare_source_with_prelude` referencing `codec_class_meet`
    //    across `1,024 -> 8,192` functions (`<= 9.0x`, proving zero quadratic prelude re-parsing
    //    while linear user work dominates fixed `O(1)` embedded prelude parsing).
    let link_rep = check_scaling_allocating(
        "zed_driver_prepare_prelude_with_codec_1024_to_8192",
        1_024,
        5,
        |n| {
            let mut src = String::with_capacity(n * 80);
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "mix_{i}(a: CodecClass, b: CodecClass) -> CodecClass = codec_class_meet(a, b);"
                );
            }
            src
        },
        |src| {
            let prep = prepare_source_with_prelude(src, true);
            assert!(prep.prelude_used);
            black_box((prep.included_decls, prep.source.len()))
        },
    )?;
    log_report(&link_rep);
    link_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    link_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        link_rep.work_ratio <= PREFERRED_RATIO,
        "prelude codec linking work {:.2}x > {PREFERRED_RATIO:.1}x",
        link_rep.work_ratio
    );
    if let Some(br) = link_rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "prelude codec linking bytes {br:.2}x > {PREFERRED_RATIO:.1}x"
        );
    }

    // 3. Explicit quadratic negative control proving `> 10.5x` fails with `WorkLimitExceeded`.
    let quad = check_scaling(
        "zed_driver_codec_prelude_quadratic_negative_control",
        256,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add(black_box(x ^ y));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad:?}"
    );

    // 4. Explicit `ExpectZero` negative control proving unexpected allocation is rejected.
    let alloc_neg = check_scaling_allocating(
        "zed_driver_codec_prelude_expect_zero_negative_control",
        256,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(
        alloc_neg
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocating closure must fail BytesExpectation::ExpectZero"
    );
    Ok(())
}
