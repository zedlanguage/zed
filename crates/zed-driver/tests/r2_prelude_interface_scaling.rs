//! Pinned hardware-PMU `1x -> 8x` scaling verification and negative controls
//! for the precompiled `PreludeInterface` (`R2-04/prelude-load`):
//!
//! 1. `O(1)` (`<= 1.5x`, `BytesExpectation::ExpectZero`, `0 -> 0 B`) precompiled
//!    prelude lookup on clean user files across an `8x` growing `PreludeInterface`
//!    (`64 -> 512` declarations), proving zero prelude re-parsing and zero heap
//!    allocations;
//! 2. Linear `1x -> 8x` (`<= 9.0x` work & heap bytes, `MustAllocate`) transitive
//!    demand extraction via `PreludeInterface::collect_transitive_decls` AND
//!    `prepare_source_with_custom_interface` over `64 -> 512` chained prelude
//!    declarations;
//! 3. Linear `1x -> 8x` (`<= 9.0x`, `MustAllocate`) deterministic binary
//!    `encode_binary` + `decode_binary` roundtrip over `64 -> 512` declarations;
//! 4. All three fail-closed negative controls: quadratic `WorkLimitExceeded`,
//!    allocating under `ExpectZero` (`UnexpectedAllocation`), and linear under
//!    `Sublinear` (`SublinearLimitExceeded`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_driver::{
    PreludeInterface, SyntaxMode, prepare_source_with_custom_interface,
    prepare_source_with_interface,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct SyntheticPreludeFixture {
    source: String,
    interface: PreludeInterface,
    entry_name: String,
}

/// Builds a synthetic prelude unit containing a chain of `n` functions
/// (`p_0` <- `p_1` <- ... <- `p_{n-1}`) so demanding `p_{n-1}` transitively
/// extracts all `n` declarations.
fn build_synthetic_prelude(n: usize) -> SyntheticPreludeFixture {
    let mut source = String::with_capacity(n * 48);
    let _ = writeln!(source, "local p_0(x: int) -> int = x + 1;");
    for i in 1..n {
        let vis = if i + 1 == n { "" } else { "local " };
        let prev = i - 1;
        let _ = writeln!(
            source,
            "{vis}p_{i}(x: int) -> int = {{ local v = p_{prev}(x); v + 1 }};"
        );
    }
    let specs: &[(&[&str], &str, &str)] = &[(&["bench", "prel"], "bench.prel", &source)];
    let interface = PreludeInterface::from_units(specs, 1);
    let entry_name = format!("p_{}", n - 1);
    SyntheticPreludeFixture {
        source,
        interface,
        entry_name,
    }
}

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r2_prelude_interface_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn precompiled_prelude_lookup_on_clean_files_is_o1_zero_alloc() -> BenchRes {
    let small = build_synthetic_prelude(64);
    let large = build_synthetic_prelude(512);
    let clean_user = "\
compute_a(x: int, y: int) -> int = x * 2 + y;
compute_b(n: int) -> int = compute_a(n, n + 3);
main() -> int = compute_b(21);
";

    let rep = check_scaling(
        "r2_prelude_interface_o1_clean_lookup_64_to_512",
        64,
        7,
        |n| n == 512,
        |&is_large| {
            let fix = if is_large { &large } else { &small };
            let srcs = [fix.source.as_str()];
            let mut hits = 0usize;
            for _ in 0..256 {
                let prep = prepare_source_with_custom_interface(
                    black_box(clean_user),
                    true,
                    SyntaxMode::DotAssign,
                    &fix.interface,
                    &srcs,
                );
                assert!(!prep.prelude_used);
                hits += usize::from(fix.interface.is_unary_public_func(black_box("p_0")));
                hits += usize::from(fix.interface.contains_public_export(black_box("missing")));
                hits += fix.interface.lookup_decls(black_box("missing")).len();
                hits += usize::from(fix.interface.content_hash().as_bytes()[0]);
            }
            black_box(hits)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )?;

    // Also verify zero-allocation clean lookup against the full 9-unit embedded interface.
    let embedded = zed_driver::build_embedded_prelude_interface();
    let rep_emb = check_scaling(
        "r2_prelude_embedded_interface_clean_zero_alloc",
        64,
        7,
        |n| n == 512,
        |&_is_large| {
            let mut acc = 0usize;
            for _ in 0..256 {
                let prep = prepare_source_with_interface(
                    black_box(clean_user),
                    true,
                    SyntaxMode::DotAssign,
                    &embedded,
                );
                assert!(!prep.prelude_used);
                acc += usize::from(embedded.is_unary_public_func(black_box("is_even")));
                acc += usize::from(embedded.is_unary_public_func(black_box("complex")));
            }
            black_box(acc)
        },
    )?;
    assert_report(
        &rep_emb,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )
}

#[test]
fn transitive_demand_extraction_and_binary_codec_scale_linearly_1x_to_8x() -> BenchRes {
    let small = build_synthetic_prelude(256);
    let large = build_synthetic_prelude(2_048);
    let user_small = format!("main() -> int = {}(1);\n", small.entry_name);
    let user_large = format!("main() -> int = {}(1);\n", large.entry_name);

    // 1. Pure O(V + E) transitive closure BFS on precompiled `PreludeInterface` (`256 -> 2,048`).
    let rep_bfs = check_scaling_allocating(
        "r2_prelude_collect_transitive_decls_256_to_2048",
        256,
        5,
        |n| n == 2_048,
        |&is_large| {
            let fix = if is_large { &large } else { &small };
            let mut out = Vec::new();
            fix.interface
                .collect_transitive_decls([black_box(fix.entry_name.as_str())], &mut out);
            assert_eq!(out.len(), fix.interface.decls().len());
            black_box(out)
        },
    )?;
    assert_report(
        &rep_bfs,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 2. End-to-end `prepare_source_with_custom_interface` DotAssign emission (`256 -> 2,048` decls).
    let rep_extract = check_scaling_allocating(
        "r2_prelude_transitive_demand_extract_256_to_2048",
        256,
        5,
        |n| n == 2_048,
        |&is_large| {
            let (fix, user) = if is_large {
                (&large, user_large.as_str())
            } else {
                (&small, user_small.as_str())
            };
            let srcs = [fix.source.as_str()];
            let prep = prepare_source_with_custom_interface(
                black_box(user),
                true,
                SyntaxMode::DotAssign,
                &fix.interface,
                &srcs,
            );
            assert!(prep.prelude_used);
            assert_eq!(prep.included_decls, fix.interface.decls().len());
            black_box((prep.included_decls, prep.source.len()))
        },
    )?;
    assert_report(
        &rep_extract,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 3. Deterministic binary encode + decode + BLAKE3 integrity verification (`256 -> 2,048` decls).
    let rep_codec = check_scaling_allocating(
        "r2_prelude_interface_binary_codec_256_to_2048",
        256,
        5,
        |n| n == 2_048,
        |&is_large| {
            let fix = if is_large { &large } else { &small };
            let encoded = fix.interface.encode_binary();
            let decoded = PreludeInterface::decode_binary(black_box(&encoded));
            assert!(decoded.is_ok(), "decode failed");
            black_box((encoded.len(), decoded.map(|d| d.decls().len())))
        },
    )?;
    assert_report(
        &rep_codec,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r2_prelude_interface_negative_controls_3_of_3() -> BenchRes {
    // 1. Quadratic loop must fail closed with `WorkLimitExceeded`.
    let quad = check_scaling(
        "r2_prelude_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // 2. Allocating closure must fail closed under `BytesExpectation::ExpectZero`.
    let alloc_rep = check_scaling(
        "r2_prelude_neg_alloc_under_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear loop must fail closed under `WorkExpectation::Sublinear`.
    let lin_rep = check_scaling(
        "r2_prelude_neg_linear_under_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 1;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) ^ 0x9e37_79b9_7f4a_7c15);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
