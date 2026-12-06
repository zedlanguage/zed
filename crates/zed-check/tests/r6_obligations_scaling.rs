//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `zed_check::obligations` (`R6-03/discharge-ladder`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_allocating,
};
use zed_check::obligations::{CheckBuildPolicy, ObligationsReport, check_unit_obligations};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct UnitInput {
    n: usize,
    src: String,
    parsed: ParseOutput,
    interner: Interner,
}

fn build_obligations_unit(n: usize) -> UnitInput {
    let mut src = String::with_capacity(n * 192);
    src.push_str("@deprecated(use: \"add_v2\")\nadd_v1(a: int, b: int) -> int = a + b;\n");
    src.push_str("add_v2(a: int, b: int) -> int = a + b;\n");
    for i in 0..n {
        src.push_str(&format!(
            "@law\nlaw_{i}(a: int, b: int) -> bool = a + b == b + a;\n\
             @ensure(x + 0 == x)\n\
             fn_{i}(x: int) -> int = {{ assert(x >= 0, callLocation); add_v1(x, {i}) }};\n"
        ));
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty());
    UnitInput {
        n,
        src,
        parsed,
        interner,
    }
}

struct LookupInput {
    report: ObligationsReport,
    key: Digest,
}

fn build_lookup_input(n: usize) -> LookupInput {
    let unit = build_obligations_unit(n);
    let report = check_unit_obligations(
        &unit.parsed.arena,
        &unit.parsed.top_decls,
        &unit.interner,
        Some(&unit.src),
        CheckBuildPolicy::DEFAULT,
    );
    let key = report.obligations[0].obligation_digest;
    LookupInput { report, key }
}

#[test]
fn obligations_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(V + E) linear scaling of `check_unit_obligations` across 16 -> 128 functions.
    //    Returns `ObligationsReport` so drop/teardown stays strictly outside the measured closure.
    let rep_lin = check_scaling_allocating(
        "obligations_check_unit_linear_16_to_128",
        16,
        5,
        build_obligations_unit,
        |unit| {
            let rep = check_unit_obligations(
                &unit.parsed.arena,
                &unit.parsed.top_decls,
                &unit.interner,
                Some(&unit.src),
                CheckBuildPolicy::DEFAULT,
            );
            assert!(rep.is_ok());
            assert_eq!(rep.obligations.len(), unit.n * 2);
            assert_eq!(rep.deprecated_sites.len(), unit.n);
            assert!(rep.deprecated_sites.iter().all(|s| s.repair.is_some()));
            rep
        },
    )?;
    rep_lin.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    eprintln!(
        "[obligations_check_unit_linear_16_to_128] work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep_lin.work_ratio,
        rep_lin.work_small,
        rep_lin.work_large,
        rep_lin.bytes_ratio,
        rep_lin.bytes_small,
        rep_lin.bytes_large
    );

    // 2. O(1) zero-allocation digest lookup (`ExpectZero`).
    let rep_o1 = check_scaling(
        "obligations_lookup_o1_zero_alloc",
        16,
        5,
        build_lookup_input,
        |inp| {
            let mut hits = 0usize;
            for _ in 0..256 {
                if inp.report.lookup_obligation(inp.key).is_some() {
                    hits += 1;
                }
            }
            assert_eq!(hits, 256);
            hits
        },
    )?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[obligations_lookup_o1_zero_alloc] work={:.2}x ({} -> {}), bytes={} -> {} B",
        rep_o1.work_ratio,
        rep_o1.work_small,
        rep_o1.work_large,
        rep_o1.bytes_small,
        rep_o1.bytes_large
    );

    // 3. Negative control: quadratic O(n^2) scan MUST FAIL `< 10.5x`.
    let neg_quad = check_scaling(
        "obligations_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i + j) as u64) ^ 0x55);
                }
            }
            black_box(acc)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[obligations_neg_ctrl_quadratic] rejected as expected: {ratio:.2}x");
        }
        other => {
            return Err(
                format!("quadratic negative control unexpectedly passed: {other:?}").into(),
            );
        }
    }

    // 4. Negative control: `ExpectZero` MUST FAIL when allocating.
    let rep_alloc = check_scaling(
        "obligations_neg_ctrl_expect_zero",
        16,
        3,
        |n| n,
        |&n| (0..n).collect::<Vec<usize>>(),
    )?;
    assert!(
        matches!(
            rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control unexpectedly passed"
    );
    Ok(())
}
