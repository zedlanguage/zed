//! Hardware-PMU `1x -> 8x` scaling benchmarks for [`zed_check::cost_check`]
//! (`R6-03/cost-plan`):
//! 1. `O(V + E)` iterative SCC + bottom-up cost derivation (`64 -> 512` annotated
//!    functions in a DAG, pre-parsed & pre-resolved outside the measured closure,
//!    `BytesExpectation::MustAllocate`, `<= 9.0x` preferred).
//! 2. Quadratic `O(n^2)` and allocating `ExpectZero` negative controls proving
//!    every scaling and zero-allocation check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, WorkExpectation,
    check_scaling,
};
use zed_check::cost_check::{CostCheckConfig, check_unit_cost_plan};
use zed_check::standard_prelude_with_collections;
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct CostUnitFixture {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
    fn_count: usize,
}

fn build_cost_unit_fixture(n: usize) -> CostUnitFixture {
    let mut src = String::with_capacity(n * 140 + 64);
    src.push_str("@cost(#required);\n");
    for i in 0..n {
        if i % 4 == 0 {
            src.push_str(&format!(
                "@cost(O(k), depth: O(log(k)))\nf_{i}(k: int) -> [int] = for j in 0..<k {{ j + {i} }};\n"
            ));
        } else {
            let prev = (i / 4) * 4;
            src.push_str(&format!(
                "@cost(O(k))\nf_{i}(k: int) -> [int] = f_{prev}(k);\n"
            ));
        }
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty());
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    CostUnitFixture {
        parsed,
        resolved,
        interner,
        fn_count: n,
    }
}

#[test]
fn cost_check_pmu_scaling_and_negative_controls() -> BenchRes {
    let report = check_scaling(
        "cost_check_unit_dag",
        64,
        3,
        build_cost_unit_fixture,
        |fx| {
            let rep = check_unit_cost_plan(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &fx.interner,
                CostCheckConfig::default(),
            );
            assert!(rep.ran_analysis);
            assert!(rep.is_ok());
            assert_eq!(rep.functions.len(), fx.fn_count);
            black_box(rep.functions.len())
        },
    )?;
    eprintln!(
        "[cost_check_unit_dag] work={:.2}x ({} -> {} {:?}), bytes={:?} ({} -> {} B)",
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.metric,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
        report.work_ratio
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes_ratio {br:.2}x exceeded preferred {PREFERRED_RATIO:.1}x"
        );
    }

    // Negative control 1: quadratic work MUST fail / exceed hard cap
    let quad = check_scaling(
        "neg_ctrl_quadratic_cost_check",
        160,
        3,
        |n| vec![1u64; n],
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad {
        Err(err) => eprintln!("[neg_ctrl_quadratic_cost_check] rejected as expected: {err}"),
        Ok(rep) => {
            assert!(
                rep.work_ratio > HARD_LIMIT_RATIO,
                "quadratic negative control must exceed {HARD_LIMIT_RATIO:.1}x, got {:.2}x",
                rep.work_ratio
            );
        }
    }

    // Negative control 2: ExpectZero MUST fail on allocating workload
    assert!(
        report.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "ExpectZero MUST reject allocating cost_check_unit_dag"
    );
    Ok(())
}
