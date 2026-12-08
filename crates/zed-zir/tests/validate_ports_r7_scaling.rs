//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R7`/`R8`/`R9-CONV-ZIR`
//! parametric `validate_ports` (`O(V + E)`) and `prim_is_non_retaining_read`
//! (`O(1)` / `ExpectZero`) under `ZED_BENCH_REQUIRE_PMU=1`:
//! 1. `validate_ports_r7_polymorphic_direct_and_lambda_128_to_1024`:
//!    `128 -> 1,024` polymorphic `Direct` + known-`Lambda` `Indirect` + higher-order
//!    `ZirType::Function` calls alternating `State(io)` and `Int` (`WorkExpectation::Linear`,
//!    `BytesExpectation::MustAllocate`, `<= 9.0x` preferred / `< 10.5x` hard cap).
//! 2. `prim_is_non_retaining_read_zero_alloc_1024_to_8192`:
//!    `1,024 -> 8,192` table probes (`WorkExpectation::Linear`, `BytesExpectation::ExpectZero`).
//! 3. `validate_ports_r7_mutual_scc_ring_128_to_1024`:
//!    `128 -> 1,024` mutually recursive polymorphic SCC ring (`O(V + E)`).
//! 4. `validate_ports_r8_nested_gamma_root_consts_128_to_1024`:
//!    `D = T = 128 -> 1,024` nested Gamma branches with `T` outer root constants.
//! 5. `validate_ports_r9_nested_gamma_state_params_128_to_1024` &
//!    `validate_ports_r9_nested_gamma_root_unit_tokens_128_to_1024`:
//!    `D = T = 128 -> 1,024` nested Gamma branches consuming `T` outer `State`
//!    params or `T` distinct `RootPort` tokens (closing `R9-U5` `O(D * T)`).
//! 6. Explicit quadratic and `ExpectZero` negative controls proving every check can fail.

#![forbid(unsafe_code)]

#[path = "validate_ports_r7_scaling/builders.rs"]
mod builders;

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_zir::reuse_loop::prim_is_non_retaining_read;
use zed_zir::{PrimOp, validate_module};

use self::builders::{
    build_mutual_scc_ring_module, build_nested_gamma_root_consts_module,
    build_nested_gamma_state_tokens_module, build_poly_calls_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    eprintln!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn validate_ports_r7_polymorphic_direct_and_lambda_128_to_1024() -> BenchRes {
    let small = build_poly_calls_module(128)?;
    let large = build_poly_calls_module(1024)?;
    validate_module(&small)?;
    validate_module(&large)?;
    let report = check_scaling(
        "validate_ports_r7_poly_direct_lambda",
        128,
        3,
        |n| n == 128,
        |&is_small| {
            let m = if is_small { &small } else { &large };
            let res = validate_module(black_box(m));
            assert!(res.is_ok(), "validate_module failed: {res:?}");
            black_box(res)
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn prim_is_non_retaining_read_zero_alloc_1024_to_8192() -> BenchRes {
    let ops = [
        PrimOp::ArrayLen,
        PrimOp::TupleGet(0),
        PrimOp::SeqMake,
        PrimOp::SeqSort,
        PrimOp::ArraySet,
        PrimOp::MapRemove,
        PrimOp::SetUnion,
        PrimOp::ArraySlice,
    ];
    let report = check_scaling(
        "prim_is_non_retaining_read_zero_alloc",
        1024,
        3,
        |n| {
            (0..n)
                .map(|i| (ops[i & 7], i & 3))
                .collect::<Vec<(PrimOp, usize)>>()
        },
        |pairs| {
            let mut hits = 0usize;
            for &(op, slot) in pairs.iter() {
                if prim_is_non_retaining_read(black_box(op), black_box(slot)) {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    assert_linear(&report, BytesExpectation::ExpectZero)?;
    assert_eq!(report.bytes_small, 0);
    assert_eq!(report.bytes_large, 0);
    Ok(())
}

#[test]
fn validate_ports_r7_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "validate_ports_r7_quad_neg_ctrl",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs.iter() {
                for &b in xs.iter() {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail PMU hard limit (got {quad:?})"
    );

    let alloc_neg = check_scaling(
        "validate_ports_r7_expect_zero_neg_ctrl",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut out = Vec::with_capacity(xs.len());
            out.extend_from_slice(xs);
            black_box(out)
        },
    )?;
    assert!(matches!(
        alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn validate_ports_r7_mutual_scc_ring_128_to_1024() -> BenchRes {
    let small = build_mutual_scc_ring_module(128)?;
    let large = build_mutual_scc_ring_module(1024)?;
    validate_module(&small)?;
    validate_module(&large)?;
    let report = check_scaling(
        "validate_ports_r7_mutual_scc_ring",
        128,
        3,
        |n| n == 128,
        |&is_small| {
            let m = if is_small { &small } else { &large };
            let res = validate_module(black_box(m));
            assert!(res.is_ok(), "validate_module failed: {res:?}");
            black_box(res)
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn validate_ports_r8_nested_gamma_root_consts_128_to_1024() -> BenchRes {
    let small = build_nested_gamma_root_consts_module(128, 128)?;
    let large = build_nested_gamma_root_consts_module(1024, 1024)?;
    validate_module(&small)?;
    validate_module(&large)?;
    let report = check_scaling(
        "validate_ports_r8_nested_gamma_root_consts",
        128,
        3,
        |n| n == 128,
        |&is_small| {
            let m = if is_small { &small } else { &large };
            let res = validate_module(black_box(m));
            assert!(res.is_ok(), "validate_module failed: {res:?}");
            black_box(res)
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn check_nested_state_tokens(name: &str, use_root_unit_tokens: bool) -> BenchRes {
    let small = build_nested_gamma_state_tokens_module(128, 128, use_root_unit_tokens)?;
    let large = build_nested_gamma_state_tokens_module(1024, 1024, use_root_unit_tokens)?;
    validate_module(&small)?;
    validate_module(&large)?;
    let report = check_scaling(
        name,
        128,
        3,
        |n| n == 128,
        |&is_small| {
            let m = if is_small { &small } else { &large };
            let res = validate_module(black_box(m));
            assert!(res.is_ok(), "validate_module failed: {res:?}");
            black_box(res)
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn validate_ports_r9_nested_gamma_state_params_128_to_1024() -> BenchRes {
    check_nested_state_tokens("validate_ports_r9_nested_gamma_state_params", false)
}

#[test]
fn validate_ports_r9_nested_gamma_root_unit_tokens_128_to_1024() -> BenchRes {
    check_nested_state_tokens("validate_ports_r9_nested_gamma_root_unit_tokens", true)
}
