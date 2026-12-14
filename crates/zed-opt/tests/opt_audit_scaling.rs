//! Hardware-PMU `1x -> 8x` scaling test & negative controls for `zed-opt` audit fixes.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation,
    check_scaling,
};
use zed_opt::quant_gemm_fuse::{QuantOperand, quant_gemv_fused};
use zed_zir::NodeId;
use zed_zir::ml_kernel::{KernelShape, QuantCodec, QuantFormat, QuantKernelPlan, ReductionOrder};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn make_plan() -> QuantKernelPlan {
    QuantKernelPlan {
        theta: NodeId(0),
        update: NodeId(0),
        format: QuantFormat::I4,
        shape: KernelShape::Gemv,
        codec: QuantCodec {
            mask: 0x0f,
            codes_per_word: 2,
            zero_point: 8,
            lut: false,
        },
        block: 8,
        super_block: 0,
        lanes: 3,
        order: ReductionOrder::CanonicalBlockTree,
        row_parallel: true,
    }
}

fn build_fixture(rows: usize, cols: usize) -> (usize, Vec<i64>, Vec<f64>, Vec<f64>) {
    let total = rows * cols;
    let words = (0..total.div_ceil(2))
        .map(|w| (((w * 3 + 1) % 15) as i64) | ((((w * 5 + 2) % 15) as i64) << 4))
        .collect();
    let scales = (0..total.div_ceil(8).max(1))
        .map(|i| 0.25 + (i % 7) as f64 * 0.125)
        .collect();
    let x = (0..cols).map(|c| (c as f64) * 0.5 - 1.25).collect();
    (rows, words, scales, x)
}

#[test]
fn quant_gemv_fused_non_multiple_scales_linearly_1x_to_8x() -> TestRes {
    let plan = make_plan();
    let cols = 13_usize;
    let report = check_scaling(
        "quant_gemv_fused_non_multiple_256_to_2048",
        256,
        3,
        |rows| build_fixture(rows, cols),
        |(rows, words, scales, x)| {
            let op = QuantOperand {
                words,
                scales,
                super_scales: &[],
                lut: &[],
                rows: *rows,
                cols,
            };
            black_box(quant_gemv_fused(&plan, &op, x, 1).len())
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(report.work_ratio <= PREFERRED_RATIO);
    report.assert_bytes(BytesExpectation::MustAllocate)?;

    let neg_quad = check_scaling(
        "opt_audit_quadratic_neg_control",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i.wrapping_mul(j)) as u64);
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
        "opt_audit_expect_zero_neg_control",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1_u64; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
