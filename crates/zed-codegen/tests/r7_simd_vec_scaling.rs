//! Hardware-PMU `1x -> 8x` scaling benchmarks for native Cranelift JIT SIMD,
//! 3-region boundary-unswitched stencil, hoisted Euclidean `FastDiv`, and
//! canonical binary-tree reduction kernels (`R7-02b/simd-vec`,
//! `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Uses borrowed pre-allocated fixtures (`check_scaling`) with ZERO setup or
//! teardown noise inside measured closures (`ExpectZero` `0 -> 0 B` heap allocs!).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::OptLevel;
use zed_codegen::simd::{
    FastDivParams, SimdElem, SimdKernelOp, SimdKernelPlan, SimdTailMode, compile_simd_kernel_jit,
};
use zed_codegen::strategy::TargetKind;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct F64PairFixture {
    src: Vec<f64>,
    dst: RefCell<Vec<f64>>,
}

struct FastDivFixture {
    src: Vec<i64>,
    quo: RefCell<Vec<i64>>,
    rem: RefCell<Vec<i64>>,
}

fn build_f64_fixture(n: usize) -> F64PairFixture {
    let src: Vec<f64> = (0..n).map(|i| (i as f64) * 0.25 + 1.0).collect();
    F64PairFixture {
        src,
        dst: RefCell::new(vec![0.0f64; n]),
    }
}

fn build_fastdiv_fixture(n: usize) -> FastDivFixture {
    let src: Vec<i64> = (0..n).map(|i| ((i as i64) * 97_531) - 1_000_000).collect();
    FastDivFixture {
        src,
        quo: RefCell::new(vec![0i64; n]),
        rem: RefCell::new(vec![0i64; n]),
    }
}

fn assert_linear_zero_alloc(report: &ScalingReport) -> Result<(), BenchError> {
    println!(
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
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    Ok(())
}

fn assert_constant_zero_alloc(report: &ScalingReport) -> Result<(), BenchError> {
    println!(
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
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn r7_codegen_simd_vec_pmu_scaling_suite() -> BenchRes {
    let k_map = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "bench_map_f64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::MapAffine {
                elem: SimdElem::F64,
                scale_bits: 1.75f64.to_bits(),
                bias_bits: 0.5f64.to_bits(),
                tail: SimdTailMode::ScalarEpilogue,
            },
            false,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_stencil = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "bench_stencil_f64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::Stencil1D3Pt {
                elem: SimdElem::F64,
                w_left_bits: 0.25f64.to_bits(),
                w_center_bits: 0.5f64.to_bits(),
                w_right_bits: 0.25f64.to_bits(),
                tail: SimdTailMode::ScalarEpilogue,
            },
            false,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_fastdiv = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "bench_fastdiv_1000003",
            TargetKind::X86_64Avx2,
            SimdKernelOp::FastDivLoop {
                params: FastDivParams::compute(1_000_003)?,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_reduce = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "bench_reduce_f64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::CanonicalTreeReduceSum {
                elem: SimdElem::F64,
            },
            false,
            true,
        )?,
        OptLevel::Speed,
    )?;

    // 1. O(N) JIT SIMD MapAffine execution (ExpectZero 0 -> 0 B).
    let r_map = check_scaling(
        "jit_simd_map_affine_f64_2048_to_16384",
        2_048,
        8,
        build_f64_fixture,
        |fix| {
            let mut dst = fix.dst.borrow_mut();
            assert!(k_map.exec_unary_f64(&fix.src, &mut dst).is_ok());
            black_box(dst[dst.len() - 1])
        },
    )?;
    assert_linear_zero_alloc(&r_map)?;

    // 2. O(N) JIT 3-region boundary-unswitched Stencil1D3Pt execution (ExpectZero 0 -> 0 B).
    let r_st = check_scaling(
        "jit_simd_stencil_3region_f64_2048_to_16384",
        2_048,
        8,
        build_f64_fixture,
        |fix| {
            let mut dst = fix.dst.borrow_mut();
            assert!(k_stencil.exec_unary_f64(&fix.src, &mut dst).is_ok());
            black_box(dst[dst.len() - 1])
        },
    )?;
    assert_linear_zero_alloc(&r_st)?;

    // 3. O(N) JIT hoisted Euclidean FastDivLoop execution (ExpectZero 0 -> 0 B).
    let r_fd = check_scaling(
        "jit_fastdiv_loop_i64_2048_to_16384",
        2_048,
        8,
        build_fastdiv_fixture,
        |fix| {
            let mut q = fix.quo.borrow_mut();
            let mut r = fix.rem.borrow_mut();
            assert!(k_fastdiv.exec_fastdiv_i64(&fix.src, &mut q, &mut r).is_ok());
            black_box((q[q.len() - 1], r[r.len() - 1]))
        },
    )?;
    assert_linear_zero_alloc(&r_fd)?;

    // 4. O(N) JIT CanonicalTreeReduceSum execution (ExpectZero 0 -> 0 B).
    let r_red = check_scaling(
        "jit_canonical_tree_reduce_f64_2048_to_16384",
        2_048,
        8,
        build_f64_fixture,
        |fix| {
            let sum = k_reduce.exec_reduce_f64(&fix.src);
            assert!(sum.is_ok());
            black_box(sum.ok())
        },
    )?;
    assert_linear_zero_alloc(&r_red)?;

    // 5. O(1) zero-allocation FastDivParams::compute (<= 1.5x, ExpectZero 0 -> 0 B).
    let r_o1 = check_scaling(
        "codegen_fastdiv_compute_o1_zero_alloc_1024_to_8192",
        1_024,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for step in 0..256usize {
                let d = ((n + step) as i64) * 2 + 5;
                if let Ok(p) = FastDivParams::compute(d) {
                    acc = acc.wrapping_add(p.magic_mul);
                }
            }
            black_box(acc)
        },
    )?;
    assert_constant_zero_alloc(&r_o1)?;

    // 6. Negative controls (quadratic & ExpectZero violation).
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_codegen_simd_vec",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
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
        "neg_ctrl_alloc_under_expect_zero_codegen_simd_vec",
        64,
        8,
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
