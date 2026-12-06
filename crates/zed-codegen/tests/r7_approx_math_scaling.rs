//! Hardware-PMU `1x -> 8x` scaling benchmarks for native Cranelift JIT
//! vectorized Remez minimax, PWL LUT, Newton–Raphson `rsqrt`/`rcp`, and
//! Strassen–Winograd bilinear kernels (`R7-02b/approx-math`,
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
use zed_codegen::approx_math::{
    ApproxBudget, ApproxDomain, ApproxFloatKind, BilinearKernelKind, NewtonFuncKind,
    PolyEvalScheme, RemezFuncKind, RemezSpec, compile_approx_kernel_jit, exec_approx_f64_jit,
    exec_bilinear_f64_jit, plan_bilinear_kernel, select_newton_plan, select_remez_plan,
    synthesize_pwl_lut,
};
use zed_codegen::strategy::TargetKind;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct UnaryF64Fixture {
    src: Vec<f64>,
    dst: RefCell<Vec<f64>>,
}

struct StrassenF64Fixture {
    a: Vec<f64>,
    b: Vec<f64>,
    out: RefCell<Vec<f64>>,
}

fn build_unary_fixture(n: usize) -> UnaryF64Fixture {
    let src: Vec<f64> = (0..n)
        .map(|i| 0.1 + 1.8 * ((i & 255) as f64 / 256.0))
        .collect();
    UnaryF64Fixture {
        src,
        dst: RefCell::new(vec![0.0f64; n]),
    }
}

fn build_strassen_fixture(n: usize) -> StrassenF64Fixture {
    let total = n * 4;
    let a: Vec<f64> = (0..total)
        .map(|i| -1.5 + 3.0 * ((i & 63) as f64 / 64.0))
        .collect();
    let b: Vec<f64> = (0..total)
        .map(|i| 0.5 + 1.5 * ((i & 63) as f64 / 64.0))
        .collect();
    StrassenF64Fixture {
        a,
        b,
        out: RefCell::new(vec![0.0f64; total]),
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
fn r7_codegen_approx_math_pmu_scaling_suite() -> BenchRes {
    let k_remez = compile_approx_kernel_jit(
        &select_remez_plan(
            "bench_remez_exp_f64",
            RemezSpec {
                func: RemezFuncKind::Exp,
                float_kind: ApproxFloatKind::F64,
                domain: ApproxDomain::new(-5.0, 5.0)?,
                budget: ApproxBudget::Rel(1e-7),
                scheme: PolyEvalScheme::Estrin,
            },
            TargetKind::X86_64Avx2,
            false,
        )?,
        OptLevel::Speed,
    )?;
    let k_pwl = compile_approx_kernel_jit(
        &synthesize_pwl_lut(
            "bench_pwl_gelu_f64",
            RemezFuncKind::Gelu,
            ApproxFloatKind::F64,
            ApproxDomain::new(-3.0, 3.0)?,
            ApproxBudget::Abs(1e-4),
            TargetKind::X86_64Avx2,
            false,
        )?,
        OptLevel::Speed,
    )?;
    let k_rsqrt = compile_approx_kernel_jit(
        &select_newton_plan(
            "bench_newton_rsqrt_f64",
            NewtonFuncKind::Rsqrt,
            ApproxFloatKind::F64,
            ApproxBudget::Rel(1e-5),
            TargetKind::X86_64Avx2,
            false,
        )?,
        OptLevel::Speed,
    )?;
    let k_strassen = compile_approx_kernel_jit(
        &plan_bilinear_kernel(
            "bench_strassen_f64",
            BilinearKernelKind::StrassenWinograd2x2F64,
            TargetKind::X86_64Avx2,
            true,
            false,
        )?,
        OptLevel::Speed,
    )?;

    // 1. O(N) JIT SIMD Remez Exp (Estrin) execution (ExpectZero 0 -> 0 B).
    let r_remez = check_scaling(
        "jit_simd_remez_exp_f64_2048_to_16384",
        2_048,
        8,
        build_unary_fixture,
        |fix| {
            let mut dst = fix.dst.borrow_mut();
            assert!(exec_approx_f64_jit(&k_remez, &fix.src, &mut dst).is_ok());
            black_box(dst[dst.len() - 1])
        },
    )?;
    assert_linear_zero_alloc(&r_remez)?;

    // 2. O(N) JIT SIMD PWL LUT Gelu execution (ExpectZero 0 -> 0 B).
    let r_pwl = check_scaling(
        "jit_simd_pwl_gelu_f64_2048_to_16384",
        2_048,
        8,
        build_unary_fixture,
        |fix| {
            let mut dst = fix.dst.borrow_mut();
            assert!(exec_approx_f64_jit(&k_pwl, &fix.src, &mut dst).is_ok());
            black_box(dst[dst.len() - 1])
        },
    )?;
    assert_linear_zero_alloc(&r_pwl)?;

    // 3. O(N) JIT SIMD Newton-Raphson Rsqrt execution (ExpectZero 0 -> 0 B).
    let r_nr = check_scaling(
        "jit_simd_newton_rsqrt_f64_2048_to_16384",
        2_048,
        8,
        build_unary_fixture,
        |fix| {
            let mut dst = fix.dst.borrow_mut();
            assert!(exec_approx_f64_jit(&k_rsqrt, &fix.src, &mut dst).is_ok());
            black_box(dst[dst.len() - 1])
        },
    )?;
    assert_linear_zero_alloc(&r_nr)?;

    // 4. O(N) JIT Strassen-Winograd 2x2 f64 batch execution (ExpectZero 0 -> 0 B).
    let r_str = check_scaling(
        "jit_strassen_2x2_f64_batch_2048_to_16384",
        2_048,
        8,
        build_strassen_fixture,
        |fix| {
            let mut out = fix.out.borrow_mut();
            assert!(exec_bilinear_f64_jit(&k_strassen, &fix.a, &fix.b, &mut out).is_ok());
            black_box(out[out.len() - 1])
        },
    )?;
    assert_linear_zero_alloc(&r_str)?;

    // 5. O(1) zero-allocation budget validation & domain-elision check (<= 1.5x, ExpectZero).
    let r_o1 = check_scaling(
        "codegen_approx_budget_domain_check_o1_zero_alloc",
        1_024,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for step in 0..256u64 {
                let eps = 1e-6 * (1.0 + ((n as u64 + step) & 7) as f64);
                let b = ApproxBudget::Rel(eps);
                if b.validate(ApproxFloatKind::F64).is_ok()
                    && RemezFuncKind::Exp.fits_primary_domain(ApproxDomain { lo: -0.2, hi: 0.2 })
                {
                    acc = acc.wrapping_add(1);
                }
            }
            black_box(acc)
        },
    )?;
    assert_constant_zero_alloc(&r_o1)?;

    // 6. Negative controls (quadratic & ExpectZero violation).
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_codegen_approx_math",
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
        "neg_ctrl_alloc_under_expect_zero_codegen_approx_math",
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
