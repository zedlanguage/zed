//! Hardware-PMU `1x -> 8x` scaling benchmarks for native Cranelift JIT
//! quantized SIMD (`i1` XNOR-popcnt, `t1_58` base-3 LUT, `i4` T-MAC `swizzle`
//! LUT matvec, `i8` VNNI/SDOT wide dot) and `Fixed(m, n)` SIMD kernels
//! (`R7-02b/quant-lut`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Uses pre-allocated borrowed fixtures (`check_scaling`) with ZERO setup or
//! teardown noise inside measured closures (`ExpectZero` `0 -> 0 B` heap allocs).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::OptLevel;
use zed_codegen::quant_simd::{
    FixedBinOp, FixedFormat, FixedOverflowMode, Int8DotMode, LutQuantFormat, QuantKernelOp,
    QuantKernelPlan, TernaryPack, build_lut_matvec_tables, compile_quant_kernel_jit, pack_i1_bits,
    pack_lut_matvec_weights, pack_t1_58_base3,
};
use zed_codegen::strategy::TargetKind;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct BitPairFix {
    a: Vec<u8>,
    b: Vec<u8>,
    n_bits: usize,
}

struct Base3Fix {
    w: Vec<u8>,
    acts: Vec<i8>,
}

struct MatvecFix {
    rows: usize,
    n_groups: usize,
    packed_w: Vec<u8>,
    luts: Vec<u8>,
    out: RefCell<Vec<i32>>,
}

struct I8SuFix {
    a: Vec<i8>,
    b: Vec<u8>,
}

struct Fixed16Fix {
    a: Vec<i16>,
    b: Vec<i16>,
    out: RefCell<Vec<i16>>,
}

struct Fixed32Fix {
    a: Vec<i32>,
    b: Vec<i32>,
    out: RefCell<Vec<i32>>,
}

fn build_bit_pair(n_bits: usize) -> BitPairFix {
    let sa: Vec<i8> = (0..n_bits)
        .map(|i| if (i * 7 + 1) % 3 == 0 { 1 } else { -1 })
        .collect();
    let sb: Vec<i8> = (0..n_bits)
        .map(|i| if (i * 5 + 2) % 4 < 2 { 1 } else { -1 })
        .collect();
    let a = pack_i1_bits(&sa).unwrap_or_default();
    let b = pack_i1_bits(&sb).unwrap_or_default();
    assert_eq!(a.len(), n_bits.div_ceil(8));
    assert_eq!(b.len(), n_bits.div_ceil(8));
    BitPairFix { a, b, n_bits }
}

fn build_base3_fix(n: usize) -> Base3Fix {
    let trits: Vec<i8> = (0..n).map(|i| [-1i8, 0, 1][(i * 13 + 5) % 3]).collect();
    let acts: Vec<i8> = (0..n).map(|i| ((i * 29 + 7) & 0x7F) as i8 - 64).collect();
    let w = pack_t1_58_base3(&trits).unwrap_or_default();
    assert_eq!(w.len(), n.div_ceil(5));
    Base3Fix { w, acts }
}

fn build_matvec_fix(rows: usize) -> MatvecFix {
    let cols = 256usize;
    let raw_w: Vec<i8> = (0..rows * cols)
        .map(|i| (((i * 7 + 3) % 16) as i8) - 8)
        .collect();
    let acts: Vec<i8> = (0..cols)
        .map(|i| ((i * 19 + 11) % 127) as i8 - 60)
        .collect();
    let packed_w =
        pack_lut_matvec_weights(LutQuantFormat::I4, rows, cols, &raw_w).unwrap_or_default();
    let luts = build_lut_matvec_tables(LutQuantFormat::I4, &acts);
    assert_eq!(luts.len(), cols * 32);
    MatvecFix {
        rows,
        n_groups: cols,
        packed_w,
        luts,
        out: RefCell::new(vec![0i32; rows]),
    }
}

fn build_i8_su_fix(n: usize) -> I8SuFix {
    let a: Vec<i8> = (0..n).map(|i| ((i * 17 + 3) as u8) as i8).collect();
    let b: Vec<u8> = (0..n).map(|i| (i * 31 + 11) as u8).collect();
    I8SuFix { a, b }
}

fn build_fixed16_fix(n: usize) -> Fixed16Fix {
    let a: Vec<i16> = (0..n).map(|i| ((i as i32) * 193 - 15_000) as i16).collect();
    let b: Vec<i16> = (0..n)
        .map(|i| ((i as i32) * -157 + 12_000) as i16)
        .collect();
    Fixed16Fix {
        a,
        b,
        out: RefCell::new(vec![0i16; n]),
    }
}

fn build_fixed32_fix(n: usize) -> Fixed32Fix {
    let a: Vec<i32> = (0..n)
        .map(|i| (i as i32).wrapping_mul(97_531).wrapping_sub(50_000_000))
        .collect();
    let b: Vec<i32> = (0..n)
        .map(|i| (i as i32).wrapping_mul(-65_437).wrapping_add(40_000_000))
        .collect();
    Fixed32Fix {
        a,
        b,
        out: RefCell::new(vec![0i32; n]),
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
fn r7_quant_lut_pmu_scaling_suite() -> BenchRes {
    let k_i1 = compile_quant_kernel_jit(
        &QuantKernelPlan::new(
            "bench_i1_xnor",
            TargetKind::X86_64Avx2,
            QuantKernelOp::BinaryI1XnorDot,
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_b3 = compile_quant_kernel_jit(
        &QuantKernelPlan::new(
            "bench_t158_b3",
            TargetKind::X86_64Avx2,
            QuantKernelOp::TernaryT158LutDot {
                pack: TernaryPack::Base3FivePerByte,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_mv = compile_quant_kernel_jit(
        &QuantKernelPlan::new(
            "bench_i4_mv",
            TargetKind::X86_64Avx2,
            QuantKernelOp::QuantLutMatvec {
                format: LutQuantFormat::I4,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_i8 = compile_quant_kernel_jit(
        &QuantKernelPlan::new(
            "bench_i8_su",
            TargetKind::X86_64Avx2,
            QuantKernelOp::Int8WideDot {
                mode: Int8DotMode::SignedUnsigned,
                require_hw_vnni_sdot: false,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_f16 = compile_quant_kernel_jit(
        &QuantKernelPlan::new(
            "bench_fix_q1_15",
            TargetKind::X86_64Avx2,
            QuantKernelOp::FixedSimdBinOp {
                format: FixedFormat::Q1_15,
                op: FixedBinOp::Mul,
                overflow: FixedOverflowMode::Saturating,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_f32 = compile_quant_kernel_jit(
        &QuantKernelPlan::new(
            "bench_fix_q9_23",
            TargetKind::X86_64Avx2,
            QuantKernelOp::FixedSimdBinOp {
                format: FixedFormat::Q9_23,
                op: FixedBinOp::Mul,
                overflow: FixedOverflowMode::WrappingExact,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;

    // 1. #i1 XNOR-popcnt binary dot (65,536 -> 524,288 bits, ExpectZero 0 -> 0 B)
    let r_i1 = check_scaling(
        "jit_quant_i1_xnor_dot_65536_to_524288_bits",
        65_536,
        8,
        build_bit_pair,
        |fix| {
            let res = k_i1.exec_i1_xnor_dot(&fix.a, &fix.b, fix.n_bits);
            assert!(res.is_ok());
            black_box(res.ok())
        },
    )?;
    assert_linear_zero_alloc(&r_i1)?;

    // 2. #t1_58 Base3FivePerByte 1.6-bit swizzle LUT dot (4,000 -> 32,000 elems, ExpectZero)
    let r_b3 = check_scaling(
        "jit_quant_t1_58_base3_dot_4000_to_32000",
        4_000,
        8,
        build_base3_fix,
        |fix| {
            let res = k_b3.exec_t1_58_dot(&fix.w, &fix.acts);
            assert!(res.is_ok());
            black_box(res.ok())
        },
    )?;
    assert_linear_zero_alloc(&r_b3)?;

    // 3. #i4 T-MAC split-i16 swizzle LUT matvec (64 -> 512 rows x 256 cols, ExpectZero)
    let r_mv = check_scaling(
        "jit_quant_i4_lut_matvec_64x256_to_512x256",
        64,
        8,
        build_matvec_fix,
        |fix| {
            let mut out = fix.out.borrow_mut();
            let res =
                k_mv.exec_lut_matvec(fix.rows, fix.n_groups, &fix.packed_w, &fix.luts, &mut out);
            assert!(res.is_ok());
            black_box(out[out.len() - 1])
        },
    )?;
    assert_linear_zero_alloc(&r_mv)?;

    // 4. #i8/#u8 wide VNNI/SDOT dot (4,096 -> 32,768 elems, ExpectZero)
    let r_i8 = check_scaling(
        "jit_quant_i8_vnni_dot_4096_to_32768",
        4_096,
        8,
        build_i8_su_fix,
        |fix| {
            let res = k_i8.exec_i8_dot_su(&fix.a, &fix.b);
            assert!(res.is_ok());
            black_box(res.ok())
        },
    )?;
    assert_linear_zero_alloc(&r_i8)?;

    // 5. Fixed Q1.15 SIMD saturating ties-to-even mul (4,096 -> 32,768, ExpectZero)
    let r_f16 = check_scaling(
        "jit_quant_fixed_q1_15_mul_4096_to_32768",
        4_096,
        8,
        build_fixed16_fix,
        |fix| {
            let mut out = fix.out.borrow_mut();
            let res = k_f16.exec_fixed_i16(&fix.a, &fix.b, &mut out);
            assert!(res.is_ok());
            black_box(out[out.len() - 1])
        },
    )?;
    assert_linear_zero_alloc(&r_f16)?;

    // 6. Fixed Q9.23 SIMD ties-to-even mul (4,096 -> 32,768, ExpectZero)
    let r_f32 = check_scaling(
        "jit_quant_fixed_q9_23_mul_4096_to_32768",
        4_096,
        8,
        build_fixed32_fix,
        |fix| {
            let mut out = fix.out.borrow_mut();
            let res = k_f32.exec_fixed_i32(&fix.a, &fix.b, &mut out);
            assert!(res.is_ok());
            black_box(out[out.len() - 1])
        },
    )?;
    assert_linear_zero_alloc(&r_f32)?;

    // 7. O(1) zero-allocation plan validation (<= 1.5x, ExpectZero)
    let static_plan = QuantKernelPlan::new(
        "bench_o1_validate",
        TargetKind::X86_64Avx512,
        QuantKernelOp::Int8WideDot {
            mode: Int8DotMode::SignedUnsigned,
            require_hw_vnni_sdot: true,
        },
        true,
        true,
    )?;
    let r_o1 = check_scaling(
        "o1_quant_plan_validate_zero_alloc_1024_to_8192",
        1_024,
        8,
        |n| n,
        |&_n| {
            let mut ok_count = 0u64;
            for _ in 0..256usize {
                if static_plan.validate().is_ok() {
                    ok_count += 1;
                }
            }
            black_box(ok_count)
        },
    )?;
    assert_constant_zero_alloc(&r_o1)?;

    // 8. Negative controls: quadratic work AND ExpectZero allocation violation MUST fail!
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_quant_lut",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 15) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );

    let neg_alloc_rep = check_scaling(
        "neg_ctrl_expect_zero_quant_lut",
        128,
        4,
        |n| n,
        |&n| black_box(vec![1u8; n]),
    )?;
    let neg_alloc = neg_alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(neg_alloc, Err(BenchError::UnexpectedAllocation { .. })),
        "allocating closure under ExpectZero must fail with UnexpectedAllocation, got {neg_alloc:?}"
    );
    Ok(())
}
