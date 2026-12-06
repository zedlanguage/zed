//! Real native Cranelift x86-64 JIT execution, bit-identical parity,
//! CLIF/`vcode` inspection, AOT `.o` verification, and exhaustive `TargetBlocker`
//! tests for `R7-02b/simd-vec` (`crates/zed-codegen/src/simd`).

#![forbid(unsafe_code)]

use std::error::Error;

use cranelift_codegen::settings;
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_codegen::simd::{
    FastDivParams, SIMD_KERNEL_PLAN_DOMAIN, SimdElem, SimdKernelOp, SimdKernelPlan, SimdLowerError,
    SimdTailMode, SimdVecBinOp, compile_simd_kernel_jit, emit_simd_kernel_object,
    eval_axpy_ref_f32, eval_axpy_ref_f64, eval_axpy_ref_i32, eval_axpy_ref_i64,
    eval_canonical_tree_reduce_ref_f32, eval_canonical_tree_reduce_ref_f64,
    eval_canonical_tree_reduce_ref_i32, eval_canonical_tree_reduce_ref_i64,
    eval_map_affine_ref_f32, eval_map_affine_ref_f64, eval_map_affine_ref_i32,
    eval_map_affine_ref_i64, eval_slp_ref_f32, eval_slp_ref_f64, eval_slp_ref_i32,
    eval_slp_ref_i64, eval_stencil_1d_ref_f32, eval_stencil_1d_ref_f64, eval_stencil_1d_ref_i32,
    eval_stencil_1d_ref_i64, inspect_simd_kernel_codegen, lower_simd_plan_into_module,
};
use zed_codegen::strategy::{ALL_TARGETS, TargetKind};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, find_disallowed_symbols, list_elf_symbols};
use zed_rt::RtHeap;

type TestRes = Result<(), Box<dyn Error>>;

const TEST_LENS: [usize; 12] = [0, 1, 2, 3, 4, 7, 8, 15, 16, 17, 65, 257];

fn assert_f64_bits_eq(got: &[f64], exp: &[f64]) {
    assert_eq!(got.len(), exp.len());
    for (i, (&g, &e)) in got.iter().zip(exp.iter()).enumerate() {
        assert_eq!(g.to_bits(), e.to_bits(), "f64 mismatch at {i}: {g} vs {e}");
    }
}

fn assert_f32_bits_eq(got: &[f32], exp: &[f32]) {
    assert_eq!(got.len(), exp.len());
    for (i, (&g, &e)) in got.iter().zip(exp.iter()).enumerate() {
        assert_eq!(g.to_bits(), e.to_bits(), "f32 mismatch at {i}: {g} vs {e}");
    }
}

#[test]
fn jit_simd_map_axpy_stencil_evl_and_reduce_bit_identical_all_lengths() -> TestRes {
    const {
        assert!(!SIMD_KERNEL_PLAN_DOMAIN.is_empty());
    }
    let heap = RtHeap::new();

    // 1. MapAffine across F64, F32, I64, I32.
    let map_f64_p = SimdKernelPlan::new(
        "zed_map_f64",
        TargetKind::X86_64Avx2,
        SimdKernelOp::MapAffine {
            elem: SimdElem::F64,
            scale_bits: 1.75f64.to_bits(),
            bias_bits: (-0.625f64).to_bits(),
            tail: SimdTailMode::ScalarEpilogue,
        },
        false,
        true,
    )?;
    let map_f32_p = SimdKernelPlan::new(
        "zed_map_f32",
        TargetKind::X86_64Avx2,
        SimdKernelOp::MapAffine {
            elem: SimdElem::F32,
            scale_bits: u64::from(2.25f32.to_bits()),
            bias_bits: u64::from((-1.5f32).to_bits()),
            tail: SimdTailMode::ScalarEpilogue,
        },
        false,
        true,
    )?;
    let map_i64_p = SimdKernelPlan::new(
        "zed_map_i64",
        TargetKind::X86_64Avx2,
        SimdKernelOp::MapAffine {
            elem: SimdElem::I64,
            scale_bits: 7i64 as u64,
            bias_bits: (-13i64) as u64,
            tail: SimdTailMode::ScalarEpilogue,
        },
        true,
        true,
    )?;
    let map_i32_p = SimdKernelPlan::new(
        "zed_map_i32",
        TargetKind::X86_64Avx2,
        SimdKernelOp::MapAffine {
            elem: SimdElem::I32,
            scale_bits: (5i32 as u32) as u64,
            bias_bits: (-11i32 as u32) as u64,
            tail: SimdTailMode::ScalarEpilogue,
        },
        true,
        true,
    )?;

    let k_map_f64 = compile_simd_kernel_jit(&map_f64_p, OptLevel::Speed)?;
    let k_map_f32 = compile_simd_kernel_jit(&map_f32_p, OptLevel::Speed)?;
    let k_map_i64 = compile_simd_kernel_jit(&map_i64_p, OptLevel::Speed)?;
    let k_map_i32 = compile_simd_kernel_jit(&map_i32_p, OptLevel::Speed)?;
    assert_eq!(k_map_f64.symbol(), "zed_map_f64");

    // 2. Axpy across F64, F32, I64, I32.
    let k_axpy_f64 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_axpy_f64",
            TargetKind::X86_64Avx512,
            SimdKernelOp::Axpy {
                elem: SimdElem::F64,
                tail: SimdTailMode::EvlPredicated,
            },
            false,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_axpy_f32 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_axpy_f32",
            TargetKind::X86_64Avx2,
            SimdKernelOp::Axpy {
                elem: SimdElem::F32,
                tail: SimdTailMode::MaskedLoop,
            },
            false,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_axpy_i64 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_axpy_i64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::Axpy {
                elem: SimdElem::I64,
                tail: SimdTailMode::ScalarEpilogue,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_axpy_i32 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_axpy_i32",
            TargetKind::X86_64Avx2,
            SimdKernelOp::Axpy {
                elem: SimdElem::I32,
                tail: SimdTailMode::ScalarEpilogue,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;

    // 3. 3-Region Boundary-Unswitched Stencil1D3Pt across F64, F32, I64, I32.
    let k_st_f64 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_st_f64",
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
    let k_st_f32 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_st_f32",
            TargetKind::X86_64Avx2,
            SimdKernelOp::Stencil1D3Pt {
                elem: SimdElem::F32,
                w_left_bits: u64::from(0.25f32.to_bits()),
                w_center_bits: u64::from(0.5f32.to_bits()),
                w_right_bits: u64::from(0.25f32.to_bits()),
                tail: SimdTailMode::ScalarEpilogue,
            },
            false,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_st_i64 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_st_i64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::Stencil1D3Pt {
                elem: SimdElem::I64,
                w_left_bits: 1u64,
                w_center_bits: 2u64,
                w_right_bits: 1u64,
                tail: SimdTailMode::ScalarEpilogue,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_st_i32 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_st_i32",
            TargetKind::X86_64Avx2,
            SimdKernelOp::Stencil1D3Pt {
                elem: SimdElem::I32,
                w_left_bits: 1u64,
                w_center_bits: 3u64,
                w_right_bits: 2u64,
                tail: SimdTailMode::ScalarEpilogue,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;

    // 4. CanonicalTreeReduceSum & MaskedEvlCopyScale across all 4 element types.
    let k_red_f64 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_red_f64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::CanonicalTreeReduceSum {
                elem: SimdElem::F64,
            },
            false,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_red_f32 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_red_f32",
            TargetKind::X86_64Avx2,
            SimdKernelOp::CanonicalTreeReduceSum {
                elem: SimdElem::F32,
            },
            false,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_red_i64 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_red_i64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::CanonicalTreeReduceSum {
                elem: SimdElem::I64,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_red_i32 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_red_i32",
            TargetKind::X86_64Avx2,
            SimdKernelOp::CanonicalTreeReduceSum {
                elem: SimdElem::I32,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;

    let k_evl_f64 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_evl_f64",
            TargetKind::X86_64Avx512,
            SimdKernelOp::MaskedEvlCopyScale {
                elem: SimdElem::F64,
                scale_bits: 3.5f64.to_bits(),
            },
            false,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_evl_f32 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_evl_f32",
            TargetKind::X86_64Avx512,
            SimdKernelOp::MaskedEvlCopyScale {
                elem: SimdElem::F32,
                scale_bits: u64::from(2.5f32.to_bits()),
            },
            false,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_evl_i64 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_evl_i64",
            TargetKind::X86_64Avx512,
            SimdKernelOp::MaskedEvlCopyScale {
                elem: SimdElem::I64,
                scale_bits: (-9i64) as u64,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;
    let k_evl_i32 = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "zed_evl_i32",
            TargetKind::X86_64Avx512,
            SimdKernelOp::MaskedEvlCopyScale {
                elem: SimdElem::I32,
                scale_bits: (7i32 as u32) as u64,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
    )?;

    for &len in &TEST_LENS {
        // Non-associative IEEE f64 inputs stressing strict canonical tree rounding!
        let x64: Vec<f64> = (0..len)
            .map(|i| match i % 4 {
                0 => 1e16 + (i as f64) * 0.125,
                1 => 1.0 + (i as f64) * 0.0625,
                2 => -1e16 + (i as f64) * 0.25,
                _ => -0.5 + (i as f64) * 0.375,
            })
            .collect();
        let y64: Vec<f64> = (0..len).map(|i| (i as f64) * -0.75 + 3.125).collect();
        let x32: Vec<f32> = (0..len).map(|i| (i as f32) * 0.375 - 12.25).collect();
        let y32: Vec<f32> = (0..len).map(|i| (i as f32) * -0.5 + 4.5).collect();
        let xi64: Vec<i64> = (0..len).map(|i| (i as i64) * 19 - 500).collect();
        let yi64: Vec<i64> = (0..len).map(|i| (i as i64) * -11 + 77).collect();
        let xi32: Vec<i32> = (0..len).map(|i| (i as i32) * 13 - 200).collect();
        let yi32: Vec<i32> = (0..len).map(|i| (i as i32) * -7 + 33).collect();

        // MapAffine parity
        let (mut g64, mut e64) = (vec![0.0f64; len], vec![0.0f64; len]);
        k_map_f64.exec_unary_f64(&x64, &mut g64)?;
        eval_map_affine_ref_f64(&x64, 1.75, -0.625, &mut e64);
        assert_f64_bits_eq(&g64, &e64);

        let (mut g32, mut e32) = (vec![0.0f32; len], vec![0.0f32; len]);
        k_map_f32.exec_unary_f32(&x32, &mut g32)?;
        eval_map_affine_ref_f32(&x32, 2.25, -1.5, &mut e32);
        assert_f32_bits_eq(&g32, &e32);

        let (mut gi64, mut ei64) = (vec![0i64; len], vec![0i64; len]);
        k_map_i64.exec_unary_i64(&xi64, &mut gi64)?;
        eval_map_affine_ref_i64(&xi64, 7, -13, &mut ei64);
        assert_eq!(gi64, ei64);

        let (mut gi32, mut ei32) = (vec![0i32; len], vec![0i32; len]);
        k_map_i32.exec_unary_i32(&xi32, &mut gi32)?;
        eval_map_affine_ref_i32(&xi32, 5, -11, &mut ei32);
        assert_eq!(gi32, ei32);

        // Axpy parity
        k_axpy_f64.exec_axpy_f64(2.5, &x64, &y64, &mut g64)?;
        eval_axpy_ref_f64(2.5, &x64, &y64, &mut e64);
        assert_f64_bits_eq(&g64, &e64);

        k_axpy_f32.exec_axpy_f32(-1.25, &x32, &y32, &mut g32)?;
        eval_axpy_ref_f32(-1.25, &x32, &y32, &mut e32);
        assert_f32_bits_eq(&g32, &e32);

        k_axpy_i64.exec_axpy_i64(-3, &xi64, &yi64, &mut gi64)?;
        eval_axpy_ref_i64(-3, &xi64, &yi64, &mut ei64);
        assert_eq!(gi64, ei64);

        k_axpy_i32.exec_axpy_i32(4, &xi32, &yi32, &mut gi32)?;
        eval_axpy_ref_i32(4, &xi32, &yi32, &mut ei32);
        assert_eq!(gi32, ei32);

        // 3-region Stencil1D3Pt parity
        k_st_f64.exec_unary_f64(&x64, &mut g64)?;
        eval_stencil_1d_ref_f64(&x64, 0.25, 0.5, 0.25, &mut e64);
        assert_f64_bits_eq(&g64, &e64);

        k_st_f32.exec_unary_f32(&x32, &mut g32)?;
        eval_stencil_1d_ref_f32(&x32, 0.25, 0.5, 0.25, &mut e32);
        assert_f32_bits_eq(&g32, &e32);

        k_st_i64.exec_unary_i64(&xi64, &mut gi64)?;
        eval_stencil_1d_ref_i64(&xi64, 1, 2, 1, &mut ei64);
        assert_eq!(gi64, ei64);

        k_st_i32.exec_unary_i32(&xi32, &mut gi32)?;
        eval_stencil_1d_ref_i32(&xi32, 1, 3, 2, &mut ei32);
        assert_eq!(gi32, ei32);

        // CanonicalTreeReduceSum bit-identical IEEE & integer parity
        assert_eq!(
            k_red_f64.exec_reduce_f64(&x64)?.to_bits(),
            eval_canonical_tree_reduce_ref_f64(&x64).to_bits(),
            "canonical tree f64 mismatch at len={len}"
        );
        assert_eq!(
            k_red_f32.exec_reduce_f32(&x32)?.to_bits(),
            eval_canonical_tree_reduce_ref_f32(&x32).to_bits(),
            "canonical tree f32 mismatch at len={len}"
        );
        assert_eq!(
            k_red_i64.exec_reduce_i64(&xi64)?,
            eval_canonical_tree_reduce_ref_i64(&xi64)
        );
        assert_eq!(
            k_red_i32.exec_reduce_i32(&xi32)?,
            eval_canonical_tree_reduce_ref_i32(&xi32)
        );

        // MaskedEvlCopyScale parity
        k_evl_f64.exec_unary_f64(&x64, &mut g64)?;
        eval_map_affine_ref_f64(&x64, 3.5, 0.0, &mut e64);
        assert_f64_bits_eq(&g64, &e64);

        k_evl_f32.exec_unary_f32(&x32, &mut g32)?;
        eval_map_affine_ref_f32(&x32, 2.5, 0.0, &mut e32);
        assert_f32_bits_eq(&g32, &e32);

        k_evl_i64.exec_unary_i64(&xi64, &mut gi64)?;
        eval_map_affine_ref_i64(&xi64, -9, 0, &mut ei64);
        assert_eq!(gi64, ei64);

        k_evl_i32.exec_unary_i32(&xi32, &mut gi32)?;
        eval_map_affine_ref_i32(&xi32, 7, 0, &mut ei32);
        assert_eq!(gi32, ei32);
    }

    // Inspect CLIF + vcode + AOT ELF object for native SIMD instructions & zero compiler symbols.
    for plan in [map_f64_p, map_f32_p, map_i64_p, map_i32_p] {
        let info = inspect_simd_kernel_codegen(&plan, OptLevel::Speed)?;
        assert!(info.uses_simd_types, "expected SIMD types in {}", info.clif);
        assert!(!info.vcode.is_empty() && info.code_bytes > 0);
        let obj = emit_simd_kernel_object(&plan, OptLevel::Speed)?;
        assert!(find_disallowed_symbols(&obj, COMPILER_SYMBOL_DENYLIST)?.is_empty());
        assert!(list_elf_symbols(&obj)?.iter().any(|s| s == &plan.symbol));
    }

    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn jit_slp_fastdiv_and_single_branch_unsigned_bounds() -> TestRes {
    let heap = RtHeap::new();

    // 1. Straight-line SLP packed ops across Add/Sub/Mul and F64/F32/I64/I32.
    for op in [SimdVecBinOp::Add, SimdVecBinOp::Sub, SimdVecBinOp::Mul] {
        let kf64 = compile_simd_kernel_jit(
            &SimdKernelPlan::new(
                "zed_slp_f64",
                TargetKind::X86_64Avx2,
                SimdKernelOp::SlpPackedBinOp {
                    elem: SimdElem::F64,
                    op,
                    lanes: 4,
                },
                false,
                true,
            )?,
            OptLevel::Speed,
        )?;
        let (a, b) = ([1.25, -3.5, 8.0, 0.125], [2.5, 4.25, -1.5, 6.0]);
        let (mut got, mut exp) = ([0.0; 4], [0.0; 4]);
        kf64.exec_slp_f64(&a, &b, &mut got)?;
        eval_slp_ref_f64(op, &a, &b, &mut exp);
        assert_f64_bits_eq(&got, &exp);

        let kf32 = compile_simd_kernel_jit(
            &SimdKernelPlan::new(
                "zed_slp_f32",
                TargetKind::X86_64Avx2,
                SimdKernelOp::SlpPackedBinOp {
                    elem: SimdElem::F32,
                    op,
                    lanes: 8,
                },
                false,
                true,
            )?,
            OptLevel::Speed,
        )?;
        let a32 = [1.0f32, -2.0, 3.5, 4.25, -5.0, 6.5, 7.25, -8.5];
        let b32 = [2.5f32, 3.0, -1.5, 2.0, 4.5, -2.5, 1.25, 3.5];
        let (mut g32, mut e32) = ([0.0f32; 8], [0.0f32; 8]);
        kf32.exec_slp_f32(&a32, &b32, &mut g32)?;
        eval_slp_ref_f32(op, &a32, &b32, &mut e32);
        assert_f32_bits_eq(&g32, &e32);

        let ki64 = compile_simd_kernel_jit(
            &SimdKernelPlan::new(
                "zed_slp_i64",
                TargetKind::X86_64Avx2,
                SimdKernelOp::SlpPackedBinOp {
                    elem: SimdElem::I64,
                    op,
                    lanes: 4,
                },
                true,
                true,
            )?,
            OptLevel::Speed,
        )?;
        let ai64 = [10i64, -20, 300, -4000];
        let bi64 = [7i64, 11, -13, 17];
        let (mut gi64, mut ei64) = ([0i64; 4], [0i64; 4]);
        ki64.exec_slp_i64(&ai64, &bi64, &mut gi64)?;
        eval_slp_ref_i64(op, &ai64, &bi64, &mut ei64);
        assert_eq!(gi64, ei64);

        let ki32 = compile_simd_kernel_jit(
            &SimdKernelPlan::new(
                "zed_slp_i32",
                TargetKind::X86_64Avx2,
                SimdKernelOp::SlpPackedBinOp {
                    elem: SimdElem::I32,
                    op,
                    lanes: 8,
                },
                true,
                true,
            )?,
            OptLevel::Speed,
        )?;
        let ai32 = [1i32, -2, 3, -4, 5, -6, 7, -8];
        let bi32 = [9i32, 10, -11, 12, -13, 14, -15, 16];
        let (mut gi32, mut ei32) = ([0i32; 8], [0i32; 8]);
        ki32.exec_slp_i32(&ai32, &bi32, &mut gi32)?;
        eval_slp_ref_i32(op, &ai32, &bi32, &mut ei32);
        assert_eq!(gi32, ei32);
    }

    // 2. Native JIT FastDiv across all boundary dividends x all boundary divisors + ZERO idiv audit!
    let dividends: Vec<i64> = [
        i64::MIN,
        i64::MIN + 1,
        i64::MIN + 2,
        i64::MIN + 3,
        i64::MIN + 4,
        -1_000_004,
        -1_000_003,
        -7,
        -6,
        -5,
        -4,
        -3,
        -2,
        -1,
        0,
        1,
        2,
        3,
        4,
        5,
        6,
        7,
        1_000_003,
        i64::MAX - 4,
        i64::MAX - 3,
        i64::MAX - 2,
        i64::MAX - 1,
        i64::MAX,
    ]
    .to_vec();
    for d in [1i64, 2, 3, 5, 7, 16, 1_000_003, 1i64 << 62, i64::MAX] {
        let params = FastDivParams::compute(d)?;
        let plan = SimdKernelPlan::new(
            format!("zed_fastdiv_{d}"),
            TargetKind::X86_64Avx2,
            SimdKernelOp::FastDivLoop { params },
            true,
            true,
        )?;
        let info = inspect_simd_kernel_codegen(&plan, OptLevel::Speed)?;
        assert!(
            !info.has_hw_div_op,
            "FastDiv emitted hardware division for d={d}:\nCLIF:\n{}\nVCODE:\n{}",
            info.clif, info.vcode
        );
        let k = compile_simd_kernel_jit(&plan, OptLevel::Speed)?;
        let mut quo = vec![0i64; dividends.len()];
        let mut rem = vec![0i64; dividends.len()];
        k.exec_fastdiv_i64(&dividends, &mut quo, &mut rem)?;
        for (i, &a) in dividends.iter().enumerate() {
            assert_eq!(quo[i], a.div_euclid(d), "quo mismatch a={a} d={d}");
            assert_eq!(rem[i], a.rem_euclid(d), "rem mismatch a={a} d={d}");
            assert_eq!((quo[i], rem[i]), params.eval_ref(a));
        }
    }

    // 3. Single-branch unsigned bounds check (i64 & i32): catches idx < 0 AND idx >= len in ONE branch.
    let b64_plan = SimdKernelPlan::new(
        "zed_ubounds_i64",
        TargetKind::X86_64Avx2,
        SimdKernelOp::UnsignedBoundsRead { elem_is_i64: true },
        true,
        true,
    )?;
    let b64_info = inspect_simd_kernel_codegen(&b64_plan, OptLevel::Speed)?;
    assert!(b64_info.has_unsigned_bounds_cmp);
    assert_eq!(b64_info.clif.matches("icmp ult").count(), 1);
    let kb64 = compile_simd_kernel_jit(&b64_plan, OptLevel::Speed)?;
    let data64 = [101i64, -202, 303, -404, 505];
    for (i, &exp) in data64.iter().enumerate() {
        assert_eq!(kb64.exec_unsigned_bounds_read_i64(&data64, i as i64)?, exp);
    }
    for bad_idx in [i64::MIN, -100, -1, 5, 6, i64::MAX] {
        assert_eq!(
            kb64.exec_unsigned_bounds_read_i64(&data64, bad_idx),
            Err(SimdLowerError::OutOfBounds {
                idx: bad_idx,
                len: 5,
            })
        );
    }
    assert_eq!(
        kb64.exec_unsigned_bounds_read_i64(&[], 0),
        Err(SimdLowerError::OutOfBounds { idx: 0, len: 0 })
    );

    let b32_plan = SimdKernelPlan::new(
        "zed_ubounds_i32",
        TargetKind::X86_64Avx2,
        SimdKernelOp::UnsignedBoundsRead { elem_is_i64: false },
        true,
        true,
    )?;
    let kb32 = compile_simd_kernel_jit(&b32_plan, OptLevel::Speed)?;
    let data32 = [11i32, -22, 33];
    assert_eq!(kb32.exec_unsigned_bounds_read_i32(&data32, 1)?, -22);
    assert_eq!(
        kb32.exec_unsigned_bounds_read_i32(&data32, -1),
        Err(SimdLowerError::OutOfBounds { idx: -1, len: 3 })
    );
    assert_eq!(
        kb32.exec_unsigned_bounds_read_i32(&data32, 3),
        Err(SimdLowerError::OutOfBounds { idx: 3, len: 3 })
    );

    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn target_blocker_and_fail_closed_validation_across_all_12_targets() -> TestRes {
    // Symbol validation.
    for bad_sym in ["", "9bad", "bad-sym"] {
        assert!(matches!(
            SimdKernelPlan::new(
                bad_sym,
                TargetKind::X86_64Avx2,
                SimdKernelOp::UnsignedBoundsRead { elem_is_i64: true },
                false,
                true,
            ),
            Err(SimdLowerError::InvalidSymbol { .. })
        ));
    }

    // Non-affine swizzle guard & @cryptosafe float ban.
    let f64_map = SimdKernelOp::MapAffine {
        elem: SimdElem::F64,
        scale_bits: 1.0f64.to_bits(),
        bias_bits: 0,
        tail: SimdTailMode::ScalarEpilogue,
    };
    assert_eq!(
        SimdKernelPlan::new("sw_bad", TargetKind::X86_64Avx2, f64_map, false, false),
        Err(SimdLowerError::NonAffineSwizzleBlocked)
    );
    assert_eq!(
        SimdKernelPlan::new("ct_bad", TargetKind::X86_64Avx2, f64_map, true, true),
        Err(SimdLowerError::CryptosafeFloatForbidden {
            elem: SimdElem::F64
        })
    );

    // Exhaustive TargetBlocker matrix across all 12 TargetKinds.
    for kind in ALL_TARGETS {
        let evl_op = SimdKernelOp::MapAffine {
            elem: SimdElem::I64,
            scale_bits: 2,
            bias_bits: 1,
            tail: SimdTailMode::EvlPredicated,
        };
        let evl_res = SimdKernelPlan::new("k_evl", kind, evl_op, false, true);
        let p = zed_codegen::strategy::target_profile(kind);
        if p.simd_lane_bits > 0 && p.has_evl_predication {
            assert!(evl_res.is_ok(), "expected EVL ok on {kind:?}");
        } else {
            assert!(matches!(evl_res, Err(SimdLowerError::TargetBlocker { .. })));
        }

        let f64_res = SimdKernelPlan::new("k_f64", kind, f64_map, false, true);
        if p.simd_lane_bits > 0 && p.has_hw_fpu && p.supports_f64 {
            assert!(f64_res.is_ok(), "expected f64 SIMD ok on {kind:?}");
        } else {
            assert!(matches!(f64_res, Err(SimdLowerError::TargetBlocker { .. })));
        }
    }

    // SLP width & lane validation.
    assert!(matches!(
        SimdKernelPlan::new(
            "slp_wide",
            TargetKind::WasmSimd128,
            SimdKernelOp::SlpPackedBinOp {
                elem: SimdElem::F64,
                op: SimdVecBinOp::Add,
                lanes: 4,
            },
            false,
            true,
        ),
        Err(SimdLowerError::TargetBlocker {
            feature: "simd_width",
            ..
        })
    ));
    assert!(matches!(
        SimdKernelPlan::new(
            "slp_bad_lanes",
            TargetKind::X86_64Avx2,
            SimdKernelOp::SlpPackedBinOp {
                elem: SimdElem::F32,
                op: SimdVecBinOp::Add,
                lanes: 2,
            },
            false,
            true,
        ),
        Err(SimdLowerError::InvalidSlpLanes { .. })
    ));

    // Corrupted FastDivParams & non-positive divisor fail closed.
    assert_eq!(
        FastDivParams::compute(0),
        Err(SimdLowerError::NonPositiveFastDivisor { divisor: 0 })
    );
    let mut bad_fd = FastDivParams::compute(7)?;
    bad_fd.magic_mul ^= 1;
    assert_eq!(
        bad_fd.validate(),
        Err(SimdLowerError::InvalidFastDivParams { divisor: 7 })
    );
    assert_eq!(
        SimdKernelPlan::new(
            "fd_bad",
            TargetKind::X86_64Avx2,
            SimdKernelOp::FastDivLoop { params: bad_fd },
            false,
            true,
        ),
        Err(SimdLowerError::InvalidFastDivParams { divisor: 7 })
    );

    // ExecutionMismatch fail-closed guards across kernel types & mismatched lengths.
    let k_bounds = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "kb_guard",
            TargetKind::X86_64Avx2,
            SimdKernelOp::UnsignedBoundsRead { elem_is_i64: true },
            false,
            true,
        )?,
        OptLevel::Fast,
    )?;
    let mut dst64 = [0.0f64; 2];
    let mut dst32 = [0.0f32; 2];
    let mut di64 = [0i64; 2];
    let mut di32 = [0i32; 2];
    assert!(matches!(
        k_bounds.exec_unary_f64(&[1.0, 2.0], &mut dst64),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_unary_f32(&[1.0, 2.0], &mut dst32),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_unary_i64(&[1, 2], &mut di64),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_unary_i32(&[1, 2], &mut di32),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_axpy_f64(1.0, &[1.0], &[1.0], &mut dst64[..1]),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_axpy_f32(1.0, &[1.0], &[1.0], &mut dst32[..1]),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_axpy_i64(1, &[1], &[1], &mut di64[..1]),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_axpy_i32(1, &[1], &[1], &mut di32[..1]),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_reduce_f64(&[1.0]),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_reduce_f32(&[1.0]),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_reduce_i64(&[1]),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_reduce_i32(&[1]),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_slp_f64(&[1.0; 2], &[1.0; 2], &mut dst64),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_slp_f32(&[1.0; 2], &[1.0; 2], &mut dst32),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_slp_i64(&[1; 2], &[1; 2], &mut di64),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_slp_i32(&[1; 2], &[1; 2], &mut di32),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_fastdiv_i64(&[1], &mut di64[..1], &mut [0i64; 1]),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_bounds.exec_unsigned_bounds_read_i32(&[1], 0),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));

    // Length mismatch guard on unary & SLP kernels.
    let k_map = compile_simd_kernel_jit(
        &SimdKernelPlan::new("km_len", TargetKind::X86_64Avx2, f64_map, false, true)?,
        OptLevel::Fast,
    )?;
    assert!(matches!(
        k_map.exec_unary_f64(&[1.0], &mut dst64),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    assert!(matches!(
        k_map.exec_unsigned_bounds_read_i64(&[1], 0),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));
    let k_slp = compile_simd_kernel_jit(
        &SimdKernelPlan::new(
            "ks_len",
            TargetKind::X86_64Avx2,
            SimdKernelOp::SlpPackedBinOp {
                elem: SimdElem::F64,
                op: SimdVecBinOp::Add,
                lanes: 4,
            },
            false,
            true,
        )?,
        OptLevel::Fast,
    )?;
    assert!(matches!(
        k_slp.exec_slp_f64(&[1.0; 2], &[1.0; 2], &mut dst64),
        Err(SimdLowerError::ExecutionMismatch { .. })
    ));

    // All lowering entrypoints fail closed on an invalid plan.
    let mut bad_plan = SimdKernelPlan::new("k_bad", TargetKind::X86_64Avx2, f64_map, false, true)?;
    bad_plan.symbol.clear();
    assert!(matches!(
        compile_simd_kernel_jit(&bad_plan, OptLevel::Fast),
        Err(SimdLowerError::InvalidSymbol { .. })
    ));
    assert!(matches!(
        emit_simd_kernel_object(&bad_plan, OptLevel::Fast),
        Err(SimdLowerError::InvalidSymbol { .. })
    ));
    assert!(matches!(
        inspect_simd_kernel_codegen(&bad_plan, OptLevel::Fast),
        Err(SimdLowerError::InvalidSymbol { .. })
    ));

    // Direct module lowering propagates declare/define symbol conflicts cleanly.
    let dup_plan =
        SimdKernelPlan::new("zed_simd_dup", TargetKind::X86_64Avx2, f64_map, false, true)?;
    let flags = settings::Flags::new(settings::builder());
    let isa1 = cranelift_native::builder()?.finish(flags.clone())?;
    let mut obj_dup = ObjectModule::new(ObjectBuilder::new(
        isa1,
        "dup_def",
        default_libcall_names(),
    )?);
    let _ = lower_simd_plan_into_module(&mut obj_dup, &dup_plan)?;
    assert!(matches!(
        lower_simd_plan_into_module(&mut obj_dup, &dup_plan),
        Err(SimdLowerError::Codegen(_))
    ));
    let isa2 = cranelift_native::builder()?.finish(flags)?;
    let mut obj_conf = ObjectModule::new(ObjectBuilder::new(
        isa2,
        "dup_decl",
        default_libcall_names(),
    )?);
    let _ = obj_conf.declare_data(&dup_plan.symbol, Linkage::Export, false, false)?;
    assert!(matches!(
        lower_simd_plan_into_module(&mut obj_conf, &dup_plan),
        Err(SimdLowerError::Codegen(_))
    ));
    Ok(())
}
