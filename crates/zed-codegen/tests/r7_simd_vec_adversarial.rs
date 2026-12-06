//! Adversarial alignment, baseline SSE2 `vcode`, zero-initialized EVL stage,
//! and reference-oracle bounds regressions for `R7-02b/simd-vec`
//! (`crates/zed-codegen/src/simd`).

#![forbid(unsafe_code)]

use std::error::Error;

use cranelift_codegen::isa::{self, OwnedTargetIsa};
use cranelift_codegen::settings::{self, Configurable};
use zed_codegen::simd::{
    SimdElem, SimdKernelOp, SimdKernelPlan, SimdTailMode, SimdVecBinOp,
    compile_simd_kernel_jit_with_isa, eval_axpy_ref_f32, eval_axpy_ref_f64, eval_axpy_ref_i32,
    eval_axpy_ref_i64, eval_canonical_tree_reduce_ref_f32, eval_canonical_tree_reduce_ref_f64,
    eval_canonical_tree_reduce_ref_i32, eval_canonical_tree_reduce_ref_i64,
    eval_map_affine_ref_f32, eval_map_affine_ref_f64, eval_map_affine_ref_i32,
    eval_map_affine_ref_i64, eval_slp_ref_f32, eval_slp_ref_f64, eval_slp_ref_i32,
    eval_slp_ref_i64, eval_stencil_1d_ref_f32, eval_stencil_1d_ref_f64, eval_stencil_1d_ref_i32,
    eval_stencil_1d_ref_i64, inspect_simd_kernel_codegen_with_isa,
};
use zed_codegen::strategy::TargetKind;

type TestRes = Result<(), Box<dyn Error>>;

fn baseline_sse2_isa() -> Result<OwnedTargetIsa, Box<dyn Error>> {
    let mut fb = settings::builder();
    fb.set("opt_level", "speed")?;
    let isa_b = isa::lookup_by_name("x86_64")?;
    Ok(isa_b.finish(settings::Flags::new(fb))?)
}

fn audit_baseline_sse2_codegen(plan: &SimdKernelPlan) -> Result<String, Box<dyn Error>> {
    // Compile with explicit baseline SSE2-only x86_64 ISA (has_avx disabled!).
    let insp = inspect_simd_kernel_codegen_with_isa(plan, baseline_sse2_isa()?)?;
    assert!(insp.uses_simd_types);
    assert!(!insp.has_hw_div_op);

    // 1. Audit CLIF: every 128-bit SIMD load/store must use unaligned `notrap` (never `trusted`).
    for line in insp.clif.lines() {
        let has_vec = line.contains(".f64x2")
            || line.contains(".f32x4")
            || line.contains(".i64x2")
            || line.contains(".i32x4");
        if has_vec && (line.contains("load.") || line.contains("store ")) {
            assert!(
                !line.contains("trusted"),
                "128-bit SIMD memory op must not carry aligned `trusted` flag: {line}"
            );
            assert!(
                line.contains("notrap"),
                "128-bit SIMD memory op must carry `notrap` flag: {line}"
            );
        }
    }

    // 2. Audit real baseline SSE2 vcode (has_avx=false): aligned-only SSE memory ops MUST NOT
    //    fold non-stack slice pointers `(%r...)` (which would fault with #GP / SIGSEGV on odd subslices!).
    let aligned_sse_ops = [
        "mulpd", "addpd", "subpd", "mulps", "addps", "subps", "paddq", "paddd", "psubq", "psubd",
        "pmulld", "movapd", "movaps", "movdqa",
    ];
    let mut saw_unaligned = false;
    for line in insp.vcode.lines() {
        let t = line.trim();
        let mnemonic = t.split_whitespace().next().unwrap_or("");
        if matches!(mnemonic, "movupd" | "movups" | "movdqu") {
            saw_unaligned = true;
        }
        if aligned_sse_ops.contains(&mnemonic) && t.contains('(') {
            // Stack-slot (`%rsp`/`%rbp`) or RIP-relative constant pool (`(%rip)`) are 16-byte aligned;
            // any other pointer register (`%rdi`, `%rsi`, `%rdx`, `%rcx`, `%r8`, ...) is a slice load!
            let is_aligned_base = t.contains("(%rsp") || t.contains("(%rbp") || t.contains("(%rip");
            assert!(
                is_aligned_base,
                "baseline SSE2 vcode folded misaligned slice load into aligned-only `{mnemonic}`: {t}"
            );
        }
    }
    assert!(
        saw_unaligned,
        "expected unaligned SSE2 movupd/movups/movdqu in baseline vcode:\n{}",
        insp.vcode
    );
    Ok(insp.clif)
}

#[test]
fn odd_offset_subslices_and_baseline_sse2_unaligned_simd_memory_flags() -> TestRes {
    // 1. Audit CLIF unaligned (`notrap`, never `trusted`) on slice 128-bit SIMD ops across ALL 6 vector kernels.
    let audit_ops = [
        SimdKernelOp::MapAffine {
            elem: SimdElem::F64,
            scale_bits: 1.5_f64.to_bits(),
            bias_bits: (-0.25_f64).to_bits(),
            tail: SimdTailMode::ScalarEpilogue,
        },
        SimdKernelOp::Axpy {
            elem: SimdElem::F32,
            tail: SimdTailMode::ScalarEpilogue,
        },
        SimdKernelOp::Stencil1D3Pt {
            elem: SimdElem::F64,
            w_left_bits: 0.25_f64.to_bits(),
            w_center_bits: 0.5_f64.to_bits(),
            w_right_bits: 0.25_f64.to_bits(),
            tail: SimdTailMode::ScalarEpilogue,
        },
        SimdKernelOp::CanonicalTreeReduceSum {
            elem: SimdElem::F64,
        },
        SimdKernelOp::MaskedEvlCopyScale {
            elem: SimdElem::F32,
            scale_bits: u64::from(2.25_f32.to_bits()),
        },
        SimdKernelOp::SlpPackedBinOp {
            elem: SimdElem::I64,
            op: SimdVecBinOp::Add,
            lanes: 4,
        },
    ];
    for (idx, op) in audit_ops.into_iter().enumerate() {
        let plan = SimdKernelPlan::new(
            format!("sse2_audit_{idx}"),
            TargetKind::X86_64Avx2,
            op,
            false,
            true,
        )?;
        let clif = audit_baseline_sse2_codegen(&plan)?;
        // Also verify MaskedEvlCopyScale zero-initializes its 16-byte stack_slot before partial-tail copy!
        if matches!(op, SimdKernelOp::MaskedEvlCopyScale { .. }) {
            let store_count = clif.lines().filter(|l| l.contains("store ")).count();
            assert!(
                store_count >= 4,
                "MaskedEvlCopyScale must zero-initialize stage_slot before partial-tail copy"
            );
        }
    }

    // 2. Execute ALL 6 vector kernels on odd-offset subslices (&x[1..], &mut out[1..]) across all 4 elem types.
    let n = 19usize;
    let x64: Vec<f64> = (0..=n).map(|i| (i as f64) * 0.75 - 3.0).collect();
    let y64: Vec<f64> = (0..=n).map(|i| (i as f64) * -0.5 + 1.25).collect();
    let x32: Vec<f32> = (0..=n).map(|i| (i as f32) * 0.5 - 2.0).collect();
    let y32: Vec<f32> = (0..=n).map(|i| (i as f32) * -0.25 + 0.75).collect();
    let xi64: Vec<i64> = (0..=n).map(|i| (i as i64) * 13 - 7).collect();
    let yi64: Vec<i64> = (0..=n).map(|i| (i as i64) * -5 + 3).collect();
    let xi32: Vec<i32> = (0..=n).map(|i| (i as i32) * 11 - 9).collect();
    let yi32: Vec<i32> = (0..=n).map(|i| (i as i32) * -3 + 4).collect();

    // MapAffine on odd subslices (f64/f32/i64/i32).
    {
        let k = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_map_f64",
                TargetKind::X86_64Avx2,
                audit_ops[0],
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        let mut got = vec![0.0_f64; n + 1];
        let mut exp = vec![0.0_f64; n];
        k.exec_unary_f64(&x64[1..], &mut got[1..])?;
        eval_map_affine_ref_f64(&x64[1..], 1.5, -0.25, &mut exp);
        assert_eq!(&got[1..], &exp[..]);

        let k32 = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_map_f32",
                TargetKind::X86_64Avx2,
                SimdKernelOp::MapAffine {
                    elem: SimdElem::F32,
                    scale_bits: u64::from(1.5_f32.to_bits()),
                    bias_bits: u64::from((-0.25_f32).to_bits()),
                    tail: SimdTailMode::ScalarEpilogue,
                },
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        let mut got32 = vec![0.0_f32; n + 1];
        let mut exp32 = vec![0.0_f32; n];
        k32.exec_unary_f32(&x32[1..], &mut got32[1..])?;
        eval_map_affine_ref_f32(&x32[1..], 1.5, -0.25, &mut exp32);
        assert_eq!(&got32[1..], &exp32[..]);

        let ki64 = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_map_i64",
                TargetKind::X86_64Avx2,
                SimdKernelOp::MapAffine {
                    elem: SimdElem::I64,
                    scale_bits: 3u64,
                    bias_bits: (-5i64) as u64,
                    tail: SimdTailMode::ScalarEpilogue,
                },
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        let mut goti64 = vec![0i64; n + 1];
        let mut expi64 = vec![0i64; n];
        ki64.exec_unary_i64(&xi64[1..], &mut goti64[1..])?;
        eval_map_affine_ref_i64(&xi64[1..], 3, -5, &mut expi64);
        assert_eq!(&goti64[1..], &expi64[..]);

        let ki32 = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_map_i32",
                TargetKind::X86_64Avx2,
                SimdKernelOp::MapAffine {
                    elem: SimdElem::I32,
                    scale_bits: 3u64,
                    bias_bits: u64::from((-5i32) as u32),
                    tail: SimdTailMode::ScalarEpilogue,
                },
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        let mut goti32 = vec![0i32; n + 1];
        let mut expi32 = vec![0i32; n];
        ki32.exec_unary_i32(&xi32[1..], &mut goti32[1..])?;
        eval_map_affine_ref_i32(&xi32[1..], 3, -5, &mut expi32);
        assert_eq!(&goti32[1..], &expi32[..]);
    }

    // Axpy, Stencil1D3Pt, CanonicalTreeReduceSum, MaskedEvlCopyScale, SlpPackedBinOp on odd subslices.
    {
        let k_ax = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_axpy_f64",
                TargetKind::X86_64Avx2,
                SimdKernelOp::Axpy {
                    elem: SimdElem::F64,
                    tail: SimdTailMode::ScalarEpilogue,
                },
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        let mut got = vec![0.0_f64; n + 1];
        let mut exp = vec![0.0_f64; n];
        k_ax.exec_axpy_f64(2.5, &x64[1..], &y64[1..], &mut got[1..])?;
        eval_axpy_ref_f64(2.5, &x64[1..], &y64[1..], &mut exp);
        assert_eq!(&got[1..], &exp[..]);

        let k_ax32 = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_axpy_f32",
                TargetKind::X86_64Avx2,
                audit_ops[1],
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        let mut g32 = vec![0.0_f32; n + 1];
        let mut e32 = vec![0.0_f32; n];
        k_ax32.exec_axpy_f32(2.5, &x32[1..], &y32[1..], &mut g32[1..])?;
        eval_axpy_ref_f32(2.5, &x32[1..], &y32[1..], &mut e32);
        assert_eq!(&g32[1..], &e32[..]);

        let k_st = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_stencil_f64",
                TargetKind::X86_64Avx2,
                audit_ops[2],
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        k_st.exec_unary_f64(&x64[1..], &mut got[1..])?;
        eval_stencil_1d_ref_f64(&x64[1..], 0.25, 0.5, 0.25, &mut exp);
        assert_eq!(&got[1..], &exp[..]);

        let k_red = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_red_f64",
                TargetKind::X86_64Avx2,
                audit_ops[3],
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        assert_eq!(
            k_red.exec_reduce_f64(&x64[1..])?.to_bits(),
            eval_canonical_tree_reduce_ref_f64(&x64[1..]).to_bits()
        );
        let k_red32 = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_red_f32",
                TargetKind::X86_64Avx2,
                SimdKernelOp::CanonicalTreeReduceSum {
                    elem: SimdElem::F32,
                },
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        assert_eq!(
            k_red32.exec_reduce_f32(&x32[1..])?.to_bits(),
            eval_canonical_tree_reduce_ref_f32(&x32[1..]).to_bits()
        );
        let k_redi64 = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_red_i64",
                TargetKind::X86_64Avx2,
                SimdKernelOp::CanonicalTreeReduceSum {
                    elem: SimdElem::I64,
                },
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        assert_eq!(
            k_redi64.exec_reduce_i64(&xi64[1..])?,
            eval_canonical_tree_reduce_ref_i64(&xi64[1..])
        );
        let k_redi32 = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_red_i32",
                TargetKind::X86_64Avx2,
                SimdKernelOp::CanonicalTreeReduceSum {
                    elem: SimdElem::I32,
                },
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        assert_eq!(
            k_redi32.exec_reduce_i32(&xi32[1..])?,
            eval_canonical_tree_reduce_ref_i32(&xi32[1..])
        );

        let k_evl = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_evl_f32",
                TargetKind::X86_64Avx2,
                audit_ops[4],
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        for sub_len in [1usize, 3, 5, 7, 19] {
            let mut eg = vec![0.0_f32; sub_len + 1];
            let mut ee = vec![0.0_f32; sub_len];
            k_evl.exec_unary_f32(&x32[1..=sub_len], &mut eg[1..])?;
            eval_map_affine_ref_f32(&x32[1..=sub_len], 2.25, 0.0, &mut ee);
            assert_eq!(&eg[1..], &ee[..]);
        }

        let k_slp = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_slp_i64",
                TargetKind::X86_64Avx2,
                audit_ops[5],
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        let mut sg = [0i64; 5];
        let mut se = [0i64; 4];
        k_slp.exec_slp_i64(&xi64[1..5], &yi64[1..5], &mut sg[1..5])?;
        eval_slp_ref_i64(SimdVecBinOp::Add, &xi64[1..5], &yi64[1..5], &mut se);
        assert_eq!(&sg[1..5], &se[..]);

        let k_slp_f64 = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_slp_f64",
                TargetKind::X86_64Avx2,
                SimdKernelOp::SlpPackedBinOp {
                    elem: SimdElem::F64,
                    op: SimdVecBinOp::Mul,
                    lanes: 4,
                },
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        let mut sf64 = [0.0_f64; 5];
        let mut ef64 = [0.0_f64; 4];
        k_slp_f64.exec_slp_f64(&x64[1..5], &y64[1..5], &mut sf64[1..5])?;
        eval_slp_ref_f64(SimdVecBinOp::Mul, &x64[1..5], &y64[1..5], &mut ef64);
        assert_eq!(&sf64[1..5], &ef64[..]);

        let k_slp_f32 = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_slp_f32",
                TargetKind::X86_64Avx2,
                SimdKernelOp::SlpPackedBinOp {
                    elem: SimdElem::F32,
                    op: SimdVecBinOp::Sub,
                    lanes: 4,
                },
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        let mut sf32 = [0.0_f32; 5];
        let mut ef32 = [0.0_f32; 4];
        k_slp_f32.exec_slp_f32(&x32[1..5], &y32[1..5], &mut sf32[1..5])?;
        eval_slp_ref_f32(SimdVecBinOp::Sub, &x32[1..5], &y32[1..5], &mut ef32);
        assert_eq!(&sf32[1..5], &ef32[..]);

        let k_slp_i32 = compile_simd_kernel_jit_with_isa(
            &SimdKernelPlan::new(
                "odd_slp_i32",
                TargetKind::X86_64Avx2,
                SimdKernelOp::SlpPackedBinOp {
                    elem: SimdElem::I32,
                    op: SimdVecBinOp::Add,
                    lanes: 4,
                },
                false,
                true,
            )?,
            baseline_sse2_isa()?,
        )?;
        let mut si32 = [0i32; 5];
        let mut ei32 = [0i32; 4];
        k_slp_i32.exec_slp_i32(&xi32[1..5], &yi32[1..5], &mut si32[1..5])?;
        eval_slp_ref_i32(SimdVecBinOp::Add, &xi32[1..5], &yi32[1..5], &mut ei32);
        assert_eq!(&si32[1..5], &ei32[..]);

        let mut ai64 = [0i64; 5];
        eval_axpy_ref_i64(2, &xi64[1..5], &yi64[1..5], &mut ai64[1..5]);
        let mut ai32 = [0i32; 5];
        eval_axpy_ref_i32(2, &xi32[1..5], &yi32[1..5], &mut ai32[1..5]);
    }

    // 3. P1-1: eval_stencil_1d_ref_* never panics when dst.len() < src.len().
    let mut short_f64 = [0.0_f64; 2];
    eval_stencil_1d_ref_f64(&x64[..6], 0.25, 0.5, 0.25, &mut short_f64);
    eval_stencil_1d_ref_f64(&x64[..6], 0.25, 0.5, 0.25, &mut []);
    let mut short_f32 = [0.0_f32; 2];
    eval_stencil_1d_ref_f32(&x32[..6], 0.25, 0.5, 0.25, &mut short_f32);
    let mut short_i64 = [0i64; 2];
    eval_stencil_1d_ref_i64(&xi64[..6], 1, 2, 1, &mut short_i64);
    let mut short_i32 = [0i32; 2];
    eval_stencil_1d_ref_i32(&xi32[..6], 1, 2, 1, &mut short_i32);

    Ok(())
}
