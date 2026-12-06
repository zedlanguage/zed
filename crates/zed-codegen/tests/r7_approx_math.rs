//! End-to-end JIT, AOT, IEEE special-value, adversarial budget, exhaustive
//! 12-target, and baseline SSE2 odd-offset alignment tests for
//! `zed_codegen::approx_math` (`R7-02b/approx-math`).

#![forbid(unsafe_code)]

use std::error::Error;

use cranelift_codegen::isa;
use cranelift_codegen::settings::{self, Configurable};
use zed_codegen::approx_math::{
    ApproxBudget, ApproxDomain, ApproxFloatKind, ApproxMathError, ApproxMathOp, BilinearKernelKind,
    NewtonFuncKind, NewtonStrategy, PolyEvalScheme, RemezFuncKind, RemezSpec,
    compile_approx_kernel_jit, compile_approx_kernel_jit_with_isa, emit_approx_kernel_object,
    eval_approx_func_exact, eval_de_groote_quat_i64_ref, eval_gauss_complex_i64_ref,
    eval_karatsuba_2limb_i64_ref, eval_newton_func_exact, eval_strassen_2x2_f32_ref,
    eval_strassen_2x2_f64_ref, eval_strassen_2x2_i64_ref, exec_approx_f32_jit, exec_approx_f64_jit,
    exec_bilinear_f32_jit, exec_bilinear_f64_jit, exec_bilinear_i64_jit,
    inspect_approx_kernel_codegen, inspect_approx_kernel_codegen_with_isa, plan_bilinear_kernel,
    select_newton_plan, select_remez_plan, synthesize_pwl_lut,
};
use zed_codegen::strategy::{ALL_TARGETS, TargetKind, target_profile};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, find_disallowed_symbols, list_elf_symbols};

type TestRes = Result<(), Box<dyn Error>>;

fn baseline_sse2_isa() -> Result<isa::OwnedTargetIsa, Box<dyn Error>> {
    let mut fb = settings::builder();
    fb.set("opt_level", "speed")?;
    let isa_builder = isa::lookup_by_name("x86_64")?;
    Ok(isa_builder.finish(settings::Flags::new(fb))?)
}

fn assert_vcode_no_aligned_slice_mem_op(vcode: &str, label: &str) {
    for line in vcode.lines() {
        let t = line.trim();
        let has_mem_operand =
            t.contains('(') && !t.contains("%rsp") && !t.contains("%rbp") && !t.contains("%rip");
        if !has_mem_operand {
            continue;
        }
        let op = t.split_whitespace().next().unwrap_or("");
        assert!(
            !matches!(
                op,
                "movapd"
                    | "movaps"
                    | "movdqa"
                    | "addpd"
                    | "subpd"
                    | "mulpd"
                    | "addps"
                    | "subps"
                    | "mulps"
                    | "paddq"
                    | "paddd"
            ),
            "{label}: SSE2 vcode emitted aligned-only 128-bit memory operand `{t}`"
        );
    }
}

fn assert_special_matches(actual: f64, expected: f64, label: &str) {
    if expected.is_nan() {
        assert!(actual.is_nan(), "{label}: expected NaN, got {actual}");
    } else if expected == 0.0 {
        assert!(
            actual == 0.0 && actual.is_sign_negative() == expected.is_sign_negative(),
            "{label}: expected signed zero {expected:?}, got {actual:?}"
        );
    } else if expected.is_infinite() {
        assert!(
            actual.is_infinite() && actual.is_sign_negative() == expected.is_sign_negative(),
            "{label}: expected {expected:?}, got {actual:?}"
        );
    } else {
        assert!(
            (actual - expected).abs() <= 1e-6,
            "{label}: expected {expected}, got {actual}"
        );
    }
}

#[test]
fn remez_all_six_functions_elided_horner_and_estrin_f64_and_f32() -> TestRes {
    for &func in &RemezFuncKind::ALL {
        let (p_lo, p_hi) = func.primary_domain();
        let dom = ApproxDomain::new(p_lo, p_hi)?;
        for scheme in [PolyEvalScheme::Horner, PolyEvalScheme::Estrin] {
            // f64 primary-domain elided kernel
            let spec64 = RemezSpec {
                func,
                float_kind: ApproxFloatKind::F64,
                domain: dom,
                budget: ApproxBudget::Both {
                    abs: 1.5e-3,
                    rel: 1.5e-2,
                },
                scheme,
            };
            let plan64 =
                select_remez_plan("remez_elide_f64", spec64, TargetKind::X86_64Avx2, false)?;
            let ApproxMathOp::RemezPoly {
                elide_range_reduction,
                proved_max_abs_err,
                proved_max_rel_err,
                ..
            } = plan64.op
            else {
                return Err("expected RemezPoly".into());
            };
            assert!(elide_range_reduction);

            let insp = inspect_approx_kernel_codegen(&plan64, OptLevel::Speed)?;
            assert!(insp.uses_simd_types);
            assert!(insp.has_unaligned_vec_mem);
            assert!(!insp.has_trusted_vec_mem);

            let jit64 = compile_approx_kernel_jit(&plan64, OptLevel::Speed)?;
            let mut xs: Vec<f64> = (0..257)
                .map(|i| p_lo + (p_hi - p_lo) * (i as f64 / 256.0))
                .collect();
            xs.push(0.0);
            xs.push(-0.0);
            xs.push(f64::INFINITY);
            xs.push(f64::NEG_INFINITY);
            xs.push(f64::NAN);
            let mut out = vec![0.0f64; xs.len()];
            exec_approx_f64_jit(&jit64, &xs, &mut out)?;

            for i in 0..257 {
                let exact = eval_approx_func_exact(func, xs[i]);
                let abs_err = (out[i] - exact).abs();
                assert!(
                    abs_err <= proved_max_abs_err,
                    "{func:?} {scheme:?} f64 x={} abs_err={abs_err:e} > {proved_max_abs_err:e}",
                    xs[i]
                );
                if exact.abs() > 1e-12 {
                    let rel_err = abs_err / exact.abs();
                    assert!(
                        rel_err <= proved_max_rel_err,
                        "{func:?} {scheme:?} f64 x={} rel_err={rel_err:e} > {proved_max_rel_err:e}",
                        xs[i]
                    );
                }
            }
            for &idx in &[257usize, 258, 259, 260, 261] {
                let exact = eval_approx_func_exact(func, xs[idx]);
                assert_special_matches(out[idx], exact, &format!("{func:?} special {}", xs[idx]));
            }

            // f32 primary-domain elided kernel
            let spec32 = RemezSpec {
                func,
                float_kind: ApproxFloatKind::F32,
                domain: dom,
                budget: ApproxBudget::Abs(1.5e-3),
                scheme,
            };
            let plan32 =
                select_remez_plan("remez_elide_f32", spec32, TargetKind::X86_64Avx2, false)?;
            let jit32 = compile_approx_kernel_jit(&plan32, OptLevel::Speed)?;
            let xs32: Vec<f32> = (0..131)
                .map(|i| (p_lo + (p_hi - p_lo) * (i as f64 / 130.0)) as f32)
                .collect();
            let mut out32 = vec![0.0f32; xs32.len()];
            exec_approx_f32_jit(&jit32, &xs32, &mut out32)?;
            for i in 0..xs32.len() {
                let exact = eval_approx_func_exact(func, f64::from(xs32[i]));
                assert!((f64::from(out32[i]) - exact).abs() <= 1.5e-3);
            }
        }
    }
    Ok(())
}

#[test]
fn remez_wide_domain_range_reduction_and_subnormals() -> TestRes {
    // 1. Wide Exp including subnormal output (-720.0), overflow (+750.0), underflow (-800.0)
    let exp_plan = select_remez_plan(
        "wide_exp_f64",
        RemezSpec {
            func: RemezFuncKind::Exp,
            float_kind: ApproxFloatKind::F64,
            domain: ApproxDomain::new(-720.0, 100.0)?,
            budget: ApproxBudget::Rel(1e-8),
            scheme: PolyEvalScheme::Estrin,
        },
        TargetKind::X86_64Avx2,
        false,
    )?;
    assert!(matches!(
        exp_plan.op,
        ApproxMathOp::RemezPoly {
            elide_range_reduction: false,
            degree: 7,
            ..
        }
    ));
    let jit_exp = compile_approx_kernel_jit(&exp_plan, OptLevel::Speed)?;
    let exp_in = [
        -720.0f64,
        -708.0,
        -50.0,
        -1.0,
        0.0,
        1.0,
        50.0,
        100.0,
        750.0,
        -800.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
    ];
    let mut exp_out = [0.0f64; 13];
    exec_approx_f64_jit(&jit_exp, &exp_in, &mut exp_out)?;
    for i in 0..8 {
        let exact = exp_in[i].exp();
        assert!(exact > 0.0);
        let rel = (exp_out[i] - exact).abs() / exact;
        assert!(rel <= 1e-8, "exp({}) rel={rel:e}", exp_in[i]);
    }
    assert!(exp_out[0].is_subnormal()); // -720.0 survives as exact subnormal!
    assert_eq!(exp_out[8], f64::INFINITY);
    assert_eq!(exp_out[9], 0.0);
    assert_eq!(exp_out[10], f64::INFINITY);
    assert_eq!(exp_out[11], 0.0);
    assert!(exp_out[12].is_nan());

    // 2. Wide Sin, Cos, Tanh, Sigmoid, Gelu in f64 & f32
    let wide_cases = [
        (RemezFuncKind::Sin, -50.0, 50.0, ApproxBudget::Abs(1e-6)),
        (RemezFuncKind::Cos, -50.0, 50.0, ApproxBudget::Abs(1e-6)),
        (
            RemezFuncKind::Tanh,
            -12.0,
            12.0,
            ApproxBudget::Both {
                abs: 1e-3,
                rel: 1e-3,
            },
        ),
        (
            RemezFuncKind::Sigmoid,
            -20.0,
            20.0,
            ApproxBudget::Both {
                abs: 1e-6,
                rel: 1e-6,
            },
        ),
        (RemezFuncKind::Gelu, -12.0, 12.0, ApproxBudget::Abs(1e-3)),
    ];
    for (func, lo, hi, budget) in wide_cases {
        let plan = select_remez_plan(
            "wide_func_f64",
            RemezSpec {
                func,
                float_kind: ApproxFloatKind::F64,
                domain: ApproxDomain::new(lo, hi)?,
                budget,
                scheme: PolyEvalScheme::Horner,
            },
            TargetKind::X86_64Avx2,
            false,
        )?;
        let jit = compile_approx_kernel_jit(&plan, OptLevel::Speed)?;
        let xs: Vec<f64> = (0..199)
            .map(|i| lo + (hi - lo) * (i as f64 / 198.0))
            .collect();
        let mut out = vec![0.0f64; xs.len()];
        exec_approx_f64_jit(&jit, &xs, &mut out)?;
        for i in 0..xs.len() {
            let exact = eval_approx_func_exact(func, xs[i]);
            let abs_err = (out[i] - exact).abs();
            if let Some(lim) = budget.abs_limit() {
                assert!(
                    abs_err <= lim,
                    "{func:?} x={} abs_err={abs_err:e} > {lim:e}",
                    xs[i]
                );
            }
        }
    }

    // Wide Exp & Trig in f32
    for func in [
        RemezFuncKind::Exp,
        RemezFuncKind::Sin,
        RemezFuncKind::Sigmoid,
    ] {
        let plan = select_remez_plan(
            "wide_f32",
            RemezSpec {
                func,
                float_kind: ApproxFloatKind::F32,
                domain: ApproxDomain::new(-10.0, 10.0)?,
                budget: if func == RemezFuncKind::Exp {
                    ApproxBudget::Rel(1e-5)
                } else {
                    ApproxBudget::Abs(1e-4)
                },
                scheme: PolyEvalScheme::Horner,
            },
            TargetKind::X86_64Avx2,
            false,
        )?;
        let jit = compile_approx_kernel_jit(&plan, OptLevel::Speed)?;
        let xs: Vec<f32> = (-20..=20).map(|i| (i as f32) * 0.5).collect();
        let mut out = vec![0.0f32; xs.len()];
        exec_approx_f32_jit(&jit, &xs, &mut out)?;
        for i in 0..xs.len() {
            let exact = eval_approx_func_exact(func, f64::from(xs[i]));
            let err = (f64::from(out[i]) - exact).abs();
            if func == RemezFuncKind::Exp {
                assert!(err / exact <= 1e-5);
            } else {
                assert!(err <= 1e-4);
            }
        }
    }
    Ok(())
}

#[test]
fn pwl_lut_synthesis_and_jit_execution_with_adversarial_inputs() -> TestRes {
    for &func in &RemezFuncKind::ALL {
        let dom = ApproxDomain::new(-3.0, 3.0)?;
        let plan64 = synthesize_pwl_lut(
            "pwl_f64",
            func,
            ApproxFloatKind::F64,
            dom,
            ApproxBudget::Abs(1e-4),
            TargetKind::X86_64Avx2,
            false,
        )?;
        let ApproxMathOp::PwlLut {
            proved_max_abs_err,
            ref table,
            ..
        } = plan64.op
        else {
            return Err("expected PwlLut".into());
        };
        assert!(table.segments.is_power_of_two() && table.segments >= 4);
        assert!(proved_max_abs_err <= 1e-4);

        let jit64 = compile_approx_kernel_jit(&plan64, OptLevel::Speed)?;
        let mut xs: Vec<f64> = (0..259).map(|i| -3.0 + 6.0 * (i as f64 / 258.0)).collect();
        // Adversarial out-of-domain + IEEE special inputs must NEVER read out-of-bounds!
        xs.extend_from_slice(&[
            -1e100,
            1e100,
            0.0,
            -0.0,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ]);
        let mut out = vec![0.0f64; xs.len()];
        exec_approx_f64_jit(&jit64, &xs, &mut out)?;
        for i in 0..259 {
            let exact = eval_approx_func_exact(func, xs[i]);
            assert!(
                (out[i] - exact).abs() <= proved_max_abs_err,
                "pwl f64 {func:?} x={} err={:e} > {proved_max_abs_err:e}",
                xs[i],
                (out[i] - exact).abs()
            );
        }
        assert!(out[xs.len() - 1].is_nan());

        // f32 PWL LUT
        let plan32 = synthesize_pwl_lut(
            "pwl_f32",
            func,
            ApproxFloatKind::F32,
            dom,
            ApproxBudget::Abs(5e-4),
            TargetKind::X86_64Avx2,
            false,
        )?;
        let jit32 = compile_approx_kernel_jit(&plan32, OptLevel::Speed)?;
        let xs32: Vec<f32> = (0..67)
            .map(|i| -3.0f32 + 6.0f32 * (i as f32 / 66.0f32))
            .collect();
        let mut out32 = vec![0.0f32; xs32.len()];
        exec_approx_f32_jit(&jit32, &xs32, &mut out32)?;
        for i in 0..xs32.len() {
            let exact = eval_approx_func_exact(func, f64::from(xs32[i]));
            assert!((f64::from(out32[i]) - exact).abs() <= 5e-4);
        }
    }
    Ok(())
}

#[test]
fn newton_raphson_all_tiers_subnormals_and_ieee_specials() -> TestRes {
    let budgets_and_expected = [
        (5e-2, NewtonStrategy::Refined { iterations: 0 }),
        (2e-3, NewtonStrategy::Refined { iterations: 1 }),
        (1e-5, NewtonStrategy::Refined { iterations: 2 }),
        (1e-12, NewtonStrategy::ExactIeeeFallback),
    ];

    for func in [
        NewtonFuncKind::Rcp,
        NewtonFuncKind::Rsqrt,
        NewtonFuncKind::Sqrt,
    ] {
        for (rel_lim, expected_strat) in budgets_and_expected {
            let plan64 = select_newton_plan(
                "newton_f64",
                func,
                ApproxFloatKind::F64,
                ApproxBudget::Rel(rel_lim),
                TargetKind::X86_64Avx2,
                false,
            )?;
            let ApproxMathOp::NewtonRefine {
                strategy,
                proved_max_rel_err,
                ..
            } = plan64.op
            else {
                return Err("expected NewtonRefine".into());
            };
            if func != NewtonFuncKind::Rcp {
                assert_eq!(strategy, expected_strat);
            }
            let jit64 = compile_approx_kernel_jit(&plan64, OptLevel::Speed)?;
            // Includes subnormal (1e-310), huge normal (1e300), positive, negative, ±0, ±∞, NaN!
            let xs = [
                1e-310_f64,
                1e-50,
                0.25,
                1.0,
                2.0,
                3.7,
                1e50,
                1e300,
                -2.5,
                0.0,
                -0.0,
                f64::INFINITY,
                f64::NEG_INFINITY,
                f64::NAN,
            ];
            let mut out = [0.0f64; 14];
            exec_approx_f64_jit(&jit64, &xs, &mut out)?;

            for i in 0..8 {
                let exact = eval_newton_func_exact(func, xs[i]);
                if exact.is_finite() && exact != 0.0 {
                    let rel = (out[i] - exact).abs() / exact.abs();
                    assert!(
                        rel <= proved_max_rel_err * 1.05 + 1e-14,
                        "{func:?} {strategy:?} x={:e} rel={rel:e} > {proved_max_rel_err:e}",
                        xs[i]
                    );
                }
            }
            // Negative input + special values
            for &idx in &[8usize, 9, 10, 11, 12, 13] {
                let exact = eval_newton_func_exact(func, xs[idx]);
                if exact.is_finite() && exact != 0.0 {
                    let rel = (out[idx] - exact).abs() / exact.abs();
                    assert!(rel <= proved_max_rel_err * 1.05 + 1e-14);
                } else {
                    assert_special_matches(out[idx], exact, &format!("{func:?} x={}", xs[idx]));
                }
            }
        }

        // f32 Newton (refined + exact fallback)
        for rel_lim in [1e-2, 1e-5, 1e-7] {
            let plan32 = select_newton_plan(
                "newton_f32",
                func,
                ApproxFloatKind::F32,
                ApproxBudget::Rel(rel_lim),
                TargetKind::X86_64Avx2,
                false,
            )?;
            let jit32 = compile_approx_kernel_jit(&plan32, OptLevel::Speed)?;
            let xs32 = [
                1e-40_f32,
                0.5,
                1.5,
                9.0,
                1e35,
                0.0,
                -0.0,
                f32::INFINITY,
                f32::NAN,
            ];
            let mut out32 = [0.0f32; 9];
            exec_approx_f32_jit(&jit32, &xs32, &mut out32)?;
            for i in 0..5 {
                let exact = eval_newton_func_exact(func, f64::from(xs32[i]));
                if exact.is_finite()
                    && exact != 0.0
                    && (exact as f32).is_finite()
                    && (exact as f32) != 0.0
                {
                    let rel = (f64::from(out32[i]) - exact).abs() / exact.abs();
                    assert!(rel <= rel_lim * 1.1 + 1e-6);
                }
            }
            assert!(out32[8].is_nan());
        }
    }
    Ok(())
}

#[test]
fn bilinear_kernels_exact_mul_counts_and_aot_object_clean() -> TestRes {
    let cases = [
        (BilinearKernelKind::GaussComplexI64, false, "bilin_gauss"),
        (BilinearKernelKind::DeGrooteQuatI64, false, "bilin_degroote"),
        (BilinearKernelKind::Karatsuba2LimbI64, false, "bilin_karat"),
        (
            BilinearKernelKind::StrassenWinograd2x2I64,
            false,
            "bilin_strassen_i64",
        ),
        (
            BilinearKernelKind::StrassenWinograd2x2F64,
            true,
            "bilin_strassen_f64",
        ),
        (
            BilinearKernelKind::StrassenWinograd2x2F32,
            true,
            "bilin_strassen_f32",
        ),
    ];
    for (kind, approx_opt_in, sym) in cases {
        let plan = plan_bilinear_kernel(sym, kind, TargetKind::X86_64Avx2, approx_opt_in, false)?;
        let insp = inspect_approx_kernel_codegen(&plan, OptLevel::Speed)?;
        assert_eq!(insp.symbol, sym);
        assert!(insp.code_bytes > 0);
        // Verify EXACT scalar multiplication count in CLIF (3 / 7 / 8)!
        assert_eq!(
            insp.scalar_mul_count,
            kind.mul_count(),
            "{kind:?} expected {} muls, got {}\nCLIF:\n{}",
            kind.mul_count(),
            insp.scalar_mul_count,
            insp.clif
        );
        // AOT relocatable ELF .o emission has 0 compiler symbols!
        let obj_bytes = emit_approx_kernel_object(&plan, OptLevel::Speed)?;
        assert!(!obj_bytes.is_empty());
        let syms = list_elf_symbols(&obj_bytes)?;
        assert!(syms.iter().any(|s| s == sym));
        assert!(find_disallowed_symbols(&obj_bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());

        // Execute and verify results against exact schoolbook reference
        let jit = compile_approx_kernel_jit(&plan, OptLevel::Speed)?;
        match kind {
            BilinearKernelKind::GaussComplexI64 => {
                let a = [12i64, -7, -3, 19];
                let b = [5i64, 11, 23, -13];
                let mut out = [0i64; 4];
                exec_bilinear_i64_jit(&jit, &a, &b, &mut out)?;
                assert_eq!(&out[0..2], &eval_gauss_complex_i64_ref([12, -7], [5, 11]));
                assert_eq!(&out[2..4], &eval_gauss_complex_i64_ref([-3, 19], [23, -13]));
            }
            BilinearKernelKind::DeGrooteQuatI64 => {
                let a = [9i64, -4, 7, -11];
                let b = [-5i64, 8, -3, 13];
                let mut out = [0i64; 4];
                exec_bilinear_i64_jit(&jit, &a, &b, &mut out)?;
                assert_eq!(out, eval_de_groote_quat_i64_ref(a, b));
            }
            BilinearKernelKind::Karatsuba2LimbI64 => {
                let a = [17i64, -19];
                let b = [-23i64, 29];
                let mut out = [0i64; 3];
                exec_bilinear_i64_jit(&jit, &a, &b, &mut out)?;
                assert_eq!(out, eval_karatsuba_2limb_i64_ref(a, b));
            }
            BilinearKernelKind::StrassenWinograd2x2I64 => {
                let a = [11i64, -13, 17, -19];
                let b = [23i64, -29, 31, -37];
                let mut out = [0i64; 4];
                exec_bilinear_i64_jit(&jit, &a, &b, &mut out)?;
                assert_eq!(out, eval_strassen_2x2_i64_ref(a, b));
            }
            BilinearKernelKind::StrassenWinograd2x2F64 => {
                let a = [1.5f64, -2.25, 0.75, 3.0];
                let b = [-0.5f64, 1.25, -2.0, 0.25];
                let mut out = [0.0f64; 4];
                exec_bilinear_f64_jit(&jit, &a, &b, &mut out)?;
                let rf = eval_strassen_2x2_f64_ref(a, b);
                for i in 0..4 {
                    assert!((out[i] - rf[i]).abs() <= 1e-12);
                }
            }
            BilinearKernelKind::StrassenWinograd2x2F32 => {
                let a = [1.5f32, -2.25, 0.75, 3.0];
                let b = [-0.5f32, 1.25, -2.0, 0.25];
                let mut out = [0.0f32; 4];
                exec_bilinear_f32_jit(&jit, &a, &b, &mut out)?;
                let rf = eval_strassen_2x2_f32_ref(a, b);
                for i in 0..4 {
                    assert!((out[i] - rf[i]).abs() <= 1e-5);
                }
            }
        }
    }
    Ok(())
}

#[test]
fn baseline_sse2_unaligned_odd_offset_subslices_execute_and_audit_clean() -> TestRes {
    let sse2 = baseline_sse2_isa()?;
    let plans = [
        select_remez_plan(
            "sse2_remez_exp_f64",
            RemezSpec {
                func: RemezFuncKind::Exp,
                float_kind: ApproxFloatKind::F64,
                domain: ApproxDomain::new(-5.0, 5.0)?,
                budget: ApproxBudget::Rel(1e-6),
                scheme: PolyEvalScheme::Estrin,
            },
            TargetKind::X86_64Avx2,
            false,
        )?,
        synthesize_pwl_lut(
            "sse2_pwl_tanh_f64",
            RemezFuncKind::Tanh,
            ApproxFloatKind::F64,
            ApproxDomain::new(-2.0, 2.0)?,
            ApproxBudget::Abs(1e-4),
            TargetKind::X86_64Avx2,
            false,
        )?,
        select_newton_plan(
            "sse2_newton_rsqrt_f64",
            NewtonFuncKind::Rsqrt,
            ApproxFloatKind::F64,
            ApproxBudget::Rel(1e-5),
            TargetKind::X86_64Avx2,
            false,
        )?,
    ];

    for plan in &plans {
        let insp = inspect_approx_kernel_codegen_with_isa(plan, sse2.clone())?;
        assert!(insp.uses_simd_types);
        assert!(insp.has_unaligned_vec_mem);
        assert!(!insp.has_trusted_vec_mem);
        assert!(!insp.uses_native_fma); // baseline SSE2 has_fma == false!
        assert_vcode_no_aligned_slice_mem_op(&insp.vcode, &plan.symbol);
        assert!(
            insp.vcode.contains("movupd"),
            "{}: expected unaligned movupd in SSE2 vcode",
            plan.symbol
        );

        // Execute on deliberately odd-offset subslices (&src[1..], &mut dst[1..])!
        let jit = compile_approx_kernel_jit_with_isa(plan, sse2.clone())?;
        let src_backing: Vec<f64> = (0..18).map(|i| 0.2 + (i as f64) * 0.1).collect();
        let mut dst_backing = [0.0f64; 18];
        exec_approx_f64_jit(&jit, &src_backing[1..16], &mut dst_backing[1..16])?;
        for &val in &dst_backing[1..16] {
            assert!(val.is_finite());
        }
    }

    // Odd-offset f32 subslice (&src[1..], &mut dst[1..]) on baseline SSE2!
    let p32 = select_remez_plan(
        "sse2_remez_sin_f32",
        RemezSpec {
            func: RemezFuncKind::Sin,
            float_kind: ApproxFloatKind::F32,
            domain: ApproxDomain::new(-0.5, 0.5)?,
            budget: ApproxBudget::Abs(1e-5),
            scheme: PolyEvalScheme::Horner,
        },
        TargetKind::X86_64Avx2,
        false,
    )?;
    let insp32 = inspect_approx_kernel_codegen_with_isa(&p32, sse2.clone())?;
    assert!(insp32.has_unaligned_vec_mem && !insp32.has_trusted_vec_mem);
    assert_vcode_no_aligned_slice_mem_op(&insp32.vcode, "sse2_remez_sin_f32");
    assert!(insp32.vcode.contains("movups"));

    let jit32 = compile_approx_kernel_jit_with_isa(&p32, sse2)?;
    let s32: Vec<f32> = (0..22).map(|i| -0.4f32 + (i as f32) * 0.04).collect();
    let mut d32 = [0.0f32; 22];
    exec_approx_f32_jit(&jit32, &s32[1..20], &mut d32[1..20])?;
    for i in 1..20 {
        assert!((d32[i] - s32[i].sin()).abs() <= 1e-5);
    }
    Ok(())
}

#[test]
fn adversarial_budgets_cryptosafe_targets_and_exec_mismatch_fail_closed() -> TestRes {
    let dom = ApproxDomain::new(-0.3, 0.3)?;
    // 1. Invalid symbols
    for bad in ["", "9bad", "bad-sym"] {
        assert!(matches!(
            plan_bilinear_kernel(
                bad,
                BilinearKernelKind::GaussComplexI64,
                TargetKind::X86_64Avx2,
                false,
                false
            ),
            Err(ApproxMathError::InvalidSymbol { .. })
        ));
    }

    // 2. Budget <= 0, NaN, Inf, or < u rejected
    for bad_b in [
        ApproxBudget::Abs(0.0),
        ApproxBudget::Rel(-1.0),
        ApproxBudget::Abs(f64::NAN),
        ApproxBudget::Rel(f64::INFINITY),
        ApproxBudget::Both {
            abs: 1e-3,
            rel: 0.0,
        },
    ] {
        assert!(matches!(
            bad_b.validate(ApproxFloatKind::F64),
            Err(ApproxMathError::InvalidBudget { .. })
        ));
    }
    assert!(matches!(
        ApproxBudget::Abs(1e-20).validate(ApproxFloatKind::F64),
        Err(ApproxMathError::BudgetBelowUnitRoundoff { .. })
    ));
    assert!(matches!(
        ApproxBudget::Rel(1e-10).validate(ApproxFloatKind::F32),
        Err(ApproxMathError::BudgetBelowUnitRoundoff { .. })
    ));

    // 3. Invalid domains
    assert!(matches!(
        ApproxDomain::new(1.0, -1.0),
        Err(ApproxMathError::InvalidDomain { .. })
    ));
    assert!(matches!(
        ApproxDomain::new(f64::NAN, 1.0),
        Err(ApproxMathError::InvalidDomain { .. })
    ));
    assert!(matches!(
        synthesize_pwl_lut(
            "deg_pwl",
            RemezFuncKind::Exp,
            ApproxFloatKind::F64,
            ApproxDomain::new(1.0, 1.0)?,
            ApproxBudget::Abs(1e-2),
            TargetKind::X86_64Avx2,
            false
        ),
        Err(ApproxMathError::InvalidDomain { .. })
    ));

    // 4. @cryptosafe forbids all approximate float ops
    let mk_spec = |func, domain, budget| RemezSpec {
        func,
        float_kind: ApproxFloatKind::F64,
        domain,
        budget,
        scheme: PolyEvalScheme::Horner,
    };
    let avx2 = TargetKind::X86_64Avx2;
    let b3 = ApproxBudget::Abs(1e-3);
    assert!(matches!(
        select_remez_plan("c_remez", mk_spec(RemezFuncKind::Exp, dom, b3), avx2, true),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    ));
    assert!(matches!(
        synthesize_pwl_lut(
            "c_pwl",
            RemezFuncKind::Exp,
            ApproxFloatKind::F64,
            dom,
            b3,
            avx2,
            true
        ),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    ));
    assert!(matches!(
        select_newton_plan(
            "c_nr",
            NewtonFuncKind::Rcp,
            ApproxFloatKind::F64,
            ApproxBudget::Rel(1e-3),
            avx2,
            true
        ),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    ));
    assert!(matches!(
        plan_bilinear_kernel(
            "c_str",
            BilinearKernelKind::StrassenWinograd2x2F64,
            avx2,
            true,
            true
        ),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    ));
    assert!(matches!(
        plan_bilinear_kernel(
            "strict_str",
            BilinearKernelKind::StrassenWinograd2x2F64,
            avx2,
            false,
            false
        ),
        Err(ApproxMathError::StrictFloatBilinearForbidden { .. })
    ));

    // 5. Unsatisfiable ErrorExceedsBudget negative controls
    for (sym, spec) in [
        (
            "too_tight",
            mk_spec(
                RemezFuncKind::Sin,
                ApproxDomain::new(-10.0, 10.0)?,
                ApproxBudget::Rel(1e-3),
            ),
        ),
        (
            "huge_sin",
            mk_spec(
                RemezFuncKind::Sin,
                ApproxDomain::new(-1e8, 1e8)?,
                ApproxBudget::Abs(1e-2),
            ),
        ),
        (
            "huge_exp_abs",
            mk_spec(
                RemezFuncKind::Exp,
                ApproxDomain::new(0.0, 800.0)?,
                ApproxBudget::Abs(1e-2),
            ),
        ),
        (
            "huge_sig_rel",
            mk_spec(
                RemezFuncKind::Sigmoid,
                ApproxDomain::new(-800.0, 10.0)?,
                ApproxBudget::Rel(1e-3),
            ),
        ),
    ] {
        assert!(matches!(
            select_remez_plan(sym, spec, avx2, false),
            Err(ApproxMathError::ErrorExceedsBudget { .. })
        ));
    }
    assert!(matches!(
        synthesize_pwl_lut(
            "pwl_rel",
            RemezFuncKind::Exp,
            ApproxFloatKind::F64,
            dom,
            ApproxBudget::Rel(1e-3),
            avx2,
            false
        ),
        Err(ApproxMathError::ErrorExceedsBudget { .. })
    ));
    assert!(matches!(
        synthesize_pwl_lut(
            "pwl_huge",
            RemezFuncKind::Exp,
            ApproxFloatKind::F64,
            ApproxDomain::new(0.0, 800.0)?,
            ApproxBudget::Abs(1e-9),
            avx2,
            false
        ),
        Err(ApproxMathError::ErrorExceedsBudget { .. })
    ));
    assert!(matches!(
        select_newton_plan(
            "nr_abs",
            NewtonFuncKind::Rcp,
            ApproxFloatKind::F64,
            b3,
            avx2,
            false
        ),
        Err(ApproxMathError::ErrorExceedsBudget { .. })
    ));

    // 6. Exhaustive 12-target TargetBlocker audit (FPU-less, no-F64, scalar-Wasm)
    for &target in &ALL_TARGETS {
        let prof = target_profile(target);
        let res64 = select_remez_plan("t_f64", mk_spec(RemezFuncKind::Exp, dom, b3), target, false);
        if prof.has_hw_fpu && prof.supports_f64 && prof.simd_lane_bits > 0 {
            assert!(res64.is_ok(), "target {target:?} should accept f64 SIMD");
        } else {
            assert!(matches!(res64, Err(ApproxMathError::TargetBlocker { .. })));
        }
    }

    // 7. KernelMismatch & SliceLengthMismatch execution guards + live_objects() == 0
    let p_i64 = plan_bilinear_kernel(
        "m_i64",
        BilinearKernelKind::GaussComplexI64,
        TargetKind::X86_64Avx2,
        false,
        false,
    )?;
    let k_i64 = compile_approx_kernel_jit(&p_i64, OptLevel::Speed)?;
    let mut out_f64 = [0.0f64; 2];
    let mut out_f32 = [0.0f32; 2];
    let mut out_i64 = [0i64; 2];
    assert!(matches!(
        exec_approx_f64_jit(&k_i64, &[1.0, 2.0], &mut out_f64),
        Err(ApproxMathError::KernelMismatch { .. })
    ));
    assert!(matches!(
        exec_bilinear_f64_jit(&k_i64, &[1.0; 4], &[1.0; 4], &mut [0.0; 4]),
        Err(ApproxMathError::KernelMismatch { .. })
    ));
    assert!(matches!(
        exec_bilinear_f32_jit(&k_i64, &[1.0; 4], &[1.0; 4], &mut [0.0; 4]),
        Err(ApproxMathError::KernelMismatch { .. })
    ));
    assert!(matches!(
        exec_bilinear_i64_jit(&k_i64, &[1, 2, 3], &[1, 2, 3], &mut out_i64),
        Err(ApproxMathError::SliceLengthMismatch { .. })
    ));
    assert!(matches!(
        exec_bilinear_i64_jit(&k_i64, &[1, 2], &[1], &mut out_i64),
        Err(ApproxMathError::SliceLengthMismatch { .. })
    ));

    let p_f64 = plan_bilinear_kernel(
        "m_f64",
        BilinearKernelKind::StrassenWinograd2x2F64,
        TargetKind::X86_64Avx2,
        true,
        false,
    )?;
    let k_f64 = compile_approx_kernel_jit(&p_f64, OptLevel::Speed)?;
    assert!(matches!(
        exec_bilinear_i64_jit(&k_f64, &[1; 4], &[1; 4], &mut [0; 4]),
        Err(ApproxMathError::KernelMismatch { .. })
    ));

    let p_nr = select_newton_plan(
        "m_nr",
        NewtonFuncKind::Rcp,
        ApproxFloatKind::F64,
        ApproxBudget::Rel(1e-3),
        TargetKind::X86_64Avx2,
        false,
    )?;
    let k_nr = compile_approx_kernel_jit(&p_nr, OptLevel::Speed)?;
    assert!(matches!(
        exec_approx_f32_jit(&k_nr, &[1.0, 2.0], &mut out_f32),
        Err(ApproxMathError::KernelMismatch { .. })
    ));
    assert!(matches!(
        exec_bilinear_i64_jit(&k_nr, &[1; 4], &[1; 4], &mut [0; 4]),
        Err(ApproxMathError::KernelMismatch { .. })
    ));
    assert!(matches!(
        exec_approx_f64_jit(&k_nr, &[1.0, 2.0, 3.0], &mut out_f64),
        Err(ApproxMathError::SliceLengthMismatch { .. })
    ));
    assert_eq!(zed_rt::RtHeap::new().live_objects(), 0);
    Ok(())
}
