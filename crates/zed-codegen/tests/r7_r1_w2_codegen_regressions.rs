//! Dedicated `#1077` regressions for `U-10` and `U-11` (`zed-codegen`):
//! - `DeGrooteQuatI64` overflow-free half-sum & half-diff (`a = b = [0, 1<<31, 0, 0]`).
//! - `PwlLut` Cody-Waite `F32` large-offset domain `[1e6 + 0.03, 1e6 + 1.03]`.
//! - `QuantLutMatvec` constant-time register-resident `swizzle` tail (zero data-indexed scalar loads).
//! - `abi_dual` `Bool(99)` rejection, `UnboxedSingleton` atom preservation, `F32` `fpromote`
//!   CLIF/codec promotion, and unified `k >= 33` bare-atom union `UnboxedScalar (8 B)` parity.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::OptLevel;
use zed_codegen::abi_dual::{
    AbiDualError, DualNicheContext, DualNicheKind, TaggedWord, classify_dual_niche,
    decode_niche_word, emit_niche_boundary_clif, encode_niche_word,
};
use zed_codegen::approx_math::{
    ApproxBudget, ApproxDomain, ApproxFloatKind, ApproxMathOp, BilinearKernelKind, RemezFuncKind,
    compile_approx_kernel_jit, eval_approx_func_exact, eval_de_groote_quat_i64_ref,
    exec_approx_f32_jit, exec_bilinear_i64_jit, plan_bilinear_kernel, synthesize_pwl_lut,
};
use zed_codegen::quant_simd::{
    LutQuantFormat, QuantKernelOp, QuantKernelPlan, build_lut_matvec_tables,
    compile_quant_kernel_jit, eval_lut_matvec_ref, inspect_quant_kernel_codegen,
    pack_lut_matvec_weights,
};
use zed_codegen::strategy::TargetKind;
use zed_intern::SymId;
use zed_rt::tag;
use zed_zir::{CanonicalNicheContext, CanonicalNicheKind, ZirType, classify_canonical_niche};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn u10_degroote_quat_i64_overflow_free_half_sum_and_half_diff() -> TestRes {
    let plan = plan_bilinear_kernel(
        "u10_dg_quat",
        BilinearKernelKind::DeGrooteQuatI64,
        TargetKind::X86_64Avx2,
        false,
        false,
    )?;
    let jit = compile_approx_kernel_jit(&plan, OptLevel::Speed)?;

    // Exact C-B13 reproducer: m4 = m5 = (1<<31)*(1<<31) = 1<<62 -> m4 + m5 = 1<<63 overflows i64!
    let half_pos = 1i64 << 31;
    let cases = [
        ([0i64, half_pos, 0, 0], [0i64, half_pos, 0, 0]),
        ([half_pos, 0, 0, 0], [half_pos, 0, 0, 0]),
        ([0, 0, half_pos, 0], [0, 0, -half_pos, 0]),
        ([0, 0, 0, half_pos], [0, 0, 0, half_pos]),
        (
            [1 << 30, -(1 << 30), 1 << 30, -(1 << 30)],
            [-(1 << 30), 1 << 30, -(1 << 30), 1 << 30],
        ),
    ];
    for (a, b) in cases {
        let mut got = [0i64; 4];
        exec_bilinear_i64_jit(&jit, &a, &b, &mut got)?;
        let expected = eval_de_groote_quat_i64_ref(a, b);
        assert_eq!(
            got, expected,
            "DeGrooteQuatI64 mismatch on a={a:?}, b={b:?}"
        );
    }
    let mut repro_out = [0i64; 4];
    exec_bilinear_i64_jit(
        &jit,
        &[0, half_pos, 0, 0],
        &[0, half_pos, 0, 0],
        &mut repro_out,
    )?;
    assert_eq!(repro_out, [-4_611_686_018_427_387_904, 0, 0, 0]);
    Ok(())
}

#[test]
fn u10_pwl_lut_cody_waite_f32_large_offset_domain_accuracy() -> TestRes {
    let lo = 1_000_000.03f64;
    let hi = 1_000_001.03f64;
    let dom = ApproxDomain::new(lo, hi)?;
    let plan = synthesize_pwl_lut(
        "u10_pwl_cw_f32",
        RemezFuncKind::Sin,
        ApproxFloatKind::F32,
        dom,
        ApproxBudget::Abs(1e-3),
        TargetKind::X86_64Avx2,
        false,
    )?;
    let ApproxMathOp::PwlLut {
        proved_max_abs_err, ..
    } = plan.op
    else {
        return Err("expected PwlLut plan".into());
    };
    assert!(proved_max_abs_err <= 1e-3);

    let jit = compile_approx_kernel_jit(&plan, OptLevel::Speed)?;
    // Enumerate strictly in-domain `f32` values inside `[lo, hi]` (rounding `lo` down or `hi` up
    // produces out-of-domain floats that clamp to the boundary).
    let xs: Vec<f32> = (0..1025)
        .map(|i| (lo + (hi - lo) * (f64::from(i) / 1024.0)) as f32)
        .filter(|&x| f64::from(x) >= lo && f64::from(x) <= hi)
        .collect();
    assert!(!xs.is_empty());
    let mut out = vec![0.0f32; xs.len()];
    exec_approx_f32_jit(&jit, &xs, &mut out)?;
    let mut worst = 0.0f64;
    for (&x, &y) in xs.iter().zip(out.iter()) {
        let exact = eval_approx_func_exact(RemezFuncKind::Sin, f64::from(x));
        let err = (f64::from(y) - exact).abs();
        worst = worst.max(err);
    }
    assert!(
        worst <= proved_max_abs_err && worst <= 1e-3,
        "F32 PWL Cody-Waite worst error {worst:e} exceeded proved {proved_max_abs_err:e}"
    );
    Ok(())
}

#[test]
fn u10_quant_lut_matvec_constant_time_swizzle_tail_audit_and_parity() -> TestRes {
    for format in [
        LutQuantFormat::I4,
        LutQuantFormat::U4,
        LutQuantFormat::T158Pair,
    ] {
        let plan = QuantKernelPlan::new(
            format!("u10_ct_lut_{}", format.tag()),
            TargetKind::X86_64Avx2,
            QuantKernelOp::QuantLutMatvec { format },
            true,
            true,
        )?;
        let insp = inspect_quant_kernel_codegen(&plan, OptLevel::Speed)?;
        // Constant-time guarantee: BOTH main tile AND `< 16`-row remainder tail use register-resident
        // `swizzle` (NEVER scalar `sload8` / `uload8` indexing into the 16-byte LUT via secret nibble).
        let swizzle_count = insp.clif.matches("swizzle ").count();
        assert!(
            swizzle_count >= 4,
            "expected register-resident swizzle in both main loop and tail for {format:?}, got {swizzle_count}:\n{}",
            insp.clif
        );
        // Verify ZERO `sload8` (which previously indexed `[lut_ptr + nib]` in scalar tail).
        assert!(
            !insp.clif.contains("sload8"),
            "data-indexed scalar sload8 LUT load leaked into CLIF for {format:?}:\n{}",
            insp.clif
        );

        let jit = compile_quant_kernel_jit(&plan, OptLevel::Speed)?;
        let epn = format.elems_per_nibble();
        for &(rows, cols) in &[(1usize, 5usize), (5, 9), (15, 7), (19, 13)] {
            let raw_w: Vec<i8> = (0..(rows * cols))
                .map(|i| match format {
                    LutQuantFormat::I4 => ((i % 16) as i8) - 8,
                    LutQuantFormat::U4 => (i % 16) as i8,
                    LutQuantFormat::T158Pair => [-1i8, 0, 1][i % 3],
                    _ => 0,
                })
                .collect();
            let acts: Vec<i8> = (0..cols)
                .map(|i| ((i * 17) as i8).wrapping_sub(64))
                .collect();
            let packed = pack_lut_matvec_weights(format, rows, cols, &raw_w)?;
            let luts = build_lut_matvec_tables(format, &acts);
            let n_groups = cols.div_ceil(epn);
            let mut expected = vec![0i32; rows];
            eval_lut_matvec_ref(format, rows, cols, &packed, &acts, &mut expected)?;
            let mut got = vec![-1i32; rows];
            jit.exec_lut_matvec(rows, n_groups, &packed, &luts, &mut got)?;
            assert_eq!(got, expected, "CT tail mismatch {format:?} ({rows}x{cols})");
        }
    }
    Ok(())
}

#[test]
fn u11_abi_dual_bool_bounds_singleton_atom_f32_fpromote_and_niche_k_gt_32() -> TestRes {
    // 1. Bool(99) & Unit(7) rejected in both decode_niche_word and encode_niche_word.
    let bool_plan = classify_dual_niche(&ZirType::Bool, None, DualNicheContext::default());
    assert!(matches!(
        decode_niche_word(&bool_plan, 99),
        Err(AbiDualError::InvalidNicheRaw(_))
    ));
    assert!(matches!(
        encode_niche_word(
            &bool_plan,
            TaggedWord {
                tag: tag::BOOL,
                payload: 99
            }
        ),
        Err(AbiDualError::InvalidNicheValue(_))
    ));
    assert_eq!(decode_niche_word(&bool_plan, 0)?.payload, 0);
    assert_eq!(decode_niche_word(&bool_plan, 1)?.payload, 1);

    let unit_plan = classify_dual_niche(&ZirType::Unit, None, DualNicheContext::default());
    assert!(matches!(
        decode_niche_word(&unit_plan, 7),
        Err(AbiDualError::InvalidNicheRaw(_))
    ));
    assert!(matches!(
        encode_niche_word(
            &unit_plan,
            TaggedWord {
                tag: tag::UNIT,
                payload: 7
            }
        ),
        Err(AbiDualError::InvalidNicheValue(_))
    ));

    // 2. UnboxedSingleton bare atom (#myTag) preserves exact AtomId and NEVER erases to tag::UNIT!
    for (ty, wrapper_tag) in [
        (ZirType::Unit, 77u32),
        (ZirType::Atom(Some(SymId(77))), 0u32),
    ] {
        let p = classify_dual_niche(
            &ty,
            None,
            DualNicheContext {
                sole_singleton_wrapper: true,
                singleton_wrapper_tag: wrapper_tag,
                ..DualNicheContext::default()
            },
        );
        assert_eq!(p.kind, DualNicheKind::UnboxedSingleton);
        assert_eq!(p.scalar_word_tag, tag::ATOM);
        assert_eq!(p.singleton_wrapper_tag, 77);
        assert_eq!(decode_niche_word(&p, 0)?, TaggedWord::atom(77));
        assert_eq!(decode_niche_word(&p, 77)?, TaggedWord::atom(77));
        assert!(decode_niche_word(&p, 88).is_err());
        assert_eq!(encode_niche_word(&p, TaggedWord::atom(77))?, 77);
        assert!(encode_niche_word(&p, TaggedWord::atom(88)).is_err());
        let clif = emit_niche_boundary_clif("u11_singleton_atom", &p)?;
        assert!(clif.verified);
        assert!(
            clif.clif_ir.contains("iconst.i64 77"),
            "CLIF:\n{}",
            clif.clif_ir
        );
    }

    // 3. F32 promotes cleanly via fpromote.f64 before bitcasting to tag::F64 Word!
    let f32_plan = classify_dual_niche(&ZirType::F32, None, DualNicheContext::default());
    assert!(f32_plan.scalar_is_f32);
    let f32_raw = u64::from(1.5f32.to_bits());
    let decoded = decode_niche_word(&f32_plan, f32_raw)?;
    assert_eq!(decoded, TaggedWord::f64_bits(1.5f64.to_bits()));
    assert_eq!(encode_niche_word(&f32_plan, decoded)?, f32_raw);
    assert!(decode_niche_word(&f32_plan, 1u64 << 40).is_err());
    assert!(
        encode_niche_word(&f32_plan, TaggedWord::f64_bits((1.0 + 1e-12f64).to_bits())).is_err()
    );
    let f32_clif = emit_niche_boundary_clif("u11_f32_promote", &f32_plan)?;
    assert!(f32_clif.verified);
    assert!(
        f32_clif.clif_ir.contains("fpromote.f64"),
        "expected fpromote.f64 in CLIF:\n{}",
        f32_clif.clif_ir
    );

    // 4. Unified canonical niche classifier for k = 33, 64, 500 bare-atom unions!
    for k in [33u32, 64, 500] {
        let u = ZirType::Union((0..k).map(|i| ZirType::Atom(Some(SymId(i)))).collect());
        let p_zir = classify_canonical_niche(&u, None, CanonicalNicheContext::default());
        let p_cg = classify_dual_niche(&u, None, DualNicheContext::default());
        assert_eq!(p_zir.kind, CanonicalNicheKind::UnboxedScalar);
        assert_eq!(p_cg.kind, DualNicheKind::UnboxedScalar);
        assert_eq!(p_cg.register_bytes, 8);
        assert_eq!(p_cg.scalar_word_tag, tag::ATOM);
        let w = TaggedWord::atom(k - 1);
        let raw = encode_niche_word(&p_cg, w)?;
        assert_eq!(decode_niche_word(&p_cg, raw)?, w);
    }
    Ok(())
}
