//! Deep pre-`v0.0.1` adversarial soundness, precision, saturation, NaN/Inf/subnormal,
//! zero-dim/empty-tile, duplicate-arm, TRMC, and fail-closed regression suite across
//! all 13 `crates/zed-codegen` Slice B subsystems.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::approx_math::{
    ApproxBudget, ApproxDomain, ApproxFloatKind, BilinearKernelKind, NewtonFuncKind,
    PolyEvalScheme, RemezFuncKind, RemezSpec, plan_bilinear_kernel, select_newton_plan,
    select_remez_plan, synthesize_pwl_lut,
};
use zed_codegen::quant_simd::{
    FixedBinOp, FixedFormat, FixedOverflowMode, LutQuantFormat, TernaryPack, eval_fixed_i16_ref,
    eval_fixed_i32_ref, eval_i1_xnor_dot_ref, eval_i8_dot_ss_ref, eval_i8_dot_su_ref,
    eval_i8_dot_uu_ref, eval_lut_matvec_ref, eval_lut_quant_dot_ref, eval_t1_58_dot_ref,
    round_shift_ties_to_even_i32, round_shift_ties_to_even_i64,
};
use zed_codegen::simd::{
    eval_axpy_ref_f64, eval_axpy_ref_i64, eval_canonical_tree_reduce_ref_f32,
    eval_canonical_tree_reduce_ref_f64, eval_map_affine_ref_f64, eval_map_affine_ref_i64,
    eval_stencil_1d_ref_f64, eval_stencil_1d_ref_i64,
};
use zed_codegen::ssa_vec_backends::{X86IsaTier, validate_isa_tier_for_mask};
use zed_codegen::strategy::TargetKind;
use zed_codegen::wavefront_tiled::{
    WavefrontDispatchPolicy, WavefrontTiled2DPlan, compile_wavefront_tiled_2d_jit,
    exec_wavefront_tiled_edit_jit,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn slice_b_quant_simd_rounding_saturation_and_fail_closed_edges() -> TestRes {
    // Ties-to-even rounding across shift=0, normal shifts, clamped shifts, and MIN/MAX extremes.
    assert_eq!(round_shift_ties_to_even_i32(i32::MIN, 0), i32::MIN);
    assert_eq!(round_shift_ties_to_even_i32(i32::MAX, 0), i32::MAX);
    assert_eq!(round_shift_ties_to_even_i32(1, 1), 0);
    assert_eq!(round_shift_ties_to_even_i32(3, 1), 2);
    assert_eq!(round_shift_ties_to_even_i32(-1, 1), 0);
    assert_eq!(round_shift_ties_to_even_i32(-3, 1), -2);
    assert_eq!(round_shift_ties_to_even_i32(i32::MIN, 31), -1);
    assert_eq!(round_shift_ties_to_even_i32(i32::MIN, 255), -1);

    assert_eq!(round_shift_ties_to_even_i64(i64::MIN, 0), i64::MIN);
    assert_eq!(round_shift_ties_to_even_i64(i64::MAX, 0), i64::MAX);
    assert_eq!(round_shift_ties_to_even_i64(1, 1), 0);
    assert_eq!(round_shift_ties_to_even_i64(3, 1), 2);
    assert_eq!(round_shift_ties_to_even_i64(-1, 1), 0);
    assert_eq!(round_shift_ties_to_even_i64(-3, 1), -2);
    assert_eq!(round_shift_ties_to_even_i64(i64::MIN, 63), -1);
    assert_eq!(round_shift_ties_to_even_i64(i64::MIN, 255), -1);

    // Fixed(8, 8) i16 saturating vs wrapping at MIN/MAX extremes.
    let f16 = FixedFormat::new(8, 8)?;
    let mut out16 = [0i16; 3];
    eval_fixed_i16_ref(
        f16,
        FixedBinOp::Add,
        FixedOverflowMode::Saturating,
        &[i16::MAX, i16::MIN, 0],
        &[100, -100, 0],
        &mut out16,
    )?;
    assert_eq!(out16, [i16::MAX, i16::MIN, 0]);
    eval_fixed_i16_ref(
        f16,
        FixedBinOp::Sub,
        FixedOverflowMode::WrappingExact,
        &[i16::MIN, i16::MAX, 5],
        &[1, -1, 5],
        &mut out16,
    )?;
    assert_eq!(out16, [i16::MAX, i16::MIN, 0]);

    // Fixed(16, 16) i32 saturating Mul at MIN*MIN (must saturate to i32::MAX without panic).
    let f32 = FixedFormat::new(16, 16)?;
    let mut out32 = [0i32; 2];
    eval_fixed_i32_ref(
        f32,
        FixedBinOp::Mul,
        FixedOverflowMode::Saturating,
        &[i32::MIN, i32::MAX],
        &[i32::MIN, i32::MIN],
        &mut out32,
    )?;
    assert_eq!(out32, [i32::MAX, i32::MIN]);
    assert!(
        eval_fixed_i32_ref(
            f16,
            FixedBinOp::Add,
            FixedOverflowMode::Saturating,
            &[1],
            &[1],
            &mut [0],
        )
        .is_err()
    );

    // Sub-byte & ternary decoders: empty inputs, odd bit counts, and invalid base-3 byte >= 243.
    assert_eq!(eval_i1_xnor_dot_ref(&[], &[], 0)?, 0);
    assert!(eval_i1_xnor_dot_ref(&[], &[], 1).is_err());
    assert_eq!(eval_i1_xnor_dot_ref(&[0b101], &[0b101], 3)?, 3);
    assert_eq!(
        eval_t1_58_dot_ref(TernaryPack::Base3FivePerByte, &[], &[])?,
        0
    );
    assert!(eval_t1_58_dot_ref(TernaryPack::Base3FivePerByte, &[243], &[1]).is_err());
    assert!(eval_lut_quant_dot_ref(LutQuantFormat::I4, &[], &[1]).is_err());
    assert!(
        eval_lut_matvec_ref(LutQuantFormat::I4, 2, 4, &[0], &[1, 2, 3, 4], &mut [0, 0]).is_err()
    );
    assert_eq!(eval_i8_dot_ss_ref(&[i8::MIN], &[i8::MIN])?, 16_384);
    assert_eq!(eval_i8_dot_su_ref(&[i8::MIN], &[u8::MAX])?, -32_640);
    assert_eq!(eval_i8_dot_uu_ref(&[u8::MAX], &[u8::MAX])?, 65_025);
    assert!(eval_i8_dot_ss_ref(&[1], &[]).is_err());
    Ok(())
}

#[test]
fn slice_b_simd_nan_inf_signed_zero_and_empty_slice_soundness() -> TestRes {
    assert_eq!(
        eval_canonical_tree_reduce_ref_f64(&[]).to_bits(),
        0.0f64.to_bits()
    );
    assert_eq!(
        eval_canonical_tree_reduce_ref_f32(&[]).to_bits(),
        0.0f32.to_bits()
    );
    assert!(eval_canonical_tree_reduce_ref_f64(&[1.0, f64::NAN, 2.0]).is_nan());
    assert!(eval_canonical_tree_reduce_ref_f64(&[f64::INFINITY, f64::NEG_INFINITY]).is_nan());
    assert_eq!(
        eval_canonical_tree_reduce_ref_f64(&[-0.0, -0.0]).to_bits(),
        (-0.0f64).to_bits()
    );
    assert!(
        eval_canonical_tree_reduce_ref_f32(&[f32::MIN_POSITIVE / 2.0, f32::MIN_POSITIVE / 2.0])
            > 0.0
    );

    let mut empty_f = [];
    eval_stencil_1d_ref_f64(&[], 0.25, 0.5, 0.25, &mut empty_f);
    let mut one_f = [0.0f64; 1];
    eval_stencil_1d_ref_f64(&[f64::INFINITY], 1.0, 1.0, 1.0, &mut one_f);
    assert!(one_f[0].is_infinite());

    let mut out_i = [0i64; 2];
    eval_map_affine_ref_i64(&[i64::MIN, i64::MAX], -1, 1, &mut out_i);
    assert_eq!(out_i, [i64::MIN.wrapping_add(1), i64::MIN.wrapping_add(2)]);
    eval_axpy_ref_i64(-1, &[i64::MIN, 0], &[0, i64::MIN], &mut out_i);
    assert_eq!(out_i, [i64::MIN, i64::MIN]);
    eval_stencil_1d_ref_i64(&[i64::MIN, i64::MAX], 1, 1, 1, &mut out_i);
    assert_eq!(out_i, [i64::MIN.wrapping_sub(1), i64::MAX.wrapping_sub(1)]);

    let mut out_f = [0.0f64; 2];
    eval_map_affine_ref_f64(&[f64::NAN, -0.0], 1.0, -0.0, &mut out_f);
    assert!(out_f[0].is_nan());
    assert_eq!(out_f[1].to_bits(), (-0.0f64).to_bits());
    eval_axpy_ref_f64(0.0, &[f64::INFINITY, 1.0], &[1.0, -0.0], &mut out_f);
    assert!(out_f[0].is_nan());
    Ok(())
}

#[test]
fn slice_b_approx_math_and_isa_tier_fail_closed() -> TestRes {
    // Inverted / NaN domains fail closed.
    assert!(ApproxDomain::new(2.0, -2.0).is_err());
    assert!(ApproxDomain::new(f64::NAN, 1.0).is_err());
    let dom = ApproxDomain::new(-1.0, 1.0)?;
    let budget = ApproxBudget::Abs(1e-3);
    let target = TargetKind::X86_64Avx2;

    // Cryptosafe forbids float @approx synthesis.
    assert!(
        synthesize_pwl_lut(
            "pwl_cs_reject",
            RemezFuncKind::Tanh,
            ApproxFloatKind::F64,
            dom,
            budget,
            target,
            true,
        )
        .is_err()
    );
    let _pwl = synthesize_pwl_lut(
        "pwl_tanh_ok",
        RemezFuncKind::Tanh,
        ApproxFloatKind::F64,
        dom,
        budget,
        target,
        false,
    )?;
    let _rem = select_remez_plan(
        "remez_exp_ok",
        RemezSpec {
            func: RemezFuncKind::Exp,
            float_kind: ApproxFloatKind::F64,
            domain: dom,
            budget,
            scheme: PolyEvalScheme::Horner,
        },
        target,
        false,
    )?;
    let _newt = select_newton_plan(
        "newt_rsqrt_ok",
        NewtonFuncKind::Rsqrt,
        ApproxFloatKind::F32,
        ApproxBudget::Rel(1e-5),
        target,
        false,
    )?;
    // Strict IEEE float bilinear requires approx_opt_in == true.
    assert!(
        plan_bilinear_kernel(
            "bil_f64_reject",
            BilinearKernelKind::StrassenWinograd2x2F64,
            target,
            false,
            false,
        )
        .is_err()
    );
    let _bil = plan_bilinear_kernel(
        "bil_i64_ok",
        BilinearKernelKind::GaussComplexI64,
        target,
        false,
        false,
    )?;

    // ISA tier validation fails closed when required feature bits are absent.
    assert!(validate_isa_tier_for_mask(X86IsaTier::BaselineSse2, 0).is_ok());
    assert!(validate_isa_tier_for_mask(X86IsaTier::V2Plus, 0).is_err());
    assert!(validate_isa_tier_for_mask(X86IsaTier::V3Avx2, 0).is_err());
    assert!(validate_isa_tier_for_mask(X86IsaTier::V3Plus, 0).is_err());
    Ok(())
}

#[test]
fn slice_b_wavefront_zero_dim_and_1x1_boundary_and_trmc_reject() -> TestRes {
    // 2D wavefront tiled JIT must handle m=0, n=0, and 1x1 cleanly without OOB or panic.
    let plan = WavefrontTiled2DPlan {
        symbol: "audit_wf_edit".to_owned(),
        schedule: zed_rt::HyperplaneSchedule::plan(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]])?,
        body: None,
        policy: WavefrontDispatchPolicy::default(),
        static_dims: None,
    };
    let kernel = compile_wavefront_tiled_2d_jit(&plan, OptLevel::Speed)?;
    let (c00, _, _) = exec_wavefront_tiled_edit_jit(&kernel, b"", b"", 1)?;
    assert_eq!(c00, 0);
    let (c0n, _, _) = exec_wavefront_tiled_edit_jit(&kernel, b"", b"abc", 1)?;
    assert_eq!(c0n, 3);
    let (cm0, _, _) = exec_wavefront_tiled_edit_jit(&kernel, b"xy", b"", 1)?;
    assert_eq!(cm0, 2);
    let (c11_eq, _, _) = exec_wavefront_tiled_edit_jit(&kernel, b"a", b"a", 1)?;
    assert_eq!(c11_eq, 0);
    let (c11_ne, _, _) = exec_wavefront_tiled_edit_jit(&kernel, b"a", b"b", 1)?;
    assert_eq!(c11_ne, 1);

    // TRMC soundness: BoxAllocZeroed outside any Theta loop MUST be rejected fail-closed.
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let unk = EdgeFact::typed(ZirType::Unknown);
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(interner.intern("bad_trmc"), &[], true, sp)?;
    let (_, c0) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, box_v) = b.emit_prim(rid, PrimOp::BoxAllocZeroed, &[c0, c0], unk, sp)?;
    b.set_region_results(rid, &[box_v])?;
    b.set_entry(fid);
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    assert!(
        JitModule::compile(
            &zir,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms,
            },
        )
        .is_err(),
        "uncertified BoxAllocZeroed outside Theta must fail closed"
    );
    Ok(())
}

#[test]
fn slice_b_match_duplicate_arm_first_wins_and_zero_leaks() -> TestRes {
    // Right-nested Gamma chain testing x == 7 -> 100 else (x == 7 -> 200 else 300).
    // Duplicate key 7 MUST dispatch to the first arm (100), never shadowed by 200.
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(-100), Int::from(100)),
    ));
    let b_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("dup_arm"),
        &[ParamSpec::new(i_f.clone())],
        true,
        sp,
    )?;
    let (_, c7) = b.emit_const(rid, ConstVal::Int(Int::from(7)), i_f.clone(), sp)?;
    let (_, eq1) = b.emit_prim(rid, PrimOp::Eq, &[ps[0], c7], b_f.clone(), sp)?;
    let (t1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])?;
    let (_, v100) = b.emit_const(t1, ConstVal::Int(Int::from(100)), i_f.clone(), sp)?;
    b.set_region_results(t1, &[v100])?;
    let (e1, e1p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])?;
    let (_, c7_2) = b.emit_const(e1, ConstVal::Int(Int::from(7)), i_f.clone(), sp)?;
    let (_, eq2) = b.emit_prim(e1, PrimOp::Eq, &[e1p[0], c7_2], b_f, sp)?;
    let (t2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v200) = b.emit_const(t2, ConstVal::Int(Int::from(200)), i_f.clone(), sp)?;
    b.set_region_results(t2, &[v200])?;
    let (e2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v300) = b.emit_const(e2, ConstVal::Int(Int::from(300)), i_f.clone(), sp)?;
    b.set_region_results(e2, &[v300])?;
    let (_, g2) = b.emit_gamma(e1, eq2, &[], &[e2, t2], std::slice::from_ref(&i_f), sp)?;
    b.set_region_results(e1, &[g2[0]])?;
    let (_, g1) = b.emit_gamma(
        rid,
        eq1,
        &[ps[0]],
        &[e1, t1],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    b.set_region_results(rid, &[g1[0]])?;
    b.set_entry(fid);
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let sym = interner.get("dup_arm").ok_or("dup_arm")?;
    let a7 = OwnedWord::int(7);
    let r7 = jit.call_by_name_owned(sym, &mut ctx, &[&a7])?;
    assert_eq!(r7.as_raw_word().as_int(), Some(100));
    ctx.heap.release(r7)?;
    let a9 = OwnedWord::int(9);
    let r9 = jit.call_by_name_owned(sym, &mut ctx, &[&a9])?;
    assert_eq!(r9.as_raw_word().as_int(), Some(300));
    ctx.heap.release(r9)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
