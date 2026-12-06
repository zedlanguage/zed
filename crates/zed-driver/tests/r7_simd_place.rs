//! End-to-end verification suite for `R7-02b/simd-verify`:
//! 1. Differential error-bound & quantization parity (`simd-vec` + `quant-lut` + `approx-math`),
//! 2. `BilinearCert` exact-ring (all 5 checked-in templates) & `@approx` + `FPTaylor` float Strassen,
//! 3. Exhaustive Granlund–Montgomery `FastDiv` boundary parity (`0` off-by-one errors),
//! 4. Dual-strategy lowering, safe niche unboxing, `DdgEdgeRank`/`TraceOrderCert` placement,
//!    Dinic auto-RPC keypath cut, and real-Zed 4-way differential parity.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::abi_dual::{
    AbiBoundaryKind, BuildProfile, DualLoweringConfig, DualNicheContext as Dnc,
    DualNicheKind as Dnk, LoweringStrategy, TaggedWord as Tw, classify_dual_niche,
    compute_layout_witness, decode_niche_word, emit_dual_strategy_stub_clif,
    emit_niche_boundary_clif, encode_niche_word, niche_raw_skips_rc, plan_module_dual_lowering,
    seal_result_row, verify_dual_lowering_plan, verify_one_repr_per_type,
};
use zed_codegen::approx_math::{
    ApproxBudget as Ab, ApproxDomain as Ad, ApproxFloatKind as Afk, ApproxMathError as Ame,
    BilinearKernelKind as Bkk, CompiledApproxKernel, NewtonFuncKind as Nfk, PolyEvalScheme as Pes,
    RemezFuncKind as Rfk, RemezSpec, compile_approx_kernel_jit, emit_approx_kernel_object,
    eval_approx_func_exact, eval_de_groote_quat_i64_ref, eval_gauss_complex_i64_ref,
    eval_karatsuba_2limb_i64_ref, eval_newton_func_exact, eval_strassen_2x2_f32_ref,
    eval_strassen_2x2_f64_ref, eval_strassen_2x2_i64_ref, exec_approx_f32_jit, exec_approx_f64_jit,
    exec_bilinear_f32_jit, exec_bilinear_f64_jit, exec_bilinear_i64_jit, plan_bilinear_kernel,
    select_newton_plan, select_remez_plan, synthesize_pwl_lut,
};
use zed_codegen::quant_simd::{
    CompiledQuantKernel, FixedBinOp as Fbo, FixedFormat as Ff, FixedOverflowMode as Fom,
    Int8DotMode as I8m, LutQuantFormat as Lqf, QuantKernelOp as Qko, QuantKernelPlan as Qkp,
    QuantLowerError as Qle, TernaryPack as Tp, build_lut_matvec_tables, compile_quant_kernel_jit,
    emit_quant_kernel_object, eval_fixed_i16_ref, eval_fixed_i32_ref, eval_i1_xnor_dot_ref,
    eval_i8_dot_ss_ref, eval_i8_dot_su_ref, eval_i8_dot_uu_ref, eval_lut_matvec_ref,
    eval_lut_quant_dot_ref, eval_t1_58_dot_ref, pack_i1_bits, pack_lut_matvec_weights,
    pack_lut_quant_1d, pack_t1_58_base3, pack_t1_58_two_bit,
};
use zed_codegen::simd::{
    CompiledSimdKernel, FastDivParams, SimdElem as Se, SimdKernelOp as Sko, SimdKernelPlan as Skp,
    SimdLowerError as Sle, SimdTailMode as Stm, SimdVecBinOp, compile_simd_kernel_jit,
    emit_simd_kernel_object, eval_axpy_ref_f64, eval_canonical_tree_reduce_ref_f64,
    eval_map_affine_ref_f64, eval_slp_ref_i64, eval_stencil_1d_ref_f64,
};
use zed_codegen::strategy::TargetKind;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, find_disallowed_symbols};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};
use zed_opt::bilinear_lower::{
    AlgebraicCarrier as Ac, BilinearLowerError as Ble, BilinearLoweringDecision as Bld,
    BilinearLoweringPolicy as Blp, BilinearSchemeKind as Bsk, FloatStrassenSpec,
    MAX_ZED_COLLECTION_LEN, SchoolbookReason, checked_in_template_cert, eval_bilinear_cert_exact,
    verify_and_lower_bilinear as lower_bil, verify_custom_bilinear_cert,
    verify_float_strassen_fptaylor,
};
use zed_opt::placement::{
    DeviceAssignment as Da, ExecStrategy as Es, MIN_TAU_FORK_US, PlacementConfig, PlacementProfile,
    PlacementTargetKind, plan_placement, verify_placement_plan,
};
use zed_opt::rpc_cut::{
    AuthorityPin as Ap, RpcEdge, RpcGraph, RpcNodeId, RpcSide, check_contract_handshake,
    solve_rpc_cut, verify_rpc_cut,
};
use zed_opt::vectorize::FastDivPlan;
use zed_rt::RtHeap;
use zed_span::Span;
use zed_verify::fptaylor::{ErrorBudget, FpFormat, RatInterval};
use zed_zir::{
    ConstVal, CostHint, DdgEdgeRank, DomainSummary, EdgeFact, IntInterval, ModuleBuilder,
    ParamSpec, ValueDdgRank, VersionRank as Vr, ZirType as Zt,
};

type TestRes = Result<(), Box<dyn Error>>;
const AVX2: TargetKind = TargetKind::X86_64Avx2;

fn assert_clean_aot(obj: &[u8], lbl: &str) -> TestRes {
    assert!(
        !obj.is_empty() && (obj.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "{lbl}"
    );
    let bad = find_disallowed_symbols(obj, COMPILER_SYMBOL_DENYLIST)?;
    assert!(bad.is_empty(), "{lbl}: compiler syms {bad:?}");
    Ok(())
}

fn gen_i8(n: usize, seed: u64) -> Vec<i8> {
    let f = |i| {
        (((i as u64)
            .wrapping_mul(6364136223846793005)
            .wrapping_add(seed)
            >> 56) as u8) as i8
    };
    (0..n).map(f).collect()
}

fn gen_q(fmt: Lqf, n: usize, seed: u64) -> Vec<i8> {
    let f = |i| {
        let h = ((i as u64)
            .wrapping_mul(11400714819323198485)
            .wrapping_add(seed)
            >> 58) as usize;
        match fmt {
            Lqf::T158Pair => [-1i8, 0, 1][h % 3],
            Lqf::I2Pair => [-2i8, -1, 0, 1][h % 4],
            Lqf::U2Pair => (h % 4) as i8,
            Lqf::I4 => ((h % 16) as i8) - 8,
            Lqf::U4 => (h % 16) as i8,
        }
    };
    (0..n).map(f).collect()
}

fn rat_f64(x: f64) -> Result<Rat, Box<dyn Error>> {
    assert!(x.is_finite());
    if x == 0.0 {
        return Ok(Rat::zero());
    }
    let b = x.to_bits();
    let (eb, fr) = (((b >> 52) & 0x7FF) as i32, b & ((1u64 << 52) - 1));
    let (m, e) = if eb == 0 {
        (fr, -1074)
    } else {
        ((1u64 << 52) | fr, eb - 1075)
    };
    let num = if (b >> 63) != 0 {
        Int::from(m).neg()
    } else {
        Int::from(m)
    };
    if e >= 0 {
        Ok(Rat::from_int(num.mul(&Int::pow2(e as u16))))
    } else {
        Ok(Rat::new(num, Int::pow2((-e) as u16))?)
    }
}

fn bits_eq_f64(a: &[f64], b: &[f64]) -> bool {
    a.iter().zip(b).all(|(x, y)| x.to_bits() == y.to_bits())
}
fn simd_jit(n: &str, op: Sko, c: bool) -> Result<CompiledSimdKernel, Box<dyn Error>> {
    Ok(compile_simd_kernel_jit(
        &Skp::new(n, AVX2, op, c, true)?,
        OptLevel::Fast,
    )?)
}
fn quant_jit(n: &str, op: Qko) -> Result<CompiledQuantKernel, Box<dyn Error>> {
    Ok(compile_quant_kernel_jit(
        &Qkp::new(n, AVX2, op, true, true)?,
        OptLevel::Fast,
    )?)
}
fn bil_jit(n: &str, k: Bkk, a: bool, e: bool) -> Result<CompiledApproxKernel, Box<dyn Error>> {
    Ok(compile_approx_kernel_jit(
        &plan_bilinear_kernel(n, k, AVX2, a, e)?,
        OptLevel::Fast,
    )?)
}

fn check_bil_i64(n: &str, k: Bkk, sc: Option<Bsk>, a: &[i64], b: &[i64], exp: &[i64]) -> TestRes {
    let mut out = vec![0i64; exp.len()];
    exec_bilinear_i64_jit(&bil_jit(n, k, false, true)?, a, b, &mut out)?;
    assert_eq!(out, exp);
    if let Some(s) = sc {
        let av: Vec<Int> = a.iter().copied().map(Int::from).collect();
        let bv: Vec<Int> = b.iter().copied().map(Int::from).collect();
        let ev: Vec<Int> = exp.iter().copied().map(Int::from).collect();
        assert_eq!(
            eval_bilinear_cert_exact(&checked_in_template_cert(s), &av, &bv)?,
            ev
        );
    }
    Ok(())
}

fn verify_simd_kernels() -> TestRes {
    let heap = RtHeap::new();
    let (b15, bm25, b25, b5) = (
        1.5f64.to_bits(),
        (-0.25f64).to_bits(),
        0.25f64.to_bits(),
        0.5f64.to_bits(),
    );
    let op_map = Sko::MapAffine {
        elem: Se::F64,
        scale_bits: b15,
        bias_bits: bm25,
        tail: Stm::ScalarEpilogue,
    };
    let mp = Skp::new("r7_map", AVX2, op_map, false, true)?;
    let mk = compile_simd_kernel_jit(&mp, OptLevel::Fast)?;
    assert_clean_aot(&emit_simd_kernel_object(&mp, OptLevel::Fast)?, "simd_map")?;
    let ak = simd_jit(
        "r7_axpy",
        Sko::Axpy {
            elem: Se::F64,
            tail: Stm::MaskedLoop,
        },
        false,
    )?;
    let op_st = Sko::Stencil1D3Pt {
        elem: Se::F64,
        w_left_bits: b25,
        w_center_bits: b5,
        w_right_bits: b25,
        tail: Stm::ScalarEpilogue,
    };
    let sk = simd_jit("r7_st", op_st, false)?;
    let rk = simd_jit(
        "r7_red",
        Sko::CanonicalTreeReduceSum { elem: Se::F64 },
        false,
    )?;
    let op_slp = Sko::SlpPackedBinOp {
        elem: Se::I64,
        op: SimdVecBinOp::Add,
        lanes: 4,
    };
    let slp_k = simd_jit("r7_slp", op_slp, true)?;
    let bnd_k = simd_jit(
        "r7_ubnd",
        Sko::UnsignedBoundsRead { elem_is_i64: true },
        true,
    )?;

    for len in [0usize, 1, 2, 3, 4, 7, 8, 15, 16, 17, 65] {
        let src: Vec<f64> = (0..len).map(|i| (i as f64) * 0.375 - 4.5).collect();
        let y: Vec<f64> = (0..len).map(|i| (i as f64) * -0.125 + 1.0).collect();
        let (mut g, mut e) = (vec![0.0; len], vec![0.0; len]);
        mk.exec_unary_f64(&src, &mut g)?;
        eval_map_affine_ref_f64(&src, 1.5, -0.25, &mut e);
        assert!(bits_eq_f64(&g, &e));
        ak.exec_axpy_f64(2.25, &src, &y, &mut g)?;
        eval_axpy_ref_f64(2.25, &src, &y, &mut e);
        assert!(bits_eq_f64(&g, &e));
        sk.exec_unary_f64(&src, &mut g)?;
        eval_stencil_1d_ref_f64(&src, 0.25, 0.5, 0.25, &mut e);
        assert!(bits_eq_f64(&g, &e));
        assert_eq!(
            rk.exec_reduce_f64(&src)?.to_bits(),
            eval_canonical_tree_reduce_ref_f64(&src).to_bits()
        );
    }
    let (li, ri) = ([10i64, -20, 30, -40], [5i64, 7, -9, 11]);
    let (mut sg, mut se) = ([0i64; 4], [0i64; 4]);
    slp_k.exec_slp_i64(&li, &ri, &mut sg)?;
    eval_slp_ref_i64(SimdVecBinOp::Add, &li, &ri, &mut se);
    assert_eq!(sg, se);
    assert_eq!(bnd_k.exec_unsigned_bounds_read_i64(&li, 2)?, 30);
    assert!(matches!(
        bnd_k.exec_unsigned_bounds_read_i64(&li, -1),
        Err(Sle::OutOfBounds { .. })
    ));
    assert!(matches!(
        bnd_k.exec_unsigned_bounds_read_i64(&li, 4),
        Err(Sle::OutOfBounds { .. })
    ));
    let bad = Sko::Axpy {
        elem: Se::F64,
        tail: Stm::ScalarEpilogue,
    };
    assert!(matches!(
        Skp::new("r7_bad", AVX2, bad, true, true),
        Err(Sle::CryptosafeFloatForbidden { elem: Se::F64 })
    ));
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

fn verify_quant_and_fixed_kernels() -> TestRes {
    let p_i1 = Qkp::new("r7_i1", AVX2, Qko::BinaryI1XnorDot, true, true)?;
    let k_i1 = compile_quant_kernel_jit(&p_i1, OptLevel::Fast)?;
    assert_clean_aot(&emit_quant_kernel_object(&p_i1, OptLevel::Fast)?, "q_i1")?;
    for n in [0usize, 1, 7, 8, 15, 31, 64, 129, 257] {
        let a: Vec<i8> = (0..n)
            .map(|i| if (i * 7 + 1) % 3 == 0 { 1 } else { -1 })
            .collect();
        let b: Vec<i8> = (0..n)
            .map(|i| if (i * 5 + 2) % 2 == 0 { 1 } else { -1 })
            .collect();
        let (pa, pb) = (pack_i1_bits(&a)?, pack_i1_bits(&b)?);
        assert_eq!(
            k_i1.exec_i1_xnor_dot(&pa, &pb, n)?,
            eval_i1_xnor_dot_ref(&pa, &pb, n)?
        );
    }

    let trits: Vec<i8> = (0..67).map(|j| [-1i8, 0, 1][j % 3]).collect();
    let acts67 = gen_i8(67, 17);
    for (i, pack) in [Tp::TwoBit, Tp::Base3FivePerByte].into_iter().enumerate() {
        let kt = quant_jit(&format!("r7_t{i}"), Qko::TernaryT158LutDot { pack })?;
        let pk = match pack {
            Tp::TwoBit => pack_t1_58_two_bit(&trits)?,
            Tp::Base3FivePerByte => pack_t1_58_base3(&trits)?,
        };
        assert_eq!(
            kt.exec_t1_58_dot(&pk, &acts67)?,
            eval_t1_58_dot_ref(pack, &pk, &acts67)?
        );
    }
    let fmts = [Lqf::T158Pair, Lqf::I2Pair, Lqf::U2Pair, Lqf::I4, Lqf::U4];
    for (i, fmt) in fmts.into_iter().enumerate() {
        let kl = quant_jit(&format!("r7_l{i}"), Qko::QuantLutDot { format: fmt })?;
        let (vals, acts) = (gen_q(fmt, 73, 41), gen_i8(73, 99));
        let pk = pack_lut_quant_1d(fmt, &vals)?;
        assert_eq!(
            kl.exec_lut_quant_dot(&pk, &acts)?,
            eval_lut_quant_dot_ref(fmt, &pk, &acts)?
        );
    }
    let kmv = quant_jit("r7_mv", Qko::QuantLutMatvec { format: Lqf::I4 })?;
    let (rows, cols, ng) = (
        8usize,
        32usize,
        32usize.div_ceil(Lqf::I4.elems_per_nibble()),
    );
    let wp = pack_lut_matvec_weights(Lqf::I4, rows, cols, &gen_q(Lqf::I4, rows * cols, 7))?;
    let acts = gen_i8(cols, 13);
    let (lut, mut mg, mut me) = (
        build_lut_matvec_tables(Lqf::I4, &acts),
        vec![0i32; rows],
        vec![0i32; rows],
    );
    kmv.exec_lut_matvec(rows, ng, &wp, &lut, &mut mg)?;
    eval_lut_matvec_ref(Lqf::I4, rows, cols, &wp, &acts, &mut me)?;
    assert_eq!(mg, me);

    let (a_s, b_s) = (gen_i8(69, 3), gen_i8(69, 5));
    let a_u: Vec<u8> = a_s.iter().map(|&v| v as u8).collect();
    let b_u: Vec<u8> = b_s.iter().map(|&v| v as u8).collect();
    let modes = [
        I8m::SignedSigned,
        I8m::SignedUnsigned,
        I8m::UnsignedUnsigned,
    ];
    for (i, mode) in modes.into_iter().enumerate() {
        let op = Qko::Int8WideDot {
            mode,
            require_hw_vnni_sdot: false,
        };
        let k8 = quant_jit(&format!("r7_i8_{i}"), op)?;
        let (got, exp) = match mode {
            I8m::SignedSigned => (
                k8.exec_i8_dot_ss(&a_s, &b_s)?,
                eval_i8_dot_ss_ref(&a_s, &b_s)?,
            ),
            I8m::SignedUnsigned => (
                k8.exec_i8_dot_su(&a_s, &b_u)?,
                eval_i8_dot_su_ref(&a_s, &b_u)?,
            ),
            I8m::UnsignedUnsigned => (
                k8.exec_i8_dot_uu(&a_u, &b_u)?,
                eval_i8_dot_uu_ref(&a_u, &b_u)?,
            ),
        };
        assert_eq!(got, exp);
    }

    let op16 = Qko::FixedSimdBinOp {
        format: Ff::Q1_15,
        op: Fbo::Mul,
        overflow: Fom::Saturating,
    };
    let k16 = quant_jit("r7_q16", op16)?;
    let a16 = [
        16384i16, -16384, 8192, -32768, 12345, -23456, 0, 32767, 1024,
    ];
    let b16 = [
        16384i16, 16384, -8192, -32768, 20000, -10000, 1234, 32767, -2048,
    ];
    let (mut g16, mut e16) = ([0i16; 9], [0i16; 9]);
    k16.exec_fixed_i16(&a16, &b16, &mut g16)?;
    eval_fixed_i16_ref(Ff::Q1_15, Fbo::Mul, Fom::Saturating, &a16, &b16, &mut e16)?;
    assert_eq!(g16, e16);
    let s15 = Int::pow2(15);
    let r_exp =
        Rat::new(Int::from(a16[0]), s15.clone())?.mul(&Rat::new(Int::from(b16[0]), s15.clone())?);
    assert_eq!(Rat::new(Int::from(g16[0]), s15)?, r_exp);

    let op32 = Qko::FixedSimdBinOp {
        format: Ff::Q9_23,
        op: Fbo::Add,
        overflow: Fom::WrappingExact,
    };
    let k32 = quant_jit("r7_q32", op32)?;
    let a32 = [1i32 << 22, -(1 << 23), 7_000_000, 0, -500_000];
    let b32 = [1i32 << 22, 1 << 22, -3_000_000, 999, 500_000];
    let (mut g32, mut e32) = ([0i32; 5], [0i32; 5]);
    k32.exec_fixed_i32(&a32, &b32, &mut g32)?;
    eval_fixed_i32_ref(
        Ff::Q9_23,
        Fbo::Add,
        Fom::WrappingExact,
        &a32,
        &b32,
        &mut e32,
    )?;
    assert_eq!(g32, e32);
    let na = Qkp::new("r7_na", AVX2, Qko::BinaryI1XnorDot, true, false);
    assert!(matches!(na, Err(Qle::NonAffineSwizzleBlocked)));
    Ok(())
}

#[test]
fn simd_quant_lut_approx_error_bounds_and_cryptosafe_isolation() -> TestRes {
    verify_simd_kernels()?;
    verify_quant_and_fixed_kernels()?;

    let rat_lim = Rat::new(Int::from(1), Int::from(2_000))?;
    let (b64, b3, b4) = (
        Ab::Both {
            abs: 5e-4,
            rel: 5e-3,
        },
        Ab::Abs(1e-3),
        Ab::Rel(1e-4),
    );
    for (fi, &func) in Rfk::ALL.iter().enumerate() {
        let (lo, hi) = func.primary_domain();
        let dom = Ad::new(lo, hi)?;
        let xs64: Vec<f64> = (0..33)
            .map(|i| lo + (hi - lo) * (i as f64) / 32.0)
            .collect();
        let xs32: Vec<f32> = xs64.iter().map(|&x| x as f32).collect();
        for (si, scheme) in [Pes::Horner, Pes::Estrin].into_iter().enumerate() {
            let sp64 = RemezSpec {
                func,
                float_kind: Afk::F64,
                domain: dom,
                budget: b64,
                scheme,
            };
            let p64 = select_remez_plan(format!("r7_r64_{fi}_{si}"), sp64, AVX2, false)?;
            let k64 = compile_approx_kernel_jit(&p64, OptLevel::Fast)?;
            if si == 0 && fi == 0 {
                assert_clean_aot(&emit_approx_kernel_object(&p64, OptLevel::Fast)?, "approx")?;
            }
            let mut ys64 = vec![0.0; xs64.len()];
            exec_approx_f64_jit(&k64, &xs64, &mut ys64)?;
            for (&x, &y) in xs64.iter().zip(&ys64) {
                let ex = eval_approx_func_exact(func, x);
                assert!((y - ex).abs() <= 5e-4 && rat_f64(y)?.sub(&rat_f64(ex)?).abs() <= rat_lim);
            }
            let sp32 = RemezSpec {
                func,
                float_kind: Afk::F32,
                domain: dom,
                budget: b3,
                scheme,
            };
            let p32 = select_remez_plan(format!("r7_r32_{fi}_{si}"), sp32, AVX2, false)?;
            let mut ys32 = vec![0.0f32; xs32.len()];
            exec_approx_f32_jit(
                &compile_approx_kernel_jit(&p32, OptLevel::Fast)?,
                &xs32,
                &mut ys32,
            )?;
            for (&x, &y) in xs32.iter().zip(&ys32) {
                assert!((f64::from(y) - eval_approx_func_exact(func, f64::from(x))).abs() <= 1e-3);
            }
        }
    }

    let pwl_dom = Ad::new(-2.0, 2.0)?;
    let pwl_p = synthesize_pwl_lut("r7_pwl", Rfk::Tanh, Afk::F64, pwl_dom, b3, AVX2, false)?;
    let pwl_xs: Vec<f64> = (0..65).map(|i| -2.0 + 4.0 * (i as f64) / 64.0).collect();
    let mut pwl_ys = vec![0.0; pwl_xs.len()];
    exec_approx_f64_jit(
        &compile_approx_kernel_jit(&pwl_p, OptLevel::Fast)?,
        &pwl_xs,
        &mut pwl_ys,
    )?;
    assert!(
        pwl_xs
            .iter()
            .zip(&pwl_ys)
            .all(|(&x, &y)| (y - eval_approx_func_exact(Rfk::Tanh, x)).abs() <= 1e-3)
    );

    for (ni, func) in [Nfk::Rcp, Nfk::Rsqrt, Nfk::Sqrt].into_iter().enumerate() {
        let np = select_newton_plan(format!("r7_nw_{ni}"), func, Afk::F64, b4, AVX2, false)?;
        let (xs, mut ys) = (
            [0.25f64, 0.5, 1.0, 2.0, 4.0, 9.0, 16.0, 100.0, 1024.0],
            [0.0; 9],
        );
        exec_approx_f64_jit(
            &compile_approx_kernel_jit(&np, OptLevel::Fast)?,
            &xs,
            &mut ys,
        )?;
        assert!(xs.iter().zip(&ys).all(|(&x, &y)| {
            let ex = eval_newton_func_exact(func, x);
            (y - ex).abs() / ex.abs() <= 1e-4
        }));
    }

    let cs = RemezSpec {
        func: Rfk::Exp,
        float_kind: Afk::F64,
        domain: Ad::new(-0.3, 0.3)?,
        budget: b3,
        scheme: Pes::Horner,
    };
    assert_eq!(
        select_remez_plan("r7_cr", cs, AVX2, true),
        Err(Ame::CryptosafeApproxForbidden)
    );
    let tight = RemezSpec {
        budget: Ab::Abs(1e-12),
        ..cs
    };
    assert!(matches!(
        select_remez_plan("r7_tb", tight, AVX2, false),
        Err(Ame::ErrorExceedsBudget { .. })
    ));
    assert_eq!(
        synthesize_pwl_lut("r7_cp", Rfk::Tanh, Afk::F64, pwl_dom, b3, AVX2, true),
        Err(Ame::CryptosafeApproxForbidden)
    );
    assert_eq!(
        select_newton_plan("r7_cn", Nfk::Rcp, Afk::F64, Ab::Rel(1e-3), AVX2, true),
        Err(Ame::CryptosafeApproxForbidden)
    );
    Ok(())
}

#[test]
fn bilinear_cert_all_five_exact_rings_and_fptaylor_float_strassen() -> TestRes {
    let pol = Blp::standard(64, false);
    for sc in Bsk::ALL {
        match lower_bil(sc, &Ac::ExactInt, 128, &pol)? {
            Bld::LowerToScheme {
                scheme,
                rank_count,
                scale_denom,
                float_bundle,
                ..
            } => {
                assert_eq!(
                    (scheme, rank_count, scale_denom),
                    (sc, sc.expected_rank(), Int::from(sc.expected_scale_denom()))
                );
                assert!(float_bundle.is_none());
            }
            Bld::KeepSchoolbook { .. } => return Err(format!("{sc:?} kept schoolbook").into()),
        }
        assert!(matches!(
            lower_bil(sc, &Ac::ExactRat, 128, &pol)?,
            Bld::LowerToScheme { .. }
        ));
    }
    assert!(matches!(
        lower_bil(Bsk::ToomCook3Way, &Ac::ModRing { modulus: 7 }, 128, &pol)?,
        Bld::LowerToScheme { .. }
    ));
    assert!(matches!(
        lower_bil(
            Bsk::DeGrooteQuat8Mul,
            &Ac::ModRing { modulus: 4 },
            128,
            &pol
        ),
        Err(Ble::RingIncompatibility { .. })
    ));
    assert!(matches!(
        lower_bil(Bsk::ToomCook3Way, &Ac::GeneralCommRing, 128, &pol),
        Err(Ble::RingIncompatibility { .. })
    ));
    assert!(matches!(
        lower_bil(Bsk::StrassenWinograd2x2, &Ac::ExactInt, 32, &pol)?,
        Bld::KeepSchoolbook {
            reason: SchoolbookReason::BelowEquivalentCrossover,
            problem_size: 32,
            crossover_n: 64,
            ..
        }
    ));

    let (ac, bc) = ([3i64, -5], [-2i64, 4]);
    check_bil_i64(
        "r7_g",
        Bkk::GaussComplexI64,
        Some(Bsk::GaussComplex3Mul),
        &ac,
        &bc,
        &eval_gauss_complex_i64_ref(ac, bc),
    )?;
    let (aq, bq) = ([2i64, -3, 5, -7], [11i64, 13, -17, 19]);
    check_bil_i64(
        "r7_q",
        Bkk::DeGrooteQuatI64,
        Some(Bsk::DeGrooteQuat8Mul),
        &aq,
        &bq,
        &eval_de_groote_quat_i64_ref(aq, bq),
    )?;
    let (ka, kb) = ([17i64, -23], [31i64, 41]);
    check_bil_i64(
        "r7_k",
        Bkk::Karatsuba2LimbI64,
        Some(Bsk::Karatsuba2Limb),
        &ka,
        &kb,
        &eval_karatsuba_2limb_i64_ref(ka, kb),
    )?;
    check_bil_i64(
        "r7_si",
        Bkk::StrassenWinograd2x2I64,
        None,
        &aq,
        &bq,
        &eval_strassen_2x2_i64_ref(aq, bq),
    )?;

    let (pt, qt) = (
        [Int::from(3), Int::from(-5), Int::from(7)],
        [Int::from(-2), Int::from(4), Int::from(11)],
    );
    let mut tc_exp = vec![Int::zero(); 5];
    for (i, a) in pt.iter().enumerate() {
        for (j, b) in qt.iter().enumerate() {
            tc_exp[i + j] = tc_exp[i + j].add(&a.mul(b));
        }
    }
    assert_eq!(
        eval_bilinear_cert_exact(&checked_in_template_cert(Bsk::ToomCook3Way), &pt, &qt)?,
        tc_exp
    );

    let dom =
        RatInterval::new(Rat::from_int(Int::from(-2)), Rat::from_int(Int::from(2))).ok_or("iv")?;
    let s64 = FloatStrassenSpec {
        format: FpFormat::F64,
        budget: ErrorBudget::Abs(Rat::new(Int::from(1), Int::from(1_000_000_000))?),
        a_domain: dom.clone(),
        b_domain: dom.clone(),
    };
    let bnd64 = verify_float_strassen_fptaylor(&s64, &pol)?;
    assert!(matches!(
        lower_bil(Bsk::StrassenWinograd2x2, &Ac::ApproxFloat(s64), 128, &pol)?,
        Bld::LowerToScheme {
            float_bundle: Some(_),
            ..
        }
    ));
    let (af64, bf64, mut cf64) = (
        [1.25f64, -0.75, 0.5, 1.5],
        [-1.5f64, 0.25, 1.75, -0.5],
        [0.0; 4],
    );
    exec_bilinear_f64_jit(
        &bil_jit("r7_s64", Bkk::StrassenWinograd2x2F64, true, false)?,
        &af64,
        &bf64,
        &mut cf64,
    )?;
    assert!(bits_eq_f64(&cf64, &eval_strassen_2x2_f64_ref(af64, bf64)));
    let ra: Vec<Rat> = af64.iter().map(|&x| rat_f64(x)).collect::<Result<_, _>>()?;
    let rb: Vec<Rat> = bf64.iter().map(|&x| rat_f64(x)).collect::<Result<_, _>>()?;
    let exact = [
        ra[0].mul(&rb[0]).add(&ra[1].mul(&rb[2])),
        ra[0].mul(&rb[1]).add(&ra[1].mul(&rb[3])),
        ra[2].mul(&rb[0]).add(&ra[3].mul(&rb[2])),
        ra[2].mul(&rb[1]).add(&ra[3].mul(&rb[3])),
    ];
    for (&g, ex) in cf64.iter().zip(&exact) {
        assert!(rat_f64(g)?.sub(ex).abs() <= bnd64.max_abs_error);
    }

    let s32 = FloatStrassenSpec {
        format: FpFormat::F32,
        budget: ErrorBudget::Abs(Rat::new(Int::from(1), Int::from(1000))?),
        a_domain: dom.clone(),
        b_domain: dom,
    };
    let _ = verify_float_strassen_fptaylor(&s32, &pol)?;
    let (af32, bf32, mut cf32) = (af64.map(|x| x as f32), bf64.map(|x| x as f32), [0.0f32; 4]);
    exec_bilinear_f32_jit(
        &bil_jit("r7_s32", Bkk::StrassenWinograd2x2F32, true, false)?,
        &af32,
        &bf32,
        &mut cf32,
    )?;
    assert!(
        cf32.iter()
            .zip(&eval_strassen_2x2_f32_ref(af32, bf32))
            .all(|(x, y)| x.to_bits() == y.to_bits())
    );

    assert!(matches!(
        lower_bil(Bsk::StrassenWinograd2x2, &Ac::StrictIeeeF64, 128, &pol),
        Err(Ble::StrictFloatForbidden { .. })
    ));
    assert!(matches!(
        plan_bilinear_kernel("r7_sb", Bkk::StrassenWinograd2x2F64, AVX2, false, false),
        Err(Ame::StrictFloatBilinearForbidden { .. })
    ));
    let mut forged = checked_in_template_cert(Bsk::GaussComplex3Mul);
    forged.w[0].value = Int::from(2);
    assert!(matches!(
        verify_custom_bilinear_cert(&forged, Bsk::GaussComplex3Mul, &Ac::ExactInt, &pol),
        Err(Ble::CertVerification(_))
    ));
    assert_eq!(
        verify_float_strassen_fptaylor(&s32, &Blp::standard(64, true)),
        Err(Ble::CryptosafeApproxForbidden)
    );
    assert!(matches!(
        lower_bil(
            Bsk::StrassenWinograd2x2,
            &Ac::ExactInt,
            128,
            &Blp::standard(MAX_ZED_COLLECTION_LEN + 1, false)
        ),
        Err(Ble::ComplexityFloorViolation { .. })
    ));
    Ok(())
}

#[test]
fn fastdiv_exhaustive_granlund_montgomery_boundary_parity() -> TestRes {
    let mut divisors = vec![1i64, 5, i64::MAX - 1, i64::MAX];
    for k in [1u32, 2, 3, 4, 5, 6, 7, 8, 31, 32, 62] {
        let p = 1i64 << k;
        divisors.extend([p - 1, p, p + 1]);
    }
    let mut dividends = vec![
        i64::MIN,
        i64::MIN + 1,
        i64::MIN + 2,
        -(1i64 << 32) - 1,
        i64::MAX - 1,
        i64::MAX,
    ];
    for x in [0i64, 1, 2, 7, 17, 256, 257, 1i64 << 32, 1i64 << 62] {
        dividends.extend([x, -x]);
    }
    let u_edges = [
        0u64,
        1,
        2,
        (1u64 << 63) - 1,
        1u64 << 63,
        (1u64 << 63) + 1,
        u64::MAX - 1,
        u64::MAX,
    ];
    for (idx, &d) in divisors.iter().enumerate() {
        let (plan, params) = (FastDivPlan::compute(d)?, FastDivParams::compute(d)?);
        params.validate()?;
        assert_eq!(
            (plan.is_power_of_two, plan.magic_mul, plan.post_shift),
            (params.is_power_of_two, params.magic_mul, params.post_shift)
        );
        for &u in &u_edges {
            let qu = if plan.is_power_of_two {
                u >> plan.pow2_shift
            } else {
                let t = (((u as u128) * (plan.magic_mul as u128)) >> 64) as u64;
                (((u - t) >> 1) + t) >> plan.post_shift
            };
            assert_eq!(qu, u / (d as u64));
        }
        let k = simd_jit(&format!("r7_fd_{idx}"), Sko::FastDivLoop { params }, true)?;
        let (mut qj, mut rj) = (vec![0i64; dividends.len()], vec![0i64; dividends.len()]);
        k.exec_fastdiv_i64(&dividends, &mut qj, &mut rj)?;
        for (i, &a) in dividends.iter().enumerate() {
            let std_qr = (a.div_euclid(d), a.rem_euclid(d));
            assert_eq!(
                (plan.div_rem_euclid(a), params.eval_ref(a), (qj[i], rj[i])),
                (std_qr, std_qr, std_qr)
            );
            assert!(
                rj[i] >= 0
                    && rj[i] < d
                    && i128::from(qj[i]) * i128::from(d) + i128::from(rj[i]) == i128::from(a)
            );
        }
    }
    for bad in [0i64, -1, -7, i64::MIN] {
        assert!(FastDivPlan::compute(bad).is_err());
        assert_eq!(
            FastDivParams::compute(bad),
            Err(Sle::NonPositiveFastDivisor { divisor: bad })
        );
    }
    let mut bad_p = FastDivParams::compute(7)?;
    bad_p.magic_mul = bad_p.magic_mul.wrapping_add(1);
    assert!(matches!(
        bad_p.validate(),
        Err(Sle::InvalidFastDivParams { divisor: 7 })
    ));
    Ok(())
}

#[test]
fn dual_strategy_niche_unboxing_placement_rpc_cut_and_4way_parity() -> TestRes {
    let (sp, mut interner, a_err, a_eof) =
        (Span::synthetic(), Interner::new(), SymId(10), SymId(20));

    let u_i64 = Zt::Union(vec![Zt::Int, Zt::Atom(Some(a_err)), Zt::Atom(Some(a_eof))]);
    let dom_nn = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(10_000)));
    let p_i64 = classify_dual_niche(&u_i64, Some(&dom_nn), Dnc::default());
    assert_eq!(p_i64.kind, Dnk::NichedI64 { bare_atom_count: 2 });
    assert!(p_i64.abi_boundary_materializes_word);
    for w in [
        Tw::int(0),
        Tw::int(42),
        Tw::int(10_000),
        Tw::atom(10),
        Tw::atom(20),
    ] {
        let raw = encode_niche_word(&p_i64, w)?;
        assert_eq!(decode_niche_word(&p_i64, raw)?, w);
        assert!(niche_raw_skips_rc(&p_i64, raw));
    }

    let p_ptr = classify_dual_niche(
        &Zt::Union(vec![Zt::Str, Zt::Atom(Some(a_err))]),
        None,
        Dnc::default(),
    );
    assert_eq!(p_ptr.kind, Dnk::NichedPtr { bare_atom_count: 1 });
    let r_ptr = encode_niche_word(&p_ptr, Tw::heap_ptr(0x1000))?;
    assert_eq!(decode_niche_word(&p_ptr, r_ptr)?, Tw::heap_ptr(0x1000));
    let r_at = encode_niche_word(&p_ptr, Tw::atom(10))?;
    assert!(!niche_raw_skips_rc(&p_ptr, r_ptr) && niche_raw_skips_rc(&p_ptr, r_at));

    let nn_ctx = Dnc {
        non_nan_proved: true,
        ..Dnc::default()
    };
    let p_f64 = classify_dual_niche(
        &Zt::Union(vec![Zt::F64, Zt::Atom(Some(a_err))]),
        None,
        nn_ctx,
    );
    assert_eq!(p_f64.kind, Dnk::NichedF64);
    let fb = Tw::f64_bits(3.5f64.to_bits());
    assert_eq!(
        decode_niche_word(&p_f64, encode_niche_word(&p_f64, fb)?)?,
        fb
    );
    let sw_ctx = Dnc {
        sole_singleton_wrapper: true,
        ..Dnc::default()
    };
    let rec1 = Zt::Record(vec![(SymId(1), Zt::Int)]);
    assert_eq!(
        classify_dual_niche(&rec1, None, sw_ctx).kind,
        Dnk::UnboxedSingleton
    );

    let mut b = ModuleBuilder::new();
    let f_par = EdgeFact {
        ty: u_i64.clone(),
        domain: Some(dom_nn.clone()),
        ..EdgeFact::default()
    };
    let ps_spec = [ParamSpec {
        name: None,
        fact: f_par,
    }];
    let (fid, body, ps) = b.begin_function(interner.intern("niche_fn"), &ps_spec, true, sp)?;
    b.set_entry(fid);
    b.set_region_results(body, &[ps[0]])?;
    let m_dual = b.finish();
    let (mut cf, mut cs) = (
        DualLoweringConfig::new(BuildProfile::Fast),
        DualLoweringConfig::new(BuildProfile::Speed),
    );
    for cfg in [&mut cf, &mut cs] {
        cfg.polymorphic_funcs.insert(fid);
        cfg.abi_export_funcs.insert(fid);
    }
    let (pf, psp) = (
        plan_module_dual_lowering(&m_dual, &cf)?,
        plan_module_dual_lowering(&m_dual, &cs)?,
    );
    verify_dual_lowering_plan(&m_dual, &pf, &cf)?;
    verify_dual_lowering_plan(&m_dual, &psp, &cs)?;
    verify_one_repr_per_type(&pf, &psp)?;
    assert!(
        pf.func_plans[0].uses_witness_table_params && !psp.func_plans[0].uses_witness_table_params
    );
    let ext = Dnc {
        boundary: AbiBoundaryKind::ExternalCAbi,
        ..Dnc::default()
    };
    assert_eq!(
        classify_dual_niche(&u_i64, Some(&dom_nn), ext).kind,
        Dnk::StandardWord
    );
    let wit = compute_layout_witness(&u_i64, Some(&dom_nn));
    let row = seal_result_row(&u_i64, Some(&dom_nn), Dnc::default());
    let stub =
        emit_dual_strategy_stub_clif("nf", LoweringStrategy::LayoutPolymorphicWitness, &wit, &row)?;
    let bnd_ir = emit_niche_boundary_clif("nc", &p_i64)?;
    assert!(!stub.clif_ir.is_empty() && !bnd_ir.clif_ir.is_empty());

    let mut pb = ModuleBuilder::new();
    let p_param = ParamSpec {
        name: None,
        fact: EdgeFact::typed(Zt::Int).with_cost(CostHint::Constant(5)),
    };
    let (pfid, pbody, pps) =
        pb.begin_function(interner.intern("place_fn"), &[p_param], true, sp)?;
    pb.set_entry(pfid);
    let (_, vw) = pb.emit_const(
        pbody,
        ConstVal::Int(Int::from(7)),
        EdgeFact::typed(Zt::Array(Box::new(Zt::Int))).with_cost(CostHint::Bounded {
            work: 500_000,
            alloc_bytes: 16_384,
        }),
        sp,
    )?;
    let (_, vs) = pb.emit_const(
        pbody,
        ConstVal::Int(Int::from(9)),
        EdgeFact::typed(Zt::Int).with_cost(CostHint::Bounded {
            work: 500_000,
            alloc_bytes: 4_096,
        }),
        sp,
    )?;
    pb.set_region_results(pbody, &[vw])?;
    let mut pm = pb.finish();
    pm.ddg_ranks.extend([
        ValueDdgRank::new(pps[0], None, DdgEdgeRank::Tier1Static, Vr::new(0, 0)),
        ValueDdgRank::new(vw, Some(pps[0]), DdgEdgeRank::Tier1Static, Vr::new(1, 0)),
        ValueDdgRank::new(vs, Some(pps[0]), DdgEdgeRank::Tier1Static, Vr::new(1, 1)),
    ]);
    let mut gcfg = PlacementConfig::new(PlacementProfile {
        target: PlacementTargetKind::GpuCuda,
        cpu_workers: 4,
        gpu_enabled: true,
        gpu_launch_overhead_us: 20,
        pcie_bandwidth_bytes_per_us: 16_000,
        gpu_speedup_x: 16,
        tau_fork_us: MIN_TAU_FORK_US,
        allow_f64_on_gpu: false,
        cryptosafe_lock_cpu: true,
    });
    gcfg.secret_values.insert(vs);
    let p_plan = plan_placement(&pm, None, &gcfg)?;
    verify_placement_plan(&pm, &p_plan, &gcfg)?;
    let se = p_plan
        .placements
        .iter()
        .find(|n| n.value == vs)
        .ok_or("missing vs")?;
    assert_eq!((se.device, se.strategy), (Da::CpuSerial, Es::SerialInline));
    gcfg.cryptosafe_mode = true;
    let p_cry = plan_placement(&pm, None, &gcfg)?;
    assert!(
        p_cry
            .placements
            .iter()
            .all(|n| n.device == Da::CpuSerial && n.strategy == Es::SerialInline)
    );

    let mut g = RpcGraph::new();
    let (n_cli, n_mid, n_srv) = (
        g.add_node("cli", Ap::ClientOnly, false, false),
        g.add_node("mid", Ap::Flexible, false, false),
        g.add_node("srv", Ap::ServerOnly, false, false),
    );
    let mk_e = |src: RpcNodeId, dst: RpcNodeId, wire_cost: u64, tag: &str| RpcEdge {
        src,
        dst,
        keypath: tag.to_owned(),
        schema_tag: tag.to_owned(),
        wire_cost,
        grammar_serializable: true,
        secret_payload: false,
    };
    g.add_edge(mk_e(n_cli, n_mid, 128, "req.a"));
    g.add_edge(mk_e(n_mid, n_srv, 16, "req.b"));
    let cut = solve_rpc_cut(&g)?;
    verify_rpc_cut(&g, &cut)?;
    assert_eq!(
        (cut.total_wire_cost, cut.sides[n_mid.0 as usize]),
        (16, RpcSide::Client)
    );
    check_contract_handshake(cut.handshake_digest, cut.handshake_digest)?;
    let mut bad_hs = cut.handshake_digest;
    bad_hs[0] ^= 0xFF;
    assert!(check_contract_handshake(cut.handshake_digest, bad_hs).is_err());

    let src = "lookup(x: int) -> int | #missing = if x < 0 { #missing } else { x * 3 + 1 };\n\
               unwrap_or(x: int, fb: int) -> int = match lookup(x) { #missing -> fb, v -> v };\n\
               main() -> (int, int) = (unwrap_or(14, 0), unwrap_or(-5, 99));\n";
    let rep = verify_differential("r7_dual_niche", src, &OracleConfig::default())?;
    assert!(rep.kernel_canonical.contains("43") && rep.kernel_canonical.contains("99"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}
