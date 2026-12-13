//! End-to-end integration tests wiring ALL `R7-02b` codegen backends (`simd`,
//! `quant_simd`, `approx_math`, `abi_dual`, `par_fork_plan`, `placement`,
//! `bilinear_lower`) and `R9-04b` `intrinsic_vec` through the real compilation,
//! middle-end, JIT, and stripped AOT ELF pipeline (`Legacy` and `DotAssign`).

#![forbid(unsafe_code)]

#[path = "r7_backends_wire/extra.rs"]
mod extra;

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use zed_codegen::approx_math::{
    ApproxBudget, ApproxDomain, ApproxFloatKind, BilinearKernelKind, NewtonFuncKind,
    PolyEvalScheme, RemezFuncKind, RemezSpec, eval_approx_func_exact, eval_de_groote_quat_i64_ref,
    eval_gauss_complex_i64_ref, eval_karatsuba_2limb_i64_ref, eval_newton_func_exact,
    eval_strassen_2x2_f64_ref, eval_strassen_2x2_i64_ref, exec_approx_f64_jit,
    exec_bilinear_f64_jit, exec_bilinear_i64_jit, plan_bilinear_kernel, select_newton_plan,
    select_remez_plan, synthesize_pwl_lut,
};
use zed_codegen::quant_simd::{
    FixedBinOp, FixedFormat, FixedOverflowMode, Int8DotMode, LutQuantFormat, QuantKernelOp,
    QuantKernelPlan, TernaryPack, build_lut_matvec_tables, eval_fixed_i16_ref, eval_fixed_i32_ref,
    eval_i1_xnor_dot_ref, eval_i8_dot_ss_ref, eval_lut_matvec_ref, eval_lut_quant_dot_ref,
    eval_t1_58_dot_ref, pack_i1_bits, pack_lut_matvec_weights, pack_lut_quant_1d,
    pack_t1_58_two_bit,
};
use zed_codegen::simd::{
    FastDivParams, SimdElem, SimdKernelOp, SimdKernelPlan, SimdTailMode, SimdVecBinOp,
    eval_axpy_ref_f64, eval_canonical_tree_reduce_ref_f64, eval_map_affine_ref_f64,
    eval_slp_ref_i64,
};
use zed_codegen::ssa_vec_backends::{
    active_x86_isa_tier, build_gated_x86_isa, compile_gated_approx_kernel,
    compile_gated_quant_kernel, compile_gated_simd_kernel, isa_tier_supported, quant_isa_gate_ok,
    validate_isa_tier_for_mask, validate_quant_isa_gate, validate_simd_isa_gate,
};
use zed_codegen::strategy::TargetKind;
use zed_codegen::{
    AotConfig, AotOutputMode, BackendKernelBundle, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, X86IsaTier, check_standalone_elf, emit_module_object_with_backends,
    link_executable,
};
use zed_driver::middle_end::vector_par_pass::{VectorParStats, remarks_from_vector_par_stats};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    RemarkFilter, RunConfig, SyntaxMode, compile_source_with_mode, format_word_canonical, run_jit,
    verify_differential_with_mode,
};
use zed_hash::FastHashSet;
use zed_num::{Int, Rat};
use zed_rt::{RtContext, cpu_feat as rt_feat, detect_native_host_features};
use zed_span::Span;
use zed_zir::{CpuTierSpec, TargetArch, cpu_feat, plan_module_rc};

type TestRes = Result<(), Box<dyn Error>>;
const AVX2: TargetKind = TargetKind::X86_64Avx2;

const LEGACY_PROGRAM: &str = r#"
sum_loop(n: int) -> int = loop {
    initial i = 0;
    initial acc = 0;
    while i < n;
    acc' = acc + i * 3 + 1;
    i' = i + 1;
}.acc;

complex_mul(a0: int, a1: int, b0: int, b1: int) -> (int, int) = (
    a0 * b0 - a1 * b1,
    a0 * b1 + a1 * b0,
);

karatsuba_poly(a0: int, a1: int, b0: int, b1: int) -> (int, int, int) = (
    a0 * b0,
    a0 * b1 + a1 * b0,
    a1 * b1,
);

mat2_mul(
    a0: int, a1: int, a2: int, a3: int,
    b0: int, b1: int, b2: int, b3: int,
) -> (int, int, int, int) = (
    a0 * b0 + a1 * b2,
    a0 * b1 + a1 * b3,
    a2 * b0 + a3 * b2,
    a2 * b1 + a3 * b3,
);

quat_mul(
    a0: int, a1: int, a2: int, a3: int,
    b0: int, b1: int, b2: int, b3: int,
) -> (int, int, int, int) = (
    a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
    a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
    a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
    a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
);

lookup_niche(x: int) -> int | #missing = if x < 0 { #missing } else { x * 2 + 5 };

par_check(n: int, m: int) -> bool = (sum_loop(n) > 10) &&& (sum_loop(m) > 10);

main() -> (int, int, int, int, int, bool) = {
    local s = sum_loop(16);
    local cr, ci = complex_mul(3, -5, -2, 4);
    local k0, k1, k2 = karatsuba_poly(2, 3, 5, 7);
    local m0, _, _, m3 = mat2_mul(1, 2, 3, 4, 5, 6, 7, 8);
    local q0, _, _, _ = quat_mul(1, 2, 3, 4, 2, -1, 3, -2);
    local nv = lookup_niche(10) else #missing -> 0;
    local par = par_check(24, 20);
    (s + cr + ci, k0 + k1 + k2, m0 + m3, q0, nv, par)
};
"#;

const DOT_ASSIGN_PROGRAM: &str = r#"
sum_loop(n: int) -> int = loop {
    initial i = 0;
    initial .acc = 0;
    while i < n;
    acc' = acc + i * 3 + 1;
    i' = i + 1;
}.acc;

complex_mul(a0: int, a1: int, b0: int, b1: int) -> (int, int) = (
    a0 * b0 - a1 * b1,
    a0 * b1 + a1 * b0,
);

karatsuba_poly(a0: int, a1: int, b0: int, b1: int) -> (int, int, int) = (
    a0 * b0,
    a0 * b1 + a1 * b0,
    a1 * b1,
);

mat2_mul(
    a0: int, a1: int, a2: int, a3: int,
    b0: int, b1: int, b2: int, b3: int,
) -> (int, int, int, int) = (
    a0 * b0 + a1 * b2,
    a0 * b1 + a1 * b3,
    a2 * b0 + a3 * b2,
    a2 * b1 + a3 * b3,
);

quat_mul(
    a0: int, a1: int, a2: int, a3: int,
    b0: int, b1: int, b2: int, b3: int,
) -> (int, int, int, int) = (
    a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
    a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
    a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
    a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
);

lookup_niche(x: int) -> int | #missing = if x < 0 then #missing else x * 2 + 5;

par_check(n: int, m: int) -> bool = (sum_loop(n) > 10) &&& (sum_loop(m) > 10);

main() -> (int, int, int, int, int, bool) {
    s = sum_loop(16);
    (cr, ci) = complex_mul(3, -5, -2, 4);
    (k0, k1, k2) = karatsuba_poly(2, 3, 5, 7);
    (m0, _, _, m3) = mat2_mul(1, 2, 3, 4, 5, 6, 7, 8);
    (q0, _, _, _) = quat_mul(1, 2, 3, 4, 2, -1, 3, -2);
    nv = lookup_niche(10) else #missing -> 0;
    par = par_check(24, 20);
    (s + cr + ci, k0 + k1 + k2, m0 + m3, q0, nv, par)
}
"#;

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

fn temp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("zed-r7-wire-{tag}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn t1_middle_end_vector_par_passes_both_syntax_modes_and_4way_parity() -> TestRes {
    for (label, mode, src) in [
        ("legacy", SyntaxMode::Legacy, LEGACY_PROGRAM),
        ("dot", SyntaxMode::DotAssign, DOT_ASSIGN_PROGRAM),
    ] {
        let unit = compile_source_with_mode(
            &format!("r7_backends_{label}.zed"),
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            mode,
        )?;
        assert!(
            !unit.has_errors(),
            "[{label}] {}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let rep = unit.middle_end.ok_or("missing middle_end report")?;
        assert!(rep.applied && rep.skipped.is_none(), "[{label}] {rep}");
        assert!(rep.vectorized_loops >= 1, "[{label}] {rep}");
        assert!(rep.intrinsic_vec_rewrites >= 1, "[{label}] {rep}");
        assert!(rep.bilinear_lowerings >= 4, "[{label}] {rep}");
        assert!(rep.par_fork_chunks >= 1, "[{label}] {rep}");
        assert!(rep.placement_decisions >= 1, "[{label}] {rep}");
        let rendered = rep.to_string();
        for key in [
            "vectorized_loops=",
            "intrinsic_vec_rewrites=",
            "bilinear_lowerings=",
            "par_fork_chunks=",
            "placement_decisions=",
        ] {
            assert!(
                rendered.contains(key),
                "[{label}] missing `{key}` in {rendered}"
            );
        }

        let vp_stats = VectorParStats {
            vectorized_loops: rep.vectorized_loops,
            tier_vector_plans: rep.tier_vector_plans,
            intrinsic_vec_rewrites: rep.intrinsic_vec_rewrites,
            bilinear_lowerings: rep.bilinear_lowerings,
            par_fork_chunks: rep.par_fork_chunks,
            placement_decisions: rep.placement_decisions,
        };
        assert!(
            remarks_from_vector_par_stats(Span::synthetic(), vp_stats, RemarkFilter::None)
                .is_empty()
        );
        assert!(
            remarks_from_vector_par_stats(Span::synthetic(), vp_stats, RemarkFilter::Reuse)
                .is_empty()
        );
        assert_eq!(
            remarks_from_vector_par_stats(Span::synthetic(), vp_stats, RemarkFilter::Opt).len(),
            4
        );
        assert_eq!(
            remarks_from_vector_par_stats(Span::synthetic(), vp_stats, RemarkFilter::All).len(),
            4
        );

        let oracle = verify_differential_with_mode(
            &format!("r7_wire_{label}"),
            src,
            &OracleConfig::default(),
            mode,
        )?;
        assert_eq!(oracle.kernel_canonical, oracle.jit_pre_pe_canonical);
        assert_eq!(oracle.kernel_canonical, oracle.jit_post_pe_canonical);
        assert_eq!(oracle.kernel_canonical, oracle.aot_canonical);
        assert!(oracle.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
        let jit_run = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(jit_run.live_objects, 0);
        assert_eq!(jit_run.canonical, oracle.kernel_canonical);
    }
    Ok(())
}

#[test]
fn t2_lemire_x86_isa_gating_v2_v3_v4_plus_and_fail_closed_rejections() -> TestRes {
    let _host = detect_native_host_features();
    assert_eq!(
        active_x86_isa_tier(cpu_feat::SSE2),
        X86IsaTier::BaselineSse2
    );
    assert_eq!(
        active_x86_isa_tier(cpu_feat::X86_V2_PLUS),
        X86IsaTier::V2Plus
    );
    assert_eq!(active_x86_isa_tier(cpu_feat::X86_V3), X86IsaTier::V3Avx2);
    assert_eq!(
        active_x86_isa_tier(cpu_feat::X86_V3_PLUS),
        X86IsaTier::V3Plus
    );
    assert_eq!(
        active_x86_isa_tier(cpu_feat::X86_V4_PLUS),
        X86IsaTier::V4Plus
    );

    let skylake_x = cpu_feat::X86_V3_PLUS | cpu_feat::AVX512F | cpu_feat::AVX512BW;
    assert_eq!(active_x86_isa_tier(skylake_x), X86IsaTier::V3Plus);
    assert!(validate_isa_tier_for_mask(X86IsaTier::V4Plus, skylake_x).is_err());

    assert!(!isa_tier_supported(X86IsaTier::V3Avx2, cpu_feat::SSE2));
    assert!(validate_isa_tier_for_mask(X86IsaTier::V3Avx2, cpu_feat::SSE2).is_err());
    assert!(validate_isa_tier_for_mask(X86IsaTier::V3Plus, cpu_feat::X86_V2_PLUS).is_err());
    assert!(validate_isa_tier_for_mask(X86IsaTier::BaselineSse2, cpu_feat::SSE2).is_ok());

    for slug in ["baseline", "v2+", "v3", "v3+", "crypto", "v4", "v4+"] {
        let spec = CpuTierSpec::from_name(slug, TargetArch::X86_64)?;
        assert_eq!(spec.name, slug);
    }
    for tier in [
        X86IsaTier::BaselineSse2,
        X86IsaTier::V2Plus,
        X86IsaTier::V3Avx2,
        X86IsaTier::V3Plus,
        X86IsaTier::V4Plus,
    ] {
        let mask = tier.required_mask() | cpu_feat::DIT_DOIT;
        validate_isa_tier_for_mask(tier, mask)?;
        let _isa = build_gated_x86_isa(OptLevel::Speed, false, tier, mask)?;
        let _isa_pic = build_gated_x86_isa(OptLevel::Fast, true, tier, mask)?;
        assert_eq!(tier.to_cpu_tier_spec(true).name, tier.slug());
    }
    assert_eq!(rt_feat::X86_V4_PLUS, cpu_feat::X86_V4_PLUS);
    assert_eq!(rt_feat::X86_V3_PLUS, cpu_feat::X86_V3_PLUS);
    assert_eq!(rt_feat::X86_V2_PLUS, cpu_feat::X86_V2_PLUS);

    let evl_plan = SimdKernelPlan::new(
        "wire_evl",
        TargetKind::X86_64Avx512,
        SimdKernelOp::MapAffine {
            elem: SimdElem::F64,
            scale_bits: 2.0f64.to_bits(),
            bias_bits: 1.0f64.to_bits(),
            tail: SimdTailMode::EvlPredicated,
        },
        false,
        true,
    )?;
    assert!(validate_simd_isa_gate(&evl_plan, X86IsaTier::V3Plus, cpu_feat::X86_V3_PLUS).is_err());
    assert!(validate_simd_isa_gate(&evl_plan, X86IsaTier::V4Plus, cpu_feat::X86_V4_PLUS).is_ok());

    let avx512_plan = SimdKernelPlan::new(
        "wire_a512",
        TargetKind::X86_64Avx512,
        SimdKernelOp::CanonicalTreeReduceSum {
            elem: SimdElem::I64,
        },
        false,
        true,
    )?;
    assert!(
        validate_simd_isa_gate(&avx512_plan, X86IsaTier::V3Plus, cpu_feat::X86_V3_PLUS).is_err()
    );
    let q_i4_op = QuantKernelOp::QuantLutDot {
        format: LutQuantFormat::I4,
    };
    assert!(!quant_isa_gate_ok(q_i4_op, cpu_feat::SSE2));
    assert!(validate_quant_isa_gate(q_i4_op, cpu_feat::SSE2).is_err());
    assert!(validate_quant_isa_gate(q_i4_op, cpu_feat::X86_V2_PLUS).is_ok());
    let vnni_op = QuantKernelOp::Int8WideDot {
        mode: Int8DotMode::SignedUnsigned,
        require_hw_vnni_sdot: true,
    };
    assert!(!quant_isa_gate_ok(vnni_op, cpu_feat::X86_V3_PLUS));
    assert!(quant_isa_gate_ok(vnni_op, cpu_feat::X86_V4_PLUS));
    assert!(validate_quant_isa_gate(vnni_op, cpu_feat::X86_V3_PLUS).is_err());
    assert!(validate_quant_isa_gate(vnni_op, cpu_feat::X86_V4_PLUS).is_ok());
    Ok(())
}

#[test]
fn t3_gated_simd_quant_approx_jit_and_aot_bundle_execution_vs_rat_oracle() -> TestRes {
    let host_mask = zed_rt::host_cpu_feature_mask();
    let safe_tier = active_x86_isa_tier(host_mask);

    let map_plan = SimdKernelPlan::new(
        "wire_map_f64",
        AVX2,
        SimdKernelOp::MapAffine {
            elem: SimdElem::F64,
            scale_bits: 1.5f64.to_bits(),
            bias_bits: (-0.5f64).to_bits(),
            tail: SimdTailMode::ScalarEpilogue,
        },
        false,
        true,
    )?;
    let axpy_plan = SimdKernelPlan::new(
        "wire_axpy_f64",
        AVX2,
        SimdKernelOp::Axpy {
            elem: SimdElem::F64,
            tail: SimdTailMode::MaskedLoop,
        },
        false,
        true,
    )?;
    let red_plan = SimdKernelPlan::new(
        "wire_red_f64",
        AVX2,
        SimdKernelOp::CanonicalTreeReduceSum {
            elem: SimdElem::F64,
        },
        false,
        true,
    )?;
    let slp_plan = SimdKernelPlan::new(
        "wire_slp_i64",
        AVX2,
        SimdKernelOp::SlpPackedBinOp {
            elem: SimdElem::I64,
            op: SimdVecBinOp::Add,
            lanes: 4,
        },
        true,
        true,
    )?;
    let fd_plan = SimdKernelPlan::new(
        "wire_fastdiv",
        AVX2,
        SimdKernelOp::FastDivLoop {
            params: FastDivParams::compute(7)?,
        },
        true,
        true,
    )?;

    let k_map = compile_gated_simd_kernel(&map_plan, OptLevel::Speed, safe_tier, host_mask)?;
    let k_axpy = compile_gated_simd_kernel(&axpy_plan, OptLevel::Speed, safe_tier, host_mask)?;
    let k_red = compile_gated_simd_kernel(&red_plan, OptLevel::Speed, safe_tier, host_mask)?;
    let k_slp = compile_gated_simd_kernel(&slp_plan, OptLevel::Speed, safe_tier, host_mask)?;
    let k_fd = compile_gated_simd_kernel(&fd_plan, OptLevel::Speed, safe_tier, host_mask)?;
    let xs = [-3.25f64, -1.0, 0.0, 0.5, 1.75, 4.5, 9.25];
    let ys = [0.5f64, 1.5, -2.0, 3.25, -0.75, 2.0, 1.0];
    let (mut got_f, mut exp_f) = (vec![0.0; xs.len()], vec![0.0; xs.len()]);
    k_map.exec_unary_f64(&xs, &mut got_f)?;
    eval_map_affine_ref_f64(&xs, 1.5, -0.5, &mut exp_f);
    assert_eq!(got_f, exp_f);
    k_axpy.exec_axpy_f64(2.5, &xs, &ys, &mut got_f)?;
    eval_axpy_ref_f64(2.5, &xs, &ys, &mut exp_f);
    assert_eq!(got_f, exp_f);
    assert_eq!(
        k_red.exec_reduce_f64(&xs)?.to_bits(),
        eval_canonical_tree_reduce_ref_f64(&xs).to_bits()
    );
    let (li, ri, mut so, mut se) = ([10i64, -20, 30, -40], [1i64, 2, 3, 4], [0i64; 4], [0i64; 4]);
    k_slp.exec_slp_i64(&li, &ri, &mut so)?;
    eval_slp_ref_i64(SimdVecBinOp::Add, &li, &ri, &mut se);
    assert_eq!(so, se);
    let (mut qout, mut rout) = ([0i64; 4], [0i64; 4]);
    k_fd.exec_fastdiv_i64(&li, &mut qout, &mut rout)?;
    for ((&x, &q), &r) in li.iter().zip(&qout).zip(&rout) {
        assert_eq!((q, r), (x.div_euclid(7), x.rem_euclid(7)));
    }

    let q_i1 = QuantKernelPlan::new("wire_qi1", AVX2, QuantKernelOp::BinaryI1XnorDot, true, true)?;
    let q_t1 = QuantKernelPlan::new(
        "wire_qt1",
        AVX2,
        QuantKernelOp::TernaryT158LutDot {
            pack: TernaryPack::TwoBit,
        },
        true,
        true,
    )?;
    let q_i4 = QuantKernelPlan::new(
        "wire_qi4",
        AVX2,
        QuantKernelOp::QuantLutDot {
            format: LutQuantFormat::I4,
        },
        true,
        true,
    )?;
    let q_mv = QuantKernelPlan::new(
        "wire_qmv",
        AVX2,
        QuantKernelOp::QuantLutMatvec {
            format: LutQuantFormat::I4,
        },
        true,
        true,
    )?;
    let q_i8 = QuantKernelPlan::new(
        "wire_qi8",
        AVX2,
        QuantKernelOp::Int8WideDot {
            mode: Int8DotMode::SignedSigned,
            require_hw_vnni_sdot: false,
        },
        true,
        true,
    )?;
    let q_f16 = QuantKernelPlan::new(
        "wire_qf16",
        AVX2,
        QuantKernelOp::FixedSimdBinOp {
            format: FixedFormat::Q1_15,
            op: FixedBinOp::Mul,
            overflow: FixedOverflowMode::Saturating,
        },
        true,
        true,
    )?;
    let q_f32 = QuantKernelPlan::new(
        "wire_qf32",
        AVX2,
        QuantKernelOp::FixedSimdBinOp {
            format: FixedFormat::Q9_23,
            op: FixedBinOp::Add,
            overflow: FixedOverflowMode::WrappingExact,
        },
        true,
        true,
    )?;

    let ki1 = compile_gated_quant_kernel(&q_i1, OptLevel::Speed, safe_tier, host_mask)?;
    let (pa, pb) = (
        pack_i1_bits(&[1, -1, 1, 1, -1, -1, 1, -1, 1])?,
        pack_i1_bits(&[1, 1, -1, 1, -1, 1, 1, -1, -1])?,
    );
    assert_eq!(
        ki1.exec_i1_xnor_dot(&pa, &pb, 9)?,
        eval_i1_xnor_dot_ref(&pa, &pb, 9)?
    );

    let kf16 = compile_gated_quant_kernel(&q_f16, OptLevel::Speed, safe_tier, host_mask)?;
    let (a16, b16, mut g16, mut e16) = (
        [16384i16, -8192, 4096, 12000, -16384, 0, 32767, -32768, 2048],
        [
            16384i16, 16384, -8192, 10000, -16384, 999, 32767, -32768, -4096,
        ],
        [0i16; 9],
        [0i16; 9],
    );
    kf16.exec_fixed_i16(&a16, &b16, &mut g16)?;
    eval_fixed_i16_ref(
        FixedFormat::Q1_15,
        FixedBinOp::Mul,
        FixedOverflowMode::Saturating,
        &a16,
        &b16,
        &mut e16,
    )?;
    assert_eq!(g16, e16);

    let kf32 = compile_gated_quant_kernel(&q_f32, OptLevel::Speed, safe_tier, host_mask)?;
    let (a32, b32, mut g32, mut e32) = (
        [1 << 22, -(1 << 22), 500_000, 0, -123_456],
        [1 << 22, 1 << 21, -250_000, 42, 123_456],
        [0i32; 5],
        [0i32; 5],
    );
    kf32.exec_fixed_i32(&a32, &b32, &mut g32)?;
    eval_fixed_i32_ref(
        FixedFormat::Q9_23,
        FixedBinOp::Add,
        FixedOverflowMode::WrappingExact,
        &a32,
        &b32,
        &mut e32,
    )?;
    assert_eq!(g32, e32);

    let ki8 = compile_gated_quant_kernel(&q_i8, OptLevel::Speed, safe_tier, host_mask)?;
    let (i8a, i8b) = (
        [10i8, -20, 30, -40, 50, -60, 70, -80, 90],
        [2i8, -3, 4, -5, 6, -7, 8, -9, 10],
    );
    assert_eq!(
        ki8.exec_i8_dot_ss(&i8a, &i8b)?,
        eval_i8_dot_ss_ref(&i8a, &i8b)?
    );

    if (host_mask & (cpu_feat::SSSE3 | cpu_feat::SSE41)) != 0 {
        let kt1 = compile_gated_quant_kernel(&q_t1, OptLevel::Speed, safe_tier, host_mask)?;
        let pk_t = pack_t1_58_two_bit(&[-1, 0, 1, 1, -1, 0, 1, -1, 1])?;
        assert_eq!(
            kt1.exec_t1_58_dot(&pk_t, &i8a)?,
            eval_t1_58_dot_ref(TernaryPack::TwoBit, &pk_t, &i8a)?
        );
        let ki4 = compile_gated_quant_kernel(&q_i4, OptLevel::Speed, safe_tier, host_mask)?;
        let pk4 = pack_lut_quant_1d(LutQuantFormat::I4, &[-8, -3, 0, 2, 7, -1, 4, 5, -6])?;
        assert_eq!(
            ki4.exec_lut_quant_dot(&pk4, &i8a)?,
            eval_lut_quant_dot_ref(LutQuantFormat::I4, &pk4, &i8a)?
        );
        let kmv = compile_gated_quant_kernel(&q_mv, OptLevel::Speed, safe_tier, host_mask)?;
        let (rows, cols) = (4usize, 16usize);
        let ws: Vec<i8> = (0..(rows * cols)).map(|i| ((i % 15) as i8) - 7).collect();
        let acts: Vec<i8> = (0..cols).map(|i| (i as i8) - 8).collect();
        let wp = pack_lut_matvec_weights(LutQuantFormat::I4, rows, cols, &ws)?;
        let lut = build_lut_matvec_tables(LutQuantFormat::I4, &acts);
        let (mut mg, mut me) = (vec![0i32; rows], vec![0i32; rows]);
        kmv.exec_lut_matvec(rows, cols, &wp, &lut, &mut mg)?;
        eval_lut_matvec_ref(LutQuantFormat::I4, rows, cols, &wp, &acts, &mut me)?;
        assert_eq!(mg, me);
    }

    let remez_p = select_remez_plan(
        "wire_exp_remez",
        RemezSpec {
            func: RemezFuncKind::Exp,
            float_kind: ApproxFloatKind::F64,
            domain: ApproxDomain::new(-0.3, 0.3)?,
            budget: ApproxBudget::Abs(5e-4),
            scheme: PolyEvalScheme::Estrin,
        },
        AVX2,
        false,
    )?;
    let pwl_p = synthesize_pwl_lut(
        "wire_tanh_pwl",
        RemezFuncKind::Tanh,
        ApproxFloatKind::F64,
        ApproxDomain::new(-1.5, 1.5)?,
        ApproxBudget::Abs(1e-3),
        AVX2,
        false,
    )?;
    let newton_p = select_newton_plan(
        "wire_rsqrt_nw",
        NewtonFuncKind::Rsqrt,
        ApproxFloatKind::F64,
        ApproxBudget::Rel(1e-4),
        AVX2,
        false,
    )?;
    let bil_i64_p = plan_bilinear_kernel(
        "wire_gauss_i64",
        BilinearKernelKind::GaussComplexI64,
        AVX2,
        false,
        true,
    )?;
    let bil_f64_p = plan_bilinear_kernel(
        "wire_strassen_f64",
        BilinearKernelKind::StrassenWinograd2x2F64,
        AVX2,
        true,
        false,
    )?;
    let k_rem =
        compile_gated_approx_kernel(&remez_p, OptLevel::Speed, safe_tier, host_mask, false)?;
    let k_pwl = compile_gated_approx_kernel(&pwl_p, OptLevel::Speed, safe_tier, host_mask, false)?;
    let k_nw =
        compile_gated_approx_kernel(&newton_p, OptLevel::Speed, safe_tier, host_mask, false)?;
    let k_bi =
        compile_gated_approx_kernel(&bil_i64_p, OptLevel::Speed, safe_tier, host_mask, true)?;
    let k_bf =
        compile_gated_approx_kernel(&bil_f64_p, OptLevel::Speed, safe_tier, host_mask, false)?;

    let r_lim = Rat::new(Int::from(1), Int::from(2_000))?;
    let rxs = [-0.25f64, -0.1, 0.0, 0.125, 0.25];
    let mut rys = [0.0f64; 5];
    exec_approx_f64_jit(&k_rem, &rxs, &mut rys)?;
    for (&x, &y) in rxs.iter().zip(&rys) {
        let ex = eval_approx_func_exact(RemezFuncKind::Exp, x);
        assert!(rat_f64(y)?.sub(&rat_f64(ex)?).abs() <= r_lim);
    }
    exec_approx_f64_jit(&k_pwl, &rxs, &mut rys)?;
    for (&x, &y) in rxs.iter().zip(&rys) {
        assert!((y - eval_approx_func_exact(RemezFuncKind::Tanh, x)).abs() <= 1e-3);
    }
    let nxs = [0.25f64, 1.0, 4.0, 9.0, 25.0];
    exec_approx_f64_jit(&k_nw, &nxs, &mut rys)?;
    for (&x, &y) in nxs.iter().zip(&rys) {
        let ex = eval_newton_func_exact(NewtonFuncKind::Rsqrt, x);
        assert!((y - ex).abs() / ex.abs() <= 1e-4);
    }
    let mut bi_out = [0i64; 2];
    exec_bilinear_i64_jit(&k_bi, &[3, -5], &[-2, 4], &mut bi_out)?;
    assert_eq!(bi_out, eval_gauss_complex_i64_ref([3, -5], [-2, 4]));
    let (af, bf, mut cf) = ([1.5, -0.5, 0.25, 1.0], [0.5, 1.25, -0.75, 2.0], [0.0; 4]);
    exec_bilinear_f64_jit(&k_bf, &af, &bf, &mut cf)?;
    assert_eq!(cf, eval_strassen_2x2_f64_ref(af, bf));

    for (sym, kind, a, b, exp) in [
        (
            "wire_quat",
            BilinearKernelKind::DeGrooteQuatI64,
            &[2i64, -3, 5, -7][..],
            &[11i64, 13, -17, 19][..],
            eval_de_groote_quat_i64_ref([2, -3, 5, -7], [11, 13, -17, 19]).to_vec(),
        ),
        (
            "wire_kara",
            BilinearKernelKind::Karatsuba2LimbI64,
            &[17i64, -23][..],
            &[31i64, 41][..],
            eval_karatsuba_2limb_i64_ref([17, -23], [31, 41]).to_vec(),
        ),
        (
            "wire_s2i",
            BilinearKernelKind::StrassenWinograd2x2I64,
            &[2i64, -3, 5, -7][..],
            &[11i64, 13, -17, 19][..],
            eval_strassen_2x2_i64_ref([2, -3, 5, -7], [11, 13, -17, 19]).to_vec(),
        ),
    ] {
        let p = plan_bilinear_kernel(sym, kind, AVX2, false, true)?;
        let k = compile_gated_approx_kernel(&p, OptLevel::Fast, safe_tier, host_mask, true)?;
        let mut out = vec![0i64; exp.len()];
        exec_bilinear_i64_jit(&k, a, b, &mut out)?;
        assert_eq!(out, exp);
    }

    let unit = compile_source_with_mode(
        "bundle_app.zed",
        LEGACY_PROGRAM,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::Legacy,
    )?;
    let res = unit.residual().ok_or("missing residual")?;
    let mut quant_plans = vec![q_i1, q_f16, q_f32, q_i8];
    if (host_mask & (cpu_feat::SSSE3 | cpu_feat::SSE41)) != 0 {
        quant_plans.push(q_i4);
    }
    let bundle = BackendKernelBundle {
        simd_plans: vec![map_plan, slp_plan, fd_plan],
        quant_plans,
        approx_plans: vec![remez_p.clone(), pwl_p, newton_p, bil_i64_p, bil_f64_p],
        requested_isa_tier: Some(safe_tier),
        feature_mask_override: Some(host_mask),
        no_speculate: false,
        polymorphic_funcs: FastHashSet::default(),
        ..BackendKernelBundle::default()
    };
    let jit = JitModule::compile_with_backends(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
        &bundle,
    )?;
    let summary = jit.vec_backend_summary();
    assert_eq!(summary.isa_tier, safe_tier);
    assert_eq!(summary.simd_kernels_lowered, 3);
    assert!(summary.quant_kernels_lowered >= 4);
    assert_eq!(summary.approx_kernels_lowered, 5);
    assert!(summary.dual_exported_boundaries >= 1);
    let mut rt = RtContext::default();
    let w = jit.call_entry_owned(&mut rt)?;
    let jit_canon = format_word_canonical(&rt, w.as_ref(&rt.heap)?);
    rt.heap.release(w)?;
    assert_eq!(rt.heap.live_objects(), 0);

    let dir = temp_dir("aot_bundle")?;
    let exe_path = dir.join("bundle_bin");
    let (aot_obj, aot_sum) = emit_module_object_with_backends(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            emit_dwarf: false,
            emit_main: true,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
        &bundle,
    )?;
    assert_eq!(aot_sum.simd_kernels_lowered, 3);
    assert_eq!(aot_sum.approx_kernels_lowered, 5);
    let linked = link_executable(&aot_obj, &LinkConfig::new(&exe_path))?;
    let elf_bytes = fs::read(&linked.path)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let run_out = Command::new(&linked.path).output()?;
    assert!(run_out.status.success());
    assert_eq!(String::from_utf8(run_out.stdout)?.trim(), jit_canon);
    let _ = fs::remove_dir_all(&dir);

    assert!(
        compile_gated_approx_kernel(&remez_p, OptLevel::Fast, safe_tier, host_mask, true).is_err()
    );
    let mut cs_mod = res.residual_module.clone();
    if let Some(entry_fid) = cs_mod.entry {
        cs_mod.cryptosafe_funcs.push(entry_fid);
    }
    let cs_rc = plan_module_rc(&cs_mod)?;
    let cs_approx_bundle = BackendKernelBundle {
        approx_plans: vec![remez_p],
        ..BackendKernelBundle::default()
    };
    assert!(
        JitModule::compile_with_backends(&cs_mod, &cs_rc, JitConfig::default(), &cs_approx_bundle)
            .is_err()
    );
    let cs_fsimd_bundle = BackendKernelBundle {
        simd_plans: vec![axpy_plan],
        ..BackendKernelBundle::default()
    };
    assert!(
        JitModule::compile_with_backends(&cs_mod, &cs_rc, JitConfig::default(), &cs_fsimd_bundle)
            .is_err()
    );
    let bad_isa_bundle = BackendKernelBundle {
        requested_isa_tier: Some(X86IsaTier::V3Plus),
        feature_mask_override: Some(cpu_feat::SSE2),
        ..BackendKernelBundle::default()
    };
    assert!(
        JitModule::compile_with_backends(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig::default(),
            &bad_isa_bundle,
        )
        .is_err()
    );
    Ok(())
}
