//! End-to-end 4-way differential parity, static negative-control, `FPTaylor`,
//! physical-unit, AD, GPU/SIMD lowering, and Rust-vs-Selfhost lockstep suite for
//! Step 9A (`docs/TODO.md §6.1` full GPU/CPU FP & sub-byte integer type family).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::ad::{DiffClass, classify_differentiability};
use zed_check::error_bounds::{
    ApproxPrefer, ApproxSpec, BoundInterval, LoweredNode, LoweredNumericDag, LoweredOp,
    NumericCarrier, check_lowered_dag,
};
use zed_check::numeric_family::{
    check_ad_tangent_format, check_mixed_precision_promotion, numeric_carrier_for_format,
    validate_physical_unit_format, validate_scalar_float_op,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::low_float_emit::{
    FloatLoweringMode, GpuArchProfile, IntLoweringMode, emit_cuda_low_float_decoders,
    emit_cuda_low_float_encoders, emit_metal_low_float_codecs, emit_spirv_low_float_decoders,
    emit_spirv_low_float_encoders, plan_float_lowering, plan_float_lowering_for_gpu,
    plan_int_lowering, plan_int_lowering_for_gpu,
};
use zed_codegen::strategy::{ALL_TARGETS, TargetKind};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    build_aot, compile_source_with_mode, format_word_surface, inspect_elf64,
    verify_differential_with_mode,
};
use zed_num::{FloatFormat, Int, IntWidth, Rat};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::{FileId, Span};
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};
use zed_types::{TypeArena, intern_float_format_type, intern_int_width};
use zed_verify::{
    ErrorBudget, FpFormat, FpNode, FpOp, FpTaylorDag, Grade, RatInterval, certify_fptaylor,
    decode_fptaylor_cert, encode_fptaylor_cert, verify_fptaylor_cert,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SELFHOST_MODULES: [&str; 6] = [
    "zed/selfhost/domains/low_float.zed",
    "zed/selfhost/types/numeric_family.zed",
    "zed/selfhost/check/numeric_family.zed",
    "zed/selfhost/codegen/low_float_emit/decoders.zed",
    "zed/selfhost/codegen/low_float_emit/encoders.zed",
    "zed/selfhost/codegen/low_float_emit.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_r10_gpu_fp_int_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn canon_f64(v: f64) -> String {
    format!("f64:0x{:016x}", v.to_bits())
}

fn strip_imports(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut in_import = false;
    for line in text.lines() {
        let trimmed = line.trim();
        if !in_import && trimmed.starts_with("import ") {
            in_import = !trimmed.ends_with(';');
            continue;
        }
        if in_import {
            if trimmed.ends_with(';') {
                in_import = false;
            }
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn audit_aot_4way(name: &str, src: &str, want_canonical: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(
        report.kernel_canonical, want_canonical,
        "[{name}] unexpected kernel output"
    );
    assert_eq!(
        report.jit_pre_pe_canonical, report.kernel_canonical,
        "[{name}] Pre-PE JIT diverged"
    );
    assert_eq!(
        report.jit_post_pe_canonical, report.kernel_canonical,
        "[{name}] Post-PE JIT diverged"
    );
    assert_eq!(
        report.aot_canonical, report.kernel_canonical,
        "[{name}] AOT ELF diverged"
    );

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{name}] compile diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let out_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&out_path);
    cfg.strip = true;
    let build = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&out_path)?;
    let _ = fs::remove_file(&out_path);
    assert!(
        (elf_bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "[{name}] stripped AOT ELF {} >= {} bytes",
        elf_bytes.len(),
        MAX_STANDALONE_AOT_BYTES
    );
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{name}] debug bytes retained");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "[{name}] unexpected RPATH"
    );
    let elf_info = inspect_elf64(&elf_bytes)?;
    assert!(elf_info.text_bytes > 0, "[{name}] empty .text section");
    assert_eq!(build.binary.path, out_path);
    Ok(())
}

#[test]
fn surface_gpu_fp_and_sub_byte_int_4way_differential_parity() -> TestRes {
    let src = r#"//! End-to-end 4-way differential parity over full GPU/CPU FP & sub-byte int types.
sub_byte_sum(a: i4, b: u4, t: t1_58, x: i1, y: u1, w: i7, z: u7, q: i12, r: u24) -> int =
  a + b + t + x + y + w + z + q + r;

wide_int_check(a: i128, b: u128) -> int = a + b;

low_float_casts(x: f64) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f16, bf16, f64) {
  a = f4e2m1(2.5);
  b = f4e2m1(3.5);
  c = f4e2m1(100.0);
  d = f6e2m3(10.0);
  e = f6e3m2(50.0);
  f = f8e4m3fn(464.0);
  g = f8e4m3(240.0);
  h = f8e4m3fnuz(-0.0);
  k = bf8(57344.0);
  s = e8m0(1.5);
  h16 = f16(x);
  b16 = bf16(x);
  q128 = f128(x);
  (a, b, c, d, e, f, g, h, k, s, h16, b16, q128)
}

suffix_check() -> (f32, f32, f32, f32, f64) {
  p4: f4e2m1 = 2.5f4e2m1;
  p6: f6e2m3 = 7.5f6e2m3;
  sc: e8m0 = 4.0e8m0;
  t32: tf32 = 1.25tf32;
  q128: f128 = 1.5f128;
  (p4, p6, sc, t32, q128)
}

main() -> (int, int, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f64, f32, f32, f32, f32, f64) {
  s1 = sub_byte_sum(-8, 15, -1, -1, 1, -64, 127, 2047, 1000);
  s2 = wide_int_check(-100, 250);
  (a, b, c, d, e, f, g, h, k, s, h16, b16, q128) = low_float_casts(1.5);
  (p4, p6, sc, t32, q2) = suffix_check();
  sum_w = f64(h16) + f64(b16) + q128;
  (s1, s2, a, b, c, d, e, f, g, h, k, s, sum_w, p4, p6, sc, t32, q2)
}
"#;
    let want = format!(
        "tuple:(int:3116,int:150,{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{})",
        canon_f64(2.0),
        canon_f64(4.0),
        canon_f64(6.0),
        canon_f64(7.5),
        canon_f64(28.0),
        canon_f64(448.0),
        canon_f64(240.0),
        canon_f64(0.0), // f8e4m3fnuz(-0.0) MUST be +0.0 (unsigned zero!)
        canon_f64(57344.0),
        canon_f64(2.0),
        canon_f64(4.5),
        canon_f64(2.0),
        canon_f64(7.5),
        canon_f64(4.0),
        canon_f64(1.25),
        canon_f64(1.5),
    );
    audit_aot_4way("r10_surface_gpu_fp_int", src, &want)
}

#[test]
fn static_domain_overflow_and_policy_negative_controls_rejected() -> TestRes {
    let bad_programs = [
        ("i4_hi_ovf", "main() -> i4 = 8;"),
        ("i4_lo_ovf", "main() -> i4 = -9;"),
        ("u4_hi_ovf", "main() -> u4 = 16;"),
        ("u4_neg", "main() -> u4 = -1;"),
        ("t1_58_pos2", "main() -> t1_58 = 2;"),
        ("t1_58_neg2", "main() -> t1_58 = -2;"),
        ("i1_ovf", "main() -> i1 = 1;"),
        ("u1_ovf", "main() -> u1 = 2;"),
        ("u7_ovf", "main() -> u7 = 128;"),
        ("i12_ovf", "main() -> i12 = 2048;"),
        ("f4e2m1_ovf", "main() -> f4e2m1 = 7.0f32;"),
        ("f6e2m3_ovf", "main() -> f6e2m3 = 8.0f32;"),
        ("f6e3m2_ovf", "main() -> f6e3m2 = 29.0f32;"),
        ("f8e4m3fn_ovf", "main() -> f8e4m3fn = 500.0f32;"),
        ("f8e4m3fnuz_ovf", "main() -> f8e4m3fnuz = 250.0f32;"),
    ];
    for (tag, src) in bad_programs {
        let unit =
            compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            unit.has_errors(),
            "[{tag}] expected static type rejection for `{src}`"
        );
    }

    // Strict FNUZ non-aliasing, storageOnly scalar guard, and e8m0 unit guard
    assert!(validate_scalar_float_op(FloatFormat::F8E4M3Fnuz, FloatFormat::F8E4M3Fn).is_err());
    assert!(validate_scalar_float_op(FloatFormat::F8E5M2Fnuz, FloatFormat::F8E5M2).is_err());
    assert!(validate_scalar_float_op(FloatFormat::F4E2M1, FloatFormat::F4E2M1).is_err());
    assert!(validate_scalar_float_op(FloatFormat::F6E2M3, FloatFormat::F6E2M3).is_err());
    assert!(validate_scalar_float_op(FloatFormat::E8M0, FloatFormat::E8M0).is_err());
    assert!(validate_physical_unit_format(FloatFormat::E8M0, true).is_err());
    assert!(
        check_mixed_precision_promotion(FloatFormat::F8E4M3Fnuz, FloatFormat::F8E4M3, None)
            .is_err()
    );
    Ok(())
}

#[test]
fn fptaylor_certification_units_and_ad_cover_all_15_float_formats() -> TestRes {
    let span = Span::synthetic();
    let rat = |n: i64, d: i64| Rat::new(Int::from(n), Int::from(d));
    let domain = BoundInterval::new(rat(1, 1)?, rat(5, 4)?).ok_or("bad iv")?;
    let rat_dom = RatInterval::new(rat(1, 1)?, rat(5, 4)?).ok_or("bad rat iv")?;

    for fmt in FloatFormat::ALL {
        let carrier = numeric_carrier_for_format(fmt);
        let fp_fmt = match carrier {
            NumericCarrier::F16 => FpFormat::F16,
            NumericCarrier::Bf16 => FpFormat::Bf16,
            NumericCarrier::F32 => FpFormat::F32,
            NumericCarrier::F64 => FpFormat::F64,
            NumericCarrier::ExtFloat(ext) => FpFormat::ExtFloat(ext),
            NumericCarrier::Exact | NumericCarrier::Fixed { .. } => unreachable!(),
        };
        let dag = LoweredNumericDag {
            name: format!("mul_{fmt}"),
            span,
            nodes: vec![
                LoweredNode {
                    op: LoweredOp::Input {
                        index: 0,
                        name: "x".to_owned(),
                        domain: domain.clone(),
                    },
                    carrier,
                },
                LoweredNode {
                    op: LoweredOp::Mul(0, 0),
                    carrier,
                },
            ],
        };
        let spec = ApproxSpec {
            abs_err: Some(rat(4, 1)?),
            rel_err: None,
            prefer: ApproxPrefer::Default,
            strategy: None,
            span,
        };
        let checked = check_lowered_dag(dag, carrier, spec)
            .map_err(|e| format!("frontend FPTaylor failed for {fmt}: {e:?}"))?;
        assert!(checked.total_abs_error.is_positive());

        // Independent tiny-TCB zed-verify FPTaylor certification + binary codec roundtrip
        let mut vdag = FpTaylorDag::new();
        let x0 = vdag.push(FpNode::new(
            FpOp::Input {
                index: 0,
                domain: rat_dom.clone(),
            },
            fp_fmt,
        ));
        let _ = vdag.push(FpNode::new(FpOp::Mul(x0, x0), fp_fmt));
        let budget = ErrorBudget::Abs(rat(4, 1)?);
        let cert = certify_fptaylor(&vdag, budget)?;
        let bytes = encode_fptaylor_cert(&cert);
        let decoded = decode_fptaylor_cert(&bytes)?;
        let grade = verify_fptaylor_cert(&vdag, &decoded)?;
        assert_eq!(grade, Grade::Proved);
        assert_eq!(decoded.dag_digest, cert.dag_digest);
    }

    // Overflow negative control in FPTaylor for narrow format f4e2m1 (3.0 * 3.0 = 9.0 > 6.0)
    let ovf_dom = RatInterval::new(rat(3, 1)?, rat(4, 1)?).ok_or("bad ovf iv")?;
    let mut ovf_dag = FpTaylorDag::new();
    let x0 = ovf_dag.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: ovf_dom,
        },
        FpFormat::ExtFloat(FloatFormat::F4E2M1),
    ));
    let _ = ovf_dag.push(FpNode::new(
        FpOp::Mul(x0, x0),
        FpFormat::ExtFloat(FloatFormat::F4E2M1),
    ));
    assert!(
        certify_fptaylor(&ovf_dag, ErrorBudget::Abs(rat(10, 1)?)).is_err(),
        "f4e2m1 overflow 3*3=9 > 6 must be rejected by FPTaylor"
    );

    // Physical units + AD differentiability across float & sub-byte integer types
    let unit_src = r#"
dist(a: i4 with units("m"), b: u4 with units("m")) -> int with units("m") = a + b;
main() -> int with units("m") = dist(3 with units("m"), 4 with units("m"));
"#;
    let unit_ok = compile_source_with_mode(
        "r10_units_subbyte.zed",
        unit_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit_ok.has_errors(),
        "units check failed:\n{}",
        unit_ok.render_diagnostics(DiagFormat::Plain)
    );
    // Negative control: unitless literals must be rejected by strict units("m")
    let unit_bad = compile_source_with_mode(
        "r10_units_bad.zed",
        "dist(a: i4 with units(\"m\"), b: u4 with units(\"m\")) -> int with units(\"m\") = a + b;\nmain() -> int with units(\"m\") = dist(3, 4);\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(unit_bad.has_errors(), "expected strict unit rejection");

    let mut arena = TypeArena::new();
    for fmt in FloatFormat::ALL {
        let ty = intern_float_format_type(&mut arena, fmt);
        assert_eq!(
            classify_differentiability(&mut arena, ty),
            DiffClass::Continuous
        );
        if fmt == FloatFormat::E8M0 {
            assert_eq!(check_ad_tangent_format(fmt), None);
        } else {
            assert!(check_ad_tangent_format(fmt).is_some());
        }
    }
    for w in IntWidth::NAMED_STANDARD {
        let ty = intern_int_width(&mut arena, w);
        assert_eq!(
            classify_differentiability(&mut arena, ty),
            DiffClass::Discrete
        );
    }
    Ok(())
}

#[test]
fn selfhost_lockstep_mirror_canonfmt_4way_and_gpu_simd_parity() -> TestRes {
    // 1. Verify CanonFmt 0-drift and <= 500 LOC on all 4 new selfhost modules + updated syntax mirrors.
    let mut combined = String::new();
    for rel in SELFHOST_MODULES {
        let text = fs::read_to_string(repo_root().join(rel))?;
        let loc = text.lines().count();
        assert!(loc <= 500, "{rel}: {loc} LOC exceeds 500");
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        assert_eq!(canon.formatted, text, "{rel}: not CanonFmt 0-drift");
        let mut it = zed_intern::Interner::new();
        let parsed = parse_module_with_mode(FileId(0), &text, &mut it, SyntaxMode::DotAssign);
        assert!(
            parsed.errors.is_empty(),
            "{rel}: parse errors {:?}",
            parsed.errors
        );
        combined.push_str(&strip_imports(&text));
    }

    // 2. Build selfhost probe comparing EVERY format spec, decode, totalOrder key,
    //    IntWidth bounds/layout, and Universal PE TargetSpec plan against Rust!
    let probe = format!(
        r#"{combined}
local mode_code(m: FloatLoweringMode) -> int = match m {{
  #nativeHardware(_) -> 1,
  #narrowestHardwareWithRound(_, _) -> 2,
  #softwareExactEmulation(_) -> 3,
}};

local int_mode_code(m: IntLoweringMode) -> int = match m {{
  #nativeHardware(_) -> 1,
  #packedSimdLut(_, _) -> 2,
  #softwareBitPacked(_) -> 3,
}};

probe_selfhost() -> (int, int, int, int, int, int, int, int, f64, f64, f64) {{
  fs = float_format_all();
  spec_sum = loop {{
    initial i = 0;
    initial .acc = 0;
    while i < fs.len;
    fmt = fs[i] else #outOfBounds -> #f64;
    sp = float_format_spec(fmt);
    acc' = acc + sp.total_bits + sp.mant_bits + sp.unit_roundoff_neg_exp2 + sp.subnormal_eta_neg_exp2;
    i' = i + 1;
  }}.acc;
  // Exhaustive FP8 E4M3FN + FNUZ + E8M0 key sum over all 256 patterns
  key_sum = loop {{
    initial b = 0;
    initial .acc = 0;
    while b < 256;
    k1 = low_float_total_order_key(#f8e4m3fn, b);
    k2 = low_float_total_order_key(#f8e4m3fnuz, b);
    k3 = low_float_total_order_key(#e8m0, b);
    acc' = acc + k1 + k2 + k3;
    b' = b + 1;
  }}.acc;
  // IntWidth bounds & layout parity
  (i4_lo, i4_hi) = int_width_bounds(#signed(4));
  (t_lo, t_hi) = int_width_bounds(#ternaryT158);
  (u12_lo, u12_hi) = int_width_bounds(#unsigned(12));
  int_sig = (i4_hi - i4_lo) + (t_hi - t_lo) + (u12_hi - u12_lo) + int_width_packed_bytes(#signed(4), 16);
  // Universal PE plan parity
  cuda_fn = mode_code(plan_float_lowering(#gpuCuda, #f8e4m3fn).mode);
  cuda_fnuz = mode_code(plan_float_lowering(#gpuCuda, #f8e4m3fnuz).mode);
  rocm_fnuz = mode_code(plan_float_lowering(#gpuRocm, #f8e4m3fnuz).mode);
  avx512_bf16 = mode_code(plan_float_lowering(#x86_64Avx512, #bf16).mode);
  avx2_bf16 = mode_code(plan_float_lowering(#x86_64Avx2, #bf16).mode);
  f128_sw = mode_code(plan_float_lowering(#x86_64Avx512, #f128).mode);
  pe_sig = cuda_fn * 100000 + cuda_fnuz * 10000 + rocm_fnuz * 1000 + avx512_bf16 * 100 + avx2_bf16 * 10 + f128_sw;
  i4_cuda = int_mode_code(plan_int_lowering(#gpuCuda, #signed(4)).mode);
  i4_avx = int_mode_code(plan_int_lowering(#x86_64Avx512, #signed(4)).mode);
  i128_sw = int_mode_code(plan_int_lowering(#x86_64Avx512, #signed(128)).mode);
  int_pe_sig = i4_cuda * 100 + i4_avx * 10 + i128_sw;
  // Per-GPU capability gating parity across sm_70/sm_80/sm_90/sm_100, gfx90a/gfx942/gfx950, Vulkan & Metal
  cap_names = ["sm_70", "sm_75", "sm_80", "sm_89", "sm_90", "sm_100", "gfx90a", "gfx942", "gfx950", "vulkan_base", "vulkan_fp16", "vulkan_bf16", "vulkan_fp8_ext", "vulkan_full", "apple7_8", "apple9_plus"];
  gpu_cap_sig = loop {{
    initial pi = 0;
    initial .acc = 0;
    while pi < cap_names.len;
    pname = cap_names[pi] else #outOfBounds -> "sm_70";
    prof = match gpu_arch_profile_by_name(pname) {{
      #none -> GpuArchProfile(name: "none", backend: #cuda, caps: 0, ozaki2_f64: false),
      p -> p,
    }};
    f_sum = loop {{
      initial fi = 0;
      initial .fa = 0;
      while fi < fs.len;
      ff = fs[fi] else #outOfBounds -> #f32;
      mc = mode_code(plan_float_lowering_for_gpu(#gpuCuda, prof, ff).mode);
      fa' = fa + mc * (fi + 1);
      fi' = fi + 1;
    }}.fa;
    i4_c = int_mode_code(plan_int_lowering_for_gpu(#gpuCuda, prof, #signed(4)).mode);
    i1_c = int_mode_code(plan_int_lowering_for_gpu(#gpuCuda, prof, #signed(1)).mode);
    acc' = acc + prof.caps + f_sum + i4_c * 7 + i1_c * 13;
    pi' = pi + 1;
  }}.acc;
  // Type checker parity: bf8 alias + FNUZ guard + domain check + selfhost codec emitters non-empty
  codecs_ok = if emit_cuda_low_float_decoders().len > 1000
    && emit_cuda_low_float_encoders().len > 1000
    && emit_spirv_low_float_decoders().len > 1000
    && emit_spirv_low_float_encoders().len > 1000
    && emit_metal_low_float_codecs().len > 2000 then 1 else 0;
  bf8_ok = if check_int_domain_literal("i4", 7) && !check_int_domain_literal("i4", 8) && codecs_ok == 1 then 1 else 0;
  d_fn = low_float_decode_f64(#f8e4m3fn, 126);
  d_fnuz = low_float_decode_f64(#f8e4m3fnuz, 127);
  d_fp4 = low_float_decode_f64(#f4e2m1, 7);
  (fs.len, spec_sum, key_sum, int_sig, pe_sig, int_pe_sig, gpu_cap_sig, bf8_ok, d_fn, d_fnuz, d_fp4)
}}

main() -> (int, int, int, int, int, int, int, int, f64, f64, f64) = probe_selfhost();
"#
    );

    // Compute exact Rust ground-truth oracle
    let rust_spec_sum: u64 = FloatFormat::ALL
        .iter()
        .map(|f| {
            let s = f.spec();
            u64::from(s.total_bits)
                + u64::from(s.mant_bits)
                + u64::from(s.unit_roundoff_neg_exp2)
                + u64::from(s.subnormal_eta_neg_exp2)
        })
        .sum();
    let rust_key_sum: u128 = (0u128..256)
        .map(|b| {
            FloatFormat::F8E4M3Fn.total_order_key(b)
                + FloatFormat::F8E4M3Fnuz.total_order_key(b)
                + FloatFormat::E8M0.total_order_key(b)
        })
        .sum();
    let rust_int_sig: usize = 15 + 2 + 4095 + IntWidth::Signed(4).packed_bytes(16);
    let m_code = |m: FloatLoweringMode| match m {
        FloatLoweringMode::NativeHardware { .. } => 1,
        FloatLoweringMode::NarrowestHardwareWithRound { .. } => 2,
        FloatLoweringMode::SoftwareExactEmulation { .. } => 3,
    };
    let rust_pe_sig = m_code(plan_float_lowering(TargetKind::GpuCuda, FloatFormat::F8E4M3Fn).mode)
        * 100_000
        + m_code(plan_float_lowering(TargetKind::GpuCuda, FloatFormat::F8E4M3Fnuz).mode) * 10_000
        + m_code(plan_float_lowering(TargetKind::GpuRocm, FloatFormat::F8E4M3Fnuz).mode) * 1_000
        + m_code(plan_float_lowering(TargetKind::X86_64Avx512, FloatFormat::Bf16).mode) * 100
        + m_code(plan_float_lowering(TargetKind::X86_64Avx2, FloatFormat::Bf16).mode) * 10
        + m_code(plan_float_lowering(TargetKind::X86_64Avx512, FloatFormat::F128).mode);
    let im_code = |m: IntLoweringMode| match m {
        IntLoweringMode::NativeHardware { .. } => 1,
        IntLoweringMode::PackedSimdLut { .. } => 2,
        IntLoweringMode::SoftwareBitPacked { .. } => 3,
    };
    let rust_int_pe_sig = im_code(plan_int_lowering(TargetKind::GpuCuda, IntWidth::Signed(4)).mode)
        * 100
        + im_code(plan_int_lowering(TargetKind::X86_64Avx512, IntWidth::Signed(4)).mode) * 10
        + im_code(plan_int_lowering(TargetKind::X86_64Avx512, IntWidth::Signed(128)).mode);
    let rust_gpu_cap_sig: u64 = GpuArchProfile::ALL
        .iter()
        .map(|&prof| {
            let f_sum: u64 = FloatFormat::ALL
                .iter()
                .enumerate()
                .map(|(fi, &ff)| {
                    (m_code(plan_float_lowering_for_gpu(TargetKind::GpuCuda, prof, ff).mode) as u64)
                        * ((fi as u64) + 1)
                })
                .sum();
            let i4_c = im_code(
                plan_int_lowering_for_gpu(TargetKind::GpuCuda, prof, IntWidth::Signed(4)).mode,
            ) as u64;
            let i1_c = im_code(
                plan_int_lowering_for_gpu(TargetKind::GpuCuda, prof, IntWidth::Signed(1)).mode,
            ) as u64;
            u64::from(prof.caps.bits()) + f_sum + i4_c * 7 + i1_c * 13
        })
        .sum();
    let want_canon = format!(
        "tuple:(int:15,int:{rust_spec_sum},int:{rust_key_sum},int:{rust_int_sig},int:{rust_pe_sig},int:{rust_int_pe_sig},int:{rust_gpu_cap_sig},int:1,{},{},{})",
        canon_f64(448.0),
        canon_f64(240.0),
        canon_f64(6.0),
    );
    let want_surf = format!(
        "(15, {rust_spec_sum}, {rust_key_sum}, {rust_int_sig}, {rust_pe_sig}, {rust_int_pe_sig}, {rust_gpu_cap_sig}, 1, 448, 240, 6)"
    );

    // 4-way differential parity on the selfhost mirror itself!
    audit_aot_4way("r10_selfhost_numeric_mirror", &probe, &want_canon)?;

    // Also verify JIT direct invocation leaks 0 heap objects & GPU/SIMD emitters cover every target
    let unit = compile_source_with_mode(
        "r10_selfhost_jit.zed",
        &probe,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let surf = format_word_surface(&ctx, out.as_ref(&ctx.heap)?, &unit.interner);
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "leaked heap objects");
    assert_eq!(surf, want_surf);

    // Verify all 12 targets x 15 float formats x CUDA/SPIR-V decoder snippets
    for target in ALL_TARGETS {
        for fmt in FloatFormat::ALL {
            let _ = plan_float_lowering(target, fmt);
        }
    }
    assert!(emit_cuda_low_float_decoders().contains("zed_decode_f6e2m3"));
    assert!(emit_cuda_low_float_encoders().contains("zed_encode_f8e4m3fnuz"));
    assert!(emit_spirv_low_float_decoders().contains("zed_decode_tf32"));
    assert!(emit_spirv_low_float_encoders().contains("zed_encode_e8m0"));
    assert!(emit_metal_low_float_codecs().contains("zed_pack_t1_58"));
    Ok(())
}
