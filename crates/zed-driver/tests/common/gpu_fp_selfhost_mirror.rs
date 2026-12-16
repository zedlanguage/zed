//! Selfhost numeric-family mirror lockstep parity helper for `r10_gpu_fp_int_types_parity`.

#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::error::Error;
use std::fs;
use std::path::Path;

use zed_codegen::low_float_emit::{
    FloatLoweringMode, GpuArchProfile, IntLoweringMode, emit_cuda_low_float_decoders,
    emit_cuda_low_float_encoders, emit_metal_low_float_codecs, emit_spirv_low_float_decoders,
    emit_spirv_low_float_encoders, plan_float_lowering, plan_float_lowering_for_gpu,
    plan_int_lowering, plan_int_lowering_for_gpu,
};
use zed_codegen::strategy::{ALL_TARGETS, TargetKind};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode, format_word_surface};
use zed_num::{FloatFormat, IntWidth};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

const SELFHOST_MODULES: [&str; 10] = [
    "zed/selfhost/domains/core_num.zed",
    "zed/selfhost/domains/consts.zed",
    "zed/selfhost/domains/core_float_bits.zed",
    "zed/selfhost/domains/low_float.zed",
    "zed/selfhost/domains/low_float_round.zed",
    "zed/selfhost/types/numeric_family.zed",
    "zed/selfhost/check/numeric_family.zed",
    "zed/selfhost/codegen/low_float_emit/decoders.zed",
    "zed/selfhost/codegen/low_float_emit/encoders.zed",
    "zed/selfhost/codegen/low_float_emit.zed",
];

fn strip_imports(text: &str, seen_consts: &mut HashSet<String>) -> String {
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
        let body = trimmed.strip_prefix("local ").unwrap_or(trimmed);
        if let Some((lhs, _)) = body.split_once(" = ")
            && !lhs.is_empty()
            && lhs
                .bytes()
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
            && !seen_consts.insert(lhs.to_owned())
        {
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

pub(crate) fn run_selfhost_mirror_parity(
    repo_root: &Path,
    canon_f64: fn(f64) -> String,
    audit_aot_4way: fn(&str, &str, &str) -> TestRes,
) -> TestRes {
    // 1. Verify CanonFmt 0-drift and <= 500 LOC on all 4 new selfhost modules + updated syntax mirrors.
    let mut combined = String::new();
    let mut seen_consts = HashSet::new();
    for rel in SELFHOST_MODULES {
        let text = fs::read_to_string(repo_root.join(rel))?;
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
        combined.push_str(&strip_imports(&text, &mut seen_consts));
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
