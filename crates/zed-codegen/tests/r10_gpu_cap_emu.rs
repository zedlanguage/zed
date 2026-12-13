//! Comprehensive tests for Step 9A-2: per-GPU capability gating (`GpuCapMask` /
//! `GpuArchProfile`) and bit-exact GPU software decode/encode emulation across
//! CUDA, Vulkan GLSL 450 / SPIR-V, and Metal MSL.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::low_float_emit::{
    FloatLoweringMode, GpuArchProfile, GpuBackendKind, GpuCapMask, IntLoweringMode,
    emit_cuda_low_float_decoders, emit_cuda_low_float_encoders, emit_metal_low_float_codecs,
    emit_spirv_low_float_decoders, emit_spirv_low_float_encoders, eval_gpu_sw_decode_f32_bits,
    eval_gpu_sw_encode_f32_bits, eval_gpu_sw_pack_sub_byte, eval_gpu_sw_unpack_sub_byte,
    gpu_sw_float_helper, plan_float_lowering, plan_float_lowering_for_gpu, plan_int_lowering,
    plan_int_lowering_for_gpu,
};
use zed_codegen::strategy::{ALL_TARGETS, TargetKind};
use zed_num::{
    FloatFormat, IntWidth, OverflowMode, pack_i1_bipolar, pack_i4_slice, pack_sub_byte_signed,
    pack_t1_58_2bit,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> Result<std::path::PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed_r10_gpu_emu_{tag}_{}_{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn gpu_cap_mask_and_all_16_arch_profiles_gate_native_vs_emulation() {
    // GpuCapMask bitmask algebra & high-bit masking.
    assert_eq!(GpuCapMask::from_bits(u32::MAX), GpuCapMask::ALL);
    assert_eq!(GpuCapMask::EMPTY.bits(), 0);
    let m = GpuCapMask::FP16 | GpuCapMask::BF16;
    assert!(m.contains(GpuCapMask::FP16));
    assert!(m.intersects(GpuCapMask::BF16));
    assert!(!m.intersects(GpuCapMask::FP8_OCP));
    assert_eq!(m & GpuCapMask::FP16, GpuCapMask::FP16);
    assert_eq!(m.without(GpuCapMask::FP16), GpuCapMask::BF16);

    // Every named profile parses round-trip and matches catalog.
    assert_eq!(GpuArchProfile::ALL.len(), 16);
    for p in GpuArchProfile::ALL {
        assert_eq!(GpuArchProfile::parse(p.name), Some(p));
    }
    assert_eq!(
        GpuArchProfile::parse("VulkanFp8Ext"),
        Some(GpuArchProfile::VULKAN_FP8_EXT)
    );
    assert_eq!(
        GpuArchProfile::parse("VulkanBase"),
        Some(GpuArchProfile::VULKAN_BASE)
    );
    assert_eq!(
        GpuArchProfile::parse("VulkanFp16"),
        Some(GpuArchProfile::VULKAN_FP16)
    );
    assert_eq!(
        GpuArchProfile::parse("VulkanBf16"),
        Some(GpuArchProfile::VULKAN_BF16)
    );
    assert_eq!(
        GpuArchProfile::parse("VulkanFull"),
        Some(GpuArchProfile::VULKAN_FULL)
    );
    assert_eq!(
        GpuArchProfile::parse("apple7"),
        Some(GpuArchProfile::METAL_APPLE7)
    );
    assert_eq!(
        GpuArchProfile::parse("apple9+"),
        Some(GpuArchProfile::METAL_APPLE9)
    );
    assert_eq!(GpuArchProfile::parse("unknown_gpu"), None);

    // CUDA generational ladder: sm_70 -> sm_75 -> sm_80 -> sm_89/sm_90 -> sm_100.
    let is_native_f = |p, f| {
        matches!(
            plan_float_lowering_for_gpu(TargetKind::GpuCuda, p, f).mode,
            FloatLoweringMode::NativeHardware { .. }
        )
    };
    let is_native_i = |p, w| {
        matches!(
            plan_int_lowering_for_gpu(TargetKind::GpuCuda, p, w).mode,
            IntLoweringMode::NativeHardware { .. }
        )
    };
    // sm_70 Volta: FP64 + FP16 + INT8_DP4A; NO BF16/TF32/FP8/FP6/FP4/E8M0/INT4/INT1.
    assert!(is_native_f(GpuArchProfile::SM_70, FloatFormat::F64));
    assert!(is_native_f(GpuArchProfile::SM_70, FloatFormat::F16));
    assert!(!is_native_f(GpuArchProfile::SM_70, FloatFormat::Bf16));
    assert!(!is_native_f(GpuArchProfile::SM_70, FloatFormat::Tf32));
    assert!(!is_native_f(GpuArchProfile::SM_70, FloatFormat::F8E4M3Fn));
    assert!(!is_native_i(GpuArchProfile::SM_70, IntWidth::Signed(4)));
    assert!(!is_native_i(GpuArchProfile::SM_70, IntWidth::Signed(1)));
    // sm_75 Turing unlocks INT4_MMA + INT1_BMMA, still emulates BF16/TF32/FP8.
    assert!(is_native_i(GpuArchProfile::SM_75, IntWidth::Signed(4)));
    assert!(is_native_i(GpuArchProfile::SM_75, IntWidth::Signed(1)));
    assert!(!is_native_f(GpuArchProfile::SM_75, FloatFormat::Bf16));
    // sm_80 Ampere unlocks BF16 + TF32; still emulates FP8/FP6/FP4/E8M0.
    assert!(is_native_f(GpuArchProfile::SM_80, FloatFormat::Bf16));
    assert!(is_native_f(GpuArchProfile::SM_80, FloatFormat::Tf32));
    assert!(!is_native_f(GpuArchProfile::SM_80, FloatFormat::F8E4M3Fn));
    assert!(!is_native_f(GpuArchProfile::SM_80, FloatFormat::F4E2M1));
    assert!(!is_native_f(GpuArchProfile::SM_80, FloatFormat::E8M0));
    // sm_89 / sm_90 unlock FP8_OCP; still emulate FP6/FP4/E8M0.
    for p in [GpuArchProfile::SM_89, GpuArchProfile::SM_90] {
        assert!(is_native_f(p, FloatFormat::F8E4M3Fn));
        assert!(is_native_f(p, FloatFormat::F8E5M2));
        assert!(!is_native_f(p, FloatFormat::F8E4M3Fnuz));
        assert!(!is_native_f(p, FloatFormat::F6E2M3));
        assert!(!is_native_f(p, FloatFormat::F4E2M1));
        assert!(!is_native_f(p, FloatFormat::E8M0));
    }
    // sm_100 Blackwell unlocks FP6_MX + FP4_MX + E8M0 (still emulates FNUZ/F8E4M3/F128).
    assert!(is_native_f(GpuArchProfile::SM_100, FloatFormat::F6E2M3));
    assert!(is_native_f(GpuArchProfile::SM_100, FloatFormat::F6E3M2));
    assert!(is_native_f(GpuArchProfile::SM_100, FloatFormat::F4E2M1));
    assert!(is_native_f(GpuArchProfile::SM_100, FloatFormat::E8M0));
    assert!(!is_native_f(GpuArchProfile::SM_100, FloatFormat::F8E4M3));
    assert!(!is_native_f(
        GpuArchProfile::SM_100,
        FloatFormat::F8E4M3Fnuz
    ));

    // ROCm CDNA ladder: gfx90a -> gfx942 (+FNUZ) -> gfx950 (+OCP FP8/FP6/FP4/E8M0).
    let is_rocm_f = |p, f| {
        matches!(
            plan_float_lowering_for_gpu(TargetKind::GpuRocm, p, f).mode,
            FloatLoweringMode::NativeHardware { .. }
        )
    };
    assert!(is_rocm_f(GpuArchProfile::GFX90A, FloatFormat::Bf16));
    assert!(!is_rocm_f(GpuArchProfile::GFX90A, FloatFormat::F8E4M3Fnuz));
    assert!(!is_rocm_f(GpuArchProfile::GFX90A, FloatFormat::F8E4M3Fn));
    assert!(is_rocm_f(GpuArchProfile::GFX942, FloatFormat::F8E4M3Fnuz));
    assert!(is_rocm_f(GpuArchProfile::GFX942, FloatFormat::F8E5M2Fnuz));
    assert!(!is_rocm_f(GpuArchProfile::GFX942, FloatFormat::F8E4M3Fn));
    assert!(!is_rocm_f(GpuArchProfile::GFX942, FloatFormat::F4E2M1));
    assert!(is_rocm_f(GpuArchProfile::GFX950, FloatFormat::F8E4M3Fn));
    assert!(is_rocm_f(GpuArchProfile::GFX950, FloatFormat::F6E2M3));
    assert!(is_rocm_f(GpuArchProfile::GFX950, FloatFormat::F4E2M1));
    assert!(is_rocm_f(GpuArchProfile::GFX950, FloatFormat::E8M0));

    // Vulkan / SPIR-V extension gating tiers.
    assert_eq!(
        GpuArchProfile::VULKAN_BASE.required_spirv_extensions(),
        [None, None, None, None]
    );
    assert_eq!(
        GpuArchProfile::VULKAN_FP16.required_spirv_extensions(),
        [Some("SPV_KHR_16bit_storage"), None, None, None]
    );
    assert_eq!(
        GpuArchProfile::VULKAN_BF16.required_spirv_extensions(),
        [
            Some("SPV_KHR_16bit_storage"),
            Some("SPV_KHR_bfloat16"),
            None,
            None
        ]
    );
    assert_eq!(
        GpuArchProfile::VULKAN_FP8_EXT.required_spirv_extensions(),
        [
            Some("SPV_KHR_16bit_storage"),
            Some("SPV_KHR_bfloat16"),
            Some("SPV_EXT_float8"),
            Some("SPV_KHR_integer_dot_product")
        ]
    );
    assert!(matches!(
        plan_float_lowering_for_gpu(
            TargetKind::GpuCuda,
            GpuArchProfile::VULKAN_BASE,
            FloatFormat::F64
        )
        .mode,
        FloatLoweringMode::SoftwareExactEmulation {
            helper: "zed_sw_f64_emulation"
        }
    ));
    assert!(matches!(
        plan_float_lowering_for_gpu(
            TargetKind::GpuCuda,
            GpuArchProfile::VULKAN_FULL,
            FloatFormat::F64
        )
        .mode,
        FloatLoweringMode::NativeHardware { .. }
    ));

    // Metal Apple7/8 vs Apple9+ Ozaki II f64 CRT emulation.
    assert_eq!(
        plan_float_lowering_for_gpu(
            TargetKind::GpuMetal,
            GpuArchProfile::METAL_APPLE7,
            FloatFormat::F64
        )
        .mode,
        FloatLoweringMode::SoftwareExactEmulation {
            helper: "zed_sw_f64_emulation"
        }
    );
    assert_eq!(
        plan_float_lowering_for_gpu(
            TargetKind::GpuMetal,
            GpuArchProfile::METAL_APPLE9,
            FloatFormat::F64
        )
        .mode,
        FloatLoweringMode::SoftwareExactEmulation {
            helper: "zed_ozaki2_crt_f64"
        }
    );
    // Custom Metal profile with INT8_DP4A covers Metal int8 branch & with_caps helper.
    let metal_dp4a = GpuArchProfile::with_caps(
        "apple_custom",
        GpuBackendKind::Metal,
        GpuCapMask::INT8_DP4A.bits(),
    );
    assert_eq!(
        plan_int_lowering_for_gpu(TargetKind::GpuMetal, metal_dp4a, IntWidth::Signed(8)).mode,
        IntLoweringMode::NativeHardware {
            isa_op: "msl_int8_dot"
        }
    );

    // Exhaustive ALL_TARGETS x FloatFormat::ALL x IntWidth::NAMED_STANDARD + all 16 GPU profiles.
    for target in ALL_TARGETS {
        for fmt in FloatFormat::ALL {
            let p = plan_float_lowering(target, fmt);
            assert_eq!(p.format, fmt);
            assert!(!gpu_sw_float_helper(fmt).is_empty());
        }
        for w in IntWidth::NAMED_STANDARD {
            let p = plan_int_lowering(target, w);
            assert_eq!(p.width, w);
        }
    }
    for prof in GpuArchProfile::ALL {
        for fmt in FloatFormat::ALL {
            let _ = plan_float_lowering_for_gpu(TargetKind::GpuCuda, prof, fmt);
        }
        for w in IntWidth::NAMED_STANDARD {
            let _ = plan_int_lowering_for_gpu(TargetKind::GpuCuda, prof, w);
        }
    }
}

fn check_encode_parity(fmt: FloatFormat, f32_bits: u32) {
    let f = f32::from_bits(f32_bits);
    let d = f64::from(f);
    for (sat, mode) in [
        (false, OverflowMode::NonSaturate),
        (true, OverflowMode::Saturate),
    ] {
        let got = eval_gpu_sw_encode_f32_bits(fmt, f32_bits, sat);
        let want = fmt.encode_f64_bits(d, mode) as u32;
        assert_eq!(
            got,
            Some(want),
            "encode mismatch {fmt} sat={sat} f32={f} (0x{f32_bits:08x}): got={got:?} want=0x{want:x}"
        );
    }
}

fn check_decode_parity(fmt: FloatFormat, raw: u32) {
    let got_bits = eval_gpu_sw_decode_f32_bits(fmt, raw);
    let want_f64 = fmt.decode_bits_to_f64(u128::from(raw));
    let want_bits = if want_f64.is_nan() {
        0x7fc0_0000u32
    } else {
        (want_f64 as f32).to_bits()
    };
    assert_eq!(
        got_bits,
        Some(want_bits),
        "decode mismatch {fmt} raw=0x{raw:x}: got={got_bits:?} want=0x{want_bits:08x}"
    );
}

#[test]
fn exhaustive_bit_exact_gpu_sw_codecs_match_zed_num() {
    // 1. Exhaustive all 256 patterns for all 5 FP8 formats + E8M0.
    for fmt in [
        FloatFormat::F8E4M3,
        FloatFormat::F8E4M3Fn,
        FloatFormat::F8E4M3Fnuz,
        FloatFormat::F8E5M2,
        FloatFormat::F8E5M2Fnuz,
        FloatFormat::E8M0,
    ] {
        for raw in 0u32..=255 {
            check_decode_parity(fmt, raw);
            if let Some(f32_bits) = eval_gpu_sw_decode_f32_bits(fmt, raw) {
                check_encode_parity(fmt, f32_bits);
            }
        }
    }
    // 2. Exhaustive all 64 patterns for FP6 E2M3 & E3M2, and all 16 patterns for FP4 E2M1.
    for fmt in [FloatFormat::F6E2M3, FloatFormat::F6E3M2] {
        for raw in 0u32..64 {
            check_decode_parity(fmt, raw);
            if let Some(f32_bits) = eval_gpu_sw_decode_f32_bits(fmt, raw) {
                check_encode_parity(fmt, f32_bits);
            }
        }
    }
    for raw in 0u32..16 {
        check_decode_parity(FloatFormat::F4E2M1, raw);
        if let Some(f32_bits) = eval_gpu_sw_decode_f32_bits(FloatFormat::F4E2M1, raw) {
            check_encode_parity(FloatFormat::F4E2M1, f32_bits);
        }
    }
    // 3. Exhaustive all 65,536 patterns for F16 and BF16.
    for fmt in [FloatFormat::F16, FloatFormat::Bf16] {
        for raw in 0u32..=0xffff {
            check_decode_parity(fmt, raw);
            if let Some(f32_bits) = eval_gpu_sw_decode_f32_bits(fmt, raw) {
                check_encode_parity(fmt, f32_bits);
            }
        }
    }
    // 4. Exhaustive edge + strided TF32 patterns.
    let tf32_edges = [
        0u32, 1, 2, 0x3ff, 0x400, 0x1_fc00, 0x1_fc01, 0x3_fbff, 0x3_fc00, 0x3_fc01, 0x3_fe00,
        0x3_ffff, 0x4_0000, 0x4_0001, 0x7_fbff, 0x7_fc00, 0x7_ffff,
    ];
    for raw in tf32_edges {
        check_decode_parity(FloatFormat::Tf32, raw);
        if let Some(f32_bits) = eval_gpu_sw_decode_f32_bits(FloatFormat::Tf32, raw) {
            check_encode_parity(FloatFormat::Tf32, f32_bits);
        }
    }

    // 5. Adversarial f32 boundary/midpoint/tie/subnormal/overflow/NaN sweep across all 12 formats!
    let probe_f32s: &[u32] = &[
        0x0000_0000,
        0x8000_0000,
        0x0000_0001,
        0x8000_0001,
        0x0000_8000,
        0x0000_8001,
        0x0001_8000,
        0x0040_0000, // 2^-127
        0x0060_0000, // 1.5 * 2^-127 (e8m0 tie to even byte 0)
        0x0060_0001, // strictly > 1.5 * 2^-127 (e8m0 rounds up to byte 1)
        0x007f_8000,
        0x0080_0000,
        0x7f7f_0000,
        0x7f7f_8000, // bf16 overflow tie
        0x7f7f_e000,
        0x7f7f_f000, // tf32 overflow tie
        0x7f7f_ffff,
        0x7f80_0000,
        0xff80_0000,
        0x7fc0_0000,
        0x7f80_0001,
        0xffff_ffff,
        1.0f32.to_bits(),
        (-1.0f32).to_bits(),
        1.5f32.to_bits(),
        2.5f32.to_bits(),
        3.0f32.to_bits(),
        3.0001f32.to_bits(),
        3.5f32.to_bits(),
        5.0f32.to_bits(),
        7.0f32.to_bits(),
        7.5f32.to_bits(),
        7.75f32.to_bits(),
        28.0f32.to_bits(),
        30.0f32.to_bits(),
        240.0f32.to_bits(),
        248.0f32.to_bits(),
        (-248.0f32).to_bits(),
        448.0f32.to_bits(),
        464.0f32.to_bits(),
        464.5f32.to_bits(),
        57_344.0f32.to_bits(),
        61_440.0f32.to_bits(),
        65_504.0f32.to_bits(),
        65_520.0f32.to_bits(),
        100_000.0f32.to_bits(),
        (-100_000.0f32).to_bits(),
        (2.0f32.powi(-25)).to_bits(),
        (2.0f32.powi(-25) * 1.001).to_bits(),
        (2.0f32.powi(-24) - 2.0f32.powi(-26)).to_bits(),
        (2.0f32.powi(-14) - 2.0f32.powi(-25)).to_bits(),
        (2.0f32.powi(-10)).to_bits(),
        (2.0f32.powi(-10) * 1.001).to_bits(),
        (2.0f32.powi(-11)).to_bits(),
        (2.0f32.powi(-17)).to_bits(),
        (2.0f32.powi(-18)).to_bits(),
        (1.0f32 + 2.0f32.powi(-11)).to_bits(),
        (1.0f32 + 2.0f32.powi(-11) + 2.0f32.powi(-23)).to_bits(),
        (1.5f32 * 2.0f32.powi(127)).to_bits(),
        ((1.5f32 * 2.0f32.powi(127)).to_bits() + 1),
        (-1e-20f32).to_bits(),
        (1e-20f32).to_bits(),
    ];
    let emulated = [
        FloatFormat::F16,
        FloatFormat::Bf16,
        FloatFormat::Tf32,
        FloatFormat::F8E4M3,
        FloatFormat::F8E4M3Fn,
        FloatFormat::F8E4M3Fnuz,
        FloatFormat::F8E5M2,
        FloatFormat::F8E5M2Fnuz,
        FloatFormat::F6E2M3,
        FloatFormat::F6E3M2,
        FloatFormat::F4E2M1,
        FloatFormat::E8M0,
    ];
    for fmt in emulated {
        for &bits in probe_f32s {
            check_encode_parity(fmt, bits);
        }
    }
    // Non-emulated formats return None cleanly.
    for fmt in [FloatFormat::F32, FloatFormat::F64, FloatFormat::F128] {
        assert_eq!(eval_gpu_sw_decode_f32_bits(fmt, 0), None);
        assert_eq!(eval_gpu_sw_encode_f32_bits(fmt, 0, false), None);
    }

    // 6. Sub-byte integer pack/unpack mirror vs zed_num bit-for-bit!
    let i1_vals = [1i8, -1, 1, 1, -1, -1, 1, -1];
    let i1_bytes = pack_i1_bipolar(&i1_vals).unwrap_or_default();
    let mut i1_word = 0u32;
    for (lane, &v) in i1_vals.iter().enumerate() {
        i1_word |=
            eval_gpu_sw_pack_sub_byte(IntWidth::Signed(1), i32::from(v), lane as u32).unwrap_or(0);
    }
    assert_eq!(i1_word as u8, i1_bytes[0]);
    for (lane, &v) in i1_vals.iter().enumerate() {
        assert_eq!(
            eval_gpu_sw_unpack_sub_byte(IntWidth::Signed(1), i1_word, lane as u32),
            Some(i32::from(v))
        );
    }

    let i2_vals = [-2i16, -1, 0, 1];
    let i2_bytes = pack_sub_byte_signed(2, &i2_vals).unwrap_or_default();
    let mut i2_word = 0u32;
    for (lane, &v) in i2_vals.iter().enumerate() {
        i2_word |=
            eval_gpu_sw_pack_sub_byte(IntWidth::Signed(2), i32::from(v), lane as u32).unwrap_or(0);
    }
    assert_eq!(i2_word as u8, i2_bytes[0]);
    for (lane, &v) in i2_vals.iter().enumerate() {
        assert_eq!(
            eval_gpu_sw_unpack_sub_byte(IntWidth::Signed(2), i2_word, lane as u32),
            Some(i32::from(v))
        );
    }
    assert_eq!(
        eval_gpu_sw_pack_sub_byte(IntWidth::Signed(2), -99, 0),
        Some(2)
    );
    assert_eq!(
        eval_gpu_sw_pack_sub_byte(IntWidth::Signed(2), 99, 0),
        Some(1)
    );

    let i4_vals = [-8i8, -1, 0, 1, 7, -5, 3, -2];
    let i4_bytes = pack_i4_slice(&i4_vals).unwrap_or_default();
    let mut i4_word = 0u32;
    for (lane, &v) in i4_vals.iter().enumerate() {
        i4_word |=
            eval_gpu_sw_pack_sub_byte(IntWidth::Signed(4), i32::from(v), lane as u32).unwrap_or(0);
    }
    assert_eq!(i4_word.to_le_bytes(), i4_bytes.as_slice());
    for (lane, &v) in i4_vals.iter().enumerate() {
        assert_eq!(
            eval_gpu_sw_unpack_sub_byte(IntWidth::Signed(4), i4_word, lane as u32),
            Some(i32::from(v))
        );
    }
    assert_eq!(
        eval_gpu_sw_pack_sub_byte(IntWidth::Signed(4), -99, 0),
        Some(8)
    );
    assert_eq!(
        eval_gpu_sw_pack_sub_byte(IntWidth::Signed(4), 99, 0),
        Some(7)
    );

    let t_vals = [-1i8, 0, 1, -1];
    let t_bytes = pack_t1_58_2bit(&t_vals).unwrap_or_default();
    let mut t_word = 0u32;
    for (lane, &v) in t_vals.iter().enumerate() {
        t_word |= eval_gpu_sw_pack_sub_byte(IntWidth::TernaryT158, i32::from(v), lane as u32)
            .unwrap_or(0);
    }
    assert_eq!(t_word as u8, t_bytes[0]);
    for (lane, &v) in t_vals.iter().enumerate() {
        assert_eq!(
            eval_gpu_sw_unpack_sub_byte(IntWidth::TernaryT158, t_word, lane as u32),
            Some(i32::from(v))
        );
    }
    assert_eq!(
        eval_gpu_sw_unpack_sub_byte(IntWidth::TernaryT158, 3, 0),
        Some(0)
    );
    assert_eq!(
        eval_gpu_sw_unpack_sub_byte(IntWidth::Signed(32), 0, 0),
        None
    );
    assert_eq!(eval_gpu_sw_pack_sub_byte(IntWidth::Signed(32), 0, 0), None);
}

#[test]
fn emitted_cuda_spirv_and_metal_codecs_validate_and_execute_bit_exact() -> TestRes {
    let cuda_dec = emit_cuda_low_float_decoders();
    let cuda_enc = emit_cuda_low_float_encoders();
    let glsl_dec = emit_spirv_low_float_decoders();
    let glsl_enc = emit_spirv_low_float_encoders();
    let metal_all = emit_metal_low_float_codecs();

    let required_dec_syms = [
        "zed_decode_f16",
        "zed_decode_bf16",
        "zed_decode_tf32",
        "zed_decode_f8e4m3",
        "zed_decode_f8e4m3fn",
        "zed_decode_f8e4m3fnuz",
        "zed_decode_f8e5m2",
        "zed_decode_f8e5m2fnuz",
        "zed_decode_f6e2m3",
        "zed_decode_f6e3m2",
        "zed_decode_f4e2m1",
        "zed_decode_e8m0",
        "zed_unpack_i1",
        "zed_unpack_i2",
        "zed_unpack_i4",
        "zed_unpack_t1_58",
    ];
    let required_enc_syms = [
        "zed_encode_f16",
        "zed_encode_bf16",
        "zed_encode_tf32",
        "zed_encode_f8e4m3",
        "zed_encode_f8e4m3fn",
        "zed_encode_f8e4m3fnuz",
        "zed_encode_f8e5m2",
        "zed_encode_f8e5m2fnuz",
        "zed_encode_f6e2m3",
        "zed_encode_f6e3m2",
        "zed_encode_f4e2m1",
        "zed_encode_e8m0",
        "zed_pack_i1",
        "zed_pack_i2",
        "zed_pack_i4",
        "zed_pack_t1_58",
    ];
    for sym in required_dec_syms {
        assert!(cuda_dec.contains(sym), "CUDA decoders missing {sym}");
        assert!(glsl_dec.contains(sym), "GLSL decoders missing {sym}");
        assert!(metal_all.contains(sym), "Metal codecs missing {sym}");
    }
    for sym in required_enc_syms {
        assert!(cuda_enc.contains(sym), "CUDA encoders missing {sym}");
        assert!(glsl_enc.contains(sym), "GLSL encoders missing {sym}");
        assert!(metal_all.contains(sym), "Metal codecs missing {sym}");
    }

    let dir = temp_dir("shaders")?;

    // 1. Validate emitted Vulkan GLSL 450 -> SPIR-V binary with glslangValidator + spirv-val.
    if Path::new("/usr/bin/glslangValidator").is_file() {
        let comp_path = dir.join("codecs.comp");
        let spv_path = dir.join("codecs.spv");
        let shader = format!(
            "#version 450\n\
layout(local_size_x = 1) in;\n\
layout(std430, binding = 0) buffer Out {{ uint data[]; }};\n\
{glsl_dec}\n\
{glsl_enc}\n\
void main() {{\n\
  uint i = gl_GlobalInvocationID.x;\n\
  float acc = zed_decode_f16(i) + zed_decode_bf16(i) + zed_decode_tf32(i)\n\
    + zed_decode_f8e4m3(i) + zed_decode_f8e4m3fn(i) + zed_decode_f8e4m3fnuz(i)\n\
    + zed_decode_f8e5m2(i) + zed_decode_f8e5m2fnuz(i) + zed_decode_f6e2m3(i)\n\
    + zed_decode_f6e3m2(i) + zed_decode_f4e2m1(i) + zed_decode_e8m0(i);\n\
  uint enc = zed_encode_f16(acc, true) ^ zed_encode_bf16(acc, false) ^ zed_encode_tf32(acc, true)\n\
    ^ zed_encode_f8e4m3(acc, false) ^ zed_encode_f8e4m3fn(acc, true) ^ zed_encode_f8e4m3fnuz(acc, false)\n\
    ^ zed_encode_f8e5m2(acc, true) ^ zed_encode_f8e5m2fnuz(acc, true) ^ zed_encode_f6e2m3(acc, true)\n\
    ^ zed_encode_f6e3m2(acc, false) ^ zed_encode_f4e2m1(acc, true) ^ zed_encode_e8m0(acc, true);\n\
  int iu = zed_unpack_i1(i, 0u) + zed_unpack_i2(i, 1u) + zed_unpack_i4(i, 2u) + zed_unpack_t1_58(i, 3u);\n\
  uint ip = zed_pack_i1(iu, 0u) | zed_pack_i2(iu, 1u) | zed_pack_i4(iu, 2u) | zed_pack_t1_58(iu, 3u);\n\
  data[i] = enc ^ ip;\n\
}}\n"
        );
        fs::write(&comp_path, shader)?;
        let out = Command::new("/usr/bin/glslangValidator")
            .args(["-V", "-o"])
            .arg(&spv_path)
            .arg(&comp_path)
            .output()?;
        assert!(
            out.status.success(),
            "glslangValidator failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        if Path::new("/usr/bin/spirv-val").is_file() {
            let val = Command::new("/usr/bin/spirv-val").arg(&spv_path).output()?;
            assert!(
                val.status.success(),
                "spirv-val failed:\n{}",
                String::from_utf8_lossy(&val.stderr)
            );
        }
    }

    // 2. Compile & execute ACTUAL emitted CUDA C++ & Metal MSL codecs with host C++ compiler
    //    and check bit-exactness across all 256 FP8/E8M0, 64 FP6, 16 FP4, 65536 F16/BF16 patterns!
    if Path::new("/usr/bin/g++").is_file() {
        let cpp_path = dir.join("verify_cuda_metal.cpp");
        let bin_path = dir.join("verify_cuda_metal");
        let harness = format!(
            "#include <cstdint>\n#include <cstring>\n#include <cstdio>\n\
#define __device__\n#define __forceinline__ inline\n\
static inline float __uint_as_float(uint32_t u) {{ float f; std::memcpy(&f, &u, 4); return f; }}\n\
static inline uint32_t __float_as_uint(float f) {{ uint32_t u; std::memcpy(&u, &f, 4); return u; }}\n\
namespace cuda_ns {{\n{cuda_dec}\n{cuda_enc}\n}}\n\
namespace metal {{\n\
  template <typename T, typename U> static inline T as_type(U x) {{ T r; std::memcpy(&r, &x, sizeof(T)); return r; }}\n\
}}\n\
using uint = uint32_t;\n\
namespace metal_ns {{\n{metal_all}\n}}\n\
int main() {{\n\
  uint64_t h_cuda = 14695981039346656037ULL, h_metal = 14695981039346656037ULL;\n\
  auto mix = [](uint64_t& h, uint32_t v) {{ h ^= v; h *= 1099511628211ULL; }};\n\
  for (uint32_t r = 0; r < 256; ++r) {{\n\
    mix(h_cuda, __float_as_uint(cuda_ns::zed_decode_f8e4m3(r)));\n\
    mix(h_cuda, __float_as_uint(cuda_ns::zed_decode_f8e4m3fn(r)));\n\
    mix(h_cuda, __float_as_uint(cuda_ns::zed_decode_f8e4m3fnuz(r)));\n\
    mix(h_cuda, __float_as_uint(cuda_ns::zed_decode_f8e5m2(r)));\n\
    mix(h_cuda, __float_as_uint(cuda_ns::zed_decode_f8e5m2fnuz(r)));\n\
    mix(h_cuda, __float_as_uint(cuda_ns::zed_decode_e8m0(r)));\n\
    mix(h_metal, __float_as_uint(metal_ns::zed_decode_f8e4m3(r)));\n\
    mix(h_metal, __float_as_uint(metal_ns::zed_decode_f8e4m3fn(r)));\n\
    mix(h_metal, __float_as_uint(metal_ns::zed_decode_f8e4m3fnuz(r)));\n\
    mix(h_metal, __float_as_uint(metal_ns::zed_decode_f8e5m2(r)));\n\
    mix(h_metal, __float_as_uint(metal_ns::zed_decode_f8e5m2fnuz(r)));\n\
    mix(h_metal, __float_as_uint(metal_ns::zed_decode_e8m0(r)));\n\
    if (cuda_ns::zed_encode_f8e4m3fnuz(cuda_ns::zed_decode_f8e4m3fnuz(r), false) != r) return 10;\n\
    if (metal_ns::zed_encode_f8e4m3fnuz(metal_ns::zed_decode_f8e4m3fnuz(r), false) != r) return 11;\n\
    if (cuda_ns::zed_encode_e8m0(cuda_ns::zed_decode_e8m0(r), false) != r) return 12;\n\
  }}\n\
  for (uint32_t r = 0; r < 64; ++r) {{\n\
    if (cuda_ns::zed_encode_f6e2m3(cuda_ns::zed_decode_f6e2m3(r), false) != r) return 20;\n\
    if (cuda_ns::zed_encode_f6e3m2(cuda_ns::zed_decode_f6e3m2(r), true) != r) return 21;\n\
    if (metal_ns::zed_encode_f6e2m3(metal_ns::zed_decode_f6e2m3(r), true) != r) return 22;\n\
  }}\n\
  for (uint32_t r = 0; r < 16; ++r) {{\n\
    if (cuda_ns::zed_encode_f4e2m1(cuda_ns::zed_decode_f4e2m1(r), false) != r) return 30;\n\
    if (metal_ns::zed_encode_f4e2m1(metal_ns::zed_decode_f4e2m1(r), true) != r) return 31;\n\
  }}\n\
  for (uint32_t r = 0; r < 65536; ++r) {{\n\
    float f = cuda_ns::zed_decode_f16(r);\n\
    uint32_t e = cuda_ns::zed_encode_f16(f, false);\n\
    uint32_t want = ((r & 0x7FFFu) > 0x7C00u) ? 0x7E00u : r;\n\
    if (e != want) return 40;\n\
    float b = metal_ns::zed_decode_bf16(r);\n\
    uint32_t eb = metal_ns::zed_encode_bf16(b, false);\n\
    uint32_t want_b = ((r & 0x7FFFu) > 0x7F80u) ? 0x7FC0u : r;\n\
    if (eb != want_b) return 41;\n\
  }}\n\
  if (cuda_ns::zed_encode_f16(100000.0f, true) != 0x7BFFu) return 50;\n\
  if (cuda_ns::zed_encode_f16(-100000.0f, true) != 0xFBFFu) return 51;\n\
  if (cuda_ns::zed_encode_bf16(1e38f * 10.0f, true) != 0x7F7Fu) return 52;\n\
  if (cuda_ns::zed_encode_f8e4m3fnuz(-0.0f, false) != 0u) return 53;\n\
  if (cuda_ns::zed_encode_f8e4m3fnuz(248.0f, false) != 0x80u) return 54;\n\
  if (cuda_ns::zed_encode_f8e4m3fnuz(248.0f, true) != 0x7Fu) return 55;\n\
  if (cuda_ns::zed_unpack_i4(cuda_ns::zed_pack_i4(-8, 3u), 3u) != -8) return 60;\n\
  if (metal_ns::zed_unpack_t1_58(metal_ns::zed_pack_t1_58(-1, 5u), 5u) != -1) return 61;\n\
  if (h_cuda != h_metal) return 70;\n\
  std::printf(\"%llx\\n\", (unsigned long long)h_cuda);\n\
  return 0;\n\
}}\n"
        );
        fs::write(&cpp_path, harness)?;
        let cc = Command::new("/usr/bin/g++")
            .args(["-std=c++17", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
            .arg(&bin_path)
            .arg(&cpp_path)
            .output()?;
        assert!(
            cc.status.success(),
            "g++ compile of emitted CUDA/Metal codecs failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = Command::new(&bin_path).output()?;
        assert!(
            run.status.success(),
            "emitted CUDA/Metal codec harness exited with {}",
            run.status
        );
        // Compare FNV-1a digest of emitted C++/CUDA/Metal decode outputs against Rust zed_num oracle!
        let mut h_rust: u64 = 14_695_981_039_346_656_037;
        let mut mix = |v: u32| {
            h_rust ^= u64::from(v);
            h_rust = h_rust.wrapping_mul(1_099_511_628_211);
        };
        for r in 0u32..256 {
            for fmt in [
                FloatFormat::F8E4M3,
                FloatFormat::F8E4M3Fn,
                FloatFormat::F8E4M3Fnuz,
                FloatFormat::F8E5M2,
                FloatFormat::F8E5M2Fnuz,
                FloatFormat::E8M0,
            ] {
                let d = fmt.decode_bits_to_f64(u128::from(r));
                let bits = if d.is_nan() {
                    0x7fc0_0000
                } else {
                    (d as f32).to_bits()
                };
                mix(bits);
            }
        }
        let got_hex = String::from_utf8_lossy(&run.stdout).trim().to_owned();
        assert_eq!(
            got_hex,
            format!("{h_rust:x}"),
            "C++ emitted CUDA/Metal digest mismatch vs Rust zed_num oracle"
        );
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
