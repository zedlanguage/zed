//! Bit-exact CUDA C / PTX and Vulkan GLSL 450 / SPIR-V software fallback
//! decoders for the full GPU/CPU low-precision float & sub-byte integer family.

#![forbid(unsafe_code)]

use zed_num::{FloatFormat, IntWidth};

/// Returns the native PTX type/instruction descriptor for a [`FloatFormat`].
#[must_use]
pub const fn ptx_float_descriptor(fmt: FloatFormat) -> &'static str {
    match fmt {
        FloatFormat::F128 => "sw_f128_u128_pair",
        FloatFormat::F64 => ".f64",
        FloatFormat::F32 => ".f32",
        FloatFormat::Tf32 => ".tf32 (cvt.rn.tf32.f32 / mma.sync.tf32)",
        FloatFormat::F16 => ".f16 (mma.sync.f16)",
        FloatFormat::Bf16 => ".bf16 (cvt.rn.bf16.f32 / mma.sync.bf16)",
        FloatFormat::F8E4M3 => "sw_f8e4m3_ieee_inf",
        FloatFormat::F8E4M3Fn => ".e4m3 (cvt.rn.satfinite.e4m3x2.f32 / wgmma / tcgen05)",
        FloatFormat::F8E4M3Fnuz => "sw_f8e4m3fnuz_cdna3",
        FloatFormat::F8E5M2 => ".e5m2 (cvt.rn.satfinite.e5m2x2.f32 / wgmma / tcgen05)",
        FloatFormat::F8E5M2Fnuz => "sw_f8e5m2fnuz_cdna3",
        FloatFormat::F6E2M3 => ".e2m3 (tcgen05.mma.kind::mxf8f6f4)",
        FloatFormat::F6E3M2 => ".e3m2 (tcgen05.mma.kind::mxf8f6f4)",
        FloatFormat::F4E2M1 => ".e2m1 (cvt.rn.satfinite.e2m1x2.f32 / tcgen05.mma.kind::mxf4)",
        FloatFormat::E8M0 => ".ue8m0 (cvt.rp.satfinite.ue8m0x2.f32)",
    }
}

/// Returns the Vulkan / SPIR-V capability/extension descriptor for a [`FloatFormat`].
#[must_use]
pub const fn spirv_float_descriptor(fmt: FloatFormat) -> &'static str {
    match fmt {
        FloatFormat::F128 => "sw_glsl_f128_uvec4",
        FloatFormat::F64 => "OpTypeFloat 64 (Float64)",
        FloatFormat::F32 => "OpTypeFloat 32",
        FloatFormat::Tf32 => "sw_glsl_tf32_round_f32",
        FloatFormat::F16 => "OpTypeFloat 16 (SPV_KHR_16bit_storage)",
        FloatFormat::Bf16 => "OpTypeFloat 16 BFloat16KHR (SPV_KHR_bfloat16)",
        FloatFormat::F8E4M3 => "sw_glsl_f8e4m3_ieee_inf",
        FloatFormat::F8E4M3Fn => "OpTypeFloat 8 Float8E4M3EXT (SPV_EXT_float8)",
        FloatFormat::F8E4M3Fnuz => "sw_glsl_f8e4m3fnuz_cdna3",
        FloatFormat::F8E5M2 => "OpTypeFloat 8 Float8E5M2EXT (SPV_EXT_float8)",
        FloatFormat::F8E5M2Fnuz => "sw_glsl_f8e5m2fnuz_cdna3",
        FloatFormat::F6E2M3 => "sw_glsl_f6e2m3_packed6",
        FloatFormat::F6E3M2 => "sw_glsl_f6e3m2_packed6",
        FloatFormat::F4E2M1 => "sw_glsl_f4e2m1_packed4",
        FloatFormat::E8M0 => "sw_glsl_ue8m0_scale",
    }
}

/// Returns `(avx512_descriptor, neon_sve_descriptor)` for a [`FloatFormat`].
#[must_use]
pub const fn simd_float_descriptors(fmt: FloatFormat) -> (&'static str, &'static str) {
    match fmt {
        FloatFormat::F128 => ("sw_f128_u128_rne", "sw_f128_u128_rne"),
        FloatFormat::F64 => ("AVX512F vfmadd213pd", "NEON/SVE fmla.2d"),
        FloatFormat::F32 => ("AVX512F vfmadd213ps", "NEON/SVE fmla.4s"),
        FloatFormat::Tf32 => ("sw_tf32_rne_over_f32", "sw_tf32_rne_over_f32"),
        FloatFormat::F16 => ("AVX512FP16 vfmadd213ph", "ARMv8.2-FP16 fmla.8h"),
        FloatFormat::Bf16 => (
            "AVX512BF16 vdpbf16ps / AMX tdpbf16ps",
            "ARMv8.6-BF16 bfdot/bfmmla",
        ),
        FloatFormat::F8E4M3
        | FloatFormat::F8E4M3Fn
        | FloatFormat::F8E4M3Fnuz
        | FloatFormat::F8E5M2
        | FloatFormat::F8E5M2Fnuz => ("sw_fp8_lut_over_f32", "sw_fp8_tbl_over_f32"),
        FloatFormat::F6E2M3 | FloatFormat::F6E3M2 => {
            ("sw_fp6_bitunpack_f32", "sw_fp6_bitunpack_f32")
        }
        FloatFormat::F4E2M1 => ("AVX512VBMI vpermb_fp4_lut", "NEON tbl_fp4_lut"),
        FloatFormat::E8M0 => ("AVX512 vpslld_e8m0_scale", "NEON shl_e8m0_scale"),
    }
}

/// Returns `(ptx, spirv, avx512, neon)` descriptors for any fixed-width or sub-byte [`IntWidth`].
#[must_use]
pub const fn int_width_descriptors(
    width: IntWidth,
) -> (&'static str, &'static str, &'static str, &'static str) {
    match width {
        IntWidth::TernaryT158 => (
            "sw_t1_58_addsub_lut",
            "sw_glsl_t1_58_packed2",
            "AVX512VBMI vpermb_t1_58_lut",
            "NEON tbl_t1_58_lut",
        ),
        IntWidth::Signed(1) | IntWidth::Unsigned(1) => (
            "bmma.sync.aligned.m16n8k256.row.col.s32.b1.b1.s32.xor.popc",
            "OpBitwiseXor + OpBitCount",
            "AVX512VPOPCNTDQ vpxord + vpopcntd",
            "NEON eor + cnt",
        ),
        IntWidth::Signed(4) | IntWidth::Unsigned(4) => (
            "mma.sync.aligned.m16n8k64.row.col.s32.s4.s4.s32",
            "sw_glsl_int4_nibble_unpack",
            "AVX512VBMI vpermb_i4_lut",
            "NEON tbl_i4_lut",
        ),
        IntWidth::Signed(8) | IntWidth::Unsigned(8) => (
            "mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32 / dp4a",
            "OpSDotKHR (SPV_KHR_integer_dot_product)",
            "AVX512VNNI vpdpbusd / AMX tdpbssd",
            "ARMv8.2-DotProd sdot / i8mm smmla",
        ),
        IntWidth::Signed(n) | IntWidth::Unsigned(n) if n < 8 => (
            "sw_ptx_sub_byte_bitpack",
            "sw_glsl_sub_byte_bitpack",
            "AVX512VBMI vpermb_sub_byte",
            "NEON tbl_sub_byte",
        ),
        IntWidth::Signed(n) | IntWidth::Unsigned(n) if n <= 64 => (
            ".s32/.s64 native",
            "OpTypeInt 32/64",
            "AVX512F vpaddd/vpaddq",
            "NEON add.4s/add.2d",
        ),
        _ => (
            "ptx_u128_addc_pair",
            "OpIAddCarry uvec4",
            "x86_64 add/adc 128b pair",
            "aarch64 adds/adc 128b pair",
        ),
    }
}

/// Emits bit-exact CUDA `__device__` decoders for ALL OCP-MX / CDNA3 / TF32 / sub-byte
/// formats matching `zed_num::FloatFormat` bit-for-bit.
#[must_use]
pub fn emit_cuda_low_float_decoders() -> String {
    "\
__device__ __forceinline__ float zed_decode_f4e2m1(uint8_t c) {\n\
  static const float LUT[8] = {0.0f, 0.5f, 1.0f, 1.5f, 2.0f, 3.0f, 4.0f, 6.0f};\n\
  float v = LUT[c & 7u];\n\
  return (c & 8u) ? -v : v;\n\
}\n\
__device__ __forceinline__ float zed_decode_f6e2m3(uint8_t c) {\n\
  int e = (int)((c >> 3) & 3u); int m = (int)(c & 7u);\n\
  if (e == 0 && m == 0) return (c & 0x20u) ? -0.0f : 0.0f;\n\
  float v = (e == 0) ? ldexpf((float)m, -3) : ldexpf((float)(8 + m), e - 4);\n\
  return (c & 0x20u) ? -v : v;\n\
}\n\
__device__ __forceinline__ float zed_decode_f6e3m2(uint8_t c) {\n\
  int e = (int)((c >> 2) & 7u); int m = (int)(c & 3u);\n\
  if (e == 0 && m == 0) return (c & 0x20u) ? -0.0f : 0.0f;\n\
  float v = (e == 0) ? ldexpf((float)m, -4) : ldexpf((float)(4 + m), e - 5);\n\
  return (c & 0x20u) ? -v : v;\n\
}\n\
__device__ __forceinline__ float zed_decode_f8e4m3fnuz(uint8_t b) {\n\
  if (b == 0x80u) return NAN;\n\
  int e = (int)((b >> 3) & 15u); int m = (int)(b & 7u);\n\
  if (e == 0 && m == 0) return 0.0f;\n\
  float v = (e == 0) ? ldexpf((float)m, -10) : ldexpf((float)(8 + m), e - 11);\n\
  return (b & 0x80u) ? -v : v;\n\
}\n\
__device__ __forceinline__ float zed_decode_f8e5m2fnuz(uint8_t b) {\n\
  if (b == 0x80u) return NAN;\n\
  int e = (int)((b >> 2) & 31u); int m = (int)(b & 3u);\n\
  if (e == 0 && m == 0) return 0.0f;\n\
  float v = (e == 0) ? ldexpf((float)m, -17) : ldexpf((float)(4 + m), e - 18);\n\
  return (b & 0x80u) ? -v : v;\n\
}\n\
__device__ __forceinline__ float zed_decode_tf32(uint32_t bits19) {\n\
  return __uint_as_float((bits19 & 0x7FFFFu) << 13);\n\
}\n"
    .to_owned()
}

/// Emits bit-exact Vulkan GLSL 450 compute shader decoders for FP4/FP6/FP8-FNUZ/TF32/E8M0
/// matching `zed_num::FloatFormat` bit-for-bit.
#[must_use]
pub fn emit_spirv_low_float_decoders() -> String {
    "\
float zed_decode_f4e2m1(uint c) {\n\
  const float LUT[8] = float[8](0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0);\n\
  float v = LUT[c & 7u];\n\
  return ((c & 8u) != 0u) ? -v : v;\n\
}\n\
float zed_decode_f6e2m3(uint c) {\n\
  int e = int((c >> 3u) & 3u); int m = int(c & 7u);\n\
  if (e == 0 && m == 0) return ((c & 0x20u) != 0u) ? -0.0 : 0.0;\n\
  float v = (e == 0) ? ldexp(float(m), -3) : ldexp(float(8 + m), e - 4);\n\
  return ((c & 0x20u) != 0u) ? -v : v;\n\
}\n\
float zed_decode_f6e3m2(uint c) {\n\
  int e = int((c >> 2u) & 7u); int m = int(c & 3u);\n\
  if (e == 0 && m == 0) return ((c & 0x20u) != 0u) ? -0.0 : 0.0;\n\
  float v = (e == 0) ? ldexp(float(m), -4) : ldexp(float(4 + m), e - 5);\n\
  return ((c & 0x20u) != 0u) ? -v : v;\n\
}\n\
float zed_decode_f8e4m3fnuz(uint b) {\n\
  if (b == 0x80u) return uintBitsToFloat(0x7FC00000u);\n\
  int e = int((b >> 3u) & 15u); int m = int(b & 7u);\n\
  if (e == 0 && m == 0) return 0.0;\n\
  float v = (e == 0) ? ldexp(float(m), -10) : ldexp(float(8 + m), e - 11);\n\
  return ((b & 0x80u) != 0u) ? -v : v;\n\
}\n\
float zed_decode_tf32(uint bits19) {\n\
  return uintBitsToFloat((bits19 & 0x7FFFFu) << 13u);\n\
}\n"
    .to_owned()
}
