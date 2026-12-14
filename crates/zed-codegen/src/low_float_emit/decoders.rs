//! Bit-exact CUDA C / PTX, Vulkan GLSL 450 / SPIR-V, and Metal MSL software
//! fallback decoders and sub-byte integer unpackers for the full GPU/CPU
//! low-precision float & sub-byte integer family.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_num::{FloatFormat, IntWidth};

/// Target GPU shading/kernel language dialect for software codec emission.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum ShaderLang {
    Cuda,
    Glsl450,
    MetalMsl,
}

impl ShaderLang {
    pub(super) const fn fn_qual(self) -> &'static str {
        match self {
            Self::Cuda => "__device__ __forceinline__ ",
            Self::Glsl450 => "",
            Self::MetalMsl => "static inline ",
        }
    }

    pub(super) const fn u32_ty(self) -> &'static str {
        match self {
            Self::Cuda => "uint32_t",
            Self::Glsl450 | Self::MetalMsl => "uint",
        }
    }

    pub(super) const fn u2f(self) -> &'static str {
        match self {
            Self::Cuda => "__uint_as_float",
            Self::Glsl450 => "uintBitsToFloat",
            Self::MetalMsl => "metal::as_type<float>",
        }
    }

    pub(super) const fn f2u(self) -> &'static str {
        match self {
            Self::Cuda => "__float_as_uint",
            Self::Glsl450 => "floatBitsToUint",
            Self::MetalMsl => "metal::as_type<uint>",
        }
    }
}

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

fn push_wide_float_decoders(out: &mut String, lang: ShaderLang) {
    let (q, u, u2f) = (lang.fn_qual(), lang.u32_ty(), lang.u2f());
    let _ = writeln!(
        out,
        "{q}float zed_decode_ieee_core({u} sign, {u} e, {u} m, int bias, {u} m_bits) {{\n\
  {u} s = sign << 31u;\n\
  if (e == 0u) {{\n\
    if (m == 0u) return {u2f}(s);\n\
    int exp = 1 - bias;\n\
    {u} lead = 1u << m_bits;\n\
    while ((m & lead) == 0u) {{ m <<= 1u; exp -= 1; }}\n\
    m &= lead - 1u;\n\
    return {u2f}(s | ({u}(exp + 127) << 23u) | (m << (23u - m_bits)));\n\
  }}\n\
  {u} f32_e = {u}(int(e) - bias + 127);\n\
  return {u2f}(s | (f32_e << 23u) | (m << (23u - m_bits)));\n\
}}\n\
{q}float zed_decode_f16({u} raw) {{\n\
  {u} b = raw & 0xFFFFu; {u} s = b >> 15u; {u} e = (b >> 10u) & 0x1Fu; {u} m = b & 0x3FFu;\n\
  if (e == 31u) return {u2f}((m != 0u) ? 0x7FC00000u : ((s << 31u) | 0x7F800000u));\n\
  return zed_decode_ieee_core(s, e, m, 15, 10u);\n\
}}\n\
{q}float zed_decode_bf16({u} raw) {{\n\
  {u} b = raw & 0xFFFFu;\n\
  if ((b & 0x7FFFu) > 0x7F80u) return {u2f}(0x7FC00000u);\n\
  return {u2f}(b << 16u);\n\
}}\n\
{q}float zed_decode_tf32({u} bits19) {{\n\
  {u} b = bits19 & 0x7FFFFu;\n\
  if ((b & 0x3FFFFu) > 0x3FC00u) return {u2f}(0x7FC00000u);\n\
  return {u2f}(b << 13u);\n\
}}"
    );
}

fn push_narrow_float_decoders(out: &mut String, lang: ShaderLang) {
    let (q, u, u2f) = (lang.fn_qual(), lang.u32_ty(), lang.u2f());
    let _ = writeln!(
        out,
        "{q}float zed_decode_f8e4m3({u} raw) {{\n\
  {u} b = raw & 0xFFu; {u} s = b >> 7u; {u} e = (b >> 3u) & 0xFu; {u} m = b & 7u;\n\
  if (e == 15u) return {u2f}((m != 0u) ? 0x7FC00000u : ((s << 31u) | 0x7F800000u));\n\
  return zed_decode_ieee_core(s, e, m, 7, 3u);\n\
}}\n\
{q}float zed_decode_f8e4m3fn({u} raw) {{\n\
  {u} b = raw & 0xFFu; {u} s = b >> 7u; {u} e = (b >> 3u) & 0xFu; {u} m = b & 7u;\n\
  if (e == 15u && m == 7u) return {u2f}(0x7FC00000u);\n\
  return zed_decode_ieee_core(s, e, m, 7, 3u);\n\
}}\n\
{q}float zed_decode_f8e4m3fnuz({u} raw) {{\n\
  {u} b = raw & 0xFFu;\n\
  if (b == 0x80u) return {u2f}(0x7FC00000u);\n\
  if (b == 0u) return {u2f}(0u);\n\
  return zed_decode_ieee_core(b >> 7u, (b >> 3u) & 0xFu, b & 7u, 8, 3u);\n\
}}\n\
{q}float zed_decode_f8e5m2({u} raw) {{\n\
  {u} b = raw & 0xFFu; {u} s = b >> 7u; {u} e = (b >> 2u) & 0x1Fu; {u} m = b & 3u;\n\
  if (e == 31u) return {u2f}((m != 0u) ? 0x7FC00000u : ((s << 31u) | 0x7F800000u));\n\
  return zed_decode_ieee_core(s, e, m, 15, 2u);\n\
}}\n\
{q}float zed_decode_f8e5m2fnuz({u} raw) {{\n\
  {u} b = raw & 0xFFu;\n\
  if (b == 0x80u) return {u2f}(0x7FC00000u);\n\
  if (b == 0u) return {u2f}(0u);\n\
  return zed_decode_ieee_core(b >> 7u, (b >> 2u) & 0x1Fu, b & 3u, 16, 2u);\n\
}}\n\
{q}float zed_decode_f6e2m3({u} raw) {{\n\
  {u} b = raw & 0x3Fu;\n\
  return zed_decode_ieee_core(b >> 5u, (b >> 3u) & 3u, b & 7u, 1, 3u);\n\
}}\n\
{q}float zed_decode_f6e3m2({u} raw) {{\n\
  {u} b = raw & 0x3Fu;\n\
  return zed_decode_ieee_core(b >> 5u, (b >> 2u) & 7u, b & 3u, 3, 2u);\n\
}}\n\
{q}float zed_decode_f4e2m1({u} raw) {{\n\
  {u} b = raw & 0xFu;\n\
  return zed_decode_ieee_core(b >> 3u, (b >> 1u) & 3u, b & 1u, 1, 1u);\n\
}}\n\
{q}float zed_decode_e8m0({u} raw) {{\n\
  {u} b = raw & 0xFFu;\n\
  if (b == 0xFFu) return {u2f}(0x7FC00000u);\n\
  if (b == 0u) return {u2f}(0x00400000u);\n\
  return {u2f}(b << 23u);\n\
}}"
    );
}

fn push_int_unpackers(out: &mut String, lang: ShaderLang) {
    let q = lang.fn_qual();
    let u = lang.u32_ty();
    let _ = writeln!(
        out,
        "{q}int zed_unpack_i1({u} word, {u} lane) {{\n\
  return (((word >> (lane & 31u)) & 1u) != 0u) ? 1 : -1;\n\
}}\n\
{q}int zed_unpack_i2({u} word, {u} lane) {{\n\
  {u} r = (word >> ((lane & 15u) * 2u)) & 3u;\n\
  return (r >= 2u) ? (int(r) - 4) : int(r);\n\
}}\n\
{q}int zed_unpack_i4({u} word, {u} lane) {{\n\
  {u} r = (word >> ((lane & 7u) * 4u)) & 0xFu;\n\
  return (r >= 8u) ? (int(r) - 16) : int(r);\n\
}}\n\
{q}int zed_unpack_u1({u} word, {u} lane) {{\n\
  return int((word >> (lane & 31u)) & 1u);\n\
}}\n\
{q}int zed_unpack_u2({u} word, {u} lane) {{\n\
  return int((word >> ((lane & 15u) * 2u)) & 3u);\n\
}}\n\
{q}int zed_unpack_u4({u} word, {u} lane) {{\n\
  return int((word >> ((lane & 7u) * 4u)) & 0xFu);\n\
}}\n\
{q}int zed_unpack_t1_58({u} word, {u} lane) {{\n\
  {u} r = (word >> ((lane & 15u) * 2u)) & 3u;\n\
  return (r == 1u) ? 1 : ((r == 2u) ? -1 : 0);\n\
}}"
    );
}

pub(super) fn emit_low_float_decoders_for(lang: ShaderLang) -> String {
    let mut out = String::with_capacity(2800);
    push_wide_float_decoders(&mut out, lang);
    push_narrow_float_decoders(&mut out, lang);
    push_int_unpackers(&mut out, lang);
    out
}

/// Emits bit-exact CUDA `__device__ __forceinline__` decoders for all 12 emulated
/// float formats (`f16`, `bf16`, `tf32`, `f8e4m3*`, `f8e5m2*`, `f6*`, `f4e2m1`,
/// `e8m0`) plus packed sub-byte integer unpackers (`i1`, `i2`, `i4`, `t1_58`).
#[must_use]
pub fn emit_cuda_low_float_decoders() -> String {
    emit_low_float_decoders_for(ShaderLang::Cuda)
}

/// Emits bit-exact Vulkan GLSL 450 compute shader decoders for all 12 emulated
/// float formats (`f16`, `bf16`, `tf32`, `f8e4m3*`, `f8e5m2*`, `f6*`, `f4e2m1`,
/// `e8m0`) plus packed sub-byte integer unpackers (`i1`, `i2`, `i4`, `t1_58`).
#[must_use]
pub fn emit_spirv_low_float_decoders() -> String {
    emit_low_float_decoders_for(ShaderLang::Glsl450)
}

const fn decode_ieee_core(sign: u32, e: u32, mut m: u32, bias: i32, m_bits: u32) -> u32 {
    let s = sign << 31;
    if e == 0 {
        if m == 0 {
            return s;
        }
        let mut exp = 1 - bias;
        let lead = 1u32 << m_bits;
        while (m & lead) == 0 {
            m <<= 1;
            exp -= 1;
        }
        m &= lead - 1;
        return s | (((exp + 127) as u32) << 23) | (m << (23 - m_bits));
    }
    let f32_e = ((e as i32) - bias + 127) as u32;
    s | (f32_e << 23) | (m << (23 - m_bits))
}

const fn decode_ieee_with_inf(s: u32, e: u32, m: u32, inf_e: u32, bias: i32, m_bits: u32) -> u32 {
    if e == inf_e {
        if m != 0 {
            0x7fc0_0000
        } else {
            (s << 31) | 0x7f80_0000
        }
    } else {
        decode_ieee_core(s, e, m, bias, m_bits)
    }
}

/// Pure-integer Rust mirror of the emitted GPU shader decoders, returning canonical
/// IEEE 754 `f32` bits for all 12 emulated float formats (`None` for `F32`/`F64`/`F128`).
#[must_use]
pub const fn eval_gpu_sw_decode_f32_bits(fmt: FloatFormat, raw: u32) -> Option<u32> {
    const QNAN: u32 = 0x7fc0_0000;
    let bits = match fmt {
        FloatFormat::F16 => {
            decode_ieee_with_inf((raw >> 15) & 1, (raw >> 10) & 0x1f, raw & 0x3ff, 31, 15, 10)
        }
        FloatFormat::Bf16 => {
            let b = raw & 0xffff;
            if (b & 0x7fff) > 0x7f80 { QNAN } else { b << 16 }
        }
        FloatFormat::Tf32 => {
            let b = raw & 0x7_ffff;
            if (b & 0x3_ffff) > 0x3_fc00 {
                QNAN
            } else {
                b << 13
            }
        }
        FloatFormat::F8E4M3 => {
            decode_ieee_with_inf((raw >> 7) & 1, (raw >> 3) & 0xf, raw & 7, 15, 7, 3)
        }
        FloatFormat::F8E4M3Fn => {
            let (s, e, m) = ((raw >> 7) & 1, (raw >> 3) & 0xf, raw & 7);
            if e == 15 && m == 7 {
                QNAN
            } else {
                decode_ieee_core(s, e, m, 7, 3)
            }
        }
        FloatFormat::F8E4M3Fnuz => match raw & 0xff {
            0x80 => QNAN,
            0 => 0,
            b => decode_ieee_core(b >> 7, (b >> 3) & 0xf, b & 7, 8, 3),
        },
        FloatFormat::F8E5M2 => {
            decode_ieee_with_inf((raw >> 7) & 1, (raw >> 2) & 0x1f, raw & 3, 31, 15, 2)
        }
        FloatFormat::F8E5M2Fnuz => match raw & 0xff {
            0x80 => QNAN,
            0 => 0,
            b => decode_ieee_core(b >> 7, (b >> 2) & 0x1f, b & 3, 16, 2),
        },
        FloatFormat::F6E2M3 => {
            let b = raw & 0x3f;
            decode_ieee_core(b >> 5, (b >> 3) & 3, b & 7, 1, 3)
        }
        FloatFormat::F6E3M2 => {
            let b = raw & 0x3f;
            decode_ieee_core(b >> 5, (b >> 2) & 7, b & 3, 3, 2)
        }
        FloatFormat::F4E2M1 => {
            let b = raw & 0x0f;
            decode_ieee_core(b >> 3, (b >> 1) & 3, b & 1, 1, 1)
        }
        FloatFormat::E8M0 => match raw & 0xff {
            0xff => QNAN,
            0 => 0x0040_0000,
            b => b << 23,
        },
        FloatFormat::F32 | FloatFormat::F64 | FloatFormat::F128 => return None,
    };
    Some(bits)
}

/// Pure-integer Rust mirror of the emitted GPU sub-byte integer unpackers
/// (`i1` bipolar, `i2`, `i4`, `t1_58`).
#[must_use]
pub const fn eval_gpu_sw_unpack_sub_byte(width: IntWidth, word: u32, lane: u32) -> Option<i32> {
    match width {
        IntWidth::Signed(1) => Some(if ((word >> (lane & 31)) & 1) != 0 {
            1
        } else {
            -1
        }),
        IntWidth::Signed(2) => {
            let r = (word >> ((lane & 15) * 2)) & 3;
            Some(if r >= 2 { (r as i32) - 4 } else { r as i32 })
        }
        IntWidth::Signed(4) => {
            let r = (word >> ((lane & 7) * 4)) & 0xf;
            Some(if r >= 8 { (r as i32) - 16 } else { r as i32 })
        }
        IntWidth::Unsigned(1) => Some(((word >> (lane & 31)) & 1) as i32),
        IntWidth::Unsigned(2) => Some(((word >> ((lane & 15) * 2)) & 3) as i32),
        IntWidth::Unsigned(4) => Some(((word >> ((lane & 7) * 4)) & 0xf) as i32),
        IntWidth::TernaryT158 => {
            let r = (word >> ((lane & 15) * 2)) & 3;
            Some(match r {
                1 => 1,
                2 => -1,
                _ => 0,
            })
        }
        _ => None,
    }
}
