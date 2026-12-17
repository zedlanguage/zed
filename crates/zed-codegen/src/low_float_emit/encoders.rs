//! Bit-exact CUDA C / PTX, Vulkan GLSL 450 / SPIR-V, and Metal MSL software
//! fallback encoders and sub-byte integer packers matching `zed_num::FloatFormat`
//! single-step RNE / saturating / FN / FNUZ / OCP-MX semantics bit-for-bit.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_num::{FloatFormat, IntWidth};

use super::decoders::{ShaderLang, emit_low_float_decoders_for};

fn push_encode_ieee_core(out: &mut String, lang: ShaderLang) {
    let q = lang.fn_qual();
    let u = lang.u32_ty();
    let _ = writeln!(
        out,
        "{q}{u} zed_encode_ieee_core({u} raw, {u} m_bits, int bias, {u} sign_shift, \
         {u} max_e, {u} max_m, {u} pos_inf, {u} canon_nan, {u} flags) {{\n\
  {u} sign = raw >> 31u; {u} sign_bit = sign << sign_shift; {u} abs_u = raw & 0x7FFFFFFFu;\n\
  bool has_inf = (flags & 1u) != 0u; bool has_nan = (flags & 2u) != 0u;\n\
  bool has_sz = (flags & 4u) != 0u; bool sat = (flags & 8u) != 0u;\n\
  {u} zero_out = has_sz ? sign_bit : 0u;\n\
  {u} max_fin = sign_bit | (max_e << m_bits) | max_m;\n\
  {u} ovf_out = (sat || (!has_inf && !has_nan)) ? max_fin : (has_inf ? (sign_bit | pos_inf) : canon_nan);\n\
  if (abs_u > 0x7F800000u) return has_nan ? canon_nan : 0u;\n\
  if (abs_u == 0x7F800000u) return ovf_out;\n\
  if (abs_u == 0u) return zero_out;\n\
  {u} f32_exp = abs_u >> 23u; {u} f32_frac = abs_u & 0x007FFFFFu;\n\
  if (f32_exp == 0u) return zero_out;\n\
  int unbiased = int(f32_exp) - 127; int emin = 1 - bias;\n\
  {u} sig24 = 0x00800000u | f32_frac;\n\
  {u} be = 0u; {u} mant = 0u;\n\
  if (unbiased >= emin) {{\n\
    {u} sh = 23u - m_bits; {u} qv = sig24 >> sh;\n\
    {u} rem = sig24 & ((1u << sh) - 1u); {u} half_bit = 1u << (sh - 1u);\n\
    if (rem > half_bit || (rem == half_bit && (qv & 1u) != 0u)) qv += 1u;\n\
    int be_i = unbiased + bias;\n\
    if (qv == (2u << m_bits)) {{ qv = 1u << m_bits; be_i += 1; }}\n\
    if (be_i > int(max_e)) return ovf_out;\n\
    be = {u}(be_i); mant = qv & ((1u << m_bits) - 1u);\n\
  }} else {{\n\
    int sh_i = int(23u - m_bits) + (emin - unbiased);\n\
    if (sh_i >= 25) return zero_out;\n\
    {u} sh = {u}(sh_i); {u} qv = sig24 >> sh;\n\
    {u} rem = sig24 & ((1u << sh) - 1u); {u} half_bit = 1u << (sh - 1u);\n\
    if (rem > half_bit || (rem == half_bit && (qv & 1u) != 0u)) qv += 1u;\n\
    if (qv == 0u) return zero_out;\n\
    if (qv == (1u << m_bits)) {{ be = 1u; mant = 0u; }} else {{ be = 0u; mant = qv; }}\n\
  }}\n\
  if (be > max_e || (be == max_e && mant > max_m)) return ovf_out;\n\
  return sign_bit | (be << m_bits) | mant;\n\
}}"
    );
}

fn push_float_encoders(out: &mut String, lang: ShaderLang) {
    let q = lang.fn_qual();
    let u = lang.u32_ty();
    let f2u = lang.f2u();
    let _ = writeln!(
        out,
        "{q}{u} zed_encode_f16(float x, bool sat) {{\n\
  return zed_encode_ieee_core({f2u}(x), 10u, 15, 15u, 30u, 0x3FFu, 0x7C00u, 0x7E00u, sat ? 15u : 7u);\n\
}}\n\
{q}{u} zed_encode_bf16(float x, bool sat) {{\n\
  {u} raw = {f2u}(x); {u} s = (raw >> 16u) & 0x8000u; {u} a = raw & 0x7FFFFFFFu;\n\
  if (a > 0x7F800000u) return 0x7FC0u;\n\
  if (a == 0x7F800000u) return s | (sat ? 0x7F7Fu : 0x7F80u);\n\
  {u} r = (a + 0x7FFFu + ((a >> 16u) & 1u)) >> 16u;\n\
  if (r >= 0x7F80u) return s | (sat ? 0x7F7Fu : 0x7F80u);\n\
  return s | r;\n\
}}\n\
{q}{u} zed_encode_tf32(float x, bool sat) {{\n\
  {u} raw = {f2u}(x); {u} s = (raw >> 13u) & 0x40000u; {u} a = raw & 0x7FFFFFFFu;\n\
  if (a > 0x7F800000u) return 0x3FE00u;\n\
  if (a == 0x7F800000u) return s | (sat ? 0x3FBFFu : 0x3FC00u);\n\
  {u} r = (a + 0x0FFFu + ((a >> 13u) & 1u)) >> 13u;\n\
  if (r >= 0x3FC00u) return s | (sat ? 0x3FBFFu : 0x3FC00u);\n\
  return s | r;\n\
}}\n\
{q}{u} zed_encode_f8e4m3(float x, bool sat) {{\n\
  return zed_encode_ieee_core({f2u}(x), 3u, 7, 7u, 14u, 7u, 0x78u, 0x7Cu, sat ? 15u : 7u);\n\
}}\n\
{q}{u} zed_encode_f8e4m3fn(float x, bool sat) {{\n\
  return zed_encode_ieee_core({f2u}(x), 3u, 7, 7u, 15u, 6u, 0u, 0x7Fu, sat ? 14u : 6u);\n\
}}\n\
{q}{u} zed_encode_f8e4m3fnuz(float x, bool sat) {{\n\
  return zed_encode_ieee_core({f2u}(x), 3u, 8, 7u, 15u, 7u, 0u, 0x80u, sat ? 10u : 2u);\n\
}}\n\
{q}{u} zed_encode_f8e5m2(float x, bool sat) {{\n\
  return zed_encode_ieee_core({f2u}(x), 2u, 15, 7u, 30u, 3u, 0x7Cu, 0x7Eu, sat ? 15u : 7u);\n\
}}\n\
{q}{u} zed_encode_f8e5m2fnuz(float x, bool sat) {{\n\
  return zed_encode_ieee_core({f2u}(x), 2u, 16, 7u, 31u, 3u, 0u, 0x80u, sat ? 10u : 2u);\n\
}}\n\
{q}{u} zed_encode_f6e2m3(float x, bool sat) {{\n\
  return zed_encode_ieee_core({f2u}(x), 3u, 1, 5u, 3u, 7u, 0u, 0u, sat ? 12u : 4u);\n\
}}\n\
{q}{u} zed_encode_f6e3m2(float x, bool sat) {{\n\
  return zed_encode_ieee_core({f2u}(x), 2u, 3, 5u, 7u, 3u, 0u, 0u, sat ? 12u : 4u);\n\
}}\n\
{q}{u} zed_encode_f4e2m1(float x, bool sat) {{\n\
  return zed_encode_ieee_core({f2u}(x), 1u, 1, 3u, 3u, 1u, 0u, 0u, sat ? 12u : 4u);\n\
}}\n\
{q}{u} zed_encode_e8m0(float x, bool sat) {{\n\
  {u} raw = {f2u}(x); {u} a = raw & 0x7FFFFFFFu;\n\
  if (a == 0u) return sat ? 0u : 0xFFu;\n\
  if (a > 0x7F800000u || (raw >> 31u) != 0u) return 0xFFu;\n\
  if (a == 0x7F800000u) return sat ? 0xFEu : 0xFFu;\n\
  {u} e = a >> 23u; {u} f = a & 0x007FFFFFu;\n\
  if (e == 0u) return (f > 0x00600000u) ? 1u : 0u;\n\
  if (f > 0x00400000u || (f == 0x00400000u && (e & 1u) != 0u)) e += 1u;\n\
  if (e > 254u) return sat ? 0xFEu : 0xFFu;\n\
  return e;\n\
}}"
    );
}

fn push_int_packers(out: &mut String, lang: ShaderLang) {
    let q = lang.fn_qual();
    let u = lang.u32_ty();
    let _ = writeln!(
        out,
        "{q}{u} zed_pack_i1(int v, {u} lane) {{\n\
  return ((v > 0) ? 1u : 0u) << (lane & 31u);\n\
}}\n\
{q}{u} zed_pack_i2(int v, {u} lane) {{\n\
  int c = (v < -2) ? -2 : ((v > 1) ? 1 : v);\n\
  return ({u}(c + 4) & 3u) << ((lane & 15u) * 2u);\n\
}}\n\
{q}{u} zed_pack_i4(int v, {u} lane) {{\n\
  int c = (v < -8) ? -8 : ((v > 7) ? 7 : v);\n\
  return ({u}(c + 16) & 0xFu) << ((lane & 7u) * 4u);\n\
}}\n\
{q}{u} zed_pack_u1(int v, {u} lane) {{\n\
  return ((v > 0) ? 1u : 0u) << (lane & 31u);\n\
}}\n\
{q}{u} zed_pack_u2(int v, {u} lane) {{\n\
  int c = (v < 0) ? 0 : ((v > 3) ? 3 : v);\n\
  return ({u}(c) & 3u) << ((lane & 15u) * 2u);\n\
}}\n\
{q}{u} zed_pack_u4(int v, {u} lane) {{\n\
  int c = (v < 0) ? 0 : ((v > 15) ? 15 : v);\n\
  return ({u}(c) & 0xFu) << ((lane & 7u) * 4u);\n\
}}\n\
{q}{u} zed_pack_t1_58(int v, {u} lane) {{\n\
  {u} code = (v > 0) ? 1u : ((v < 0) ? 2u : 0u);\n\
  return code << ((lane & 15u) * 2u);\n\
}}"
    );
}

pub(super) fn emit_low_float_encoders_for(lang: ShaderLang) -> String {
    let mut out = String::with_capacity(4200);
    push_encode_ieee_core(&mut out, lang);
    push_float_encoders(&mut out, lang);
    push_int_packers(&mut out, lang);
    out
}

/// Emits bit-exact CUDA `__device__ __forceinline__` encoders for all 12 emulated
/// float formats (`f16`, `bf16`, `tf32`, `f8e4m3*`, `f8e5m2*`, `f6*`, `f4e2m1`,
/// `e8m0`) plus packed sub-byte integer packers (`i1`, `i2`, `i4`, `t1_58`).
#[must_use]
pub fn emit_cuda_low_float_encoders() -> String {
    emit_low_float_encoders_for(ShaderLang::Cuda)
}

/// Emits bit-exact Vulkan GLSL 450 compute shader encoders for all 12 emulated
/// float formats (`f16`, `bf16`, `tf32`, `f8e4m3*`, `f8e5m2*`, `f6*`, `f4e2m1`,
/// `e8m0`) plus packed sub-byte integer packers (`i1`, `i2`, `i4`, `t1_58`).
#[must_use]
pub fn emit_spirv_low_float_encoders() -> String {
    emit_low_float_encoders_for(ShaderLang::Glsl450)
}

/// Emits the complete Apple Metal Shading Language (MSL) `static inline` decoder
/// and encoder suite for all 12 emulated float formats plus packed sub-byte
/// integer codecs (`i1`, `i2`, `i4`, `t1_58`).
#[must_use]
pub fn emit_metal_low_float_codecs() -> String {
    let mut out = emit_low_float_decoders_for(ShaderLang::MetalMsl);
    out.push_str(&emit_low_float_encoders_for(ShaderLang::MetalMsl));
    out
}

#[derive(Clone, Copy)]
struct CoreEncodeSpec {
    m_bits: u32,
    bias: i32,
    sign_shift: u32,
    max_e: u32,
    max_m: u32,
    pos_inf: u32,
    canon_nan: u32,
    flags: u32,
}

const fn encode_ieee_core(raw: u32, s: CoreEncodeSpec, sat: bool) -> u32 {
    let sign = raw >> 31;
    let sign_bit = sign << s.sign_shift;
    let abs_u = raw & 0x7fff_ffff;
    let has_inf = (s.flags & 1) != 0;
    let has_nan = (s.flags & 2) != 0;
    let has_sz = (s.flags & 4) != 0;
    let zero_out = if has_sz { sign_bit } else { 0 };
    let max_fin = sign_bit | (s.max_e << s.m_bits) | s.max_m;
    let ovf_out = if sat || (!has_inf && !has_nan) {
        max_fin
    } else if has_inf {
        sign_bit | s.pos_inf
    } else {
        s.canon_nan
    };
    if abs_u > 0x7f80_0000 {
        return if has_nan { s.canon_nan } else { 0 };
    }
    if abs_u == 0x7f80_0000 {
        return ovf_out;
    }
    if abs_u == 0 {
        return zero_out;
    }
    let f32_exp = abs_u >> 23;
    let f32_frac = abs_u & 0x007f_ffff;
    if f32_exp == 0 {
        return zero_out;
    }
    let unbiased = (f32_exp as i32) - 127;
    let emin = 1 - s.bias;
    let sig24 = 0x0080_0000 | f32_frac;
    let (be, mant) = if unbiased >= emin {
        let sh = 23 - s.m_bits;
        let mut qv = sig24 >> sh;
        let rem = sig24 & ((1u32 << sh) - 1);
        let half = 1u32 << (sh - 1);
        if rem > half || (rem == half && (qv & 1) != 0) {
            qv += 1;
        }
        let mut be_i = unbiased + s.bias;
        if qv == (2u32 << s.m_bits) {
            qv = 1u32 << s.m_bits;
            be_i += 1;
        }
        if be_i > (s.max_e as i32) {
            return ovf_out;
        }
        (be_i as u32, qv & ((1u32 << s.m_bits) - 1))
    } else {
        let sh_i = ((23 - s.m_bits) as i32) + (emin - unbiased);
        if sh_i >= 25 {
            return zero_out;
        }
        let sh = sh_i as u32;
        let mut qv = sig24 >> sh;
        let rem = sig24 & ((1u32 << sh) - 1);
        let half = 1u32 << (sh - 1);
        if rem > half || (rem == half && (qv & 1) != 0) {
            qv += 1;
        }
        if qv == 0 {
            return zero_out;
        }
        if qv == (1u32 << s.m_bits) {
            (1, 0)
        } else {
            (0, qv)
        }
    };
    if be > s.max_e || (be == s.max_e && mant > s.max_m) {
        return ovf_out;
    }
    sign_bit | (be << s.m_bits) | mant
}

const fn encode_bf16(raw: u32, sat: bool) -> u32 {
    let s = (raw >> 16) & 0x8000;
    let a = raw & 0x7fff_ffff;
    if a > 0x7f80_0000 {
        return 0x7fc0;
    }
    if a == 0x7f80_0000 {
        return s | if sat { 0x7f7f } else { 0x7f80 };
    }
    let r = (a + 0x7fff + ((a >> 16) & 1)) >> 16;
    if r >= 0x7f80 {
        s | if sat { 0x7f7f } else { 0x7f80 }
    } else {
        s | r
    }
}

const fn encode_tf32(raw: u32, sat: bool) -> u32 {
    let s = (raw >> 13) & 0x4_0000;
    let a = raw & 0x7fff_ffff;
    if a > 0x7f80_0000 {
        return 0x3_fe00;
    }
    if a == 0x7f80_0000 {
        return s | if sat { 0x3_fbff } else { 0x3_fc00 };
    }
    let r = (a + 0x0fff + ((a >> 13) & 1)) >> 13;
    if r >= 0x3_fc00 {
        s | if sat { 0x3_fbff } else { 0x3_fc00 }
    } else {
        s | r
    }
}

const fn encode_e8m0(raw: u32, sat: bool) -> u32 {
    let a = raw & 0x7fff_ffff;
    if a == 0 {
        return if sat { 0 } else { 0xff };
    }
    if a > 0x7f80_0000 || (raw >> 31) != 0 {
        return 0xff;
    }
    if a == 0x7f80_0000 {
        return if sat { 0xfe } else { 0xff };
    }
    let mut e = a >> 23;
    let f = a & 0x007f_ffff;
    if e == 0 {
        return if f > 0x0060_0000 { 1 } else { 0 };
    }
    if f > 0x0040_0000 || (f == 0x0040_0000 && (e & 1) != 0) {
        e += 1;
    }
    if e > 254 {
        return if sat { 0xfe } else { 0xff };
    }
    e
}

impl CoreEncodeSpec {
    const fn new(
        m_bits: u32,
        bias: i32,
        sign_shift: u32,
        max_em: (u32, u32),
        specials: (u32, u32),
        flags: u32,
    ) -> Self {
        Self {
            m_bits,
            bias,
            sign_shift,
            max_e: max_em.0,
            max_m: max_em.1,
            pos_inf: specials.0,
            canon_nan: specials.1,
            flags,
        }
    }
}

const fn core_spec_for(fmt: FloatFormat) -> Option<CoreEncodeSpec> {
    let s = match fmt {
        FloatFormat::F16 => CoreEncodeSpec::new(10, 15, 15, (30, 0x3ff), (0x7c00, 0x7e00), 7),
        FloatFormat::F8E4M3 => CoreEncodeSpec::new(3, 7, 7, (14, 7), (0x78, 0x7c), 7),
        FloatFormat::F8E4M3Fn => CoreEncodeSpec::new(3, 7, 7, (15, 6), (0, 0x7f), 6),
        FloatFormat::F8E4M3Fnuz => CoreEncodeSpec::new(3, 8, 7, (15, 7), (0, 0x80), 2),
        FloatFormat::F8E5M2 => CoreEncodeSpec::new(2, 15, 7, (30, 3), (0x7c, 0x7e), 7),
        FloatFormat::F8E5M2Fnuz => CoreEncodeSpec::new(2, 16, 7, (31, 3), (0, 0x80), 2),
        FloatFormat::F6E2M3 => CoreEncodeSpec::new(3, 1, 5, (3, 7), (0, 0), 4),
        FloatFormat::F6E3M2 => CoreEncodeSpec::new(2, 3, 5, (7, 3), (0, 0), 4),
        FloatFormat::F4E2M1 => CoreEncodeSpec::new(1, 1, 3, (3, 1), (0, 0), 4),
        _ => return None,
    };
    Some(s)
}

/// Pure-integer Rust mirror of the emitted GPU shader encoders, returning packed
/// format bits for all 12 emulated float formats (`None` for `F32`/`F64`/`F128`).
#[must_use]
pub const fn eval_gpu_sw_encode_f32_bits(
    fmt: FloatFormat,
    f32_bits: u32,
    sat: bool,
) -> Option<u32> {
    match fmt {
        FloatFormat::Bf16 => Some(encode_bf16(f32_bits, sat)),
        FloatFormat::Tf32 => Some(encode_tf32(f32_bits, sat)),
        FloatFormat::E8M0 => Some(encode_e8m0(f32_bits, sat)),
        _ => match core_spec_for(fmt) {
            Some(spec) => Some(encode_ieee_core(f32_bits, spec, sat)),
            None => None,
        },
    }
}

/// Pure-integer Rust mirror of the emitted GPU sub-byte integer packers
/// (`i1` bipolar, `i2`, `i4`, `t1_58`).
#[must_use]
pub const fn eval_gpu_sw_pack_sub_byte(width: IntWidth, val: i32, lane: u32) -> Option<u32> {
    match width {
        IntWidth::Signed(1) => Some((if val > 0 { 1u32 } else { 0u32 }) << (lane & 31)),
        IntWidth::Signed(2) => {
            let c = if val < -2 {
                -2
            } else if val > 1 {
                1
            } else {
                val
            };
            Some((((c + 4) as u32) & 3) << ((lane & 15) * 2))
        }
        IntWidth::Signed(4) => {
            let c = if val < -8 {
                -8
            } else if val > 7 {
                7
            } else {
                val
            };
            Some((((c + 16) as u32) & 0xf) << ((lane & 7) * 4))
        }
        IntWidth::Unsigned(1) => Some((if val > 0 { 1u32 } else { 0u32 }) << (lane & 31)),
        IntWidth::Unsigned(2) => {
            let c = if val < 0 {
                0
            } else if val > 3 {
                3
            } else {
                val
            };
            Some(((c as u32) & 3) << ((lane & 15) * 2))
        }
        IntWidth::Unsigned(4) => {
            let c = if val < 0 {
                0
            } else if val > 15 {
                15
            } else {
                val
            };
            Some(((c as u32) & 0xf) << ((lane & 7) * 4))
        }
        IntWidth::TernaryT158 => {
            let code = if val > 0 {
                1u32
            } else if val < 0 {
                2u32
            } else {
                0u32
            };
            Some(code << ((lane & 15) * 2))
        }
        _ => None,
    }
}
