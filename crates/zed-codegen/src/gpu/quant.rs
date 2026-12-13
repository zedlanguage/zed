//! Quantization carrier metadata (`i1`..`bf16`, CDNA3 `#fp8_*fnuz`, OCP `MXFP8` block-32 `E8M0`)
//! and bit-exact host codecs matching emitted GPU kernels (`design/04-05 §6`).
#![forbid(unsafe_code)]

pub use super::ozaki::{
    OzakiAlphabet, OzakiCertSpec, OzakiSku, VerifiedOzakiCert, compute_garner_inverses,
    default_ozaki_int8_spec, sku_accum_bits, verify_ozaki_cert_with,
};
use super::tiled::TiledGpuError;

/// Exhaustive 16-carrier quantization, fixed-point, and minifloat descriptor table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum QuantCarrier {
    /// 1-bit binary (`{-1, +1}`).
    I1 = 0,
    /// 2-bit signed integer (`[-2, 1]`).
    I2 = 1,
    /// 4-bit signed integer (`[-8, 7]`).
    I4 = 2,
    /// 8-bit signed integer (`[-128, 127]`).
    I8 = 3,
    /// Signed fixed-point `Fixed(m, n)`.
    Fixed = 4,
    /// Unsigned fixed-point `UFixed(m, n)`.
    UFixed = 5,
    /// OCP FP4 E2M1 (`storageOnly`).
    Fp4E2m1 = 6,
    /// OCP FP6 E2M3 (`storageOnly`).
    Fp6E2m3 = 7,
    /// OCP FP6 E3M2 (`storageOnly`).
    Fp6E3m2 = 8,
    /// IEEE P3109 / OCP FP8 E4M3FN (bias 7, no infinities).
    Fp8E4m3Fn = 9,
    /// IEEE P3109 / OCP FP8 E5M2 (bias 15).
    Fp8E5m2 = 10,
    /// AMD CDNA3 FP8 E4M3FNUZ (bias 8, `0x80` = NaN, never aliased to `Fp8E4m3Fn`).
    Fp8E4m3Fnuz = 11,
    /// AMD CDNA3 FP8 E5M2FNUZ (bias 16, `0x80` = NaN, never aliased to `Fp8E5m2`).
    Fp8E5m2Fnuz = 12,
    /// IEEE binary16 `f16`.
    Fp16 = 13,
    /// Brain float `bf16`.
    Bf16 = 14,
    /// OCP MX shared exponent `E8M0` (`storageOnly`).
    E8m0 = 15,
}

/// Static properties of one [`QuantCarrier`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuantCarrierInfo {
    /// Carrier discriminant.
    pub carrier: QuantCarrier,
    /// Bit width per element.
    pub bits: u8,
    /// Exponent bit count.
    pub exp_bits: u8,
    /// Mantissa bit count.
    pub mant_bits: u8,
    /// Exponent bias.
    pub exp_bias: u8,
    /// `true` iff direct scalar arithmetic is statically forbidden (`storageOnly`).
    pub storage_only: bool,
    /// `true` iff this carrier is an AMD CDNA3 FNUZ unsigned-zero format.
    pub is_cdna3_fnuz: bool,
    /// `true` iff constant-time `@cryptosafe` regions admit this carrier.
    pub cryptosafe_ok: bool,
}

/// Returns the canonical [`QuantCarrierInfo`] for `carrier`.
#[must_use]
pub const fn quant_carrier_info(carrier: QuantCarrier) -> QuantCarrierInfo {
    let (bits, exp_bits, mant_bits, exp_bias) = match carrier {
        QuantCarrier::I1 => (1, 0, 0, 0),
        QuantCarrier::I2 => (2, 0, 0, 0),
        QuantCarrier::I4 => (4, 0, 0, 0),
        QuantCarrier::I8 => (8, 0, 0, 0),
        QuantCarrier::Fixed | QuantCarrier::UFixed => (64, 0, 0, 0),
        QuantCarrier::Fp4E2m1 => (4, 2, 1, 1),
        QuantCarrier::Fp6E2m3 => (6, 2, 3, 1),
        QuantCarrier::Fp6E3m2 => (6, 3, 2, 3),
        QuantCarrier::Fp8E4m3Fn => (8, 4, 3, 7),
        QuantCarrier::Fp8E5m2 => (8, 5, 2, 15),
        QuantCarrier::Fp8E4m3Fnuz => (8, 4, 3, 8),
        QuantCarrier::Fp8E5m2Fnuz => (8, 5, 2, 16),
        QuantCarrier::Fp16 => (16, 5, 10, 15),
        QuantCarrier::Bf16 => (16, 8, 7, 127),
        QuantCarrier::E8m0 => (8, 8, 0, 127),
    };
    let storage_only = matches!(
        carrier,
        QuantCarrier::I1
            | QuantCarrier::I2
            | QuantCarrier::I4
            | QuantCarrier::Fp4E2m1
            | QuantCarrier::Fp6E2m3
            | QuantCarrier::Fp6E3m2
            | QuantCarrier::E8m0
    );
    let is_cdna3_fnuz = matches!(
        carrier,
        QuantCarrier::Fp8E4m3Fnuz | QuantCarrier::Fp8E5m2Fnuz
    );
    let cryptosafe_ok = matches!(carrier, QuantCarrier::Fixed | QuantCarrier::UFixed);
    QuantCarrierInfo {
        carrier,
        bits,
        exp_bits,
        mant_bits,
        exp_bias,
        storage_only,
        is_cdna3_fnuz,
        cryptosafe_ok,
    }
}

/// Fail-closed quantization policy check enforcing explicit opt-in, `storageOnly`, and `@cryptosafe`.
pub fn check_quant_policy(
    carrier: QuantCarrier,
    explicit_opt_in: bool,
    is_cryptosafe: bool,
    direct_scalar_arith: bool,
) -> Result<QuantCarrierInfo, TiledGpuError> {
    if !explicit_opt_in {
        return Err(TiledGpuError::QuantPolicyRejected(
            "silent precision downgrade forbidden without explicit @approx/Quant opt-in",
        ));
    }
    let info = quant_carrier_info(carrier);
    if is_cryptosafe && !info.cryptosafe_ok {
        return Err(TiledGpuError::QuantPolicyRejected(
            "@cryptosafe forbids floating/sub-byte quantized carrier",
        ));
    }
    if direct_scalar_arith && info.storage_only {
        return Err(TiledGpuError::QuantPolicyRejected(
            "storageOnly carrier forbids direct scalar arithmetic",
        ));
    }
    Ok(info)
}

/// Zero-allocation `O(1)` quantization carrier descriptor lookup (`ExpectZero` PMU fast path).
#[inline(never)]
#[must_use]
pub fn lookup_quant_carrier_o1(seed: u64) -> u64 {
    const ALL: [QuantCarrier; 16] = [
        QuantCarrier::I1,
        QuantCarrier::I2,
        QuantCarrier::I4,
        QuantCarrier::I8,
        QuantCarrier::Fixed,
        QuantCarrier::UFixed,
        QuantCarrier::Fp4E2m1,
        QuantCarrier::Fp6E2m3,
        QuantCarrier::Fp6E3m2,
        QuantCarrier::Fp8E4m3Fn,
        QuantCarrier::Fp8E5m2,
        QuantCarrier::Fp8E4m3Fnuz,
        QuantCarrier::Fp8E5m2Fnuz,
        QuantCarrier::Fp16,
        QuantCarrier::Bf16,
        QuantCarrier::E8m0,
    ];
    let info = quant_carrier_info(ALL[(seed & 15) as usize]);
    u64::from(info.bits)
        + u64::from(info.exp_bias)
        + if info.is_cdna3_fnuz { 100 } else { 0 }
        + u64::from(info.storage_only)
}

/// Packs two signed 4-bit integers (`-8..=7`) into one byte (`lo` in low nibble, `hi` in high nibble).
pub fn pack_i4_pair(lo: i8, hi: i8) -> Result<u8, TiledGpuError> {
    if !(-8..=7).contains(&lo) || !(-8..=7).contains(&hi) {
        return Err(TiledGpuError::QuantPolicyRejected(
            "i4 value outside [-8, 7]",
        ));
    }
    Ok(((lo as u8) & 0x0F) | (((hi as u8) & 0x0F) << 4))
}

/// Unpacks one signed 4-bit integer (`-8..=7`) from `byte` (`hi == false` -> low nibble).
#[must_use]
pub const fn unpack_i4(byte: u8, hi: bool) -> i8 {
    let nib = if hi { (byte >> 4) & 0x0F } else { byte & 0x0F };
    if nib >= 8 {
        (nib as i8) - 16
    } else {
        nib as i8
    }
}

/// Decodes one IEEE P3109 / OCP `fp8` E4M3FN byte (bias 7, `0x7F`/`0xFF` = NaN) into exact `f32`.
#[must_use]
pub fn decode_fp8_e4m3fn(byte: u8) -> f32 {
    zed_num::CanonF8E4M3Fn::from_bits(byte).to_f32()
}

/// Encodes finite `f32` `val` into `fp8` E4M3FN byte (ties-to-even, saturating at `±448.0`).
#[must_use]
pub fn encode_fp8_e4m3fn(val: f32) -> u8 {
    zed_num::CanonF8E4M3Fn::from_f64_sat(f64::from(val)).to_bits()
}

/// Encodes shared exponent `exp` (`-127..=127`) into an OCP `E8M0` scale byte (`0..=254`).
pub fn encode_e8m0(exp: i16) -> Result<u8, TiledGpuError> {
    zed_num::CanonE8M0::from_exponent(exp)
        .map(zed_num::CanonE8M0::to_bits)
        .ok_or(TiledGpuError::QuantPolicyRejected(
            "E8M0 exponent outside [-127, 127]",
        ))
}

/// Decodes an OCP `E8M0` scale byte (`255` = NaN) into an exact `f32` power of two.
#[must_use]
pub fn decode_e8m0(byte: u8) -> f32 {
    zed_num::CanonE8M0::from_bits(byte).to_f32()
}

/// Packed OCP MX v1.0 block-32 `MXFP8` payload (`32` E4M3FN elements + `1` shared `E8M0` scale byte).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MxFp8Block {
    /// Shared power-of-two `E8M0` exponent byte.
    pub e8m0_scale: u8,
    /// Packed `fp8` E4M3FN payload bytes.
    pub payload: [u8; 32],
}

/// Exact integer `floor(log2(v))` for any strictly positive finite `f32`
/// (normal or subnormal), avoiding `f32::log2` upward rounding near powers of 2.
#[inline]
fn exact_floor_log2_pos_f32(v: f32) -> i16 {
    let bits = v.to_bits() & 0x7fff_ffff;
    let exp_bits = (bits >> 23) as i16;
    if exp_bits != 0 {
        exp_bits - 127
    } else {
        let frac = bits & 0x007f_ffff;
        (31 - frac.leading_zeros() as i16) - 149
    }
}

/// Quantizes 32 finite `f32` values into an OCP MX v1.0 [`MxFp8Block`].
pub fn quantize_mxfp8_block32(vals: &[f32; 32]) -> Result<MxFp8Block, TiledGpuError> {
    let mut max_abs = 0.0f32;
    for &v in vals {
        if !v.is_finite() {
            return Err(TiledGpuError::NonFiniteInput);
        }
        max_abs = max_abs.max(v.abs());
    }
    let exp = if max_abs == 0.0 {
        0i16
    } else {
        (exact_floor_log2_pos_f32(max_abs) - 8).clamp(-127, 127)
    };
    let e8m0_scale = encode_e8m0(exp)?;
    let inv_scale = 2.0_f64.powi(-i32::from(exp));
    let mut payload = [0u8; 32];
    for (dst, &v) in payload.iter_mut().zip(vals) {
        *dst = zed_num::CanonF8E4M3Fn::from_f64_sat(f64::from(v) * inv_scale).to_bits();
    }
    Ok(MxFp8Block {
        e8m0_scale,
        payload,
    })
}

/// Dequantizes an OCP MX v1.0 [`MxFp8Block`] back to 32 `f32` values.
#[must_use]
pub fn dequantize_mxfp8_block32(block: &MxFp8Block) -> [f32; 32] {
    let scale = decode_e8m0(block.e8m0_scale);
    let mut out = [0.0f32; 32];
    for (dst, &b) in out.iter_mut().zip(&block.payload) {
        *dst = decode_fp8_e4m3fn(b) * scale;
    }
    out
}
