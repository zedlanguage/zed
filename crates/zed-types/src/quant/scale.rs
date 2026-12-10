//! Quantization scale carrier types, zero-point modes, and block/channel/tensor
//! scaling layouts (`design/04-05 §6`).

#![forbid(unsafe_code)]

use std::fmt;

use zed_hash::Hasher;

/// Numeric carrier storing quantization block/channel/tensor scales.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ScaleCarrier {
    /// IEEE 754 binary64 (`f64`, 64 bits).
    F64 = 0,
    /// IEEE 754 binary32 (`f32`, 32 bits).
    F32 = 1,
    /// IEEE 754 binary16 (`f16`, 16 bits).
    F16 = 2,
    /// bfloat16 (`bf16`, 16 bits).
    Bf16 = 3,
    /// OCP MX shared exponent (`#e8m0`, 8 bits).
    E8M0 = 4,
    /// IEEE P3109 FP8 E4M3 (`#fp8_e4m3`, 8 bits, used by NVFP4).
    Fp8E4M3 = 5,
    /// IEEE P3109 FP8 E5M2 (`#fp8_e5m2`, 8 bits).
    Fp8E5M2 = 6,
}

impl ScaleCarrier {
    /// Parses a scale carrier name (`f64`/`f32`/`f16`/`bf16`/`#e8m0`/`#fp8_e4m3`/`#fp8_e5m2`).
    #[must_use]
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.strip_prefix('#').unwrap_or(raw) {
            "f64" => Some(Self::F64),
            "f32" => Some(Self::F32),
            "f16" => Some(Self::F16),
            "bf16" => Some(Self::Bf16),
            "e8m0" => Some(Self::E8M0),
            "fp8_e4m3" => Some(Self::Fp8E4M3),
            "fp8_e5m2" => Some(Self::Fp8E5M2),
            _ => None,
        }
    }

    /// Storage width in bits for one scale entry.
    #[must_use]
    pub const fn bits(self) -> u8 {
        match self {
            Self::F64 => 64,
            Self::F32 => 32,
            Self::F16 | Self::Bf16 => 16,
            Self::E8M0 | Self::Fp8E4M3 | Self::Fp8E5M2 => 8,
        }
    }

    /// Canonical surface spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::F64 => "f64",
            Self::F32 => "f32",
            Self::F16 => "f16",
            Self::Bf16 => "bf16",
            Self::E8M0 => "#e8m0",
            Self::Fp8E4M3 => "#fp8_e4m3",
            Self::Fp8E5M2 => "#fp8_e5m2",
        }
    }
}

impl fmt::Display for ScaleCarrier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Zero-point mode for affine/symmetric integer quantization.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ZeroPointMode {
    /// Symmetric quantization with implicit zero point `0` (`#symmetric`).
    #[default]
    Symmetric = 0,
    /// Asymmetric quantization storing an explicit per-group/channel zero point (`#asymmetric`).
    Asymmetric = 1,
}

impl ZeroPointMode {
    /// Canonical atom spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Symmetric => "#symmetric",
            Self::Asymmetric => "#asymmetric",
        }
    }
}

/// Quantization scaling granularity and scale-carrier layout (`design/04-05 §6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum QuantScale {
    /// No external scale (scalar FP8/INT8 or standalone `#e8m0` scale carrier).
    None,
    /// Single tensor-wide scale (`#perTensor(scaleType: T)`).
    PerTensor {
        /// Scale carrier type.
        scale_type: ScaleCarrier,
        /// Zero-point mode.
        zero_point: ZeroPointMode,
    },
    /// Per-channel scale along `axis` (`#perChannel(axis: k, scaleType: T)`).
    PerChannel {
        /// Quantized channel axis index.
        axis: u16,
        /// Scale carrier type.
        scale_type: ScaleCarrier,
        /// Zero-point mode.
        zero_point: ZeroPointMode,
    },
    /// Group-wise scale over `size` contiguous elements (`#group(size: k, scaleType: T, zeroPoint: ...)`).
    Group {
        /// Contiguous elements per scale group (`>= 1`).
        size: u32,
        /// Scale carrier type.
        scale_type: ScaleCarrier,
        /// Zero-point mode.
        zero_point: ZeroPointMode,
    },
    /// OCP MX v1.0 microscaling (`#mx(block: 32, scaleType: #e8m0)`).
    Mx {
        /// Block size (normatively `32` for OCP MX v1.0).
        block_size: u32,
        /// Block scale carrier (normatively `#e8m0`).
        scale_type: ScaleCarrier,
    },
    /// NVFP4 two-level microscaling (`#nvfp4(block: 16, scaleType: #fp8_e4m3, outer: f32)`).
    NvFp4 {
        /// Inner block size (normatively `16`).
        block_size: u32,
        /// Per-block scale carrier (normatively `#fp8_e4m3`).
        scale_type: ScaleCarrier,
        /// Outer tensor scale carrier (normatively `f32`).
        outer_type: ScaleCarrier,
    },
}

impl QuantScale {
    /// Writes this scale descriptor injectively into `h`.
    pub fn write_hash(self, h: &mut Hasher) {
        match self {
            Self::None => h.write_variant(0, |_| {}),
            Self::PerTensor {
                scale_type,
                zero_point,
            } => h.write_variant(1, |h| {
                h.write_u8(scale_type as u8);
                h.write_u8(zero_point as u8);
            }),
            Self::PerChannel {
                axis,
                scale_type,
                zero_point,
            } => h.write_variant(2, |h| {
                h.write_u32(u32::from(axis));
                h.write_u8(scale_type as u8);
                h.write_u8(zero_point as u8);
            }),
            Self::Group {
                size,
                scale_type,
                zero_point,
            } => h.write_variant(3, |h| {
                h.write_u32(size);
                h.write_u8(scale_type as u8);
                h.write_u8(zero_point as u8);
            }),
            Self::Mx {
                block_size,
                scale_type,
            } => h.write_variant(4, |h| {
                h.write_u32(block_size);
                h.write_u8(scale_type as u8);
            }),
            Self::NvFp4 {
                block_size,
                scale_type,
                outer_type,
            } => h.write_variant(5, |h| {
                h.write_u32(block_size);
                h.write_u8(scale_type as u8);
                h.write_u8(outer_type as u8);
            }),
        }
    }
}

impl fmt::Display for QuantScale {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::None => f.write_str("#none"),
            Self::PerTensor {
                scale_type,
                zero_point,
            } => write!(
                f,
                "#perTensor(scaleType: {scale_type}, zeroPoint: {})",
                zero_point.as_str()
            ),
            Self::PerChannel {
                axis,
                scale_type,
                zero_point,
            } => write!(
                f,
                "#perChannel(axis: {axis}, scaleType: {scale_type}, zeroPoint: {})",
                zero_point.as_str()
            ),
            Self::Group {
                size,
                scale_type,
                zero_point,
            } => write!(
                f,
                "#group(size: {size}, scaleType: {scale_type}, zeroPoint: {})",
                zero_point.as_str()
            ),
            Self::Mx {
                block_size,
                scale_type,
            } => write!(f, "#mx(block: {block_size}, scaleType: {scale_type})"),
            Self::NvFp4 {
                block_size,
                scale_type,
                outer_type,
            } => write!(
                f,
                "#nvfp4(block: {block_size}, scaleType: {scale_type}, outer: {outer_type})"
            ),
        }
    }
}
