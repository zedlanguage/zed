//! Quantization element carrier descriptors (`#i1`, `#t1_58`, `#i2`, `#u2`,
//! `#i4`, `#u4`, `#i8`, `#u8`, `#fp4_e2m1`, `#fp6_e2m3`, `#fp6_e3m2`,
//! `#fp8_e4m3`, `#fp8_e5m2`, AMD CDNA3 `#fp8_e4m3fnuz` / `#fp8_e5m2fnuz` /
//! `#fp8_e3m4`, and `#e8m0`), static `storageOnly` classification, and strict
//! CDNA3 non-aliasing (`design/04-05 §6.1–§6.2`).

#![forbid(unsafe_code)]

use std::fmt;

use zed_hash::{Digest, Domain, Hasher};
use zed_num::{Int, Rat};

use super::{DOM_TAG_QUANT_ELEM, QuantTypeError};

/// NaN bit-pattern convention for a floating-point or scale quantization carrier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NanEncoding {
    /// Format has no NaN encoding (`#i*`, `#t1_58`, `#fp4_e2m1`, `#fp6_*`).
    None,
    /// Only all-ones exponent and all-ones mantissa (`0x7F` / `0xFF`, e.g. `#fp8_e4m3`, `#fp8_e3m4`).
    AllOnesPayload,
    /// IEEE-style all-ones exponent with non-zero mantissa (`#fp8_e5m2`).
    IeeeExpAllOnes,
    /// AMD CDNA3 unsigned-zero NaN at `0x80` (`-0.0` bit pattern repurposed as NaN; no infinities).
    NegativeZero0x80,
    /// Scale-only `#e8m0` NaN at `0xFF`.
    ScaleAllOnes0xFF,
}

/// Canonical quantization element carrier (`design/04-05 §6.1–§6.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum QuantElem {
    /// 1-bit binary alphabet `{-1, +1}` (`#i1`, `storageOnly = true`).
    I1 = 0,
    /// BitNet ternary alphabet `{-1, 0, +1}` (`#t1_58`, `storageOnly = true`).
    T1_58 = 1,
    /// Signed 2-bit integer `[-2, 1]` (`#i2`, `storageOnly = true`).
    I2 = 2,
    /// Unsigned 2-bit integer `[0, 3]` (`#u2`, `storageOnly = true`).
    U2 = 3,
    /// Signed 4-bit integer `[-8, 7]` (`#i4`, `storageOnly = true`).
    I4 = 4,
    /// Unsigned 4-bit integer `[0, 15]` (`#u4`, `storageOnly = true`).
    U4 = 5,
    /// Signed 8-bit integer `[-128, 127]` (`#i8`, compute-capable).
    I8 = 6,
    /// Unsigned 8-bit integer `[0, 255]` (`#u8`, compute-capable).
    U8 = 7,
    /// OCP MX / NVFP4 4-bit float `1/2/1` (`#fp4_e2m1`, `storageOnly = true`).
    Fp4E2M1 = 8,
    /// OCP MX 6-bit float `1/2/3` (`#fp6_e2m3`, `storageOnly = true`).
    Fp6E2M3 = 9,
    /// OCP MX 6-bit float `1/3/2` (`#fp6_e3m2`, `storageOnly = true`).
    Fp6E3M2 = 10,
    /// IEEE P3109 / OCP MX 8-bit float `1/4/3` (`#fp8_e4m3`, bias 7, signed zero, compute-capable).
    Fp8E4M3 = 11,
    /// IEEE P3109 / OCP MX 8-bit float `1/5/2` (`#fp8_e5m2`, bias 15, infinities, compute-capable).
    Fp8E5M2 = 12,
    /// AMD CDNA3 unsigned-zero `1/4/3` (`#fp8_e4m3fnuz`, bias 8, `0x80` = NaN, never aliased to `#fp8_e4m3`).
    Fp8E4M3Fnuz = 13,
    /// AMD CDNA3 unsigned-zero `1/5/2` (`#fp8_e5m2fnuz`, bias 16, `0x80` = NaN, never aliased to `#fp8_e5m2`).
    Fp8E5M2Fnuz = 14,
    /// High-mantissa 8-bit float `1/3/4` (`#fp8_e3m4`, bias 3, `±15.5`, compute-capable).
    Fp8E3M4 = 15,
    /// OCP MX scale-only 8-bit exponent carrier `0/8/0` (`#e8m0`, bias 127, `storageOnly = true`).
    E8M0 = 16,
}

/// Complete static numerical and layout metadata for a [`QuantElem`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantElemInfo {
    /// Element carrier variant.
    pub elem: QuantElem,
    /// Canonical atom spelling without leading `#`.
    pub atom_name: &'static str,
    /// Packed storage bits per element (`1`, `2`, `4`, `6`, or `8`).
    pub bits_per_elem: u8,
    /// Sign bits (`0` or `1`).
    pub sign_bits: u8,
    /// Exponent bits (`0` for integer/binary/ternary carriers).
    pub exp_bits: u8,
    /// Explicit mantissa bits (`0` for integer/binary/ternary/`#e8m0`).
    pub mant_bits: u8,
    /// Exponent bias (`0` for integer/binary/ternary).
    pub exp_bias: i16,
    /// `true` iff direct scalar arithmetic is statically forbidden (`design/04-05 §6.2`).
    pub storage_only: bool,
    /// `true` iff this is an AMD CDNA3 unsigned-zero (`fnuz`) carrier.
    pub is_fnuz: bool,
    /// `true` iff format encodes signed infinities.
    pub has_inf: bool,
    /// `true` iff format distinguishes `-0.0` from `+0.0`.
    pub has_signed_zero: bool,
    /// NaN bit-pattern convention.
    pub nan_encoding: NanEncoding,
    /// Exact minimum finite value representable in this carrier.
    pub min_val: Rat,
    /// Exact maximum finite value representable in this carrier.
    pub max_val: Rat,
    /// Mantissa step `2^-M` for floating-point formats (`None` for integer/scale-only).
    pub mantissa_step: Option<Rat>,
}

impl QuantElem {
    /// All 17 canonical [`QuantElem`] variants in declaration order.
    pub const ALL: [Self; 17] = [
        Self::I1,
        Self::T1_58,
        Self::I2,
        Self::U2,
        Self::I4,
        Self::U4,
        Self::I8,
        Self::U8,
        Self::Fp4E2M1,
        Self::Fp6E2M3,
        Self::Fp6E3M2,
        Self::Fp8E4M3,
        Self::Fp8E5M2,
        Self::Fp8E4M3Fnuz,
        Self::Fp8E5M2Fnuz,
        Self::Fp8E3M4,
        Self::E8M0,
    ];

    /// Parses a canonical atom spelling (with or without leading `#`).
    ///
    /// Rejects informal `"bf8"` with [`QuantTypeError::AmbiguousFormatAlias`] pointing to `#fp8_e5m2`.
    pub fn parse(raw: &str) -> Result<Self, QuantTypeError> {
        let name = raw.strip_prefix('#').unwrap_or(raw);
        match name {
            "i1" => Ok(Self::I1),
            "t1_58" => Ok(Self::T1_58),
            "i2" => Ok(Self::I2),
            "u2" => Ok(Self::U2),
            "i4" => Ok(Self::I4),
            "u4" => Ok(Self::U4),
            "i8" => Ok(Self::I8),
            "u8" => Ok(Self::U8),
            "fp4_e2m1" => Ok(Self::Fp4E2M1),
            "fp6_e2m3" => Ok(Self::Fp6E2M3),
            "fp6_e3m2" => Ok(Self::Fp6E3M2),
            "fp8_e4m3" => Ok(Self::Fp8E4M3),
            "fp8_e5m2" => Ok(Self::Fp8E5M2),
            "fp8_e4m3fnuz" => Ok(Self::Fp8E4M3Fnuz),
            "fp8_e5m2fnuz" => Ok(Self::Fp8E5M2Fnuz),
            "fp8_e3m4" => Ok(Self::Fp8E3M4),
            "e8m0" => Ok(Self::E8M0),
            "bf8" => Err(QuantTypeError::AmbiguousFormatAlias {
                alias: name.to_owned(),
                canonical: "fp8_e5m2",
            }),
            _ => Err(QuantTypeError::UnknownQuantElem {
                name: name.to_owned(),
            }),
        }
    }

    /// Canonical atom spelling without leading `#`.
    #[must_use]
    pub const fn atom_name(self) -> &'static str {
        match self {
            Self::I1 => "i1",
            Self::T1_58 => "t1_58",
            Self::I2 => "i2",
            Self::U2 => "u2",
            Self::I4 => "i4",
            Self::U4 => "u4",
            Self::I8 => "i8",
            Self::U8 => "u8",
            Self::Fp4E2M1 => "fp4_e2m1",
            Self::Fp6E2M3 => "fp6_e2m3",
            Self::Fp6E3M2 => "fp6_e3m2",
            Self::Fp8E4M3 => "fp8_e4m3",
            Self::Fp8E5M2 => "fp8_e5m2",
            Self::Fp8E4M3Fnuz => "fp8_e4m3fnuz",
            Self::Fp8E5M2Fnuz => "fp8_e5m2fnuz",
            Self::Fp8E3M4 => "fp8_e3m4",
            Self::E8M0 => "e8m0",
        }
    }

    /// Static `storageOnly` classification (`design/04-05 §6.2`).
    ///
    /// Returns `true` for all sub-byte carriers (`#i1`, `#t1_58`, `#i2`, `#u2`,
    /// `#i4`, `#u4`, `#fp4_e2m1`, `#fp6_e2m3`, `#fp6_e3m2`) and scale-only `#e8m0`.
    #[must_use]
    pub const fn is_storage_only(self) -> bool {
        matches!(
            self,
            Self::I1
                | Self::T1_58
                | Self::I2
                | Self::U2
                | Self::I4
                | Self::U4
                | Self::Fp4E2M1
                | Self::Fp6E2M3
                | Self::Fp6E3M2
                | Self::E8M0
        )
    }

    /// Returns `true` iff this carrier is an AMD CDNA3 unsigned-zero (`fnuz`) FP8 format.
    #[must_use]
    pub const fn is_cdna3_fnuz(self) -> bool {
        matches!(self, Self::Fp8E4M3Fnuz | Self::Fp8E5M2Fnuz)
    }

    /// Returns `true` iff this carrier is a valid OCP MX v1.0 element format.
    #[must_use]
    pub const fn is_ocp_mx_elem(self) -> bool {
        matches!(
            self,
            Self::Fp4E2M1
                | Self::Fp6E2M3
                | Self::Fp6E3M2
                | Self::Fp8E4M3
                | Self::Fp8E5M2
                | Self::I8
        )
    }

    /// Strict non-aliasing compatibility predicate: two carriers alias iff they
    /// are identical (`#fp8_e4m3fnuz` NEVER aliases `#fp8_e4m3`, and `#fp8_e5m2fnuz`
    /// NEVER aliases `#fp8_e5m2`).
    #[must_use]
    pub const fn is_aliasing_compatible(self, other: Self) -> bool {
        (self as u8) == (other as u8)
    }

    /// Packed bit width per element (`1`, `2`, `4`, `6`, or `8`).
    #[must_use]
    pub const fn bits_per_elem(self) -> u8 {
        match self {
            Self::I1 => 1,
            Self::T1_58 | Self::I2 | Self::U2 => 2,
            Self::I4 | Self::U4 | Self::Fp4E2M1 => 4,
            Self::Fp6E2M3 | Self::Fp6E3M2 => 6,
            Self::I8
            | Self::U8
            | Self::Fp8E4M3
            | Self::Fp8E5M2
            | Self::Fp8E4M3Fnuz
            | Self::Fp8E5M2Fnuz
            | Self::Fp8E3M4
            | Self::E8M0 => 8,
        }
    }

    /// Returns complete static numerical and encoding metadata for this carrier.
    #[must_use]
    pub fn info(self) -> QuantElemInfo {
        let (sign_bits, exp_bits, mant_bits, exp_bias, has_inf, has_signed_zero, nan_encoding) =
            elem_bit_fields(self);
        let (min_val, max_val) = elem_exact_range(self);
        let mantissa_step = if exp_bits > 0 && mant_bits > 0 {
            Some(Rat::new(Int::one(), Int::pow2(u16::from(mant_bits))).unwrap_or_default())
        } else {
            None
        };
        QuantElemInfo {
            elem: self,
            atom_name: self.atom_name(),
            bits_per_elem: self.bits_per_elem(),
            sign_bits,
            exp_bits,
            mant_bits,
            exp_bias,
            storage_only: self.is_storage_only(),
            is_fnuz: self.is_cdna3_fnuz(),
            has_inf,
            has_signed_zero,
            nan_encoding,
            min_val,
            max_val,
            mantissa_step,
        }
    }

    /// Domain-separated BLAKE3 content hash under `Domain::Type`.
    #[must_use]
    pub fn content_hash(self) -> Digest {
        let mut h = Hasher::new(Domain::Type);
        self.write_hash(&mut h);
        h.finish()
    }

    /// Writes this [`QuantElem`] injectively into `h`.
    pub fn write_hash(self, h: &mut Hasher) {
        h.write_tag(DOM_TAG_QUANT_ELEM);
        h.write_u8(self as u8);
    }
}

impl fmt::Display for QuantElem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.atom_name())
    }
}

const fn elem_bit_fields(elem: QuantElem) -> (u8, u8, u8, i16, bool, bool, NanEncoding) {
    match elem {
        QuantElem::I1 | QuantElem::T1_58 | QuantElem::I2 | QuantElem::I4 | QuantElem::I8 => {
            (1, 0, 0, 0, false, false, NanEncoding::None)
        }
        QuantElem::U2 | QuantElem::U4 | QuantElem::U8 => {
            (0, 0, 0, 0, false, false, NanEncoding::None)
        }
        QuantElem::Fp4E2M1 => (1, 2, 1, 1, false, true, NanEncoding::None),
        QuantElem::Fp6E2M3 => (1, 2, 3, 1, false, true, NanEncoding::None),
        QuantElem::Fp6E3M2 => (1, 3, 2, 3, false, true, NanEncoding::None),
        QuantElem::Fp8E4M3 => (1, 4, 3, 7, false, true, NanEncoding::AllOnesPayload),
        QuantElem::Fp8E5M2 => (1, 5, 2, 15, true, true, NanEncoding::IeeeExpAllOnes),
        QuantElem::Fp8E4M3Fnuz => (1, 4, 3, 8, false, false, NanEncoding::NegativeZero0x80),
        QuantElem::Fp8E5M2Fnuz => (1, 5, 2, 16, false, false, NanEncoding::NegativeZero0x80),
        QuantElem::Fp8E3M4 => (1, 3, 4, 3, false, true, NanEncoding::AllOnesPayload),
        QuantElem::E8M0 => (0, 8, 0, 127, false, false, NanEncoding::ScaleAllOnes0xFF),
    }
}

fn elem_exact_range(elem: QuantElem) -> (Rat, Rat) {
    match elem {
        QuantElem::I1 | QuantElem::T1_58 => (rat_i(1).neg(), rat_i(1)),
        QuantElem::I2 => (rat_i(2).neg(), rat_i(1)),
        QuantElem::U2 => (Rat::zero(), rat_i(3)),
        QuantElem::I4 => (rat_i(8).neg(), rat_i(7)),
        QuantElem::U4 => (Rat::zero(), rat_i(15)),
        QuantElem::I8 => (rat_i(128).neg(), rat_i(127)),
        QuantElem::U8 => (Rat::zero(), rat_i(255)),
        QuantElem::Fp4E2M1 => (rat_i(6).neg(), rat_i(6)),
        QuantElem::Fp6E2M3 => {
            let lim = Rat::new(Int::from(15), Int::from(2)).unwrap_or_default();
            (lim.neg(), lim)
        }
        QuantElem::Fp6E3M2 => (rat_i(28).neg(), rat_i(28)),
        QuantElem::Fp8E4M3 => (rat_i(448).neg(), rat_i(448)),
        QuantElem::Fp8E5M2 | QuantElem::Fp8E5M2Fnuz => (rat_i(57344).neg(), rat_i(57344)),
        QuantElem::Fp8E4M3Fnuz => (rat_i(240).neg(), rat_i(240)),
        QuantElem::Fp8E3M4 => {
            let lim = Rat::new(Int::from(31), Int::from(2)).unwrap_or_default();
            (lim.neg(), lim)
        }
        QuantElem::E8M0 => (
            Rat::new(Int::one(), Int::pow2(127)).unwrap_or_default(),
            Rat::from_int(Int::pow2(127)),
        ),
    }
}

fn rat_i(v: i64) -> Rat {
    Rat::from_int(Int::from(v))
}
