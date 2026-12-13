//! Authoritative metadata specifications for the complete 15-format modern
//! CPU/GPU floating-point spectrum (`f128`..`f4e2m1` + `e8m0`).

#![forbid(unsafe_code)]

use std::fmt;

use crate::int::Int;
use crate::rat::Rat;

use super::spec_table::FORMAT_SPECS;

/// Canonical quiet NaN bit pattern for TensorFloat-32 (`tf32`, 19-bit).
pub const CANON_TF32_NAN_BITS: u32 = 0x3_fe00;
/// Canonical quiet NaN bit pattern for IEEE binary8 E4M3 (`f8e4m3`, with Inf).
pub const CANON_F8E4M3_NAN_BITS: u8 = 0x7c;
/// Canonical quiet NaN bit pattern for OCP MX / NVIDIA E4M3FN (`f8e4m3fn`).
pub const CANON_F8E4M3FN_NAN_BITS: u8 = 0x7f;
/// Canonical NaN bit pattern for AMD CDNA3 E4M3FNUZ (`f8e4m3fnuz`).
pub const CANON_F8E4M3FNUZ_NAN_BITS: u8 = 0x80;
/// Canonical quiet NaN bit pattern for IEEE / OCP MX E5M2 (`f8e5m2` / `bf8`).
pub const CANON_F8E5M2_NAN_BITS: u8 = 0x7e;
/// Canonical NaN bit pattern for AMD CDNA3 E5M2FNUZ (`f8e5m2fnuz`).
pub const CANON_F8E5M2FNUZ_NAN_BITS: u8 = 0x80;
/// Canonical NaN bit pattern for OCP MX pure-exponent block scale (`e8m0`).
pub const CANON_E8M0_NAN_BITS: u8 = 0xff;

/// Overflow rounding disposition when encoding values exceeding `max_finite`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OverflowMode {
    /// IEEE / non-saturating: overflow yields `±Inf` (if supported), `NaN` (FN/FNUZ),
    /// or clamps to `±max_finite` for finite-only formats without Inf or NaN (`f6*`, `f4*`).
    NonSaturate,
    /// OCP MX v1.0 saturating (`satfinite`): finite overflow clamps to `±max_finite`.
    Saturate,
}

/// NaN encoding rule for a floating-point format.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NanPolicy {
    /// IEEE 754 all-ones exponent with non-zero mantissa.
    IeeeExpAllOnes,
    /// OCP MX / NVIDIA FN: all-ones exponent AND all-ones mantissa only (`0x7F`/`0xFF`).
    AllOnesPayload,
    /// AMD CDNA3 FNUZ: negative-zero bit pattern `0x80` is the sole NaN.
    NegativeZero0x80,
    /// OCP MX `e8m0` scale-only carrier: `0xFF` is NaN.
    ScaleAllOnes0xFF,
    /// No NaN encoding exists (`f6e2m3`, `f6e3m2`, `f4e2m1`).
    None,
}

/// Complete 15-format modern CPU/GPU floating-point spectrum (`docs/TODO.md §6.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum FloatFormat {
    /// IEEE 754 binary128 (`f128`, 1-15-112).
    F128 = 0,
    /// IEEE 754 binary64 (`f64`, 1-11-52).
    F64 = 1,
    /// IEEE 754 binary32 (`f32`, 1-8-23).
    F32 = 2,
    /// NVIDIA TensorFloat-32 (`tf32`, 1-8-10, 19 active bits in 32-bit slot).
    Tf32 = 3,
    /// IEEE 754 binary16 (`f16`, 1-5-10).
    F16 = 4,
    /// Brain float16 (`bf16`, 1-8-7).
    Bf16 = 5,
    /// IEEE binary8 E4M3 with infinities (`f8e4m3`, 1-4-3, bias 7, max `±240`).
    F8E4M3 = 6,
    /// OCP MX v1.0 / NVIDIA Hopper-Blackwell E4M3FN (`f8e4m3fn`, 1-4-3, bias 7, max `±448`).
    F8E4M3Fn = 7,
    /// AMD CDNA3 E4M3FNUZ (`f8e4m3fnuz`, 1-4-3, bias 8, `0x80`=NaN, unsigned zero, max `±240`).
    F8E4M3Fnuz = 8,
    /// IEEE / OCP MX v1.0 E5M2 (`f8e5m2`, surface alias `bf8`, 1-5-2, bias 15, max `±57344`).
    F8E5M2 = 9,
    /// AMD CDNA3 E5M2FNUZ (`f8e5m2fnuz`, 1-5-2, bias 16, `0x80`=NaN, unsigned zero, max `±57344`).
    F8E5M2Fnuz = 10,
    /// OCP MX v1.0 FP6 E2M3 (`f6e2m3`, 1-2-3, bias 1, no Inf/NaN, max `±7.5`).
    F6E2M3 = 11,
    /// OCP MX v1.0 FP6 E3M2 (`f6e3m2`, 1-3-2, bias 3, no Inf/NaN, max `±28`).
    F6E3M2 = 12,
    /// OCP MX v1.0 / NVFP4 FP4 E2M1 (`f4e2m1`, 1-2-1, bias 1, no Inf/NaN, max `±6`).
    F4E2M1 = 13,
    /// OCP MX v1.0 pure-exponent shared block-scale carrier (`e8m0`, 0-8-0, bias 127).
    E8M0 = 14,
}

/// Complete static bit-layout, dynamic-range, rounding-error, and policy metadata
/// for one [`FloatFormat`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FloatFormatSpec {
    /// Format discriminant.
    pub format: FloatFormat,
    /// Canonical Zed surface type name.
    pub canonical_name: &'static str,
    /// Significant active bit width (`4`, `6`, `8`, `16`, `19`, `32`, `64`, `128`).
    pub total_bits: u8,
    /// Memory storage container width in bits (`4`, `6`, `8`, `16`, `32`, `64`, `128`).
    pub storage_bits: u8,
    /// Number of sign bits (`0` for `e8m0`, `1` for all signed formats).
    pub sign_bits: u8,
    /// Number of exponent bits.
    pub exp_bits: u8,
    /// Number of explicit trailing mantissa bits.
    pub mant_bits: u8,
    /// Exponent bias.
    pub bias: i32,
    /// Minimum normal unbiased exponent.
    pub emin: i32,
    /// Maximum normal unbiased exponent.
    pub emax: i32,
    /// Precision `p = mant_bits + 1`.
    pub precision: u16,
    /// `true` iff format encodes signed infinities.
    pub has_inf: bool,
    /// `true` iff format encodes NaN.
    pub has_nan: bool,
    /// `true` iff format distinguishes `-0.0` from `+0.0`.
    pub has_signed_zero: bool,
    /// `true` iff this is an AMD CDNA3 FNUZ unsigned-zero carrier.
    pub is_fnuz: bool,
    /// `true` iff direct scalar arithmetic is statically forbidden (`storageOnly`).
    pub storage_only: bool,
    /// NaN bit-pattern convention.
    pub nan_policy: NanPolicy,
    /// Canonical quiet NaN bit pattern (`0` when `!has_nan`).
    pub canon_nan_bits: u128,
    /// Positive infinity bit pattern (`None` when `!has_inf`).
    pub pos_inf_bits: Option<u128>,
    /// Negative infinity bit pattern (`None` when `!has_inf`).
    pub neg_inf_bits: Option<u128>,
    /// Exponent `k` such that IEEE unit roundoff is `u = 2^-k`.
    pub unit_roundoff_neg_exp2: u16,
    /// Exponent `k` such that subnormal half-ULP floor is `eta = 2^-k`.
    pub subnormal_eta_neg_exp2: u16,
    /// Unbiased exponent of the smallest positive subnormal (`emin - mant_bits`).
    pub min_pos_subnormal_exp: i32,
    /// Largest finite value representable in `f64` (`f64::INFINITY` for `f128` > `f64::MAX`).
    pub max_finite_f64: f64,
}

impl FloatFormat {
    /// All 15 canonical floating-point formats in descending precision / catalog order.
    pub const ALL: [Self; 15] = [
        Self::F128,
        Self::F64,
        Self::F32,
        Self::Tf32,
        Self::F16,
        Self::Bf16,
        Self::F8E4M3,
        Self::F8E4M3Fn,
        Self::F8E4M3Fnuz,
        Self::F8E5M2,
        Self::F8E5M2Fnuz,
        Self::F6E2M3,
        Self::F6E3M2,
        Self::F4E2M1,
        Self::E8M0,
    ];

    /// Stable byte tag (`0..=14`) for ZIR/wire/digest serialization.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        self as u8
    }

    /// Reconstructs a [`FloatFormat`] from its stable byte tag (`0..=14`).
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::F128),
            1 => Some(Self::F64),
            2 => Some(Self::F32),
            3 => Some(Self::Tf32),
            4 => Some(Self::F16),
            5 => Some(Self::Bf16),
            6 => Some(Self::F8E4M3),
            7 => Some(Self::F8E4M3Fn),
            8 => Some(Self::F8E4M3Fnuz),
            9 => Some(Self::F8E5M2),
            10 => Some(Self::F8E5M2Fnuz),
            11 => Some(Self::F6E2M3),
            12 => Some(Self::F6E3M2),
            13 => Some(Self::F4E2M1),
            14 => Some(Self::E8M0),
            _ => None,
        }
    }

    /// Parses a surface floating-point format name (including documented alias `"bf8"` -> `f8e5m2`).
    #[must_use]
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "f128" => Some(Self::F128),
            "f64" => Some(Self::F64),
            "f32" => Some(Self::F32),
            "tf32" => Some(Self::Tf32),
            "f16" => Some(Self::F16),
            "bf16" => Some(Self::Bf16),
            "f8e4m3" => Some(Self::F8E4M3),
            "f8e4m3fn" => Some(Self::F8E4M3Fn),
            "f8e4m3fnuz" => Some(Self::F8E4M3Fnuz),
            "f8e5m2" | "bf8" => Some(Self::F8E5M2),
            "f8e5m2fnuz" => Some(Self::F8E5M2Fnuz),
            "f6e2m3" => Some(Self::F6E2M3),
            "f6e3m2" => Some(Self::F6E3M2),
            "f4e2m1" => Some(Self::F4E2M1),
            "e8m0" => Some(Self::E8M0),
            _ => None,
        }
    }

    /// Returns the canonical Zed surface type name for this format.
    #[must_use]
    pub const fn canonical_name(self) -> &'static str {
        self.spec().canonical_name
    }

    /// Returns `true` for the four legacy core IEEE carriers (`f16`, `bf16`, `f32`, `f64`).
    #[must_use]
    pub const fn is_core_ieee(self) -> bool {
        matches!(self, Self::F16 | Self::Bf16 | Self::F32 | Self::F64)
    }

    /// Returns `true` iff this format is an AMD CDNA3 FNUZ unsigned-zero format.
    #[must_use]
    pub const fn is_fnuz(self) -> bool {
        matches!(self, Self::F8E4M3Fnuz | Self::F8E5M2Fnuz)
    }

    /// Returns `true` iff direct scalar arithmetic is statically forbidden (`storageOnly`).
    #[must_use]
    pub const fn is_storage_only(self) -> bool {
        matches!(
            self,
            Self::F6E2M3 | Self::F6E3M2 | Self::F4E2M1 | Self::E8M0
        )
    }

    /// Returns the recommended mixed-precision accumulator format for dot/GEMM operations.
    #[must_use]
    pub const fn preferred_accumulator(self) -> Self {
        match self {
            Self::F128 => Self::F128,
            Self::F64 => Self::F64,
            _ => Self::F32,
        }
    }

    /// Exact static format specification (`O(1)` const table lookup).
    #[inline]
    #[must_use]
    pub const fn spec(self) -> FloatFormatSpec {
        FORMAT_SPECS[self as usize]
    }

    /// Exact rational unit roundoff `u = 2^-p` for `FPTaylor` error-bound proofs.
    #[must_use]
    pub fn unit_roundoff_rat(self) -> Rat {
        Rat::new(Int::one(), Int::pow2(self.spec().unit_roundoff_neg_exp2)).unwrap_or_default()
    }

    /// Exact rational machine epsilon `eps = 2^-(p-1) = 2*u`.
    #[must_use]
    pub fn machine_epsilon_rat(self) -> Rat {
        Rat::new(Int::one(), Int::pow2(u16::from(self.spec().mant_bits))).unwrap_or_default()
    }

    /// Exact rational subnormal underflow half-ULP floor `eta`.
    #[must_use]
    pub fn abs_floor_rat(self) -> Rat {
        Rat::new(Int::one(), Int::pow2(self.spec().subnormal_eta_neg_exp2)).unwrap_or_default()
    }

    /// Exact rational maximum finite value representable in this format.
    #[must_use]
    pub fn max_finite_rat(self) -> Rat {
        match self {
            Self::F128 => Rat::from_int(Int::pow2(113).sub(&Int::one()).mul(&Int::pow2(16_271))),
            Self::F64 => Rat::from_int(Int::pow2(53).sub(&Int::one()).mul(&Int::pow2(971))),
            Self::F32 => Rat::from_int(Int::pow2(24).sub(&Int::one()).mul(&Int::pow2(104))),
            Self::Tf32 => Rat::from_int(Int::pow2(11).sub(&Int::one()).mul(&Int::pow2(117))),
            Self::F16 => Rat::from_int(Int::from(65_504)),
            Self::Bf16 => Rat::from_int(Int::from(255).mul(&Int::pow2(120))),
            Self::F8E4M3 | Self::F8E4M3Fnuz => Rat::from_int(Int::from(240)),
            Self::F8E4M3Fn => Rat::from_int(Int::from(448)),
            Self::F8E5M2 | Self::F8E5M2Fnuz => Rat::from_int(Int::from(57_344)),
            Self::F6E2M3 => Rat::new(Int::from(15), Int::from(2)).unwrap_or_default(),
            Self::F6E3M2 => Rat::from_int(Int::from(28)),
            Self::F4E2M1 => Rat::from_int(Int::from(6)),
            Self::E8M0 => Rat::from_int(Int::pow2(127)),
        }
    }

    /// Returns the exact unbiased binary exponent `e` of `ulp(value)` (`ulp = 2^e`),
    /// avoiding `f64` underflow for `f128` subnormals (`None` for non-finite inputs).
    #[must_use]
    pub fn ulp_exp_at(self, value: f64) -> Option<i32> {
        if !value.is_finite() {
            return None;
        }
        let s = self.spec();
        let ax = value.abs();
        let exact_exp = if ax == 0.0 {
            s.emin
        } else {
            let bits = ax.to_bits();
            let exp_raw = ((bits >> 52) & 0x7ff) as i32;
            if exp_raw != 0 {
                exp_raw - 1023
            } else {
                let frac = bits & ((1u64 << 52) - 1);
                -1022 - ((frac.leading_zeros() as i32) - 11)
            }
        };
        if self == Self::E8M0 {
            return Some(exact_exp.clamp(s.emin, s.emax));
        }
        let exp = exact_exp.max(s.emin);
        Some(exp - i32::from(s.mant_bits))
    }

    /// Returns the ULP spacing at `value` as `f64` (`None` for non-finite inputs).
    #[must_use]
    pub fn ulp_at(self, value: f64) -> Option<f64> {
        self.ulp_exp_at(value).map(|e| 2.0_f64.powi(e))
    }
}

impl fmt::Display for FloatFormat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.canonical_name())
    }
}
