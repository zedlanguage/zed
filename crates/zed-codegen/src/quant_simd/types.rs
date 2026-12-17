//! Exhaustive quantized integer/sub-byte and `Fixed(m, n)` Q-format descriptors,
//! capability requirements, and fail-closed lowering errors (`R7-02b/quant-lut`,
//! `design/04-05 §§5, 6.1`).

#![forbid(unsafe_code)]

use thiserror::Error;

use crate::CodegenError;
use crate::strategy::TargetKind;

/// Canonical BLAKE3 domain tag for [`super::plan::QuantKernelPlan::plan_digest`].
pub const QUANT_KERNEL_PLAN_DOMAIN: &str = "zed.codegen.quant_kernel_plan.v1";

/// Bit-packing format for `#t1_58` BitNet ternary weights (`{-1, 0, +1}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TernaryPack {
    /// 2.0 bits/elem: 4 trits per byte (`0b00 => 0`, `0b01 => +1`, `0b10 => -1`, `0b11 => 0`).
    TwoBit,
    /// 1.6 bits/elem: 5 trits packed in base-3 per byte (`0..243`, digit `0 => -1, 1 => 0, 2 => +1`).
    Base3FivePerByte,
}

impl TernaryPack {
    /// Number of ternary weights packed into one byte (`4` or `5`).
    #[inline]
    #[must_use]
    pub const fn elems_per_byte(self) -> usize {
        match self {
            Self::TwoBit => 4,
            Self::Base3FivePerByte => 5,
        }
    }

    /// Canonical byte discriminant for BLAKE3 plan digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::TwoBit => 1,
            Self::Base3FivePerByte => 2,
        }
    }
}

/// 4-bit nibble-indexed sub-byte quantization alphabet lowered through 16-entry
/// SIMD `swizzle` (`PSHUFB`/`VPERMB`/`TBL`) lookup tables (`design/04-05 §6.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LutQuantFormat {
    /// `#t1_58` BitNet ternary: 2 trits (`{-1, 0, +1}`) per 4-bit nibble (4 per byte).
    T158Pair,
    /// `#i2` signed 2-bit (`[-2, 1]`): 2 elements per 4-bit nibble (4 per byte).
    I2Pair,
    /// `#u2` unsigned 2-bit (`[0, 3]`): 2 elements per 4-bit nibble (4 per byte).
    U2Pair,
    /// `#i4` signed 4-bit two's complement (`[-8, 7]`): 1 element per 4-bit nibble (2 per byte).
    I4,
    /// `#u4` unsigned 4-bit (`[0, 15]`): 1 element per 4-bit nibble (2 per byte).
    U4,
}

impl LutQuantFormat {
    /// Number of logical quantized elements represented by one 4-bit nibble (`1` or `2`).
    #[inline]
    #[must_use]
    pub const fn elems_per_nibble(self) -> usize {
        match self {
            Self::T158Pair | Self::I2Pair | Self::U2Pair => 2,
            Self::I4 | Self::U4 => 1,
        }
    }

    /// Number of logical quantized elements packed into one byte (`2` or `4`).
    #[inline]
    #[must_use]
    pub const fn elems_per_byte(self) -> usize {
        self.elems_per_nibble() * 2
    }

    /// Canonical byte discriminant for BLAKE3 plan digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::T158Pair => 1,
            Self::I2Pair => 2,
            Self::U2Pair => 3,
            Self::I4 => 4,
            Self::U4 => 5,
        }
    }

    /// Decodes a 2-bit code (`0..4`) for 2-bit formats (`T158Pair`, `I2Pair`, `U2Pair`).
    #[inline]
    #[must_use]
    pub const fn decode_two_bit(self, code: u8) -> i8 {
        match (self, code & 0x03) {
            (Self::T158Pair, 1) => 1,
            (Self::T158Pair, 2) => -1,
            (Self::T158Pair, _) => 0,
            (Self::I2Pair, 0) => 0,
            (Self::I2Pair, 1) => 1,
            (Self::I2Pair, 2) => -2,
            (Self::I2Pair, _) => -1,
            (Self::U2Pair, c) => c as i8,
            (Self::I4 | Self::U4, _) => 0,
        }
    }

    /// Decodes a 4-bit nibble (`0..16`) for 4-bit formats (`I4`, `U4`).
    #[inline]
    #[must_use]
    pub const fn decode_nibble_scalar(self, nib: u8) -> i8 {
        let n = nib & 0x0F;
        match self {
            Self::I4 => {
                if n >= 8 {
                    (n as i8) - 16
                } else {
                    n as i8
                }
            }
            Self::U4 => n as i8,
            Self::T158Pair | Self::I2Pair | Self::U2Pair => self.decode_two_bit(n),
        }
    }

    /// Decodes a 4-bit nibble into `(lane0, lane1)` weights (`lane1 == 0` for 4-bit formats).
    #[inline]
    #[must_use]
    pub const fn decode_nibble_weights(self, nib: u8) -> (i8, i8) {
        let n = nib & 0x0F;
        match self {
            Self::T158Pair | Self::I2Pair | Self::U2Pair => {
                (self.decode_two_bit(n & 0x03), self.decode_two_bit(n >> 2))
            }
            Self::I4 | Self::U4 => (self.decode_nibble_scalar(n), 0),
        }
    }
}

/// Sign combination for 8-bit wide widening `i32` (chunked `i64`) SIMD dot products.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Int8DotMode {
    /// Signed `i8` × signed `i8` -> `i32` accumulation (matches AArch64 `sdot` ISLE fold).
    SignedSigned,
    /// Signed `i8` × unsigned `u8` -> `i32` accumulation (matches x86 AVX-VNNI `vpdpbusd` ISLE fold).
    SignedUnsigned,
    /// Unsigned `u8` × unsigned `u8` -> `u32` accumulation (exact `i64` output).
    UnsignedUnsigned,
}

impl Int8DotMode {
    /// Canonical byte discriminant for BLAKE3 plan digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::SignedSigned => 1,
            Self::SignedUnsigned => 2,
            Self::UnsignedUnsigned => 3,
        }
    }
}

/// Physical signed integer storage width for a [`FixedFormat`] Q-format carrier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FixedStorage {
    /// 16-bit signed Q-format (`int_bits + frac_bits == 16`, e.g. `Q1.15`), 8 lanes in `I16X8`.
    I16,
    /// 32-bit signed Q-format (`int_bits + frac_bits == 32`, e.g. `Q9.23`, `Q16.16`), 4 lanes in `I32X4`.
    I32,
}

impl FixedStorage {
    /// Number of lanes per 128-bit Cranelift SIMD register (`8` or `4`).
    #[inline]
    #[must_use]
    pub const fn lanes_128(self) -> i64 {
        match self {
            Self::I16 => 8,
            Self::I32 => 4,
        }
    }
}

/// Signed exact Q-format fixed-point descriptor `Fixed(intBits: m, fracBits: n)`
/// (`design/04-05 §5`, scale `2^-n`, range `[-2^(m-1), 2^(m-1) - 2^-n]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FixedFormat {
    /// Signed integer bit count `m` (including sign bit; must be `>= 1`).
    pub int_bits: u8,
    /// Fractional scale bit count `n` (`0 <= n < total_bits`).
    pub frac_bits: u8,
}

impl FixedFormat {
    /// Standard 16-bit audio sample format `Q1.15` (`[-1.0, 1.0 - 2^-15]`).
    pub const Q1_15: Self = Self {
        int_bits: 1,
        frac_bits: 15,
    };
    /// Standard 32-bit accumulator format `Q9.23` (`[-256.0, 256.0 - 2^-23]`).
    pub const Q9_23: Self = Self {
        int_bits: 9,
        frac_bits: 23,
    };
    /// Standard 32-bit balanced format `Q16.16`.
    pub const Q16_16: Self = Self {
        int_bits: 16,
        frac_bits: 16,
    };

    /// Constructs and validates a `Fixed(int_bits, frac_bits)` descriptor.
    pub fn new(int_bits: u8, frac_bits: u8) -> Result<Self, QuantLowerError> {
        let fmt = Self {
            int_bits,
            frac_bits,
        };
        fmt.validate()?;
        Ok(fmt)
    }

    /// Validates that `int_bits >= 1` and `int_bits + frac_bits` is `16` or `32`.
    pub const fn validate(self) -> Result<(), QuantLowerError> {
        let total = (self.int_bits as u16) + (self.frac_bits as u16);
        if self.int_bits == 0 || (total != 16 && total != 32) {
            return Err(QuantLowerError::InvalidFixedFormat {
                int_bits: self.int_bits,
                frac_bits: self.frac_bits,
            });
        }
        Ok(())
    }

    /// Returns the physical storage width (`I16` or `I32`) for a validated format.
    #[inline]
    #[must_use]
    pub const fn storage(self) -> FixedStorage {
        if (self.int_bits as u16) + (self.frac_bits as u16) == 16 {
            FixedStorage::I16
        } else {
            FixedStorage::I32
        }
    }
}

/// Binary arithmetic operation lowered for [`FixedFormat`] SIMD kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FixedBinOp {
    /// Exact scaled addition (`a + b`).
    Add,
    /// Exact scaled subtraction (`a - b`).
    Sub,
    /// Widening multiply (`Qm.n * Qm.n -> Q2m.2n`) followed by unbiased ties-to-even shift by `n`.
    Mul,
}

impl FixedBinOp {
    /// Canonical byte discriminant for BLAKE3 plan digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Sub => 2,
            Self::Mul => 3,
        }
    }
}

/// Container narrowing/overflow policy for [`FixedFormat`] SIMD kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FixedOverflowMode {
    /// Exact wrapping narrowing (used when `zed-domains` statically proves zero overflow).
    WrappingExact,
    /// Signed saturating clamp to `[MIN, MAX]` of the storage width.
    Saturating,
}

impl FixedOverflowMode {
    /// Canonical byte discriminant for BLAKE3 plan digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::WrappingExact => 1,
            Self::Saturating => 2,
        }
    }
}

/// Exhaustive set of native Cranelift quantized and `Fixed(m, n)` SIMD kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum QuantKernelOp {
    /// `#i1` bit-packed binary XNOR + POPCNT dot product (`{-1, +1}`, 128 bits/iter).
    BinaryI1XnorDot,
    /// `#t1_58` BitNet ternary dot product (`TwoBit` 2.0b or `Base3FivePerByte` 1.6b) via `swizzle` LUTs.
    TernaryT158LutDot {
        /// Ternary bit-packing scheme (`TwoBit` or `Base3FivePerByte`).
        pack: TernaryPack,
    },
    /// 1D quantized dot product (`#t1_58`/`#i2`/`#u2`/`#i4`/`#u4`) decoded via 16-entry `swizzle` LUTs.
    QuantLutDot {
        /// Nibble-indexed quantized weight format.
        format: LutQuantFormat,
    },
    /// T-MAC dynamic split-`i16` `swizzle` (`PSHUFB`/`VPERMB`/`TBL`) LUT quantized matvec.
    QuantLutMatvec {
        /// Nibble-indexed quantized weight format (determines packing and LUT construction).
        format: LutQuantFormat,
    },
    /// `#i8`/`#u8` wide widening `i32` (chunked `i64`) dot product matching VNNI `vpdpbusd` / `sdot`.
    Int8WideDot {
        /// Sign combination (`SignedSigned`, `SignedUnsigned`, or `UnsignedUnsigned`).
        mode: Int8DotMode,
        /// When `true`, requires `target_profile(target).has_vnni_sdot`
        /// (fail-closed `TargetBlocker` otherwise).
        require_hw_vnni_sdot: bool,
    },
    /// Exact zero-FPU `Fixed(m, n)` SIMD elementwise arithmetic with unbiased ties-to-even shift rounding.
    FixedSimdBinOp {
        /// Validated Q-format (`int_bits + frac_bits` in `{16, 32}`).
        format: FixedFormat,
        /// Arithmetic operation (`Add`, `Sub`, or widening `Mul`).
        op: FixedBinOp,
        /// Overflow/narrowing policy (`WrappingExact` or `Saturating`).
        overflow: FixedOverflowMode,
    },
}

impl QuantKernelOp {
    /// Returns `true` iff this kernel relies on SIMD 16-byte shuffle LUTs (`PSHUFB`/`VPERMB`/`TBL`).
    #[inline]
    #[must_use]
    pub const fn requires_pshufb_tbl(self) -> bool {
        matches!(
            self,
            Self::TernaryT158LutDot { .. } | Self::QuantLutDot { .. } | Self::QuantLutMatvec { .. }
        )
    }

    /// Returns `true` iff this kernel requires native hardware VNNI/SDOT ISA support on the target.
    #[inline]
    #[must_use]
    pub const fn requires_hw_vnni_sdot(self) -> bool {
        matches!(
            self,
            Self::Int8WideDot {
                require_hw_vnni_sdot: true,
                ..
            }
        )
    }
}

/// Fail-closed validation, target capability, packing, or execution error for `quant_simd`.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum QuantLowerError {
    /// Exported symbol name was empty or contained invalid characters.
    #[error("invalid quantized SIMD kernel symbol: {reason}")]
    InvalidSymbol {
        /// Exact rejection reason.
        reason: &'static str,
    },
    /// Requested hardware capability is unavailable on `target` (`design/05-04 §5`).
    #[error("TargetBlocker on {target:?} for feature `{feature}`: {reason}")]
    TargetBlocker {
        /// Target rejecting the requested capability.
        target: TargetKind,
        /// Unsupported hardware feature name.
        feature: &'static str,
        /// Static explanation.
        reason: &'static str,
    },
    /// Non-affine Entry-10 XOR swizzle layout (`is_affine == false`) forbids contiguous SIMD loads.
    #[error("non-affine swizzle layout (is_affine=false) blocks contiguous SIMD lowering")]
    NonAffineSwizzleBlocked,
    /// Invalid `Fixed(intBits, fracBits)` specification.
    #[error(
        "invalid Fixed({int_bits}, {frac_bits}): int_bits must be >= 1 and total bits must be 16 or 32"
    )]
    InvalidFixedFormat {
        /// Supplied integer bit width.
        int_bits: u8,
        /// Supplied fractional bit width.
        frac_bits: u8,
    },
    /// Packed input data or quantization element value violated the format alphabet.
    #[error("invalid quantized pack data: {reason}")]
    InvalidPackData {
        /// Exact validation failure reason.
        reason: &'static str,
    },
    /// Runtime caller invoked a kernel with mismatched op variant or invalid slice lengths.
    #[error("quantized SIMD execution argument mismatch: {reason}")]
    ExecutionMismatch {
        /// Exact mismatch description.
        reason: &'static str,
    },
    /// Underlying Cranelift backend error.
    #[error("cranelift quantized SIMD codegen error: {0}")]
    Codegen(#[from] CodegenError),
}
