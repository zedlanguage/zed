//! Fixed-width (`i1`..`i128`, `u1`..`u128`) and balanced-ternary (`t1_58`)
//! integer descriptors unified with Zed's `int[lo..=hi]` lattice, plus exact
//! packed-bit memory, XNOR-popcount, balanced-ternary, INT4, FP4, and FP6 helpers.

#![forbid(unsafe_code)]

use std::fmt;

use crate::int::Int;

pub mod codecs;

pub use codecs::{
    dot_t1_58_2bit, pack_fp4_slice, pack_fp6_slice, pack_i1_bipolar, pack_i4_slice,
    pack_sub_byte_signed, pack_sub_byte_unsigned, pack_t1_58_2bit, pack_t1_58_base3,
    unpack_fp4_slice, unpack_fp6_slice, unpack_i1_bipolar, unpack_i4_slice, unpack_sub_byte_signed,
    unpack_sub_byte_unsigned, unpack_t1_58_2bit, unpack_t1_58_base3, xnor_popcount_dot_i1,
};

/// SIMD / vector lowering family for a fixed-width or sub-byte integer carrier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IntSimdKind {
    /// 1-bit binary (`i1`/`u1`): `XOR`/`XNOR` + `POPCNT` (`VPOPCNTD`, `bmma`).
    XnorPopcnt,
    /// Balanced ternary (`t1_58`): multiplier-free add/sub or `PSHUFB`/`VPERMB`/`TBL` LUT.
    TernaryLut,
    /// Sub-byte 2..7-bit integer: packed bit/nibble unpack or SIMD `swizzle` LUT.
    NibbleLut,
    /// 8-bit integer (`i8`/`u8`): `VPDPBUSD`, AMX-INT8, `SDOT`/`UDOT`, `dp4a`/`IMMA`.
    Int8Dot,
    /// Register-width integer (`9..=64` bits): native scalar & SIMD integer lanes.
    NativeScalar,
    /// Wide 65..128-bit integer (`i128`/`u128`): 128-bit register pair lowering.
    WidePair128,
}

/// GPU Tensor-Core matrix multiply-accumulate unit matching a packed integer width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TensorCoreMma {
    /// No dedicated Tensor-Core MMA format; widen to narrowest native carrier.
    None,
    /// 1-bit binary Tensor-Core MMA (`bmma.sync ... .b1.xor.popc`).
    Bmma1Bit,
    /// 4-bit integer Tensor-Core MMA (`mma.sync ... .s4` / `.u4`).
    ImmaInt4,
    /// 8-bit integer Tensor-Core MMA (`mma.sync` / `wgmma` / `tcgen05` `.s8` / `.u8`).
    ImmaInt8,
}

/// Fixed-width or sub-byte integer type unified with `int[lo..=hi]` (`docs/TODO.md §6.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntWidth {
    /// Two's-complement signed `i<N>` (`1 <= N <= 128`): `int[-2^(N-1) ..= 2^(N-1)-1]`.
    Signed(u8),
    /// Unsigned `u<N>` (`1 <= N <= 128`): `int[0 ..= 2^N - 1]`.
    Unsigned(u8),
    /// BitNet balanced ternary `t1_58`: `int[-1..=1]` (`{-1, 0, +1}`).
    TernaryT158,
}

/// Explicit packed memory, SIMD, and Tensor-Core ABI layout metadata for [`IntWidth`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct IntLayoutMeta {
    /// Logical width descriptor.
    pub width: IntWidth,
    /// Active bit width per element (`1..=128`; `2` for packed 2-bit `t1_58`).
    pub bit_width: u8,
    /// `true` for signed integers and balanced ternary `t1_58`.
    pub signed: bool,
    /// `true` iff this is balanced ternary `t1_58`.
    pub is_ternary: bool,
    /// Unpacked scalar register container width in bits (`8`, `16`, `32`, `64`, or `128`).
    pub register_bits: u8,
    /// Minimum alignment in bytes for packed array storage (`1..=16`).
    pub alignment_bytes: u8,
    /// `true` iff elements pack multiple values per byte (`bit_width < 8` or `t1_58`).
    pub is_sub_byte: bool,
    /// `true` iff direct scalar arithmetic requires widening / fused quantized lowering.
    pub storage_only: bool,
    /// SIMD lowering strategy.
    pub simd_kind: IntSimdKind,
    /// Matching GPU Tensor-Core MMA unit.
    pub tensor_core_mma: TensorCoreMma,
}

impl IntWidth {
    /// Standard named sub-byte and register-width integer types in canonical order.
    pub const NAMED_STANDARD: [Self; 25] = [
        Self::Signed(1),
        Self::Unsigned(1),
        Self::TernaryT158,
        Self::Signed(2),
        Self::Unsigned(2),
        Self::Signed(3),
        Self::Unsigned(3),
        Self::Signed(4),
        Self::Unsigned(4),
        Self::Signed(5),
        Self::Unsigned(5),
        Self::Signed(6),
        Self::Unsigned(6),
        Self::Signed(7),
        Self::Unsigned(7),
        Self::Signed(8),
        Self::Unsigned(8),
        Self::Signed(16),
        Self::Unsigned(16),
        Self::Signed(32),
        Self::Unsigned(32),
        Self::Signed(64),
        Self::Unsigned(64),
        Self::Signed(128),
        Self::Unsigned(128),
    ];

    /// Parses `i<N>`, `u<N>` (`1 <= N <= 128`, no leading zeros) or `t1_58`.
    #[must_use]
    pub fn parse(raw: &str) -> Option<Self> {
        if raw == "t1_58" {
            return Some(Self::TernaryT158);
        }
        let (signed, digits) = if let Some(rest) = raw.strip_prefix('i') {
            (true, rest)
        } else {
            (false, raw.strip_prefix('u')?)
        };
        if digits.is_empty()
            || digits.starts_with('0')
            || !digits.bytes().all(|b| b.is_ascii_digit())
        {
            return None;
        }
        let n: u8 = digits.parse().ok()?;
        if !(1..=128).contains(&n) {
            return None;
        }
        Some(if signed {
            Self::Signed(n)
        } else {
            Self::Unsigned(n)
        })
    }

    /// Returns the canonical surface spelling (`"i4"`, `"u128"`, `"t1_58"`, ...).
    #[must_use]
    pub fn canonical_name(self) -> String {
        match self {
            Self::Signed(n) => format!("i{}", Self::clamp_bit_width(n)),
            Self::Unsigned(n) => format!("u{}", Self::clamp_bit_width(n)),
            Self::TernaryT158 => "t1_58".to_owned(),
        }
    }

    const fn clamp_bit_width(n: u8) -> u8 {
        if n < 1 {
            1
        } else if n > 128 {
            128
        } else {
            n
        }
    }

    /// Returns the exact inclusive `(lo, hi)` domain bounds for Zed's `int[lo..=hi]` lattice.
    #[must_use]
    pub fn bounds(self) -> (Int, Int) {
        match self {
            Self::TernaryT158 => (Int::from(-1), Int::from(1)),
            Self::Signed(n) => {
                let half = Int::pow2(u16::from(Self::clamp_bit_width(n) - 1));
                (half.neg(), half.sub(&Int::one()))
            }
            Self::Unsigned(n) => {
                let limit = Int::pow2(u16::from(Self::clamp_bit_width(n)));
                (Int::zero(), limit.sub(&Int::one()))
            }
        }
    }

    /// Returns `true` iff `value` lies within `self`'s exact domain bounds.
    #[must_use]
    pub fn contains(self, value: &Int) -> bool {
        let (lo, hi) = self.bounds();
        value >= &lo && value <= &hi
    }

    /// Infers the narrowest packed [`IntWidth`] enclosing `[lo..=hi]`, if it fits in 128 bits.
    #[must_use]
    pub fn tightest_for_bounds(lo: &Int, hi: &Int) -> Option<Self> {
        if lo > hi {
            return None;
        }
        if !lo.is_negative() {
            let bits = hi.bit_len();
            if bits == 0 {
                return Some(Self::Unsigned(1));
            }
            return (bits <= 128).then_some(Self::Unsigned(bits as u8));
        }
        if *lo == Int::from(-1) && *hi == Int::from(1) {
            return Some(Self::TernaryT158);
        }
        let neg_mag = lo.neg().sub(&Int::one()).bit_len();
        let pos_mag = if hi.is_negative() { 0 } else { hi.bit_len() };
        let needed = neg_mag.max(pos_mag) + 1;
        (needed <= 128).then_some(Self::Signed(needed.max(1) as u8))
    }

    /// Returns explicit packed memory, SIMD, and Tensor-Core ABI layout metadata.
    #[must_use]
    pub const fn layout(self) -> IntLayoutMeta {
        let (bit_width, signed, is_ternary) = match self {
            Self::Signed(n) => (Self::clamp_bit_width(n), true, false),
            Self::Unsigned(n) => (Self::clamp_bit_width(n), false, false),
            Self::TernaryT158 => (2, true, true),
        };
        let register_bits = if bit_width <= 8 {
            8
        } else if bit_width <= 16 {
            16
        } else if bit_width <= 32 {
            32
        } else if bit_width <= 64 {
            64
        } else {
            128
        };
        let is_sub_byte = bit_width < 8 || is_ternary;
        let simd_kind = if is_ternary {
            IntSimdKind::TernaryLut
        } else if bit_width == 1 {
            IntSimdKind::XnorPopcnt
        } else if bit_width < 8 {
            IntSimdKind::NibbleLut
        } else if bit_width == 8 {
            IntSimdKind::Int8Dot
        } else if bit_width <= 64 {
            IntSimdKind::NativeScalar
        } else {
            IntSimdKind::WidePair128
        };
        let tensor_core_mma = if is_ternary {
            TensorCoreMma::None
        } else if bit_width == 1 {
            TensorCoreMma::Bmma1Bit
        } else if bit_width == 4 {
            TensorCoreMma::ImmaInt4
        } else if bit_width == 8 {
            TensorCoreMma::ImmaInt8
        } else {
            TensorCoreMma::None
        };
        IntLayoutMeta {
            width: self,
            bit_width,
            signed,
            is_ternary,
            register_bits,
            alignment_bytes: register_bits / 8,
            is_sub_byte,
            storage_only: is_sub_byte,
            simd_kind,
            tensor_core_mma,
        }
    }

    /// Minimum packed byte length to store `count` contiguous elements of `self`.
    #[must_use]
    pub const fn packed_bytes(self, count: usize) -> usize {
        let bits = match self {
            Self::Signed(n) | Self::Unsigned(n) => Self::clamp_bit_width(n) as usize,
            Self::TernaryT158 => 2,
        };
        count.saturating_mul(bits).div_ceil(8)
    }
}

impl fmt::Display for IntWidth {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.canonical_name())
    }
}
