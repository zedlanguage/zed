//! Overflow-checked Q-format fixed-point specifications (`Fixed(m, n)` / `UFixed(m, n)`),
//! exact widening rules, and bit-exact unbiased ties-to-even shift rounding
//! (`design/04-05 §5`).

#![forbid(unsafe_code)]

use std::fmt;

use zed_hash::{Digest, Domain, Hasher};
use zed_num::{Int, Rat};

use super::{DOM_TAG_FIXED_SPEC, MAX_FIXED_TOTAL_BITS, QuantTypeError};

/// Minimal integer storage container backing a [`FixedSpec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FixedStorage {
    /// Signed 8-bit integer (`i8`).
    I8,
    /// Unsigned 8-bit integer (`u8`).
    U8,
    /// Signed 16-bit integer (`i16`).
    I16,
    /// Unsigned 16-bit integer (`u16`).
    U16,
    /// Signed 32-bit integer (`i32`).
    I32,
    /// Unsigned 32-bit integer (`u32`).
    U32,
    /// Signed 64-bit integer (`i64`).
    I64,
    /// Unsigned 64-bit integer (`u64`).
    U64,
    /// Signed 128-bit integer (`i128`).
    I128,
    /// Unsigned 128-bit integer (`u128`).
    U128,
}

impl FixedStorage {
    /// Returns the bit width of this storage container (`8`, `16`, `32`, `64`, or `128`).
    #[must_use]
    pub const fn bits(self) -> u16 {
        match self {
            Self::I8 | Self::U8 => 8,
            Self::I16 | Self::U16 => 16,
            Self::I32 | Self::U32 => 32,
            Self::I64 | Self::U64 => 64,
            Self::I128 | Self::U128 => 128,
        }
    }

    /// Returns `true` iff this storage container is signed.
    #[must_use]
    pub const fn is_signed(self) -> bool {
        matches!(
            self,
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::I128
        )
    }

    /// Returns the surface type name (`"i8"`..`"u128"`).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::I8 => "i8",
            Self::U8 => "u8",
            Self::I16 => "i16",
            Self::U16 => "u16",
            Self::I32 => "i32",
            Self::U32 => "u32",
            Self::I64 => "i64",
            Self::U64 => "u64",
            Self::I128 => "i128",
            Self::U128 => "u128",
        }
    }
}

/// Canonical Q-format fixed-point type descriptor (`Fixed(intBits: m, fracBits: n)`
/// or `UFixed(intBits: m, fracBits: n)`, scale `2^-n`).
///
/// Signed `Qm.n` spans `[-2^(m-1), 2^(m-1) - 2^-n]`; unsigned `UQm.n` spans
/// `[0, 2^m - 2^-n]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FixedSpec {
    /// Integer bits `m` (includes the sign bit when `signed == true`, so `m >= 1`).
    pub int_bits: u16,
    /// Fractional bits `n` (quantum = `2^-n`).
    pub frac_bits: u16,
    /// `true` for signed `Fixed`, `false` for unsigned `UFixed`.
    pub signed: bool,
}

impl FixedSpec {
    /// Validates and constructs a [`FixedSpec`].
    pub fn new(int_bits: u16, frac_bits: u16, signed: bool) -> Result<Self, QuantTypeError> {
        if signed && int_bits == 0 {
            return Err(QuantTypeError::SignedMissingSignBit { int_bits });
        }
        let total = u32::from(int_bits) + u32::from(frac_bits);
        if total == 0 || total > u32::from(MAX_FIXED_TOTAL_BITS) {
            return Err(QuantTypeError::InvalidFixedWidth { total_bits: total });
        }
        Ok(Self {
            int_bits,
            frac_bits,
            signed,
        })
    }

    /// Shorthand for signed `Fixed(intBits: m, fracBits: n)`.
    pub fn signed(int_bits: u16, frac_bits: u16) -> Result<Self, QuantTypeError> {
        Self::new(int_bits, frac_bits, true)
    }

    /// Shorthand for unsigned `UFixed(intBits: m, fracBits: n)`.
    pub fn unsigned(int_bits: u16, frac_bits: u16) -> Result<Self, QuantTypeError> {
        Self::new(int_bits, frac_bits, false)
    }

    /// Total bit width `m + n`.
    #[must_use]
    pub const fn total_bits(self) -> u16 {
        self.int_bits + self.frac_bits
    }

    /// Minimal power-of-two hardware integer storage container holding `m + n` bits.
    #[must_use]
    pub const fn storage(self) -> FixedStorage {
        let bits = self.total_bits();
        match (self.signed, bits) {
            (true, 0..=8) => FixedStorage::I8,
            (false, 0..=8) => FixedStorage::U8,
            (true, 9..=16) => FixedStorage::I16,
            (false, 9..=16) => FixedStorage::U16,
            (true, 17..=32) => FixedStorage::I32,
            (false, 17..=32) => FixedStorage::U32,
            (true, 33..=64) => FixedStorage::I64,
            (false, 33..=64) => FixedStorage::U64,
            (true, _) => FixedStorage::I128,
            (false, _) => FixedStorage::U128,
        }
    }

    /// Minimum representable scaled raw integer (`-2^(m+n-1)` signed, `0` unsigned).
    #[must_use]
    pub fn min_raw(self) -> Int {
        if self.signed {
            Int::pow2(self.total_bits() - 1).neg()
        } else {
            Int::zero()
        }
    }

    /// Maximum representable scaled raw integer (`2^(m+n-1) - 1` signed, `2^(m+n) - 1` unsigned).
    #[must_use]
    pub fn max_raw(self) -> Int {
        if self.signed {
            Int::pow2(self.total_bits() - 1).sub(&Int::one())
        } else {
            Int::pow2(self.total_bits()).sub(&Int::one())
        }
    }

    /// Exact quantum (1 ULP = `2^-frac_bits`).
    #[must_use]
    pub fn ulp(self) -> Rat {
        Rat::new(Int::one(), Int::pow2(self.frac_bits)).unwrap_or_default()
    }

    /// Minimum representable exact rational value (`-2^(m-1)` signed, `0` unsigned).
    #[must_use]
    pub fn min_rat(self) -> Rat {
        Rat::new(self.min_raw(), Int::pow2(self.frac_bits)).unwrap_or_default()
    }

    /// Maximum representable exact rational value (`2^(m-1) - 2^-n` signed, `2^m - 2^-n` unsigned).
    #[must_use]
    pub fn max_rat(self) -> Rat {
        Rat::new(self.max_raw(), Int::pow2(self.frac_bits)).unwrap_or_default()
    }

    /// Returns `true` iff exact scaled integer `raw` lies within `[min_raw, max_raw]`.
    #[must_use]
    pub fn contains_raw(self, raw: &Int) -> bool {
        *raw >= self.min_raw() && *raw <= self.max_raw()
    }

    /// Returns `true` iff exact rational `val` lies within `[min_rat, max_rat]`.
    #[must_use]
    pub fn contains_rat(self, val: &Rat) -> bool {
        *val >= self.min_rat() && *val <= self.max_rat()
    }

    /// Exact widening intermediate product format (`Qm1.n1 * Qm2.n2 -> Q(m1+m2).(n1+n2)`
    /// for same-signedness operands; adds 1 sign bit for mixed signed/unsigned).
    pub fn mul_widened(self, rhs: Self) -> Result<Self, QuantTypeError> {
        let signed = self.signed || rhs.signed;
        let extra = u16::from(self.signed != rhs.signed);
        let int_bits = self
            .int_bits
            .saturating_add(rhs.int_bits)
            .saturating_add(extra);
        let frac_bits = self.frac_bits.saturating_add(rhs.frac_bits);
        Self::new(int_bits, frac_bits, signed)
    }

    /// Exact aligned non-overflowing sum/difference format (`max(n1, n2)` fractional bits).
    pub fn add_sub_widened(self, rhs: Self, is_sub: bool) -> Result<Self, QuantTypeError> {
        let signed = self.signed || rhs.signed || is_sub;
        let frac_bits = self.frac_bits.max(rhs.frac_bits);
        let lhs_int = if signed && !self.signed {
            self.int_bits.saturating_add(1)
        } else {
            self.int_bits
        };
        let rhs_int = if signed && !rhs.signed {
            rhs.int_bits.saturating_add(1)
        } else {
            rhs.int_bits
        };
        let int_bits = lhs_int.max(rhs_int).saturating_add(1);
        Self::new(int_bits, frac_bits, signed)
    }

    /// Domain-separated BLAKE3 content hash under `Domain::Type`.
    #[must_use]
    pub fn content_hash(self) -> Digest {
        let mut h = Hasher::new(Domain::Type);
        self.write_hash(&mut h);
        h.finish()
    }

    /// Writes this [`FixedSpec`] injectively into `h`.
    pub fn write_hash(self, h: &mut Hasher) {
        h.write_tag(DOM_TAG_FIXED_SPEC);
        h.write_u32(u32::from(self.int_bits));
        h.write_u32(u32::from(self.frac_bits));
        h.write_bool(self.signed);
    }
}

impl fmt::Display for FixedSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = if self.signed { "Fixed" } else { "UFixed" };
        write!(
            f,
            "{name}(intBits: {}, fracBits: {})",
            self.int_bits, self.frac_bits
        )
    }
}

/// Bit-exact unbiased round-to-nearest ties-to-even arithmetic right shift by `shift` bits
/// (`design/04-05 §5`: rounds `acc / 2^shift` to the nearest integer, ties to even).
///
/// Exact formula over Euclidean floor division `q = floor(acc / 2^shift)`:
/// `floor((acc + (2^(shift - 1) - 1) + (q & 1)) / 2^shift)` for `shift > 0`,
/// and `acc` unchanged for `shift == 0`.
#[must_use]
pub fn shift_round_ties_to_even(acc: &Int, shift: u16) -> Int {
    if shift == 0 {
        return acc.clone();
    }
    let denom = Int::pow2(shift);
    let q = acc.div_floor(&denom).unwrap_or_default();
    let half_minus_one = Int::pow2(shift - 1).sub(&Int::one());
    let tie_bias = if q.is_odd() { Int::one() } else { Int::zero() };
    let adjusted = acc.add(&half_minus_one).add(&tie_bias);
    adjusted.div_floor(&denom).unwrap_or_default()
}

/// Quantizes an exact rational `val` into `spec`'s scaled raw integer using unbiased
/// ties-to-even rounding, returning [`QuantTypeError::FixedValueOverflow`] on overflow.
pub fn quantize_rat_ties_to_even(val: &Rat, spec: FixedSpec) -> Result<Int, QuantTypeError> {
    let scaled = val.mul(&Rat::from_int(Int::pow2(spec.frac_bits)));
    let raw = round_rat_ties_to_even(&scaled);
    if !spec.contains_raw(&raw) {
        return Err(QuantTypeError::FixedValueOverflow {
            value: raw.to_string(),
            spec: spec.to_string(),
        });
    }
    Ok(raw)
}

/// Exact aligned addition of two fixed-point raw values into `dst`, checking overflow.
pub fn fixed_add_exact(
    a: &Int,
    a_spec: FixedSpec,
    b: &Int,
    b_spec: FixedSpec,
    dst: FixedSpec,
) -> Result<Int, QuantTypeError> {
    fixed_add_sub_inner(a, a_spec, b, b_spec, dst, false)
}

/// Exact aligned subtraction `a - b` of two fixed-point raw values into `dst`, checking overflow.
pub fn fixed_sub_exact(
    a: &Int,
    a_spec: FixedSpec,
    b: &Int,
    b_spec: FixedSpec,
    dst: FixedSpec,
) -> Result<Int, QuantTypeError> {
    fixed_add_sub_inner(a, a_spec, b, b_spec, dst, true)
}

fn fixed_add_sub_inner(
    a: &Int,
    a_spec: FixedSpec,
    b: &Int,
    b_spec: FixedSpec,
    dst: FixedSpec,
    is_sub: bool,
) -> Result<Int, QuantTypeError> {
    let hi_frac = a_spec.frac_bits.max(b_spec.frac_bits).max(dst.frac_bits);
    let a_aligned = a.mul(&Int::pow2(hi_frac - a_spec.frac_bits));
    let b_aligned = b.mul(&Int::pow2(hi_frac - b_spec.frac_bits));
    let sum = if is_sub {
        a_aligned.sub(&b_aligned)
    } else {
        a_aligned.add(&b_aligned)
    };
    let shift = hi_frac - dst.frac_bits;
    let rounded = shift_round_ties_to_even(&sum, shift);
    if !dst.contains_raw(&rounded) {
        return Err(QuantTypeError::FixedValueOverflow {
            value: rounded.to_string(),
            spec: dst.to_string(),
        });
    }
    Ok(rounded)
}

/// Exact widening fixed-point multiplication (`a * b` in `Q(m1+m2).(n1+n2)`) followed by
/// unbiased ties-to-even shift rounding into `dst`, checking overflow.
pub fn fixed_mul_round_ties_to_even(
    a: &Int,
    a_spec: FixedSpec,
    b: &Int,
    b_spec: FixedSpec,
    dst: FixedSpec,
) -> Result<Int, QuantTypeError> {
    let prod = a.mul(b);
    let prod_frac = u32::from(a_spec.frac_bits) + u32::from(b_spec.frac_bits);
    let dst_frac = u32::from(dst.frac_bits);
    let rounded = if prod_frac >= dst_frac {
        let shift = u16::try_from(prod_frac - dst_frac).unwrap_or(u16::MAX);
        shift_round_ties_to_even(&prod, shift)
    } else {
        let lshift = u16::try_from(dst_frac - prod_frac).unwrap_or(u16::MAX);
        prod.mul(&Int::pow2(lshift))
    };
    if !dst.contains_raw(&rounded) {
        return Err(QuantTypeError::FixedValueOverflow {
            value: rounded.to_string(),
            spec: dst.to_string(),
        });
    }
    Ok(rounded)
}

fn round_rat_ties_to_even(r: &Rat) -> Int {
    let q = r.floor();
    let rem = r.sub(&Rat::from_int(q.clone()));
    let half = Rat::new(Int::one(), Int::from(2)).unwrap_or_default();
    if rem > half || (rem == half && q.is_odd()) {
        q.add(&Int::one())
    } else {
        q
    }
}
