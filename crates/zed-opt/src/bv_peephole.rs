//! Verified `i64` machine-word peephole / superoptimizer rewrite catalog (`Step 9C`, `docs/TODO.md` §6.2).
//!
//! Each [`BvPeepholeRule`] rewrites a machine operation into a cheaper branch-free, division-free
//! right-hand side backed by a `--trust=0` Lean theorem in `verify/lean/ZedVerify.lean`
//! ([`BvPeepholeRule::lean_theorem`]). Soundness is a refinement on [`BvPeepholeRule::admits`].

#![forbid(unsafe_code)]

/// Operands of one peephole site (`x`, optional `y`, and select condition `cond`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BvOperands {
    /// Primary operand (dividend / multiplicand / select `then` value).
    pub x: i64,
    /// Secondary operand (select `else` value / min / max / average operand).
    pub y: i64,
    /// Select condition bit.
    pub cond: bool,
}

impl BvOperands {
    /// Operands for a unary-on-`x` rule.
    #[must_use]
    pub const fn unary(x: i64) -> Self {
        Self::binary(x, 0)
    }

    /// Operands for a binary `(x, y)` rule.
    #[must_use]
    pub const fn binary(x: i64, y: i64) -> Self {
        Self { x, y, cond: false }
    }
}

/// Division / remainder flavour of a constant-divisor source operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BvDivKind {
    /// Unsigned (`div`/`udiv`, operands reinterpreted as `u64`).
    Unsigned,
    /// Signed truncating (`idiv`/`sdiv`, traps on `i64::MIN / -1`).
    SignedTrunc,
    /// Zed's Euclidean `div` / `mod` (remainder always `>= 0`).
    Euclid,
}

/// One verified peephole rewrite (all shift amounts are bit positions).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BvPeepholeRule {
    /// `x * (1 + 2^shift) -> x + (x << shift)` (`lea`), `shift ∈ {1, 2, 3}`.
    MulLea {
        /// Scale exponent (`1`, `2`, or `3`).
        shift: u8,
    },
    /// `x * (2^shift - 1) -> (x << shift) - x`, `shift ∈ 2..=63`.
    MulPow2MinusOne {
        /// Shift exponent (`2..=63`).
        shift: u8,
    },
    /// `x * 2^k -> x << k` (wrapping), `k <= 63`.
    MulPow2Shl {
        /// Power-of-two exponent.
        k: u8,
    },
    /// Unsigned `x / 2^k -> x >>> k`, `k <= 63`.
    UDivPow2Shr {
        /// Power-of-two exponent.
        k: u8,
    },
    /// Unsigned `x % 2^k -> x & (2^k - 1)`, `k <= 63`.
    URemPow2Mask {
        /// Power-of-two exponent.
        k: u8,
    },
    /// Euclidean `x div 2^k -> x >> k` (arithmetic), valid for every `x`, `k <= 62`.
    DivEuclidPow2Sar {
        /// Power-of-two exponent.
        k: u8,
    },
    /// Euclidean `x mod 2^k -> x & (2^k - 1)`, valid for every `x`, `k <= 62`.
    RemEuclidPow2Mask {
        /// Power-of-two exponent.
        k: u8,
    },
    /// Range-proved signed `x / 2^k -> x >>> k` when `x >= 0`, `k <= 62`.
    SDivPow2NonNeg {
        /// Power-of-two exponent.
        k: u8,
    },
    /// Range-proved signed `x % 2^k -> x & (2^k - 1)` when `x >= 0`, `k <= 62`.
    SRemPow2NonNeg {
        /// Power-of-two exponent.
        k: u8,
    },
    /// Congruence-proved exact signed `x / 2^k -> x >> k` when `x ≡ 0 (mod 2^k)`, `k <= 62`.
    SDivPow2ExactSar {
        /// Power-of-two exponent.
        k: u8,
    },
    /// Signed `x / -1 -> -x` (wrapping; total where `idiv` traps on `i64::MIN`).
    SDivNegOne,
    /// Range-proved remainder identity `x mod d -> x` when `d > 0` and `0 <= x < d`.
    RemBoundedId {
        /// Positive divisor `d > 0`.
        d: i64,
    },
    /// Branchless `@cryptosafe` select `c ? x : y -> y ^ ((x ^ y) & -c)`.
    CtSelectMask,
    /// Branchless wrapping `|x| -> (x ^ (x >> 63)) - (x >> 63)` (`|i64::MIN| = i64::MIN`).
    AbsBranchless,
    /// Range-proved `|x| -> x` when `x >= 0`.
    AbsNonNegId,
    /// Range-proved wrapping `|x| -> -x` when `x <= 0`.
    AbsNonPosNeg,
    /// Overflow-free `@cryptosafe` branchless `min(x, y)`.
    CtMinBranchless,
    /// Overflow-free `@cryptosafe` branchless `max(x, y)`.
    CtMaxBranchless,
    /// Overflow-free `@cryptosafe` branchless floor average `(x & y) + ((x ^ y) >> 1)`.
    CtAvgFloorBranchless,
    /// Overflow-free `@cryptosafe` branchless ceil average `(x | y) - ((x ^ y) >> 1)`.
    CtAvgCeilBranchless,
    /// Overflow-free unsigned floor average `(x & y) + ((x ^ y) >>> 1)`.
    UAvgFloorBranchless,
    /// Overflow-free unsigned ceil average `(x | y) - ((x ^ y) >>> 1)`.
    UAvgCeilBranchless,
    /// Branchless unsigned saturating add `s | -(s <u x)` (`s = x + y`).
    UAddSatBranchless,
    /// Branchless unsigned saturating sub `d & -(d <=u x)` (`d = x - y`).
    USubSatBranchless,
    /// Branchless signed signum `(x >> 63) | ((-x) >>> 63)` in `{-1, 0, +1}`.
    SignumBranchless,
    /// Branchless `@cryptosafe` non-zero mask `(x | -x) >> 63` (`-1` iff `x != 0`).
    CtNeZeroMask,
    /// BMI1 `blsr` identity `x ^ (x & -x) -> x & (x - 1)` (clear lowest set bit).
    ClearLowestSetBit,
}

/// Every Lean theorem backing the catalog (including edge-case and refutation lemmas).
pub const BV_PEEPHOLE_LEAN_THEOREMS: &[&str] = &[
    "peep_mul_lea3",
    "peep_mul_lea5",
    "peep_mul_lea9",
    "peep_mul_pow2_minus_one",
    "peep_mul_pow2_shl",
    "peep_udiv_pow2_shr",
    "peep_urem_pow2_mask",
    "peep_div_euclid_pow2_sar",
    "peep_rem_euclid_pow2_mask",
    "peep_sdiv_pow2_nonneg",
    "peep_srem_pow2_nonneg",
    "peep_sdiv_pow2_exact_sar",
    "peep_sdiv_neg_one",
    "peep_rem_bounded_id",
    "peep_neg_int_min",
    "peep_sdiv_int_min_neg_one",
    "peep_select_mask",
    "peep_abs_branchless",
    "peep_abs_nonneg_id",
    "peep_abs_nonpos_neg",
    "peep_ct_min_branchless",
    "peep_ct_max_branchless",
    "peep_ct_avg_floor_branchless",
    "peep_ct_avg_ceil_branchless",
    "peep_uavg_floor_branchless",
    "peep_uavg_ceil_branchless",
    "peep_uadd_sat_branchless",
    "peep_usub_sat_branchless",
    "peep_signum_branchless",
    "peep_ct_ne_zero_mask",
    "peep_clear_lowest_set_bit",
    "peep_range_check_unsigned_fold",
    "peep_abs_int_min_negative",
    "peep_sdiv_ne_sar_refuted",
];

const fn pow2_exponent(c: i64) -> Option<u8> {
    let u = c.cast_unsigned();
    if u != 0 && u & (u - 1) == 0 {
        Some(u.trailing_zeros() as u8)
    } else {
        None
    }
}

const fn low_mask(k: u8) -> i64 {
    ((1u64 << k) - 1).cast_signed()
}

const fn ct_signed_lt_mask(x: i64, y: i64) -> i64 {
    let d = x.wrapping_sub(y);
    (d ^ ((x ^ y) & (d ^ x))) >> 63
}

const fn exact_savg(x: i64, y: i64, bias: i128) -> i64 {
    ((x as i128 + y as i128 + bias) >> 1) as i64
}

const fn exact_uavg(x: u64, y: u64, bias: u128) -> i64 {
    (((x as u128 + y as u128 + bias) >> 1) as u64).cast_signed()
}

impl BvPeepholeRule {
    /// Name of the machine-checked `verify/lean/ZedVerify.lean` theorem.
    #[must_use]
    pub const fn lean_theorem(self) -> &'static str {
        match self {
            Self::MulLea { shift: 1 } => "peep_mul_lea3",
            Self::MulLea { shift: 2 } => "peep_mul_lea5",
            Self::MulLea { .. } => "peep_mul_lea9",
            Self::MulPow2MinusOne { .. } => "peep_mul_pow2_minus_one",
            Self::MulPow2Shl { .. } => "peep_mul_pow2_shl",
            Self::UDivPow2Shr { .. } => "peep_udiv_pow2_shr",
            Self::URemPow2Mask { .. } => "peep_urem_pow2_mask",
            Self::DivEuclidPow2Sar { .. } => "peep_div_euclid_pow2_sar",
            Self::RemEuclidPow2Mask { .. } => "peep_rem_euclid_pow2_mask",
            Self::SDivPow2NonNeg { .. } => "peep_sdiv_pow2_nonneg",
            Self::SRemPow2NonNeg { .. } => "peep_srem_pow2_nonneg",
            Self::SDivPow2ExactSar { .. } => "peep_sdiv_pow2_exact_sar",
            Self::SDivNegOne => "peep_sdiv_neg_one",
            Self::RemBoundedId { .. } => "peep_rem_bounded_id",
            Self::CtSelectMask => "peep_select_mask",
            Self::AbsBranchless => "peep_abs_branchless",
            Self::AbsNonNegId => "peep_abs_nonneg_id",
            Self::AbsNonPosNeg => "peep_abs_nonpos_neg",
            Self::CtMinBranchless => "peep_ct_min_branchless",
            Self::CtMaxBranchless => "peep_ct_max_branchless",
            Self::CtAvgFloorBranchless => "peep_ct_avg_floor_branchless",
            Self::CtAvgCeilBranchless => "peep_ct_avg_ceil_branchless",
            Self::UAvgFloorBranchless => "peep_uavg_floor_branchless",
            Self::UAvgCeilBranchless => "peep_uavg_ceil_branchless",
            Self::UAddSatBranchless => "peep_uadd_sat_branchless",
            Self::USubSatBranchless => "peep_usub_sat_branchless",
            Self::SignumBranchless => "peep_signum_branchless",
            Self::CtNeZeroMask => "peep_ct_ne_zero_mask",
            Self::ClearLowestSetBit => "peep_clear_lowest_set_bit",
        }
    }

    /// Returns `true` iff the rule's shape parameters are inside its proved range.
    #[must_use]
    pub const fn is_well_formed(self) -> bool {
        match self {
            Self::MulLea { shift } => matches!(shift, 1..=3),
            Self::MulPow2MinusOne { shift } => matches!(shift, 2..=63),
            Self::MulPow2Shl { k } | Self::UDivPow2Shr { k } | Self::URemPow2Mask { k } => k <= 63,
            Self::DivEuclidPow2Sar { k }
            | Self::RemEuclidPow2Mask { k }
            | Self::SDivPow2NonNeg { k }
            | Self::SRemPow2NonNeg { k }
            | Self::SDivPow2ExactSar { k } => k <= 62,
            Self::RemBoundedId { d } => d > 0,
            _ => true,
        }
    }

    /// Domain precondition checked against concrete operands (`x >= 0`, `x <= 0`,
    /// congruence `x ≡ 0 (mod 2^k)`, or `0 <= x < d`).
    #[must_use]
    pub const fn admits(self, ops: BvOperands) -> bool {
        match self {
            Self::SDivPow2NonNeg { .. } | Self::SRemPow2NonNeg { .. } | Self::AbsNonNegId => {
                ops.x >= 0
            }
            Self::AbsNonPosNeg => ops.x <= 0,
            Self::SDivPow2ExactSar { k } => k <= 62 && (ops.x & low_mask(k)) == 0,
            Self::RemBoundedId { d } => d > 0 && ops.x >= 0 && ops.x < d,
            _ => true,
        }
    }

    /// Source semantics (`None` when the machine instruction traps or the rule is ill-formed).
    #[must_use]
    pub const fn lhs_eval(self, ops: BvOperands) -> Option<i64> {
        if !self.is_well_formed() {
            return None;
        }
        let (x, y, ux, uy) = (ops.x, ops.y, ops.x.cast_unsigned(), ops.y.cast_unsigned());
        match self {
            Self::MulLea { shift } => Some(x.wrapping_mul(1 + (1i64 << shift))),
            Self::MulPow2MinusOne { shift } => Some(x.wrapping_mul(low_mask(shift))),
            Self::MulPow2Shl { k } => Some(x.wrapping_mul((1u64 << k).cast_signed())),
            Self::UDivPow2Shr { k } => Some((ux / (1u64 << k)).cast_signed()),
            Self::URemPow2Mask { k } => Some((ux % (1u64 << k)).cast_signed()),
            Self::DivEuclidPow2Sar { k } => Some(x.div_euclid(1i64 << k)),
            Self::RemEuclidPow2Mask { k } => Some(x.rem_euclid(1i64 << k)),
            Self::SDivPow2NonNeg { k } | Self::SDivPow2ExactSar { k } => x.checked_div(1i64 << k),
            Self::SRemPow2NonNeg { k } => x.checked_rem(1i64 << k),
            Self::SDivNegOne => x.checked_div(-1),
            Self::RemBoundedId { d } => Some(x.rem_euclid(d)),
            Self::CtSelectMask => Some(if ops.cond { x } else { y }),
            Self::AbsBranchless | Self::AbsNonNegId | Self::AbsNonPosNeg => Some(x.wrapping_abs()),
            Self::CtMinBranchless => Some(if x < y { x } else { y }),
            Self::CtMaxBranchless => Some(if x < y { y } else { x }),
            Self::CtAvgFloorBranchless => Some(exact_savg(x, y, 0)),
            Self::CtAvgCeilBranchless => Some(exact_savg(x, y, 1)),
            Self::UAvgFloorBranchless => Some(exact_uavg(ux, uy, 0)),
            Self::UAvgCeilBranchless => Some(exact_uavg(ux, uy, 1)),
            Self::UAddSatBranchless => Some(ux.saturating_add(uy).cast_signed()),
            Self::USubSatBranchless => Some(ux.saturating_sub(uy).cast_signed()),
            Self::SignumBranchless => Some(if x < 0 { -1 } else { (x > 0) as i64 }),
            Self::CtNeZeroMask => Some(if x != 0 { -1 } else { 0 }),
            Self::ClearLowestSetBit => Some(x ^ x.isolate_lowest_one()),
        }
    }

    /// Rewritten (branch-free, division-free) semantics (`None` only for ill-formed rules).
    #[must_use]
    pub const fn rhs_eval(self, ops: BvOperands) -> Option<i64> {
        if !self.is_well_formed() {
            return None;
        }
        let (x, y, ux, uy) = (ops.x, ops.y, ops.x.cast_unsigned(), ops.y.cast_unsigned());
        let (s, d) = (ux.wrapping_add(uy), ux.wrapping_sub(uy));
        Some(match self {
            Self::MulLea { shift } => x.wrapping_add(x << shift),
            Self::MulPow2MinusOne { shift } => (x << shift).wrapping_sub(x),
            Self::MulPow2Shl { k } => x << k,
            Self::UDivPow2Shr { k } | Self::SDivPow2NonNeg { k } => (ux >> k).cast_signed(),
            Self::URemPow2Mask { k }
            | Self::RemEuclidPow2Mask { k }
            | Self::SRemPow2NonNeg { k } => x & low_mask(k),
            Self::DivEuclidPow2Sar { k } | Self::SDivPow2ExactSar { k } => x >> k,
            Self::SDivNegOne | Self::AbsNonPosNeg => x.wrapping_neg(),
            Self::RemBoundedId { .. } | Self::AbsNonNegId => x,
            Self::CtSelectMask => y ^ ((x ^ y) & 0i64.wrapping_sub(ops.cond as i64)),
            Self::AbsBranchless => (x ^ (x >> 63)).wrapping_sub(x >> 63),
            Self::CtMinBranchless => y ^ ((x ^ y) & ct_signed_lt_mask(x, y)),
            Self::CtMaxBranchless => x ^ ((x ^ y) & ct_signed_lt_mask(x, y)),
            Self::CtAvgFloorBranchless => (x & y).wrapping_add((x ^ y) >> 1),
            Self::CtAvgCeilBranchless => (x | y).wrapping_sub((x ^ y) >> 1),
            Self::UAvgFloorBranchless => ((ux & uy).wrapping_add((ux ^ uy) >> 1)).cast_signed(),
            Self::UAvgCeilBranchless => ((ux | uy).wrapping_sub((ux ^ uy) >> 1)).cast_signed(),
            Self::UAddSatBranchless => (s | 0u64.wrapping_sub((s < ux) as u64)).cast_signed(),
            Self::USubSatBranchless => (d & 0u64.wrapping_sub((d <= ux) as u64)).cast_signed(),
            Self::SignumBranchless => {
                (x >> 63) | (x.wrapping_neg().cast_unsigned() >> 63).cast_signed()
            }
            Self::CtNeZeroMask => (x | x.wrapping_neg()) >> 63,
            Self::ClearLowestSetBit => x & x.wrapping_sub(1),
        })
    }
}

/// Branchless single-compare fold of `lo <= x && x <= hi` into `(x - lo) <=u (hi - lo)`.
#[must_use]
pub const fn range_check_unsigned_fold(x: i64, lo: i64, hi: i64) -> Option<bool> {
    if lo > hi {
        None
    } else {
        Some(x.wrapping_sub(lo).cast_unsigned() <= hi.wrapping_sub(lo).cast_unsigned())
    }
}

/// Selects the strength-reduction rule for `x * c` (`lea` for `3`/`5`/`9`, shift for `2^k`).
#[must_use]
pub const fn select_mul_const(c: i64) -> Option<BvPeepholeRule> {
    use BvPeepholeRule as R;
    match (c, pow2_exponent(c)) {
        (3, _) => Some(R::MulLea { shift: 1 }),
        (5, _) => Some(R::MulLea { shift: 2 }),
        (9, _) => Some(R::MulLea { shift: 3 }),
        (_, Some(k)) => Some(R::MulPow2Shl { k }),
        _ => None,
    }
}

/// Extended multiplier selector adding `x * (2^k - 1) -> (x << k) - x` (`7, 15, 31, 63, ...`).
#[must_use]
pub const fn select_mul_const_shift_sub(c: i64) -> Option<BvPeepholeRule> {
    match (select_mul_const(c), pow2_exponent(c.wrapping_add(1))) {
        (Some(r), _) => Some(r),
        (None, Some(k)) if c > 0 && k >= 2 && k <= 63 => {
            Some(BvPeepholeRule::MulPow2MinusOne { shift: k })
        }
        _ => None,
    }
}

/// Selects the division rewrite for `x / c` given `kind` and whether `x >= 0` is range-proved.
#[must_use]
pub const fn select_div_const(kind: BvDivKind, c: i64, x_nonneg: bool) -> Option<BvPeepholeRule> {
    select_div_const_refined(kind, c, x_nonneg, false)
}

/// Refinement-aware division selector also exploiting congruence `x ≡ 0 (mod c)`.
#[must_use]
pub const fn select_div_const_refined(
    k: BvDivKind,
    c: i64,
    nonneg: bool,
    div: bool,
) -> Option<BvPeepholeRule> {
    use {BvDivKind as D, BvPeepholeRule as R};
    match (k, pow2_exponent(c)) {
        (D::Unsigned, Some(p)) => Some(R::UDivPow2Shr { k: p }),
        (D::Euclid, Some(p)) if p <= 62 => Some(R::DivEuclidPow2Sar { k: p }),
        (D::SignedTrunc, Some(p)) if p <= 62 && nonneg => Some(R::SDivPow2NonNeg { k: p }),
        (D::SignedTrunc, Some(p)) if p <= 62 && div => Some(R::SDivPow2ExactSar { k: p }),
        (D::SignedTrunc, _) if c == -1 => Some(R::SDivNegOne),
        _ => None,
    }
}

/// Selects the remainder rewrite for `x % c` (`and`-mask for power-of-two divisors).
#[must_use]
pub const fn select_rem_const(kind: BvDivKind, c: i64) -> Option<BvPeepholeRule> {
    select_rem_const_refined(kind, c, false, false)
}

/// Refinement-aware remainder selector exploiting `x >= 0` and `0 <= x < c` proofs.
#[must_use]
pub const fn select_rem_const_refined(
    k: BvDivKind,
    c: i64,
    nonneg: bool,
    lt: bool,
) -> Option<BvPeepholeRule> {
    use {BvDivKind as D, BvPeepholeRule as R};
    match (k, pow2_exponent(c)) {
        (D::Euclid | D::SignedTrunc, _) if c > 0 && nonneg && lt => Some(R::RemBoundedId { d: c }),
        (D::Unsigned, Some(p)) => Some(R::URemPow2Mask { k: p }),
        (D::Euclid, Some(p)) if p <= 62 => Some(R::RemEuclidPow2Mask { k: p }),
        (D::SignedTrunc, Some(p)) if p <= 62 && nonneg => Some(R::SRemPow2NonNeg { k: p }),
        _ => None,
    }
}

/// Refinement-aware absolute-value selector exploiting proved sign bounds.
#[must_use]
pub const fn select_abs_refined(x_nonneg: bool, x_nonpos: bool) -> BvPeepholeRule {
    match (x_nonneg, x_nonpos) {
        (true, _) => BvPeepholeRule::AbsNonNegId,
        (_, true) => BvPeepholeRule::AbsNonPosNeg,
        _ => BvPeepholeRule::AbsBranchless,
    }
}

/// Returns `Some(k)` iff `mask == 2^k - 1` for `k ∈ 0..=63` (`0, 1, 3, ..., 0xff, ..., i64::MAX`).
#[must_use]
pub const fn is_low_bit_mask(mask: i64) -> Option<u8> {
    let u = mask.cast_unsigned();
    if mask >= 0 && ((u + 1) & u) == 0 {
        Some((u + 1).trailing_zeros() as u8)
    } else {
        None
    }
}

/// Returns `Some(k)` iff `d == 2^k` is a strictly positive `i64` power of two (`k ∈ 0..=62`).
#[must_use]
pub const fn pow2_shift_nonneg(d: i64) -> Option<u8> {
    if d > 0 { pow2_exponent(d) } else { None }
}

/// Extracts exact `(must_one, may_one)` bit masks for `0 <= lo <= hi <= i64::MAX`.
#[must_use]
pub const fn nonneg_interval_bit_bounds(lo: i128, hi: i128) -> Option<(u64, u64)> {
    if lo < 0 || hi < lo || hi > i64::MAX as i128 {
        return None;
    }
    let (l, d) = (lo as u64, (lo ^ hi) as u64);
    let v = match d {
        0 => 0,
        _ => u64::MAX >> d.leading_zeros(),
    };
    Some((l & !v, l | v))
}

/// Returns `true` iff `x & mask == x` for every `x ∈ [lo, hi]` (`lo >= 0`, `mask >= 0`).
#[must_use]
pub const fn can_elide_nonneg_mask(lo: i128, hi: i128, mask: i64) -> bool {
    mask >= 0
        && matches!(nonneg_interval_bit_bounds(lo, hi), Some((_, may)) if (may & !mask.cast_unsigned()) == 0)
}

/// Combines chained non-negative shift amounts `a + b` when `0 <= a, b` and `a + b <= 63`.
#[must_use]
pub const fn combine_shift_amounts(a: i128, b: i128) -> Option<u8> {
    if a >= 0 && b >= 0 && a <= 63 && b <= 63 && a + b <= 63 {
        Some((a + b) as u8)
    } else {
        None
    }
}

/// Statically evaluates `(x & mask) == 0` for `x ∈ [lo, hi]` and `mask >= 0` when constant.
#[must_use]
pub const fn bitand_zero_static(lo: i128, hi: i128, mask: i64) -> Option<bool> {
    match (mask, nonneg_interval_bit_bounds(lo, hi)) {
        (m, _) if m < 0 => None,
        (0, _) => Some(true),
        (m, Some((_, may))) if (may & m.cast_unsigned()) == 0 => Some(true),
        (m, Some((must, _))) if (must & m.cast_unsigned()) != 0 => Some(false),
        _ => None,
    }
}
