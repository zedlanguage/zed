//! Unified IEEE 754 `totalOrder` floating-point interval domain across `f16`,
//! `bf16`, `f32`, and `f64`, with exact `O(n log n)` union, intersection, and
//! coverage/difference emptiness via monotonic unsigned key bijections.

use std::cmp::Ordering;

use zed_domains::{
    CanonFloat, FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16,
};
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64};

use crate::carrier::Carrier;

/// IEEE floating-point precision format.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatKind {
    /// IEEE 754 binary16 (`f16`).
    F16,
    /// IEEE bfloat16 (`bf16`).
    Bf16,
    /// IEEE 754 binary32 (`f32`).
    F32,
    /// IEEE 754 binary64 (`f64`).
    F64,
}

impl FloatKind {
    /// Returns the disjoint [`Carrier`] for this float precision.
    #[must_use]
    pub const fn carrier(self) -> Carrier {
        match self {
            Self::F16 => Carrier::F16,
            Self::Bf16 => Carrier::Bf16,
            Self::F32 => Carrier::F32,
            Self::F64 => Carrier::F64,
        }
    }

    /// Returns the Zed surface type name for this float format.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::F16 => "f16",
            Self::Bf16 => "bf16",
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }
}

/// Precision-tagged IEEE 754 `totalOrder` float interval (`f16`, `bf16`, `f32`, `f64`).
///
/// Tracks `-0.0`, `+0.0`, `-Inf`, `+Inf`, and `NaN` exactly without cross-precision
/// implicit coercion.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FloatDomain {
    /// Refined IEEE binary16 interval.
    F16(FloatInterval16),
    /// Refined bfloat16 interval.
    Bf16(FloatIntervalBf16),
    /// Refined IEEE binary32 interval.
    F32(FloatInterval32),
    /// Refined IEEE binary64 interval.
    F64(FloatInterval64),
}

impl FloatDomain {
    /// Returns the universal (top) float interval for `kind`.
    #[must_use]
    pub fn top(kind: FloatKind) -> Self {
        match kind {
            FloatKind::F16 => Self::F16(FloatInterval16::top()),
            FloatKind::Bf16 => Self::Bf16(FloatIntervalBf16::top()),
            FloatKind::F32 => Self::F32(FloatInterval32::top()),
            FloatKind::F64 => Self::F64(FloatInterval64::top()),
        }
    }

    /// Returns the empty (bottom) float interval for `kind`.
    #[must_use]
    pub const fn empty(kind: FloatKind) -> Self {
        match kind {
            FloatKind::F16 => Self::F16(FloatInterval16::empty()),
            FloatKind::Bf16 => Self::Bf16(FloatIntervalBf16::empty()),
            FloatKind::F32 => Self::F32(FloatInterval32::empty()),
            FloatKind::F64 => Self::F64(FloatInterval64::empty()),
        }
    }

    /// Returns the float precision tag.
    #[must_use]
    pub const fn kind(self) -> FloatKind {
        match self {
            Self::F16(_) => FloatKind::F16,
            Self::Bf16(_) => FloatKind::Bf16,
            Self::F32(_) => FloatKind::F32,
            Self::F64(_) => FloatKind::F64,
        }
    }

    /// Returns the corresponding [`Carrier`].
    #[must_use]
    pub const fn carrier(self) -> Carrier {
        self.kind().carrier()
    }

    /// Returns `true` when the interval contains no values (not even `NaN`).
    #[must_use]
    pub const fn is_empty(self) -> bool {
        match self {
            Self::F16(iv) => iv.is_empty(),
            Self::Bf16(iv) => iv.is_empty(),
            Self::F32(iv) => iv.is_empty(),
            Self::F64(iv) => iv.is_empty(),
        }
    }

    /// Returns `true` when this domain equals `[-Inf, +Inf] | NaN`.
    #[must_use]
    pub fn is_top(self) -> bool {
        self == Self::top(self.kind())
    }

    /// Returns `true` when `NaN` belongs to this domain.
    #[must_use]
    pub const fn may_nan(self) -> bool {
        match self {
            Self::F16(iv) => iv.may_nan(),
            Self::Bf16(iv) => iv.may_nan(),
            Self::F32(iv) => iv.may_nan(),
            Self::F64(iv) => iv.may_nan(),
        }
    }

    /// Returns the inclusive monotonic `totalOrder` key range `(lo, hi)` of the
    /// non-NaN bounds, if any.
    #[must_use]
    pub fn key_range(self) -> Option<(u64, u64)> {
        match self {
            Self::F16(iv) => iv.bounds().map(|(lo, hi)| (f16_to_key(lo), f16_to_key(hi))),
            Self::Bf16(iv) => iv
                .bounds()
                .map(|(lo, hi)| (bf16_to_key(lo), bf16_to_key(hi))),
            Self::F32(iv) => iv.bounds().map(|(lo, hi)| (f32_to_key(lo), f32_to_key(hi))),
            Self::F64(iv) => iv.bounds().map(|(lo, hi)| (f64_to_key(lo), f64_to_key(hi))),
        }
    }

    /// Reconstructs a [`FloatDomain`] of `kind` from a monotonic `totalOrder`
    /// key range and explicit `may_nan` flag.
    #[must_use]
    pub fn from_key_range(kind: FloatKind, range: Option<(u64, u64)>, may_nan: bool) -> Self {
        match kind {
            FloatKind::F16 => match range {
                Some((lo, hi)) => Self::F16(FloatInterval16::closed(
                    key_to_f16(lo),
                    key_to_f16(hi),
                    may_nan,
                )),
                None if may_nan => Self::F16(FloatInterval16::nan_only()),
                None => Self::F16(FloatInterval16::empty()),
            },
            FloatKind::Bf16 => match range {
                Some((lo, hi)) => Self::Bf16(FloatIntervalBf16::closed(
                    key_to_bf16(lo),
                    key_to_bf16(hi),
                    may_nan,
                )),
                None if may_nan => Self::Bf16(FloatIntervalBf16::nan_only()),
                None => Self::Bf16(FloatIntervalBf16::empty()),
            },
            FloatKind::F32 => match range {
                Some((lo, hi)) => Self::F32(FloatInterval32::closed(
                    key_to_f32(lo),
                    key_to_f32(hi),
                    may_nan,
                )),
                None if may_nan => Self::F32(FloatInterval32::nan_only()),
                None => Self::F32(FloatInterval32::empty()),
            },
            FloatKind::F64 => match range {
                Some((lo, hi)) => Self::F64(FloatInterval64::closed(
                    key_to_f64(lo),
                    key_to_f64(hi),
                    may_nan,
                )),
                None if may_nan => Self::F64(FloatInterval64::nan_only()),
                None => Self::F64(FloatInterval64::empty()),
            },
        }
    }

    /// Exact intersection `self ⊓ other`, returning `None` if empty or
    /// precisions differ.
    #[must_use]
    pub fn meet(self, other: Self) -> Option<Self> {
        let out = match (self, other) {
            (Self::F16(a), Self::F16(b)) => Self::F16(a.meet(b)),
            (Self::Bf16(a), Self::Bf16(b)) => Self::Bf16(a.meet(b)),
            (Self::F32(a), Self::F32(b)) => Self::F32(a.meet(b)),
            (Self::F64(a), Self::F64(b)) => Self::F64(a.meet(b)),
            _ => return None,
        };
        (!out.is_empty()).then_some(out)
    }

    /// Returns `true` when `self ⊆ other` (requiring identical precision).
    #[must_use]
    pub fn is_subset_of(self, other: Self) -> bool {
        match (self, other) {
            (Self::F16(a), Self::F16(b)) => a.is_subset_of(b),
            (Self::Bf16(a), Self::Bf16(b)) => a.is_subset_of(b),
            (Self::F32(a), Self::F32(b)) => a.is_subset_of(b),
            (Self::F64(a), Self::F64(b)) => a.is_subset_of(b),
            _ => false,
        }
    }

    /// Deterministic total ordering used by canonical type printing.
    #[must_use]
    pub fn cmp_canonical(self, other: Self) -> Ordering {
        self.kind()
            .cmp(&other.kind())
            .then_with(|| self.key_range().cmp(&other.key_range()))
            .then_with(|| self.may_nan().cmp(&other.may_nan()))
    }
}

/// Maps a non-NaN [`CanonF64`] bijectively onto a contiguous unsigned `u64` key
/// matching IEEE 754 `totalOrder` (`key(-0.0) + 1 == key(+0.0)`).
#[must_use]
pub const fn f64_to_key(val: CanonF64) -> u64 {
    val.total_order_key()
}

/// Inverse of [`f64_to_key`] for any key in `[key(-Inf)..=key(+Inf)]`.
#[must_use]
pub fn key_to_f64(key: u64) -> CanonF64 {
    let bits = if (key & (1u64 << 63)) != 0 {
        key ^ (1u64 << 63)
    } else {
        !key
    };
    CanonF64::from_bits(bits)
}

/// Maps a non-NaN [`CanonF32`] bijectively onto a contiguous `u64` key.
#[must_use]
pub const fn f32_to_key(val: CanonF32) -> u64 {
    let bits = val.to_bits();
    let sign_mask = ((bits as i32) >> 31) as u32;
    (bits ^ (sign_mask | (1u32 << 31))) as u64
}

/// Inverse of [`f32_to_key`].
#[must_use]
pub fn key_to_f32(key: u64) -> CanonF32 {
    let k = key as u32;
    let bits = if (k & (1u32 << 31)) != 0 {
        k ^ (1u32 << 31)
    } else {
        !k
    };
    CanonF32::from_bits(bits)
}

/// Maps a non-NaN [`CanonF16`] bijectively onto a contiguous `u64` key.
#[must_use]
pub const fn f16_to_key(val: CanonF16) -> u64 {
    let bits = val.to_bits();
    let sign_mask = ((bits as i16) >> 15) as u16;
    (bits ^ (sign_mask | 0x8000)) as u64
}

/// Inverse of [`f16_to_key`].
#[must_use]
pub const fn key_to_f16(key: u64) -> CanonF16 {
    let k = key as u16;
    let bits = if (k & 0x8000) != 0 { k ^ 0x8000 } else { !k };
    CanonF16::from_bits(bits)
}

/// Maps a non-NaN [`CanonBf16`] bijectively onto a contiguous `u64` key.
#[must_use]
pub const fn bf16_to_key(val: CanonBf16) -> u64 {
    let bits = val.to_bits();
    let sign_mask = ((bits as i16) >> 15) as u16;
    (bits ^ (sign_mask | 0x8000)) as u64
}

/// Inverse of [`bf16_to_key`].
#[must_use]
pub const fn key_to_bf16(key: u64) -> CanonBf16 {
    let k = key as u16;
    let bits = if (k & 0x8000) != 0 { k ^ 0x8000 } else { !k };
    CanonBf16::from_bits(bits)
}

/// Merges sorted/unsorted inclusive `u64` key intervals into canonical disjoint
/// non-adjacent ranges in `O(k log k)`.
pub(crate) fn merge_key_ranges(ranges: &mut Vec<(u64, u64)>) {
    if ranges.len() <= 1 {
        return;
    }
    ranges.sort_unstable();
    let mut write = 0usize;
    for read in 1..ranges.len() {
        let (lo, hi) = ranges[read];
        let cur_hi = ranges[write].1;
        if lo <= cur_hi.saturating_add(1) {
            if hi > cur_hi {
                ranges[write].1 = hi;
            }
        } else {
            write += 1;
            ranges[write] = (lo, hi);
        }
    }
    ranges.truncate(write + 1);
}

/// Exact `O(k log k)` canonical union of float domains sharing `kind`.
///
/// Adjacent intervals in IEEE 754 `totalOrder` (including `-0.0` and `+0.0`)
/// merge without loss; disjoint gaps are preserved exactly.
#[must_use]
pub fn merge_float_domains(kind: FloatKind, items: &[FloatDomain]) -> Vec<FloatDomain> {
    let mut ranges = Vec::with_capacity(items.len());
    let mut may_nan = false;
    for &dom in items {
        if dom.kind() != kind || dom.is_empty() {
            continue;
        }
        may_nan |= dom.may_nan();
        if let Some(r) = dom.key_range() {
            ranges.push(r);
        }
    }
    merge_key_ranges(&mut ranges);
    if ranges.is_empty() {
        return if may_nan {
            vec![FloatDomain::from_key_range(kind, None, true)]
        } else {
            Vec::new()
        };
    }
    let mut out = Vec::with_capacity(ranges.len());
    for (idx, r) in ranges.into_iter().enumerate() {
        out.push(FloatDomain::from_key_range(
            kind,
            Some(r),
            idx == 0 && may_nan,
        ));
    }
    out
}

/// Exact `O((P + N) log(P + N))` emptiness check for `(⋃ pos) \ (⋃ neg)` over
/// precision-tagged [`FloatDomain`] intervals (never coercing across precisions).
#[must_use]
pub fn float_diff_is_empty(pos: &[FloatDomain], neg: &[FloatDomain]) -> bool {
    let (mut has_pos, mut pos_nan, mut neg_nan) = ([false; 4], [false; 4], [false; 4]);
    let mut pos_ranges: [Vec<(u64, u64)>; 4] = Default::default();
    let mut neg_ranges: [Vec<(u64, u64)>; 4] = Default::default();
    for &d in pos {
        if !d.is_empty() {
            let k = d.kind() as usize;
            has_pos[k] = true;
            pos_nan[k] |= d.may_nan();
            pos_ranges[k].extend(d.key_range());
        }
    }
    for &d in neg {
        let k = d.kind() as usize;
        if has_pos[k] && !d.is_empty() {
            neg_nan[k] |= d.may_nan();
            neg_ranges[k].extend(d.key_range());
        }
    }
    for k in 0..4 {
        if !has_pos[k] {
            continue;
        }
        if pos_nan[k] && !neg_nan[k] {
            return false;
        }
        if !pos_ranges[k].is_empty() {
            merge_key_ranges(&mut pos_ranges[k]);
            merge_key_ranges(&mut neg_ranges[k]);
            if !key_ranges_covered_by(&pos_ranges[k], &neg_ranges[k]) {
                return false;
            }
        }
    }
    true
}

/// Exact `O((A + B) log(A + B))` intersection of two same-precision float unions.
#[must_use]
pub fn float_unions_intersect(
    kind: FloatKind,
    a: &[FloatDomain],
    b: &[FloatDomain],
) -> Vec<FloatDomain> {
    let mut a_nan = false;
    let mut a_ranges = Vec::with_capacity(a.len());
    for &d in a {
        if d.kind() == kind && !d.is_empty() {
            a_nan |= d.may_nan();
            if let Some(r) = d.key_range() {
                a_ranges.push(r);
            }
        }
    }
    let mut b_nan = false;
    let mut b_ranges = Vec::with_capacity(b.len());
    for &d in b {
        if d.kind() == kind && !d.is_empty() {
            b_nan |= d.may_nan();
            if let Some(r) = d.key_range() {
                b_ranges.push(r);
            }
        }
    }
    merge_key_ranges(&mut a_ranges);
    merge_key_ranges(&mut b_ranges);
    let mut out_ranges = Vec::new();
    let mut i = 0usize;
    let mut j = 0usize;
    while i < a_ranges.len() && j < b_ranges.len() {
        let lo = a_ranges[i].0.max(b_ranges[j].0);
        let hi = a_ranges[i].1.min(b_ranges[j].1);
        if lo <= hi {
            out_ranges.push((lo, hi));
        }
        if a_ranges[i].1 < b_ranges[j].1 {
            i += 1;
        } else {
            j += 1;
        }
    }
    let inter_nan = a_nan && b_nan;
    if out_ranges.is_empty() {
        return if inter_nan {
            vec![FloatDomain::from_key_range(kind, None, true)]
        } else {
            Vec::new()
        };
    }
    out_ranges
        .into_iter()
        .enumerate()
        .map(|(idx, r)| FloatDomain::from_key_range(kind, Some(r), idx == 0 && inter_nan))
        .collect()
}

fn key_ranges_covered_by(pos: &[(u64, u64)], neg: &[(u64, u64)]) -> bool {
    let mut j = 0usize;
    for &(p_lo, p_hi) in pos {
        while j < neg.len() && neg[j].1 < p_lo {
            j += 1;
        }
        if j >= neg.len() || neg[j].0 > p_lo || neg[j].1 < p_hi {
            return false;
        }
    }
    true
}

/// Formats a finite `CanonFloat` endpoint in Zed syntax (always including a
/// decimal point or exponent for finite floats, e.g. `0.0`, `-0.0`, `1.0`).
#[must_use]
pub fn format_float_endpoint<F: CanonFloat>(val: F) -> String {
    let raw = val.to_f64();
    if raw == f64::NEG_INFINITY {
        return "-inf".to_owned();
    }
    if raw == f64::INFINITY {
        return "+inf".to_owned();
    }
    if raw.is_nan() {
        return "NaN".to_owned();
    }
    if raw == 0.0 {
        return if raw.is_sign_negative() {
            "-0.0".to_owned()
        } else {
            "0.0".to_owned()
        };
    }
    let s = val.to_string();
    if s.contains('.') || s.contains('e') || s.contains('E') {
        s
    } else {
        format!("{s}.0")
    }
}
