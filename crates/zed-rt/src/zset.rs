//! Signed `i64`-weight Z-set deltas (`ZBatch<K, V>`), persistent indexed traces
//! (`ZArrangement<K, V>`), single-arrangement `diff_distinct`, `AltNeu<K, V>`
//! dual-version linear `k`-way incremental joins, and bit-identical incremental
//! canonical-tree float accumulators (`ZFloatTree<K>`) (`design/03-05 §5.3`).
//!
//! All modules in the `zset` subsystem are `#![forbid(unsafe_code)]`, use checked
//! 64-bit signed weight arithmetic (`i64`) with explicit overflow errors, and
//! reuse `zed-rt`'s persistent `WB(3, 2)` [`crate::PamTree`] for `O(|Δ| log n)`
//! incremental updates and `O(1)` snapshot sharing.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use thiserror::Error;

use crate::pam::PamError;
use crate::pam_monoid::{AsF64, canon_f64};

pub use crate::zset_altneu::{
    AltNeu, AltNeuInput, altneu_join_k_delta, altneu_join2_delta, altneu_join3_delta,
};
pub use crate::zset_float::{FloatFoldPolicy, ZFloatTree};
pub use crate::zset_trace::ZArrangement;

/// Error returned by checked Z-set, arrangement, and incremental float operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ZSetError {
    /// Checked `i64` weight addition, subtraction, multiplication, or negation overflowed.
    #[error("Z-set signed i64 weight overflowed")]
    WeightOverflow,
    /// Underlying persistent PAM tree operation failed (for example OOM or RC overflow).
    #[error("Z-set persistent tree error: {0}")]
    Pam(#[from] PamError),
    /// Keyed float accumulator received an inconsistent or negative-weight delta.
    #[error("invalid keyed float delta: {reason}")]
    InvalidFloatDelta {
        /// Human-readable cause of the invalid delta.
        reason: &'static str,
    },
    /// Input entries violated strict ascending order or non-zero weight invariants.
    #[error("Z-set input violated canonical invariants: {reason}")]
    InvalidCanonicalBatch {
        /// Human-readable cause of the invariant violation.
        reason: &'static str,
    },
}

/// Canonical-NaN IEEE-754 `f64` wrapper with exact bit equality and total order
/// (`-0.0 < +0.0`, canonical quiet `NaN` ordered last) for Z-set entries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CanonF64(u64);

impl CanonF64 {
    /// Wraps `value`, canonicalizing any NaN payload to Zed's `CANON_NAN_BITS`.
    #[inline]
    #[must_use]
    pub fn new(value: f64) -> Self {
        Self(canon_f64(value).to_bits())
    }

    /// Returns the underlying IEEE-754 `f64` value.
    #[inline]
    #[must_use]
    pub fn to_f64(self) -> f64 {
        f64::from_bits(self.0)
    }

    /// Returns the exact canonical 64-bit IEEE-754 bit pattern.
    #[inline]
    #[must_use]
    pub const fn to_bits(self) -> u64 {
        self.0
    }
}

impl From<f64> for CanonF64 {
    #[inline]
    fn from(value: f64) -> Self {
        Self::new(value)
    }
}

impl Ord for CanonF64 {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        if self.0 == other.0 {
            return Ordering::Equal;
        }
        let a = self.to_f64();
        let b = other.to_f64();
        match (a.is_nan(), b.is_nan()) {
            (true, true) => Ordering::Equal,
            (true, false) => Ordering::Greater,
            (false, true) => Ordering::Less,
            (false, false) => a.total_cmp(&b),
        }
    }
}

impl PartialOrd for CanonF64 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl AsF64 for CanonF64 {
    #[inline]
    fn as_f64_val(&self) -> f64 {
        self.to_f64()
    }
}

/// Single weighted entry `(key, val, weight)` inside a canonical [`ZBatch`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ZEntry<K, V> {
    /// Indexed key coordinate.
    pub key: K,
    /// Associated payload value coordinate.
    pub val: V,
    /// Non-zero signed 64-bit Z-set multiplicity (`+1` insert, `-1` retract).
    pub weight: i64,
}

impl<K, V> ZEntry<K, V> {
    /// Constructs a weighted Z-set entry `(key, val, weight)`.
    #[inline]
    #[must_use]
    pub const fn new(key: K, val: V, weight: i64) -> Self {
        Self { key, val, weight }
    }
}

/// Canonical sorted signed `i64`-weight Z-set delta batch (`design/03-05 §5.3`).
///
/// Invariants maintained by every constructor and operator:
/// - `entries` are strictly ascending by `(&entry.key, &entry.val)` (zero duplicate pairs),
/// - every `entry.weight != 0` (zero-weight cancellations are eliminated immediately).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ZBatch<K, V> {
    pub(crate) entries: Vec<ZEntry<K, V>>,
}

impl<K, V> Default for ZBatch<K, V> {
    #[inline]
    fn default() -> Self {
        Self::empty()
    }
}

impl<K, V> ZBatch<K, V> {
    /// Creates an empty Z-set delta (additive identity `0`) with zero heap allocation.
    #[inline]
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    /// Creates a single-entry Z-set delta, returning [`Self::empty`] when `weight == 0`.
    #[inline]
    #[must_use]
    pub fn singleton(key: K, val: V, weight: i64) -> Self {
        if weight == 0 {
            Self::empty()
        } else {
            Self {
                entries: vec![ZEntry { key, val, weight }],
            }
        }
    }

    /// Wraps pre-consolidated entries strictly sorted by `(key, val)` with non-zero weights.
    pub(crate) const fn from_canonical_vec(entries: Vec<ZEntry<K, V>>) -> Self {
        Self { entries }
    }

    /// Returns the number of distinct non-zero `(key, val)` entries in this batch.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` iff this batch equals the additive identity `0`.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Borrows the canonical sorted slice of non-zero weighted entries.
    #[inline]
    #[must_use]
    pub fn entries(&self) -> &[ZEntry<K, V>] {
        &self.entries
    }

    /// Iterates over canonical sorted non-zero weighted entries.
    #[inline]
    pub fn iter(&self) -> std::slice::Iter<'_, ZEntry<K, V>> {
        self.entries.iter()
    }

    /// Consumes this batch, yielding its canonical sorted entry vector.
    #[inline]
    #[must_use]
    pub fn into_entries(self) -> Vec<ZEntry<K, V>> {
        self.entries
    }

    /// Sums all entry weights using checked `i64` arithmetic.
    pub fn total_weight(&self) -> Result<i64, ZSetError> {
        let mut acc = 0i64;
        for entry in &self.entries {
            acc = acc
                .checked_add(entry.weight)
                .ok_or(ZSetError::WeightOverflow)?;
        }
        Ok(acc)
    }
}

impl<K: Ord, V: Ord> ZBatch<K, V> {
    /// Sorts and consolidates arbitrary entries in `O(n log n)` time, summing
    /// duplicate `(key, val)` weights with checked `i64` arithmetic and dropping
    /// every entry whose consolidated weight equals `0`.
    pub fn from_unsorted(
        entries: impl IntoIterator<Item = ZEntry<K, V>>,
    ) -> Result<Self, ZSetError> {
        let mut raw: Vec<ZEntry<K, V>> = entries.into_iter().filter(|e| e.weight != 0).collect();
        raw.sort_by(|a, b| a.key.cmp(&b.key).then_with(|| a.val.cmp(&b.val)));
        consolidate_sorted(raw)
    }

    /// Validates that `entries` are already strictly ascending by `(key, val)`
    /// with non-zero weights, returning a canonical [`ZBatch`] in `O(n)` time.
    pub fn from_canonical_checked(entries: Vec<ZEntry<K, V>>) -> Result<Self, ZSetError> {
        for (idx, entry) in entries.iter().enumerate() {
            if entry.weight == 0 {
                return Err(ZSetError::InvalidCanonicalBatch {
                    reason: "canonical batch contains a zero-weight entry",
                });
            }
            if idx > 0 {
                let prev = &entries[idx - 1];
                let ord = prev
                    .key
                    .cmp(&entry.key)
                    .then_with(|| prev.val.cmp(&entry.val));
                if ord != Ordering::Less {
                    return Err(ZSetError::InvalidCanonicalBatch {
                        reason: "canonical batch is not strictly ascending by (key, val)",
                    });
                }
            }
        }
        Ok(Self { entries })
    }

    /// Looks up the exact signed weight of `(key, val)` in `O(log n)` time and
    /// **zero heap allocations** (returning `0` if absent).
    #[inline]
    #[must_use]
    pub fn weight_of(&self, key: &K, val: &V) -> i64 {
        match self
            .entries
            .binary_search_by(|e| e.key.cmp(key).then_with(|| e.val.cmp(val)))
        {
            Ok(idx) => self.entries[idx].weight,
            Err(_) => 0,
        }
    }

    /// Returns the contiguous sorted sub-slice of all entries matching `key`
    /// in `O(log n)` time and **zero heap allocations**.
    #[inline]
    #[must_use]
    pub fn key_slice(&self, key: &K) -> &[ZEntry<K, V>] {
        let start = self.entries.partition_point(|e| e.key < *key);
        let end = start + self.entries[start..].partition_point(|e| e.key == *key);
        &self.entries[start..end]
    }
}

/// Consolidates a non-decreasing `(key, val)` vector in `O(n)` time with checked `i64`
/// weight addition, eliminating zero-weight cancellations in place.
pub(crate) fn consolidate_sorted<K: Ord, V: Ord>(
    sorted: Vec<ZEntry<K, V>>,
) -> Result<ZBatch<K, V>, ZSetError> {
    let mut out: Vec<ZEntry<K, V>> = Vec::with_capacity(sorted.len());
    for entry in sorted {
        if let Some(last) = out.last_mut()
            && last.key == entry.key
            && last.val == entry.val
        {
            let next_w = last
                .weight
                .checked_add(entry.weight)
                .ok_or(ZSetError::WeightOverflow)?;
            if next_w == 0 {
                let _ = out.pop();
            } else {
                last.weight = next_w;
            }
            continue;
        }
        out.push(entry);
    }
    Ok(ZBatch::from_canonical_vec(out))
}
