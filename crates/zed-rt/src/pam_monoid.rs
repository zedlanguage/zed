//! Associative augmentation monoids and canonical binary-decomposition float
//! reduction for persistent weight-balanced augmented trees (PAM).
//!
//! Every [`AugMonoid`] implementation obeys the monoid laws (identity and
//! strict associativity) so tree summaries and `O(log n)` range summaries are
//! invariant under weight-balanced rotations and insertion history.
//!
//! Because IEEE-754 `f64` addition is non-associative (e.g., `(0.1 + 0.2) + 0.3`
//! differs by 1 ULP from `0.1 + (0.2 + 0.3)`), no constant-size monoid stored at
//! arbitrary WB-tree split points can simultaneously match arbitrary shifted
//! binary-decomposition ranges. Accordingly this module provides:
//! - [`ExactF64Sum`]: a strictly associative, rotation-invariant `AugMonoid`
//!   using an exact 34-limb signed fixed-point superaccumulator ([`ExactF64Acc`])
//!   with exact nearest-even IEEE-754 rounding and `-0.0` identity.
//! - [`CanonicalF64Sum`]: the exact right-to-left binary-decomposition tree
//!   reducer from `design/03-03 §3.4` (`reduce_tree(x[0..n]) = op(reduce_tree(x[0..p]),
//!   reduce_tree(x[p..n]))`, `p = max 2^k < n`), running in `O(n)` work and
//!   `O(log n)` stack space with zero heap allocations.

use std::marker::PhantomData;

pub use crate::pam_f64::{ExactF64Acc, ExactF64Sum};
use crate::word::{CANON_NAN_BITS, Word};

/// Associative monoid interface for PAM subtree augmentation.
///
/// Subtree cardinality (`size: u64`) is always maintained natively by every
/// PAM node; `AugMonoid` layers an additional arbitrary associative summary
/// (`SumI64`, `MinMax`, `ExactF64Sum`, `PairMonoid`, or user-defined monoids).
pub trait AugMonoid<K, V> {
    /// Summary value stored in each node and returned by range/prefix queries.
    type Summary: Clone;

    /// Exact monoid identity element (returned for empty trees/ranges).
    fn identity() -> Self::Summary;

    /// Computes the singleton summary for one `(key, val)` entry.
    fn from_entry(key: &K, val: &V) -> Self::Summary;

    /// Associatively combines left and right adjacent summaries.
    fn combine(left: &Self::Summary, right: &Self::Summary) -> Self::Summary;
}

/// Computes a node summary from optional left/right child summaries and the
/// node's own `(key, val)` entry without redundant identity combines.
#[inline]
pub(crate) fn combine_node_summary<K, V, M: AugMonoid<K, V>>(
    left: Option<&M::Summary>,
    key: &K,
    val: &V,
    right: Option<&M::Summary>,
) -> M::Summary {
    let mid = M::from_entry(key, val);
    match (left, right) {
        (None, None) => mid,
        (Some(l), None) => M::combine(l, &mid),
        (None, Some(r)) => M::combine(&mid, r),
        (Some(l), Some(r)) => {
            let lm = M::combine(l, &mid);
            M::combine(&lm, r)
        }
    }
}

/// Zero-sized augmentation tag maintaining only native PAM subtree sizes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SizeOnly;

impl<K, V> AugMonoid<K, V> for SizeOnly {
    type Summary = ();

    #[inline]
    fn identity() {}

    #[inline]
    fn from_entry(_key: &K, _val: &V) {}

    #[inline]
    fn combine(_left: &(), _right: &()) {}
}

/// Value projection into a signed 64-bit integer for [`SumI64`].
pub trait AsI64 {
    /// Extracts the signed integer contribution of this value.
    fn as_i64(&self) -> i64;
}

impl AsI64 for i64 {
    #[inline]
    fn as_i64(&self) -> i64 {
        *self
    }
}

impl AsI64 for i32 {
    #[inline]
    fn as_i64(&self) -> i64 {
        i64::from(*self)
    }
}

impl AsI64 for Word {
    #[inline]
    fn as_i64(&self) -> i64 {
        self.as_int().unwrap_or(0)
    }
}

/// Exact non-overflowing signed integer summation monoid (`Summary = i128`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SumI64;

impl<K, V: AsI64> AugMonoid<K, V> for SumI64 {
    type Summary = i128;

    #[inline]
    fn identity() -> i128 {
        0
    }

    #[inline]
    fn from_entry(_key: &K, val: &V) -> i128 {
        i128::from(val.as_i64())
    }

    #[inline]
    fn combine(left: &i128, right: &i128) -> i128 {
        left.wrapping_add(*right)
    }
}

/// Associative & idempotent `(min, max)` semilattice over entry values.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MinMax;

impl<K, V: Ord + Clone> AugMonoid<K, V> for MinMax {
    type Summary = Option<(V, V)>;

    #[inline]
    fn identity() -> Self::Summary {
        None
    }

    #[inline]
    fn from_entry(_key: &K, val: &V) -> Self::Summary {
        Some((val.clone(), val.clone()))
    }

    #[inline]
    fn combine(left: &Self::Summary, right: &Self::Summary) -> Self::Summary {
        match (left, right) {
            (None, r) => r.clone(),
            (l, None) => l.clone(),
            (Some((lmin, lmax)), Some((rmin, rmax))) => {
                let lo = if lmin <= rmin { lmin } else { rmin };
                let hi = if lmax >= rmax { lmax } else { rmax };
                Some((lo.clone(), hi.clone()))
            }
        }
    }
}

/// Composite augmentation monoid pairing two independent [`AugMonoid`] tags.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PairMonoid<A, B>(PhantomData<(A, B)>);

impl<K, V, A, B> AugMonoid<K, V> for PairMonoid<A, B>
where
    A: AugMonoid<K, V>,
    B: AugMonoid<K, V>,
{
    type Summary = (A::Summary, B::Summary);

    #[inline]
    fn identity() -> Self::Summary {
        (A::identity(), B::identity())
    }

    #[inline]
    fn from_entry(key: &K, val: &V) -> Self::Summary {
        (A::from_entry(key, val), B::from_entry(key, val))
    }

    #[inline]
    fn combine(left: &Self::Summary, right: &Self::Summary) -> Self::Summary {
        (A::combine(&left.0, &right.0), B::combine(&left.1, &right.1))
    }
}

/// Value projection into IEEE-754 `f64` for [`ExactF64Sum`].
pub trait AsF64 {
    /// Extracts the floating-point contribution of this value.
    fn as_f64_val(&self) -> f64;
}

impl AsF64 for f64 {
    #[inline]
    fn as_f64_val(&self) -> f64 {
        *self
    }
}

impl AsF64 for Word {
    #[inline]
    fn as_f64_val(&self) -> f64 {
        self.as_f64().unwrap_or(-0.0)
    }
}

/// Canonicalizes any NaN payload to Zed's [`CANON_NAN_BITS`].
#[inline]
pub(crate) fn canon_f64(value: f64) -> f64 {
    if value.is_nan() {
        f64::from_bits(CANON_NAN_BITS)
    } else {
        value
    }
}

/// Exact right-to-left binary-decomposition `f64` reducer (`design/03-03 §3.4`).
///
/// Evaluates `reduce_tree(x[0..n]) = op(reduce_tree(x[0..p]), reduce_tree(x[p..n]))`
/// where `p` is the largest power of 2 strictly less than `n` (`-0.0` on empty),
/// running iteratively in `O(n)` work and fixed stack space (zero heap allocations).
#[derive(Clone, Copy, Debug)]
pub struct CanonicalF64Sum {
    blocks: [f64; 64],
    mask: u64,
}

impl Default for CanonicalF64Sum {
    fn default() -> Self {
        Self::new()
    }
}

impl CanonicalF64Sum {
    /// Creates an empty canonical binary-decomposition accumulator (`finish() == -0.0`).
    #[must_use]
    pub const fn new() -> Self {
        Self {
            blocks: [0.0; 64],
            mask: 0,
        }
    }

    /// Returns the number of elements pushed so far.
    #[must_use]
    pub const fn len(&self) -> u64 {
        self.mask
    }

    /// Returns `true` iff zero elements have been pushed.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.mask == 0
    }

    /// Pushes the next `f64` element in canonical order, merging complete
    /// power-of-two blocks on carry.
    pub fn push(&mut self, value: f64) {
        let mut cur = canon_f64(value);
        let mut h = 0u32;
        while h < 64 && ((self.mask >> h) & 1) != 0 {
            self.mask &= !(1u64 << h);
            cur = canon_f64(self.blocks[h as usize] + cur);
            h += 1;
        }
        if h < 64 {
            self.blocks[h as usize] = cur;
            self.mask |= 1u64 << h;
        }
    }

    /// Folds the active power-of-two blocks **right to left**, yielding the
    /// bit-identical `design/03-03 §3.4` binary-decomposition sum (`-0.0` if empty).
    #[must_use]
    pub fn finish(&self) -> f64 {
        let mut rem = self.mask;
        if rem == 0 {
            return -0.0;
        }
        let low = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        let mut acc = self.blocks[low];
        while rem != 0 {
            let h = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            acc = canon_f64(self.blocks[h] + acc);
        }
        acc
    }

    /// Reduces a slice of `f64` values bit-identically to `design/03-03 §3.4`.
    #[must_use]
    pub fn reduce_slice(values: &[f64]) -> f64 {
        let mut acc = Self::new();
        for &v in values {
            acc.push(v);
        }
        acc.finish()
    }

    /// Reduces any iterator of `f64` values bit-identically to `design/03-03 §3.4`.
    #[must_use]
    pub fn reduce_iter(iter: impl IntoIterator<Item = f64>) -> f64 {
        let mut acc = Self::new();
        for v in iter {
            acc.push(v);
        }
        acc.finish()
    }
}
