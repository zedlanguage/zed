//! Order-relation tags, sort-pruning strategy selection, and error types for
//! persistent [`Seq`](crate::Seq) collections.
//!
//! All six [`OrderTag`] variants form a small proof lattice preserved by
//! contiguous slices and order-preserving filters, inverted involutively by
//! [`OrderTag::reversed`], and consulted by [`decide_sort_strategy`] to elide
//! redundant sorts in `O(1)` or reduce opposite-ordered sorts to `O(n)`.

use std::cmp::Ordering;

use thiserror::Error;

use crate::pam_types::PamError;

/// Exact order-relation proof tag carried by a persistent [`Seq`](crate::Seq).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum OrderTag {
    /// No proven ordering guarantee.
    #[default]
    Unordered,
    /// Monotone non-decreasing under canonical element order (`a <= b`).
    Ascending,
    /// Monotone non-increasing under canonical element order (`a >= b`).
    Descending,
    /// Strictly increasing under canonical element order (`a < b`, zero ties).
    StrictlyAscending,
    /// Strictly decreasing under canonical element order (`a > b`, zero ties).
    StrictlyDescending,
    /// Ordered by a key projection identified by `key_id` with stable tie order.
    KeyOrdered {
        /// Canonical identifier of the key-projection relation.
        key_id: u64,
        /// `true` for ascending key order, `false` for descending key order.
        ascending: bool,
        /// `true` iff adjacent projected keys are strictly ordered (zero ties).
        strict: bool,
    },
}

impl OrderTag {
    /// Returns the reversed order tag (`rev(rev(o)) == o`).
    #[inline]
    #[must_use]
    pub const fn reversed(self) -> Self {
        match self {
            Self::Unordered => Self::Unordered,
            Self::Ascending => Self::Descending,
            Self::Descending => Self::Ascending,
            Self::StrictlyAscending => Self::StrictlyDescending,
            Self::StrictlyDescending => Self::StrictlyAscending,
            Self::KeyOrdered {
                key_id,
                ascending,
                strict,
            } => Self::KeyOrdered {
                key_id,
                ascending: !ascending,
                strict,
            },
        }
    }

    /// Returns `true` iff this tag carries a non-trivial ordering guarantee.
    #[inline]
    #[must_use]
    pub const fn is_ordered(self) -> bool {
        !matches!(self, Self::Unordered)
    }

    /// Returns `true` iff this tag proves zero equal adjacent elements/keys.
    #[inline]
    #[must_use]
    pub const fn is_strict(self) -> bool {
        matches!(
            self,
            Self::StrictlyAscending
                | Self::StrictlyDescending
                | Self::KeyOrdered { strict: true, .. }
        )
    }

    /// Returns `Some(true)` for ascending tags, `Some(false)` for descending
    /// tags, and `None` for [`OrderTag::Unordered`].
    #[inline]
    #[must_use]
    pub const fn is_ascending(self) -> Option<bool> {
        match self {
            Self::Unordered => None,
            Self::Ascending | Self::StrictlyAscending => Some(true),
            Self::Descending | Self::StrictlyDescending => Some(false),
            Self::KeyOrdered { ascending, .. } => Some(ascending),
        }
    }

    /// Returns `Some(key_id)` when this tag is [`OrderTag::KeyOrdered`].
    #[inline]
    #[must_use]
    pub const fn key_id(self) -> Option<u64> {
        match self {
            Self::KeyOrdered { key_id, .. } => Some(key_id),
            _ => None,
        }
    }

    /// Returns `true` iff this tag describes canonical element order (not `Unordered`
    /// and not `KeyOrdered`).
    #[inline]
    #[must_use]
    pub const fn is_element_ordered(self) -> bool {
        matches!(
            self,
            Self::Ascending | Self::Descending | Self::StrictlyAscending | Self::StrictlyDescending
        )
    }

    /// Relaxes a strict tag to its corresponding non-strict tag.
    #[inline]
    #[must_use]
    pub const fn relaxed(self) -> Self {
        self.with_strict(false)
    }

    /// Sets the strictness flag on an ordered tag (`Unordered` stays `Unordered`).
    #[inline]
    #[must_use]
    pub const fn with_strict(self, strict: bool) -> Self {
        match self {
            Self::Unordered => Self::Unordered,
            Self::Ascending | Self::StrictlyAscending => {
                if strict {
                    Self::StrictlyAscending
                } else {
                    Self::Ascending
                }
            }
            Self::Descending | Self::StrictlyDescending => {
                if strict {
                    Self::StrictlyDescending
                } else {
                    Self::Descending
                }
            }
            Self::KeyOrdered {
                key_id, ascending, ..
            } => Self::KeyOrdered {
                key_id,
                ascending,
                strict,
            },
        }
    }

    /// Returns `true` iff a sequence tagged `self` already satisfies `required`
    /// without reordering.
    #[inline]
    #[must_use]
    pub const fn is_compatible_with(self, required: Self) -> bool {
        match (self, required) {
            (_, Self::Unordered)
            | (Self::Ascending | Self::StrictlyAscending, Self::Ascending)
            | (Self::StrictlyAscending, Self::StrictlyAscending)
            | (Self::Descending | Self::StrictlyDescending, Self::Descending)
            | (Self::StrictlyDescending, Self::StrictlyDescending) => true,
            (
                Self::KeyOrdered {
                    key_id: a,
                    ascending: aa,
                    strict: sa,
                },
                Self::KeyOrdered {
                    key_id: b,
                    ascending: ab,
                    strict: sb,
                },
            ) => a == b && aa == ab && (sa || !sb),
            _ => false,
        }
    }

    /// Returns `true` iff reversing `self` yields a tag compatible with `target`.
    #[inline]
    #[must_use]
    pub const fn is_opposite_of(self, target: Self) -> bool {
        self.is_ordered() && target.is_ordered() && self.reversed().is_compatible_with(target)
    }

    /// Returns `true` iff an adjacent comparison result `cmp(prev, next)`
    /// satisfies this order tag.
    #[inline]
    #[must_use]
    pub const fn satisfies_pair(self, cmp: Ordering) -> bool {
        match self {
            Self::Unordered => true,
            Self::Ascending
            | Self::KeyOrdered {
                ascending: true,
                strict: false,
                ..
            } => !matches!(cmp, Ordering::Greater),
            Self::StrictlyAscending
            | Self::KeyOrdered {
                ascending: true,
                strict: true,
                ..
            } => matches!(cmp, Ordering::Less),
            Self::Descending
            | Self::KeyOrdered {
                ascending: false,
                strict: false,
                ..
            } => !matches!(cmp, Ordering::Less),
            Self::StrictlyDescending
            | Self::KeyOrdered {
                ascending: false,
                strict: true,
                ..
            } => matches!(cmp, Ordering::Greater),
        }
    }

    /// Order tag preserved by any contiguous slice (`take`, `drop`, `range_slice`).
    #[inline]
    #[must_use]
    pub const fn after_slice(self) -> Self {
        self
    }

    /// Order tag preserved by any order-preserving subsequence filter.
    #[inline]
    #[must_use]
    pub const fn after_filter(self) -> Self {
        self
    }

    /// Computes the exact order tag of `concat(left, right)` given the boundary
    /// comparison `cmp(left.last(), right.first())` between two non-empty sequences.
    #[inline]
    #[must_use]
    pub const fn after_concat_boundary(left: Self, right: Self, boundary_cmp: Ordering) -> Self {
        match (left, right) {
            (
                Self::Ascending | Self::StrictlyAscending,
                Self::Ascending | Self::StrictlyAscending,
            ) => match boundary_cmp {
                Ordering::Less => {
                    if left.is_strict() && right.is_strict() {
                        Self::StrictlyAscending
                    } else {
                        Self::Ascending
                    }
                }
                Ordering::Equal => Self::Ascending,
                Ordering::Greater => Self::Unordered,
            },
            (
                Self::Descending | Self::StrictlyDescending,
                Self::Descending | Self::StrictlyDescending,
            ) => match boundary_cmp {
                Ordering::Greater => {
                    if left.is_strict() && right.is_strict() {
                        Self::StrictlyDescending
                    } else {
                        Self::Descending
                    }
                }
                Ordering::Equal => Self::Descending,
                Ordering::Less => Self::Unordered,
            },
            (
                Self::KeyOrdered {
                    key_id: k1,
                    ascending: a1,
                    strict: s1,
                },
                Self::KeyOrdered {
                    key_id: k2,
                    ascending: a2,
                    strict: s2,
                },
            ) if k1 == k2 && a1 == a2 => {
                let good_strict = if a1 {
                    matches!(boundary_cmp, Ordering::Less)
                } else {
                    matches!(boundary_cmp, Ordering::Greater)
                };
                if good_strict {
                    Self::KeyOrdered {
                        key_id: k1,
                        ascending: a1,
                        strict: s1 && s2,
                    }
                } else if matches!(boundary_cmp, Ordering::Equal) {
                    Self::KeyOrdered {
                        key_id: k1,
                        ascending: a1,
                        strict: false,
                    }
                } else {
                    Self::Unordered
                }
            }
            _ => Self::Unordered,
        }
    }
}

/// Execution strategy chosen by [`decide_sort_strategy`] for sort pruning.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SortStrategy {
    /// `O(1)` zero-copy no-op: input already satisfies target order (or `len <= 1`).
    ElideNoOp,
    /// `O(n)` zero-comparison reversal: input is strictly opposite (`0` ties).
    ReverseStrict,
    /// `O(n)` stable run-preserving reversal: input is non-strict opposite.
    ReverseStableRuns,
    /// `O(n log n)` deterministic iterative bottom-up natural-run stable merge sort.
    StableMergeSort,
}

/// Selects the fastest sound sort strategy from the proven input tag, target
/// order tag, and sequence length.
#[inline]
#[must_use]
pub const fn decide_sort_strategy(current: OrderTag, target: OrderTag, len: u64) -> SortStrategy {
    if len <= 1 || current.is_compatible_with(target) {
        return SortStrategy::ElideNoOp;
    }
    if current.is_opposite_of(target) {
        if current.is_strict() {
            SortStrategy::ReverseStrict
        } else {
            SortStrategy::ReverseStableRuns
        }
    } else {
        SortStrategy::StableMergeSort
    }
}

/// Error returned by checked [`Seq`](crate::Seq) operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SeqError {
    /// Underlying PAM tree allocation, refcount, rank, or comparator error.
    #[error(transparent)]
    Pam(#[from] PamError),
    /// Operation required an order relation incompatible with the sequence's tag.
    #[error("sequence order tag {actual:?} is incompatible with required {expected:?}")]
    IncompatibleOrder {
        /// Actual proven tag carried by the sequence.
        actual: OrderTag,
        /// Required order tag for the operation.
        expected: OrderTag,
    },
    /// Checked constructor or verifier found adjacent elements violating `order`.
    #[error("sequence order invariant violated at rank {rank} for {order:?}")]
    OrderViolation {
        /// Order tag that was violated.
        order: OrderTag,
        /// 0-based rank of the second element in the violating adjacent pair.
        rank: u64,
    },
}
