//! Public types, weight-balance constants, three-region join policies, key
//! comparators, and explicit allocation budget for PAM trees.

use std::cmp::Ordering;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use thiserror::Error;

use crate::heap::{RtError, RtHeap};
use crate::word::Word;

/// Proven Hirai-Yamamoto / Blelloch-Ferizovic-Sun weight-balance ratio `Δ = 3`.
pub const WB_DELTA: u64 = 3;

/// Proven Hirai-Yamamoto / Blelloch-Ferizovic-Sun single-rotation threshold `Γ = 2`.
pub const WB_GAMMA: u64 = 2;

/// Maximum depth of any valid `WB(3, 2)` tree up to `2^64 - 1` nodes (`< 155`).
pub(crate) const MAX_WB_DEPTH: usize = 160;

/// Returns `true` iff subtrees of sizes `left_size` and `right_size` satisfy
/// the `WB(3, 2)` balance invariant (`w(L) <= 3 * w(R) && w(R) <= 3 * w(L)`
/// where `w(t) = size(t) + 1`).
#[inline]
#[must_use]
pub const fn is_wb_balanced(left_size: u64, right_size: u64) -> bool {
    let lw = left_size.saturating_add(1);
    let rw = right_size.saturating_add(1);
    lw <= rw.saturating_mul(WB_DELTA) && rw <= lw.saturating_mul(WB_DELTA)
}

/// Venn region discriminant for three-region relational joins (`design/03-03 §3.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum JoinRegion {
    /// Keys present only in the left collection (`dom(A) \ dom(B)`).
    LeftOnly,
    /// Keys present in both collections (`dom(A) ∩ dom(B)`).
    Both,
    /// Keys present only in the right collection (`dom(B) \ dom(A)`).
    RightOnly,
}

/// Handling policy for one Venn region in [`Join3Policy`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RegionPolicy {
    /// Emit transformed entries for keys falling in this region.
    Keep,
    /// Omit keys falling in this region.
    Drop,
    /// Fail deterministically with [`PamError::RegionNotEmpty`] if any key falls here.
    AssertEmpty,
}

/// Three-region relational join policy triple (`design/03-03 §3.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Join3Policy {
    /// Policy for keys in `dom(A) \ dom(B)`.
    pub left_only: RegionPolicy,
    /// Policy for keys in `dom(A) ∩ dom(B)`.
    pub both: RegionPolicy,
    /// Policy for keys in `dom(B) \ dom(A)`.
    pub right_only: RegionPolicy,
}

impl Join3Policy {
    /// `(#drop, #keep, #drop)` — keys present in both inputs.
    #[must_use]
    pub const fn inner_join() -> Self {
        Self {
            left_only: RegionPolicy::Drop,
            both: RegionPolicy::Keep,
            right_only: RegionPolicy::Drop,
        }
    }

    /// `(#assertEmpty, #keep, #assertEmpty)` — exact keyspace equality (`zip`).
    #[must_use]
    pub const fn zip() -> Self {
        Self {
            left_only: RegionPolicy::AssertEmpty,
            both: RegionPolicy::Keep,
            right_only: RegionPolicy::AssertEmpty,
        }
    }

    /// `(#keep, #keep, #drop)` — all keys of left input.
    #[must_use]
    pub const fn left_join() -> Self {
        Self {
            left_only: RegionPolicy::Keep,
            both: RegionPolicy::Keep,
            right_only: RegionPolicy::Drop,
        }
    }

    /// `(#drop, #keep, #keep)` — all keys of right input.
    #[must_use]
    pub const fn right_join() -> Self {
        Self {
            left_only: RegionPolicy::Drop,
            both: RegionPolicy::Keep,
            right_only: RegionPolicy::Keep,
        }
    }

    /// `(#keep, #keep, #keep)` — full outer union of keys.
    #[must_use]
    pub const fn outer_join() -> Self {
        Self {
            left_only: RegionPolicy::Keep,
            both: RegionPolicy::Keep,
            right_only: RegionPolicy::Keep,
        }
    }

    /// `(#keep, #drop, #drop)` — keys of left absent from right.
    #[must_use]
    pub const fn left_anti_join() -> Self {
        Self {
            left_only: RegionPolicy::Keep,
            both: RegionPolicy::Drop,
            right_only: RegionPolicy::Drop,
        }
    }

    /// `(#drop, #drop, #keep)` — keys of right absent from left.
    #[must_use]
    pub const fn right_anti_join() -> Self {
        Self {
            left_only: RegionPolicy::Drop,
            both: RegionPolicy::Drop,
            right_only: RegionPolicy::Keep,
        }
    }

    /// `(#keep, #drop, #keep)` — keys present in strictly one side.
    #[must_use]
    pub const fn symmetric_diff() -> Self {
        Self {
            left_only: RegionPolicy::Keep,
            both: RegionPolicy::Drop,
            right_only: RegionPolicy::Keep,
        }
    }

    /// `(#keep, #assertEmpty, #keep)` — disjoint keyspace union (`⊎`).
    #[must_use]
    pub const fn disjoint_union() -> Self {
        Self {
            left_only: RegionPolicy::Keep,
            both: RegionPolicy::AssertEmpty,
            right_only: RegionPolicy::Keep,
        }
    }
}

/// Error returned by checked PAM tree operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PamError {
    /// Allocation budget exceeded or global allocator returned null.
    #[error("PAM node allocation failed for {bytes} bytes")]
    OutOfMemory {
        /// Requested node size in bytes.
        bytes: usize,
    },
    /// Reference count overflowed `u64::MAX`.
    #[error("PAM node reference count overflowed u64::MAX")]
    RefCountOverflow,
    /// Requested order-statistic rank was `>= tree.len()`.
    #[error("PAM rank {rank} out of bounds for length {len}")]
    OutOfBounds {
        /// Requested 0-based rank.
        rank: u64,
        /// Actual number of entries in the tree.
        len: u64,
    },
    /// Three-region join encountered a key in a [`RegionPolicy::AssertEmpty`] region.
    #[error("three-region join assertion failed: region {region:?} was non-empty")]
    RegionNotEmpty {
        /// Non-empty forbidden region.
        region: JoinRegion,
    },
    /// Comparator failed while ordering runtime [`Word`] keys.
    #[error("PAM key comparison failed: {0}")]
    KeyCompare(#[from] RtError),
    /// Input supplied to `from_sorted_checked` was not strictly ascending.
    #[error("PAM sorted constructor received unsorted or duplicate adjacent keys")]
    UnsortedInput,
}

/// Deterministic total key ordering strategy for PAM operations.
pub trait PamOrder<K> {
    /// Compares two keys under a strict total order.
    fn cmp_keys(&self, a: &K, b: &K) -> Result<Ordering, PamError>;
}

/// Standard [`Ord`] comparator for generic ordered keys.
#[derive(Clone, Copy, Debug, Default)]
pub struct StdOrd;

impl<K: Ord> PamOrder<K> for StdOrd {
    #[inline]
    fn cmp_keys(&self, a: &K, b: &K) -> Result<Ordering, PamError> {
        Ok(a.cmp(b))
    }
}

/// Canonical Zed runtime [`Word`] comparator backed by [`RtHeap::cmp_words`].
#[derive(Clone, Copy, Debug)]
pub struct WordOrder<'a> {
    heap: &'a RtHeap,
}

impl<'a> WordOrder<'a> {
    /// Creates a canonical [`Word`] comparator borrowing `heap`.
    ///
    /// # Safety
    /// Every [`Word`] passed to [`PamOrder::cmp_keys`] on the returned comparator must
    /// either be an immediate scalar or point to a live [`crate::RcHeader`] allocated by `heap`.
    #[expect(
        unsafe_code,
        reason = "WordOrder delegates PamOrder::cmp_keys to raw-Word RtHeap dereferencing"
    )]
    #[must_use]
    pub const unsafe fn new(heap: &'a RtHeap) -> Self {
        Self { heap }
    }
}

impl PamOrder<Word> for WordOrder<'_> {
    #[inline]
    fn cmp_keys(&self, a: &Word, b: &Word) -> Result<Ordering, PamError> {
        self.heap
            .cmp_words_inner(*a, *b)
            .map_err(PamError::KeyCompare)
    }
}

/// Allocation, deallocation, and Perceus in-place reuse counters for [`PamBudget`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PamStats {
    /// Currently live PAM nodes tracked by this budget.
    pub live_nodes: u64,
    /// Currently live heap bytes tracked by this budget.
    pub live_bytes: u64,
    /// Total fresh OS node allocations performed.
    pub total_allocs: u64,
    /// Total OS node deallocations performed.
    pub total_frees: u64,
    /// Total Perceus `rc == 1` in-place node reuses performed (zero OS allocation).
    pub total_reuses: u64,
    /// Peak `live_bytes` observed by this budget.
    pub peak_live_bytes: u64,
}

/// Shared atomic accounting ledger owned jointly by a [`PamBudget`] and every
/// live [`crate::pam_node::PamNode`] allocated under it.
///
/// Guarantees that freeing a node—whether through ordinary `Drop` or through
/// `drop_budgeted` with a different budget—always credits its true originating
/// budget and never deducts from an unrelated budget.
#[derive(Debug, Default)]
pub(crate) struct PamBudgetAccount {
    live_nodes: AtomicU64,
    live_bytes: AtomicU64,
    total_allocs: AtomicU64,
    total_frees: AtomicU64,
    total_reuses: AtomicU64,
    peak_live_bytes: AtomicU64,
}

impl PamBudgetAccount {
    #[inline]
    fn live_bytes(&self) -> u64 {
        self.live_bytes.load(AtomicOrdering::Relaxed)
    }

    #[inline]
    pub(crate) fn stats(&self) -> PamStats {
        PamStats {
            live_nodes: self.live_nodes.load(AtomicOrdering::Relaxed),
            live_bytes: self.live_bytes.load(AtomicOrdering::Relaxed),
            total_allocs: self.total_allocs.load(AtomicOrdering::Relaxed),
            total_frees: self.total_frees.load(AtomicOrdering::Relaxed),
            total_reuses: self.total_reuses.load(AtomicOrdering::Relaxed),
            peak_live_bytes: self.peak_live_bytes.load(AtomicOrdering::Relaxed),
        }
    }

    #[inline]
    pub(crate) fn record_alloc(&self, bytes: usize) {
        let b_u64 = bytes as u64;
        self.live_nodes.fetch_add(1, AtomicOrdering::Relaxed);
        let next_live = self
            .live_bytes
            .fetch_add(b_u64, AtomicOrdering::Relaxed)
            .saturating_add(b_u64);
        self.total_allocs.fetch_add(1, AtomicOrdering::Relaxed);
        self.peak_live_bytes
            .fetch_max(next_live, AtomicOrdering::Relaxed);
    }

    #[inline]
    pub(crate) fn record_free(&self, bytes: usize) {
        self.live_nodes.fetch_sub(1, AtomicOrdering::Relaxed);
        self.live_bytes
            .fetch_sub(bytes as u64, AtomicOrdering::Relaxed);
        self.total_frees.fetch_add(1, AtomicOrdering::Relaxed);
    }

    #[inline]
    pub(crate) fn record_reuse(&self) {
        self.total_reuses.fetch_add(1, AtomicOrdering::Relaxed);
    }
}

/// Explicit, zero-global-state allocation budget and Perceus reuse meter for PAM trees.
///
/// Nodes allocated under a [`PamBudget`] retain a lightweight reference to its
/// originating accounting ledger, so ordinary [`Drop`] automatically reclaims
/// budget capacity and `drop_budgeted(&mut other)` can never deduct from an
/// unrelated budget.
#[derive(Clone, Debug, Default)]
pub struct PamBudget {
    account: Option<Arc<PamBudgetAccount>>,
    unattached_reuses: u64,
    max_live_bytes: Option<u64>,
}

impl PamBudget {
    /// Creates an unbounded PAM statistics tracker with zero heap allocation.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            account: None,
            unattached_reuses: 0,
            max_live_bytes: None,
        }
    }

    /// Creates a PAM budget rejecting allocations that would exceed `max_live_bytes`.
    #[must_use]
    pub const fn with_limit(max_live_bytes: u64) -> Self {
        let mut b = Self::new();
        b.max_live_bytes = Some(max_live_bytes);
        b
    }

    /// Returns current allocation and reuse statistics.
    #[must_use]
    pub fn stats(&self) -> PamStats {
        match &self.account {
            Some(acct) => acct.stats(),
            None => PamStats {
                total_reuses: self.unattached_reuses,
                ..PamStats::default()
            },
        }
    }

    /// Returns the configured live-byte ceiling, if any.
    #[must_use]
    pub const fn memory_limit(&self) -> Option<u64> {
        self.max_live_bytes
    }

    #[inline]
    pub(crate) fn check_alloc(&self, bytes: usize) -> Result<(), PamError> {
        let b_u64 = bytes as u64;
        let cur = self
            .account
            .as_deref()
            .map_or(0, PamBudgetAccount::live_bytes);
        if let Some(limit) = self.max_live_bytes
            && cur.saturating_add(b_u64) > limit
        {
            return Err(PamError::OutOfMemory { bytes });
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn charge_alloc(&mut self, bytes: usize) -> Arc<PamBudgetAccount> {
        let acct = self.account.get_or_insert_with(|| {
            let fresh = Arc::new(PamBudgetAccount::default());
            fresh
                .total_reuses
                .store(self.unattached_reuses, AtomicOrdering::Relaxed);
            self.unattached_reuses = 0;
            fresh
        });
        acct.record_alloc(bytes);
        Arc::clone(acct)
    }

    #[inline]
    pub(crate) fn record_reuse(&mut self) {
        if let Some(acct) = &self.account {
            acct.record_reuse();
        } else {
            self.unattached_reuses = self.unattached_reuses.saturating_add(1);
        }
    }
}
