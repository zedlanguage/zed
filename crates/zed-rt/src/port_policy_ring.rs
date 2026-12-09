//! Fixed-capacity zero-steady-allocation bounded port ring buffers, exact
//! integer token-bucket rate limiters, and concurrency bounds (`R5-01a/resilience`).

#![forbid(unsafe_code)]

use crate::port_policy::PolicyError;
use crate::port_types::{OverflowPolicy, PortKind};

/// Outcome of pushing an item into a [`BoundedPortQueue`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QueuePushOutcome<T> {
    /// Item was stored into a free ring slot with zero eviction.
    Enqueued,
    /// Queue was full under `#dropOldest`; oldest item was evicted and returned.
    DroppedOldest(T),
    /// Queue was full under `#dropNewest`; incoming item was dropped and returned.
    DroppedNewest(T),
    /// Queue was full under `#block`; caller should suspend threadlessly until a pop.
    Blocked(T),
    /// Queue was full under `#full`; push rejected immediately (`#full`).
    Full(T),
}

/// Fixed-capacity `O(1)` ring buffer enforcing port [`OverflowPolicy`] semantics
/// (`design/03-06 §6.9`) with **zero heap allocation** after construction.
#[derive(Clone, Debug)]
pub struct BoundedPortQueue<T> {
    slots: Vec<Option<T>>,
    head: usize,
    len: usize,
    policy: OverflowPolicy,
    dropped_count: u64,
    blocked_waiters: u64,
}

impl<T> BoundedPortQueue<T> {
    /// Largest supported ring, including rings with zero-sized slots.
    pub const MAX_CAPACITY: usize = 1 << 20;

    /// Creates a bounded port queue with `1..=Self::MAX_CAPACITY` preallocated slots.
    pub fn new(capacity: usize, policy: OverflowPolicy) -> Result<Self, PolicyError> {
        if capacity == 0 || capacity > Self::MAX_CAPACITY {
            return Err(PolicyError::InvalidConfig {
                detail: "bounded port queue capacity must be between 1 and 1048576 slots",
            });
        }
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(capacity)
            .map_err(|_| PolicyError::InvalidConfig {
                detail: "bounded port queue capacity exceeds allocation limits",
            })?;
        slots.resize_with(capacity, || None);
        Ok(Self {
            slots,
            head: 0,
            len: 0,
            policy,
            dropped_count: 0,
            blocked_waiters: 0,
        })
    }

    /// Creates a bounded port queue after checking that `kind` permits `policy`
    /// (`design/03-06 §6.9` port-kind overflow table).
    pub fn new_for_kind(
        capacity: usize,
        kind: PortKind,
        policy: OverflowPolicy,
    ) -> Result<Self, PolicyError> {
        if !kind.permits_overflow(policy) {
            return Err(PolicyError::ContractMismatch {
                detail: format!(
                    "overflow policy #{} is not permitted for port kind {kind:?}",
                    policy.atom_name()
                ),
            });
        }
        Self::new(capacity, policy)
    }

    /// Fixed ring capacity.
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.slots.len()
    }

    /// Current number of buffered entries.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` iff zero entries are buffered.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns `true` iff `len == capacity`.
    #[must_use]
    pub fn is_full(&self) -> bool {
        self.len == self.slots.len()
    }

    /// Configured overflow policy.
    #[must_use]
    pub const fn policy(&self) -> OverflowPolicy {
        self.policy
    }

    /// Cumulative entries dropped under `#dropOldest` or `#dropNewest`.
    #[must_use]
    pub const fn dropped_count(&self) -> u64 {
        self.dropped_count
    }

    /// Number of producers currently awaiting space under `#block`.
    #[must_use]
    pub const fn blocked_waiters(&self) -> u64 {
        self.blocked_waiters
    }

    /// Peeks at the oldest buffered entry in `O(1)`.
    #[must_use]
    pub fn peek(&self) -> Option<&T> {
        if self.len == 0 {
            None
        } else {
            self.slots[self.head].as_ref()
        }
    }

    /// Pushes `item` into the ring in `O(1)` with **zero heap allocations**.
    pub fn push(&mut self, item: T) -> QueuePushOutcome<T> {
        let cap = self.slots.len();
        if self.len < cap {
            let tail = (self.head + self.len) % cap;
            self.slots[tail] = Some(item);
            self.len += 1;
            return QueuePushOutcome::Enqueued;
        }
        match self.policy {
            OverflowPolicy::DropOldest => {
                let evicted = self.slots[self.head].replace(item);
                self.head = (self.head + 1) % cap;
                self.dropped_count = self.dropped_count.saturating_add(1);
                evicted.map_or(QueuePushOutcome::Enqueued, QueuePushOutcome::DroppedOldest)
            }
            OverflowPolicy::DropNewest => {
                self.dropped_count = self.dropped_count.saturating_add(1);
                QueuePushOutcome::DroppedNewest(item)
            }
            OverflowPolicy::Block => {
                self.blocked_waiters = self.blocked_waiters.saturating_add(1);
                QueuePushOutcome::Blocked(item)
            }
            OverflowPolicy::Full => QueuePushOutcome::Full(item),
        }
    }

    /// Pops the oldest buffered entry in `O(1)` with **zero heap allocations**.
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let item = self.slots[self.head].take();
        self.head = (self.head + 1) % self.slots.len();
        self.len -= 1;
        self.blocked_waiters = self.blocked_waiters.saturating_sub(1);
        item
    }
}

/// Exact integer token-bucket rate limiter (`rate(n, per:)` in `design/05-05 §6.2`).
///
/// Tracks fractional tokens in exact `u128` units of `1 / period_ns` tokens so
/// refills suffer zero floating-point drift and zero heap allocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RateLimiter {
    burst: u64,
    period_ns: u64,
    tokens_scaled: u128,
    last_refill_ns: u64,
}

impl RateLimiter {
    /// Creates a full token bucket allowing `burst >= 1` calls per `period_ns >= 1`.
    pub const fn new(burst: u64, period_ns: u64, start_ns: u64) -> Result<Self, PolicyError> {
        if burst == 0 || period_ns == 0 {
            return Err(PolicyError::InvalidConfig {
                detail: "rate limiter burst and period must be strictly positive",
            });
        }
        Ok(Self {
            burst,
            period_ns,
            tokens_scaled: (burst as u128) * (period_ns as u128),
            last_refill_ns: start_ns,
        })
    }

    /// Configured burst capacity (`n`).
    #[must_use]
    pub const fn burst(&self) -> u64 {
        self.burst
    }

    /// Configured refill period in nanoseconds (`per:`).
    #[must_use]
    pub const fn period_ns(&self) -> u64 {
        self.period_ns
    }

    /// Whole tokens currently available at `now_ns` without consuming any.
    #[must_use]
    pub const fn available_tokens(&self, now_ns: u64) -> u64 {
        let scaled = self.refilled_scaled(now_ns);
        (scaled / (self.period_ns as u128)) as u64
    }

    /// Attempts to consume one token at monotonic timestamp `now_ns` in `O(1)`.
    pub const fn try_acquire(&mut self, now_ns: u64) -> Result<(), PolicyError> {
        self.refill(now_ns);
        let one_token = self.period_ns as u128;
        if self.tokens_scaled >= one_token {
            self.tokens_scaled -= one_token;
            Ok(())
        } else {
            let deficit = one_token - self.tokens_scaled;
            let rate = self.burst as u128;
            // Guaranteed `<= u64::MAX` since `deficit <= period_ns <= u64::MAX` and `rate >= 1`.
            let retry_after_ns = deficit.div_ceil(rate) as u64;
            Err(PolicyError::RateLimited { retry_after_ns })
        }
    }

    const fn refilled_scaled(&self, now_ns: u64) -> u128 {
        let max_scaled = (self.burst as u128) * (self.period_ns as u128);
        let elapsed = now_ns.saturating_sub(self.last_refill_ns);
        let added = (elapsed as u128).saturating_mul(self.burst as u128);
        let sum = self.tokens_scaled.saturating_add(added);
        if sum > max_scaled { max_scaled } else { sum }
    }

    const fn refill(&mut self, now_ns: u64) {
        if now_ns > self.last_refill_ns {
            self.tokens_scaled = self.refilled_scaled(now_ns);
            self.last_refill_ns = now_ns;
        }
    }
}

/// Outcome of attempting to enter a [`ConcurrencyBound`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConcurrencyOutcome {
    /// Permit acquired immediately (`in_flight` incremented).
    Acquired,
    /// Limit reached under `#block`; caller should wait threadlessly.
    Blocked,
    /// Limit reached under `#full`; call rejected immediately.
    Full,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BoundOverflow {
    Block,
    Full,
}

/// Zero-allocation `O(1)` in-flight concurrency limiter (`bound(n)` on call ports).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConcurrencyBound {
    limit: usize,
    in_flight: usize,
    overflow: BoundOverflow,
}

impl ConcurrencyBound {
    /// Creates a concurrency limiter (`limit >= 1`, overflow strictly `#block` or `#full`).
    pub fn new(limit: usize, overflow: OverflowPolicy) -> Result<Self, PolicyError> {
        if limit == 0 {
            return Err(PolicyError::InvalidConfig {
                detail: "concurrency bound must be >= 1",
            });
        }
        let bound_overflow = match overflow {
            OverflowPolicy::Block => BoundOverflow::Block,
            OverflowPolicy::Full => BoundOverflow::Full,
            OverflowPolicy::DropOldest | OverflowPolicy::DropNewest => {
                return Err(PolicyError::ContractMismatch {
                    detail: format!(
                        "concurrency bound permits only #block or #full, not #{}",
                        overflow.atom_name()
                    ),
                });
            }
        };
        Ok(Self {
            limit,
            in_flight: 0,
            overflow: bound_overflow,
        })
    }

    /// Configured maximum simultaneous in-flight operations.
    #[must_use]
    pub const fn limit(&self) -> usize {
        self.limit
    }

    /// Current number of active in-flight operations.
    #[must_use]
    pub const fn in_flight(&self) -> usize {
        self.in_flight
    }

    /// Attempts to acquire one concurrency slot in `O(1)`.
    pub const fn try_acquire(&mut self) -> ConcurrencyOutcome {
        if self.in_flight < self.limit {
            self.in_flight += 1;
            ConcurrencyOutcome::Acquired
        } else {
            match self.overflow {
                BoundOverflow::Block => ConcurrencyOutcome::Blocked,
                BoundOverflow::Full => ConcurrencyOutcome::Full,
            }
        }
    }

    /// Releases one active concurrency slot in `O(1)`.
    pub const fn release(&mut self) {
        self.in_flight = self.in_flight.saturating_sub(1);
    }
}
