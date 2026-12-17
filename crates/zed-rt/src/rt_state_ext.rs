//! Per-[`crate::RtContext`] lazy transactional [`Store`]/[`StoreTxn`] and port
//! resilience policy state tables (`R5-01a/resilience`).
//!
//! Zero heap allocation until a program invokes `store*` or `policy*` operations,
//! keeping non-store/non-policy AOT binaries compact and zero-overhead.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::iter_drop::ResourceFinalizerRegistry;
use crate::port_policy::{
    BackoffSchedule, BoundedPortQueue, CircuitBreaker, Deadline, HedgeLegResult, HedgePolicy,
    HedgeWinner, ManualClock, PolicyError, QueuePushOutcome, RateLimiter, RetryPolicy,
};
use crate::port_types::{CommitStrength, IoReason, OverflowPolicy};
use crate::store::{
    Store, StoreColType, StoreColumn, StoreError, StoreKind, StoreRow, StoreSchema, StoreTxn,
    StoreValue,
};

const KV_KEY_COL: &str = "key";
const KV_VAL_COL: &str = "value";

#[derive(Debug)]
struct StoreSlot {
    store: Store,
    registry: ResourceFinalizerRegistry<Store>,
    txns: BTreeMap<u64, StoreTxn>,
}

/// Per-execution transactional [`Store`] + [`StoreTxn`] table with Step-2
/// zero-allocation `onAbort(rollback)` cleanup on drop.
#[derive(Debug, Default)]
pub struct RtStoreTable {
    next_id: u64,
    stores: BTreeMap<u64, StoreSlot>,
}

impl Drop for RtStoreTable {
    fn drop(&mut self) {
        for slot in self.stores.values_mut() {
            slot.txns.clear();
            let _ = slot.registry.release_all(&mut slot.store);
        }
    }
}

impl RtStoreTable {
    /// Opens a fresh in-memory KV [`Store`] starting at `initial_gen`, returning its handle ID.
    pub fn open_store(&mut self, initial_gen: u64) -> Result<u64, StoreError> {
        let schema = StoreSchema::new(
            "kv",
            StoreKind::Kv,
            CommitStrength::Transactional,
            vec![
                StoreColumn::new(KV_KEY_COL, StoreColType::Utf8String { max_len: None })
                    .primary_key(),
                StoreColumn::new(KV_VAL_COL, StoreColType::Utf8String { max_len: None }),
            ],
        )?;
        let store = Store::with_initial_generation(schema, initial_gen);
        self.next_id = self.next_id.saturating_add(1);
        let id = self.next_id;
        self.stores.insert(
            id,
            StoreSlot {
                store,
                registry: ResourceFinalizerRegistry::new(),
                txns: BTreeMap::new(),
            },
        );
        Ok(id)
    }

    /// Begins a persistent-snapshot [`StoreTxn`] registered with Step-2 `onAbort(rollback)`.
    pub fn begin(&mut self, store_id: u64) -> Result<u64, StoreError> {
        let slot = self.slot_mut(store_id)?;
        let txn = StoreTxn::begin(&mut slot.store, &mut slot.registry)?;
        let tid = txn.txn_id();
        slot.txns.insert(tid, txn);
        Ok(tid)
    }

    /// Reads `key` strictly from `txn_id`'s staged writes overlaid on its pinned `base_gen` snapshot.
    pub fn get(&self, store_id: u64, txn_id: u64, key: &str) -> Result<String, StoreError> {
        let slot = self.slot(store_id)?;
        let txn = slot
            .txns
            .get(&txn_id)
            .ok_or(StoreError::TxnAlreadyConsumed { txn_id })?;
        let row = txn.get(&slot.store, key)?;
        match row.get(KV_VAL_COL) {
            Some(StoreValue::Utf8(s)) => Ok(s.clone()),
            _ => Err(StoreError::NotFound {
                key: key.to_owned(),
            }),
        }
    }

    /// Stages a key-value insert/update inside open transaction `txn_id`.
    pub fn put(
        &mut self,
        store_id: u64,
        txn_id: u64,
        key: &str,
        value: &str,
    ) -> Result<(), StoreError> {
        let slot = self.slot_mut(store_id)?;
        let txn = slot
            .txns
            .get_mut(&txn_id)
            .ok_or(StoreError::TxnAlreadyConsumed { txn_id })?;
        let row = StoreRow::new()
            .with_col(KV_KEY_COL, StoreValue::Utf8(key.to_owned()))
            .with_col(KV_VAL_COL, StoreValue::Utf8(value.to_owned()));
        txn.put(key.to_owned(), row);
        Ok(())
    }

    /// Stages a key deletion inside open transaction `txn_id`.
    pub fn delete(&mut self, store_id: u64, txn_id: u64, key: &str) -> Result<(), StoreError> {
        let slot = self.slot_mut(store_id)?;
        let txn = slot
            .txns
            .get_mut(&txn_id)
            .ok_or(StoreError::TxnAlreadyConsumed { txn_id })?;
        txn.delete(key.to_owned());
        Ok(())
    }

    /// Atomically commits `txn_id`, enforcing optimistic concurrency (`#collision`) and
    /// `checked_add(1)` generation overflow (`StoreError::GenerationOverflow`).
    pub fn commit(&mut self, store_id: u64, txn_id: u64) -> Result<u64, StoreError> {
        let slot = self.slot_mut(store_id)?;
        let txn = slot
            .txns
            .remove(&txn_id)
            .ok_or(StoreError::TxnAlreadyConsumed { txn_id })?;
        txn.commit(&mut slot.store, &mut slot.registry)
    }

    /// Explicitly rolls back `txn_id` and unregisters its Step-2 `onAbort` finalizer.
    pub fn rollback(&mut self, store_id: u64, txn_id: u64) -> Result<(), StoreError> {
        let slot = self.slot_mut(store_id)?;
        let txn = slot
            .txns
            .remove(&txn_id)
            .ok_or(StoreError::TxnAlreadyConsumed { txn_id })?;
        txn.rollback(&mut slot.store, &mut slot.registry)
    }

    /// Returns the store's current monotonically increasing generation counter.
    pub fn generation(&self, store_id: u64) -> Result<u64, StoreError> {
        Ok(self.slot(store_id)?.store.generation())
    }

    fn slot(&self, store_id: u64) -> Result<&StoreSlot, StoreError> {
        self.stores
            .get(&store_id)
            .ok_or_else(|| StoreError::NotFound {
                key: format!("store#{store_id}"),
            })
    }

    fn slot_mut(&mut self, store_id: u64) -> Result<&mut StoreSlot, StoreError> {
        self.stores
            .get_mut(&store_id)
            .ok_or_else(|| StoreError::NotFound {
                key: format!("store#{store_id}"),
            })
    }
}

/// Per-execution port resilience policy table (`breaker`, `rate`, `bound`, `retry`, `hedge`, `timeout`).
#[derive(Debug, Default)]
pub struct RtPolicyTable {
    next_id: u64,
    breakers: BTreeMap<u64, CircuitBreaker>,
    rates: BTreeMap<u64, RateLimiter>,
    queues: BTreeMap<u64, BoundedPortQueue<i64>>,
}

impl RtPolicyTable {
    fn alloc_id(&mut self) -> u64 {
        self.next_id = self.next_id.saturating_add(1);
        self.next_id
    }

    /// Checks `@timeout(budget_ns)` against simulated/observed `elapsed_ns`.
    pub fn check_timeout(budget_ns: i64, elapsed_ns: i64) -> Result<(), PolicyError> {
        if budget_ns <= 0 || elapsed_ns < 0 {
            return Err(PolicyError::InvalidConfig {
                detail: "timeout budget must be > 0 and elapsed >= 0",
            });
        }
        Deadline::at_ns(budget_ns as u64).check(elapsed_ns as u64)
    }

    /// Runs [`RetryPolicy::execute`] deterministically, returning `(attempts, total_backoff_ns)`.
    pub fn run_retry(
        max_retries: i64,
        base_delay_ns: i64,
        fail_count: i64,
        idempotent: bool,
    ) -> Result<(u32, u64), PolicyError> {
        let Ok(max_r) = u32::try_from(max_retries) else {
            return Err(PolicyError::InvalidConfig {
                detail: "max_retries must be non-negative u32",
            });
        };
        let Ok(base) = u64::try_from(base_delay_ns) else {
            return Err(PolicyError::InvalidConfig {
                detail: "base_delay_ns must be non-negative",
            });
        };
        let Ok(fails) = u32::try_from(fail_count) else {
            return Err(PolicyError::InvalidConfig {
                detail: "fail_count must be non-negative u32",
            });
        };
        let commit = if idempotent {
            CommitStrength::Idempotent
        } else {
            CommitStrength::Raw
        };
        let policy = RetryPolicy::new(
            max_r,
            BackoffSchedule::Exponential {
                base_ns: base,
                max_ns: base.saturating_mul(64).max(base),
            },
        );
        let mut clock = ManualClock::new(0);
        let out = policy.execute(commit, &mut clock, None, |attempt, _| {
            if attempt < fails {
                Err(PolicyError::Io(IoReason::Busy))
            } else {
                Ok(())
            }
        })?;
        Ok((out.attempts, out.total_backoff_ns))
    }

    /// Runs [`HedgePolicy::execute_raced`] deterministically, returning `(winner_code, elapsed_ns)`
    /// (`1` = primary, `2` = secondary).
    pub fn run_hedge(
        hedge_after_ns: i64,
        primary_ns: i64,
        secondary_ns: i64,
        idempotent: bool,
    ) -> Result<(i64, u64), PolicyError> {
        let (Ok(after), Ok(p_ns), Ok(s_ns)) = (
            u64::try_from(hedge_after_ns),
            u64::try_from(primary_ns),
            u64::try_from(secondary_ns),
        ) else {
            return Err(PolicyError::InvalidConfig {
                detail: "hedge durations must be non-negative",
            });
        };
        let commit = if idempotent {
            CommitStrength::Idempotent
        } else {
            CommitStrength::Raw
        };
        let policy = HedgePolicy::new(after)?;
        let mut clock = ManualClock::new(0);
        let out = policy.execute_raced(
            commit,
            &mut clock,
            None,
            || HedgeLegResult {
                duration_ns: p_ns,
                outcome: Ok(1i64),
            },
            || HedgeLegResult {
                duration_ns: s_ns,
                outcome: Ok(2i64),
            },
        )?;
        let winner = match out.winner {
            HedgeWinner::Primary => 1,
            HedgeWinner::Secondary => 2,
        };
        Ok((winner, out.elapsed_ns))
    }

    /// Allocates a [`CircuitBreaker`] handle.
    pub fn new_breaker(
        &mut self,
        failure_threshold: i64,
        cooldown_ns: i64,
    ) -> Result<u64, PolicyError> {
        let Ok(thresh) = u32::try_from(failure_threshold) else {
            return Err(PolicyError::InvalidConfig {
                detail: "failure_threshold must be non-negative u32",
            });
        };
        let Ok(cool) = u64::try_from(cooldown_ns) else {
            return Err(PolicyError::InvalidConfig {
                detail: "cooldown_ns must be non-negative",
            });
        };
        let breaker = CircuitBreaker::new(thresh, cool)?;
        let id = self.alloc_id();
        self.breakers.insert(id, breaker);
        Ok(id)
    }

    /// Executes one call gate through circuit breaker `handle` at `now_ns`.
    pub fn breaker_call(
        &mut self,
        handle: u64,
        ok: bool,
        now_ns: i64,
    ) -> Result<bool, PolicyError> {
        let Ok(now) = u64::try_from(now_ns) else {
            return Err(PolicyError::InvalidConfig {
                detail: "now_ns must be non-negative",
            });
        };
        let Some(breaker) = self.breakers.get_mut(&handle) else {
            return Err(PolicyError::Io(IoReason::NotFound));
        };
        breaker.allow_request(now)?;
        if ok {
            breaker.record_success();
            Ok(true)
        } else {
            breaker.record_failure(now);
            Ok(false)
        }
    }

    /// Allocates a [`RateLimiter`] handle.
    pub fn new_rate(
        &mut self,
        burst: i64,
        period_ns: i64,
        start_ns: i64,
    ) -> Result<u64, PolicyError> {
        let (Ok(b), Ok(p), Ok(s)) = (
            u64::try_from(burst),
            u64::try_from(period_ns),
            u64::try_from(start_ns),
        ) else {
            return Err(PolicyError::InvalidConfig {
                detail: "rate limiter parameters must be non-negative",
            });
        };
        let limiter = RateLimiter::new(b, p, s)?;
        let id = self.alloc_id();
        self.rates.insert(id, limiter);
        Ok(id)
    }

    /// Attempts to acquire one token from rate limiter `handle` at `now_ns`.
    pub fn rate_allow(&mut self, handle: u64, now_ns: i64) -> Result<(), PolicyError> {
        let Ok(now) = u64::try_from(now_ns) else {
            return Err(PolicyError::InvalidConfig {
                detail: "now_ns must be non-negative",
            });
        };
        let Some(limiter) = self.rates.get_mut(&handle) else {
            return Err(PolicyError::Io(IoReason::NotFound));
        };
        limiter.try_acquire(now)
    }

    /// Allocates a [`BoundedPortQueue<i64>`] handle (`mode`: 0=#full, 1=#dropOldest,
    /// 2=#dropNewest, 3=#block).
    pub fn new_bound(&mut self, capacity: i64, mode: i64) -> Result<u64, PolicyError> {
        let Ok(cap) = usize::try_from(capacity) else {
            return Err(PolicyError::InvalidConfig {
                detail: "capacity must be non-negative",
            });
        };
        let policy = match mode {
            0 => OverflowPolicy::Full,
            1 => OverflowPolicy::DropOldest,
            2 => OverflowPolicy::DropNewest,
            3 => OverflowPolicy::Block,
            _ => {
                return Err(PolicyError::InvalidConfig {
                    detail: "overflow mode must be 0..=3",
                });
            }
        };
        let queue = BoundedPortQueue::new(cap, policy)?;
        let id = self.alloc_id();
        self.queues.insert(id, queue);
        Ok(id)
    }

    /// Pushes `item` into bounded queue `handle`.
    pub fn bound_push(
        &mut self,
        handle: u64,
        item: i64,
    ) -> Result<QueuePushOutcome<i64>, PolicyError> {
        let Some(q) = self.queues.get_mut(&handle) else {
            return Err(PolicyError::Io(IoReason::NotFound));
        };
        Ok(q.push(item))
    }

    /// Pops the oldest item from bounded queue `handle`, or `Ok(None)` when empty.
    pub fn bound_pop(&mut self, handle: u64) -> Result<Option<i64>, PolicyError> {
        let Some(q) = self.queues.get_mut(&handle) else {
            return Err(PolicyError::Io(IoReason::NotFound));
        };
        Ok(q.pop())
    }
}
