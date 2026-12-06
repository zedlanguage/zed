//! Content-addressed BLAKE3 key and bounded deterministic `O(1)` FIFO/LRU cache
//! for runtime `compile` Futamura projections (`R7-01/rt-compile`,
//! `design/05-02 §3.3, §3.6`).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_zir::FuncId;

use crate::bta::BtaSeeds;
use crate::eval_cache::hash_const_val;
use crate::eval_ops::const_val_mem_bytes;
use crate::mix::{EquivalenceCert, MixStats};
use crate::residual::ResidualZir;
use crate::rt_compile::admit::{RtCompileError, RtCompileRefusal, hash_bta_seeds};
use crate::rt_compile::policy::RtCompileConfig;
use crate::spec::SpecArg;

/// Explicit BLAKE3 domain-separation tag for [`RtCompileKey`].
pub const DOM_RT_COMPILE_KEY: &[u8] = b"zed.stage.rt_compile.key.v1";

/// Explicit BLAKE3 domain-separation tag for [`RtCompileCache::state_digest`].
pub const DOM_RT_COMPILE_CACHE_STATE: &[u8] = b"zed.stage.rt_compile.cache_state.v1";

/// Content-addressed BLAKE3 key uniquely identifying a runtime `compile`
/// projection across `(alpha_inv_zir, target_func, static_args, target, limits, opt_policy)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RtCompileKey(pub Digest);

impl RtCompileKey {
    /// Returns the underlying 32-byte BLAKE3 [`Digest`].
    #[must_use]
    pub const fn as_digest(self) -> Digest {
        self.0
    }

    /// Returns the raw 32-byte digest reference.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }
}

/// Computes an interning-order-independent framed BLAKE3 [`RtCompileKey`]
/// spanning `(alpha_inv_zir, target_func, static_args, seeds, target, limits, opt_policy)`.
#[must_use]
pub fn compute_rt_compile_key(
    alpha_inv_zir_digest: Digest,
    target_func: Option<FuncId>,
    static_args: &[SpecArg],
    seeds: &BtaSeeds,
    config: &RtCompileConfig,
    interner: &Interner,
) -> RtCompileKey {
    let mut args_h = Hasher::new(Domain::Value);
    args_h.write_bytes(DOM_RT_COMPILE_KEY);
    args_h.write_u64(static_args.len() as u64);
    for arg in static_args {
        match arg {
            SpecArg::Dynamic => args_h.write_tag(0),
            SpecArg::Const(val) => {
                args_h.write_tag(1);
                hash_const_val(&mut args_h, val, Some(interner));
            }
            SpecArg::Refined(d) => {
                args_h.write_tag(2);
                args_h.write_digest(*d);
            }
            SpecArg::Closure(def) => {
                args_h.write_tag(3);
                args_h.write_u32(def.0);
            }
        }
    }
    let static_args_digest = args_h.finish();
    let seeds_digest = hash_bta_seeds(seeds, interner);

    let mut limits_h = Hasher::new(Domain::Zir);
    limits_h.write_u64(config.limits.work_limit);
    limits_h.write_u64(config.limits.mem_limit_bytes as u64);
    let limits_digest = limits_h.finish();

    let mut h = Hasher::new(Domain::Zir);
    h.write_bytes(DOM_RT_COMPILE_KEY);
    h.write_digest(alpha_inv_zir_digest);
    match target_func {
        Some(fid) => {
            h.write_tag(1);
            h.write_u32(fid.0);
        }
        None => h.write_tag(0),
    }
    h.write_digest(static_args_digest);
    h.write_digest(seeds_digest);
    h.write_digest(config.target.digest());
    h.write_digest(limits_digest);
    h.write_digest(config.opt_policy_digest());
    RtCompileKey(h.finish())
}

/// Deterministic byte footprint estimate for a validated [`ResidualZir`],
/// including pooled constant payload sizes.
#[must_use]
pub fn estimate_residual_bytes(residual: &ResidualZir) -> usize {
    let m = &residual.residual_module;
    let nodes = m.nodes.len().saturating_mul(64);
    let values = m.values.len().saturating_mul(32);
    let regions = m.regions.len().saturating_mul(48);
    let funcs = m.funcs.len().saturating_mul(64);
    let consts = m
        .consts
        .iter_enumerated()
        .map(|(_, cv)| const_val_mem_bytes(cv))
        .fold(0usize, usize::saturating_add);
    nodes
        .saturating_add(values)
        .saturating_add(regions)
        .saturating_add(funcs)
        .saturating_add(consts)
        .saturating_add(128)
}

/// Deterministic eviction policy for [`RtCompileCache`] (zero wall-clock randomness).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum EvictionPolicy {
    /// Strict first-in-first-out eviction.
    #[default]
    Fifo,
    /// Strict deterministic least-recently-used eviction (`O(1)` intrusive list).
    Lru,
}

/// Verified specialized projection stored inside [`RtCompileCache`].
#[derive(Clone, Debug)]
pub struct CachedProjection {
    /// Content-addressed cache key.
    pub key: RtCompileKey,
    /// Validated & RC-verified specialized `ResidualZir`.
    pub residual: ResidualZir,
    /// Canonical α-invariant digest of the pre-specialization `ZirModule`.
    pub pre_spec_hash: Digest,
    /// Canonical α-invariant digest of `residual.residual_module`.
    pub residual_hash: Digest,
    /// Target function handle when specialized via `mix_function`.
    pub target_func: Option<FuncId>,
    /// Original target parameter indices surviving in the specialized residual function.
    pub surviving_params: Vec<usize>,
    /// Deterministic `mix` telemetry for the specialization pass.
    pub stats: MixStats,
    /// Optional proof-backed equivalence certificate.
    pub equiv_cert: Option<EquivalenceCert>,
    /// Deterministic byte weight charged against `RtCompileCache::max_bytes`.
    pub estimated_bytes: usize,
    /// Cumulative cache hits served from this entry.
    pub hit_count: u64,
}

/// Deterministic telemetry snapshot for [`RtCompileCache`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct RtCompileCacheStats {
    /// Total cache hits served without re-specialization.
    pub hits: u64,
    /// Total cache misses triggering specialization.
    pub misses: u64,
    /// Total entries inserted into the cache.
    pub insertions: u64,
    /// Total deterministic evictions performed to honor `(max_entries, max_bytes)`.
    pub evictions: u64,
    /// Entries skipped because their own footprint exceeded `max_bytes`.
    pub oversized_skips: u64,
    /// Current active entry count.
    pub entries: usize,
    /// Current tracked byte footprint.
    pub total_bytes: usize,
}

struct CacheSlot {
    entry: CachedProjection,
    prev: Option<usize>,
    next: Option<usize>,
}

/// Bounded deterministic content-addressed projection cache with `O(1)`
/// zero-allocation [`Self::lookup`] and `O(1)` FIFO/LRU eviction.
pub struct RtCompileCache {
    slots: Vec<Option<CacheSlot>>,
    free_slots: Vec<usize>,
    index: FastHashMap<RtCompileKey, usize>,
    head: Option<usize>,
    tail: Option<usize>,
    policy: EvictionPolicy,
    max_entries: usize,
    max_bytes: usize,
    stats: RtCompileCacheStats,
    evicted_log: VecDeque<RtCompileKey>,
}

impl RtCompileCache {
    /// Creates an empty bounded cache with explicit `(max_entries, max_bytes, policy)`.
    pub fn new(
        max_entries: usize,
        max_bytes: usize,
        policy: EvictionPolicy,
    ) -> Result<Self, RtCompileError> {
        if max_entries == 0 || max_bytes == 0 {
            return Err(RtCompileRefusal::InvalidCacheBounds {
                max_entries,
                max_bytes,
            }
            .into());
        }
        Ok(Self {
            slots: Vec::new(),
            free_slots: Vec::new(),
            index: FastHashMap::default(),
            head: None,
            tail: None,
            policy,
            max_entries,
            max_bytes,
            stats: RtCompileCacheStats::default(),
            evicted_log: VecDeque::new(),
        })
    }

    /// Strictly `O(1)` zero-allocation read-only lookup by content-addressed key.
    #[inline]
    #[must_use]
    pub fn lookup(&self, key: &RtCompileKey) -> Option<&CachedProjection> {
        let &slot_idx = self.index.get(key)?;
        self.slots
            .get(slot_idx)
            .and_then(Option::as_ref)
            .map(|s| &s.entry)
    }

    /// `O(1)` zero-allocation lookup updating hit counters and LRU recency order.
    pub fn touch_and_get(&mut self, key: &RtCompileKey) -> Option<&CachedProjection> {
        let &slot_idx = self.index.get(key)?;
        if self.policy == EvictionPolicy::Lru {
            self.move_to_head(slot_idx);
        }
        self.stats.hits = self.stats.hits.saturating_add(1);
        let slot = self.slots.get_mut(slot_idx)?.as_mut()?;
        slot.entry.hit_count = slot.entry.hit_count.saturating_add(1);
        Some(&slot.entry)
    }

    /// Records a deterministic cache miss in telemetry.
    #[inline]
    pub const fn record_miss(&mut self) {
        self.stats.misses = self.stats.misses.saturating_add(1);
    }

    /// Inserts `entry` in amortized `O(1)` time, evicting victims deterministically
    /// from `tail` to stay within `(max_entries, max_bytes)`. Returns `false`
    /// without mutating existing entries when `entry.estimated_bytes > max_bytes`.
    pub fn insert(&mut self, entry: CachedProjection) -> bool {
        if entry.estimated_bytes > self.max_bytes {
            self.stats.oversized_skips = self.stats.oversized_skips.saturating_add(1);
            return false;
        }
        if let Some(existing_idx) = self.index.remove(&entry.key) {
            self.unlink_and_free(existing_idx, false);
        }
        while let Some(victim_idx) = self.tail {
            if self.stats.entries < self.max_entries
                && self.stats.total_bytes.saturating_add(entry.estimated_bytes) <= self.max_bytes
            {
                break;
            }
            self.unlink_and_free(victim_idx, true);
        }
        let key = entry.key;
        let bytes = entry.estimated_bytes;
        let slot_idx = self.alloc_slot(CacheSlot {
            entry,
            prev: None,
            next: self.head,
        });
        if let Some(old_head) = self.head
            && let Some(hslot) = self.slots.get_mut(old_head).and_then(Option::as_mut)
        {
            hslot.prev = Some(slot_idx);
        }
        self.head = Some(slot_idx);
        if self.tail.is_none() {
            self.tail = Some(slot_idx);
        }
        let _ = self.index.insert(key, slot_idx);
        self.stats.insertions = self.stats.insertions.saturating_add(1);
        self.stats.entries = self.index.len();
        self.stats.total_bytes = self.stats.total_bytes.saturating_add(bytes);
        true
    }

    /// Drains all keys evicted since the previous call so downstream Layer-4
    /// native JIT caches can release corresponding code handles in lockstep.
    pub fn drain_evicted(&mut self) -> Vec<RtCompileKey> {
        self.evicted_log.drain(..).collect()
    }

    /// Returns deterministic cache telemetry counters.
    #[inline]
    #[must_use]
    pub const fn stats(&self) -> RtCompileCacheStats {
        self.stats
    }

    /// Returns the active eviction policy.
    #[inline]
    #[must_use]
    pub const fn policy(&self) -> EvictionPolicy {
        self.policy
    }

    /// Returns the number of cached entries currently stored.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.index.len()
    }

    /// Returns `true` iff no entries are currently cached.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.index.is_empty()
    }

    /// Returns the active cache keys in deterministic head-to-tail order
    /// (newest/most-recently-used first, next eviction victim last).
    #[must_use]
    pub fn ordered_keys(&self) -> Vec<RtCompileKey> {
        let mut keys = Vec::with_capacity(self.index.len());
        let mut cur = self.head;
        while let Some(idx) = cur {
            let Some(slot) = self.slots.get(idx).and_then(Option::as_ref) else {
                break;
            };
            keys.push(slot.entry.key);
            cur = slot.next;
        }
        keys
    }

    /// Computes a canonical domain-separated BLAKE3 digest over the full cache state.
    #[must_use]
    pub fn state_digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Zir);
        h.write_bytes(DOM_RT_COMPILE_CACHE_STATE);
        h.write_u8(self.policy as u8);
        h.write_u64(self.stats.entries as u64);
        h.write_u64(self.stats.total_bytes as u64);
        let mut cur = self.head;
        while let Some(idx) = cur {
            let Some(slot) = self.slots.get(idx).and_then(Option::as_ref) else {
                break;
            };
            h.write_digest(slot.entry.key.as_digest());
            h.write_digest(slot.entry.residual_hash);
            h.write_u64(slot.entry.estimated_bytes as u64);
            cur = slot.next;
        }
        h.finish()
    }

    fn alloc_slot(&mut self, slot: CacheSlot) -> usize {
        if let Some(idx) = self.free_slots.pop() {
            self.slots[idx] = Some(slot);
            idx
        } else {
            let idx = self.slots.len();
            self.slots.push(Some(slot));
            idx
        }
    }

    fn move_to_head(&mut self, slot_idx: usize) {
        if self.head == Some(slot_idx) {
            return;
        }
        let (prev, next) = match self.slots.get(slot_idx).and_then(Option::as_ref) {
            Some(s) => (s.prev, s.next),
            None => return,
        };
        if let Some(p) = prev
            && let Some(ps) = self.slots.get_mut(p).and_then(Option::as_mut)
        {
            ps.next = next;
        }
        if let Some(n) = next
            && let Some(ns) = self.slots.get_mut(n).and_then(Option::as_mut)
        {
            ns.prev = prev;
        }
        if self.tail == Some(slot_idx) {
            self.tail = prev;
        }
        if let Some(old_head) = self.head
            && let Some(hs) = self.slots.get_mut(old_head).and_then(Option::as_mut)
        {
            hs.prev = Some(slot_idx);
        }
        if let Some(s) = self.slots.get_mut(slot_idx).and_then(Option::as_mut) {
            s.prev = None;
            s.next = self.head;
        }
        self.head = Some(slot_idx);
    }

    fn unlink_and_free(&mut self, slot_idx: usize, count_as_eviction: bool) {
        let Some(slot) = self.slots.get_mut(slot_idx).and_then(Option::take) else {
            return;
        };
        if let Some(p) = slot.prev
            && let Some(ps) = self.slots.get_mut(p).and_then(Option::as_mut)
        {
            ps.next = slot.next;
        } else {
            self.head = slot.next;
        }
        if let Some(n) = slot.next
            && let Some(ns) = self.slots.get_mut(n).and_then(Option::as_mut)
        {
            ns.prev = slot.prev;
        } else {
            self.tail = slot.prev;
        }
        let _ = self.index.remove(&slot.entry.key);
        self.stats.total_bytes = self
            .stats
            .total_bytes
            .saturating_sub(slot.entry.estimated_bytes);
        self.stats.entries = self.index.len();
        if count_as_eviction {
            self.stats.evictions = self.stats.evictions.saturating_add(1);
            let log_cap = self.max_entries.saturating_mul(4).max(64);
            if self.evicted_log.len() >= log_cap {
                let _ = self.evicted_log.pop_front();
            }
            self.evicted_log.push_back(slot.entry.key);
        }
        self.free_slots.push(slot_idx);
    }
}

impl Default for RtCompileCache {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            free_slots: Vec::new(),
            index: FastHashMap::default(),
            head: None,
            tail: None,
            policy: EvictionPolicy::Fifo,
            max_entries: 256,
            max_bytes: crate::DEFAULT_MEM_LIMIT_BYTES,
            stats: RtCompileCacheStats::default(),
            evicted_log: VecDeque::new(),
        }
    }
}
