//! Two-level content-addressed BLAKE3 residual cache ([`MixResidualCache`]) for
//! direct memoized partial evaluation (`R7-01/mix-eval`, `design/05-02 §2.10, §3.3`).
//!
//! - **Level 1 (`MixL1Key`)**: pre-evaluation lookup keyed by `(FuncId, Option<DefId>,
//!   SpecMask-projected static args digest, BtaSummary::digest(), StageLimits)` with
//!   strictly `O(1)` zero-allocation hits.
//! - **Level 2 (`CanonicalSpecHash`)**: post-fold α-invariant residual sharing onto a
//!   single [`CanonicalSpecId`] integrated with [`SpecDedupTable`].
//! - **Deterministic Bounded Memory**: FIFO eviction governed solely by
//!   [`StageLimits::mem_limit_bytes`] (`M`), with deterministic telemetry and
//!   [`MixResidualCache::state_digest`].

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_zir::{ConstVal, FuncId};

use crate::eval_cache::hash_const_val;
use crate::spec::{SpecArg, SpecMask};
use crate::spec_dedup::{CanonicalSpecHash, CanonicalSpecId, SpecDedupTable};
use crate::{StageError, StageLimits};

/// Explicit BLAKE3 domain-separation tag for [`MixL1Key`] digests.
pub const DOM_MIX_L1_KEY: u8 = 0x7A;

/// Explicit BLAKE3 domain-separation tag for [`MixResidualCache::state_digest`].
pub const DOM_MIX_CACHE_STATE: u8 = 0x7B;

const L1_LINK_OVERHEAD_BYTES: usize = 64;

/// Level-1 pre-evaluation memoization key combining function identity,
/// `SpecMask`-projected static argument digest, settled `BtaSummary` digest,
/// and explicit [`StageLimits`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MixL1Key {
    /// Target function handle inside the active module.
    pub func: FuncId,
    /// Optional resolved source definition handle when available.
    pub def: Option<DefId>,
    /// Domain-separated BLAKE3 digest over `SpecMask`-projected [`SpecArg`]s.
    pub args_hash: Digest,
    /// Canonical BLAKE3 digest of the governing [`crate::BtaSummary`].
    pub bta_digest: Digest,
    /// Explicit partial-evaluation resource bounds `(W, M)`.
    pub limits: StageLimits,
}

impl MixL1Key {
    /// Computes an interning-order-independent [`MixL1Key`] in `O(|args|)` time.
    #[must_use]
    pub fn compute(
        func: FuncId,
        def: Option<DefId>,
        mask: Option<&SpecMask>,
        args: &[SpecArg],
        bta_digest: Digest,
        limits: StageLimits,
        interner: &Interner,
    ) -> Self {
        Self {
            func,
            def,
            args_hash: hash_projected_args(mask, args, interner),
            bta_digest,
            limits,
        }
    }

    /// Computes a canonical 32-byte BLAKE3 digest for this Level-1 key.
    #[must_use]
    pub fn digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Value);
        h.write_tag(DOM_MIX_L1_KEY);
        h.write_u32(self.func.0);
        match self.def {
            Some(d) => {
                h.write_tag(1);
                h.write_u32(d.0);
            }
            None => h.write_tag(0),
        }
        h.write_digest(self.args_hash);
        h.write_digest(self.bta_digest);
        h.write_u64(self.limits.work_limit);
        h.write_u64(self.limits.mem_limit_bytes as u64);
        h.finish()
    }
}

fn hash_projected_args(mask: Option<&SpecMask>, args: &[SpecArg], interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Value);
    h.write_tag(DOM_MIX_L1_KEY);
    let len = mask.map_or(args.len(), |m| m.arity.max(args.len()));
    h.write_u64(len as u64);
    for idx in 0..len {
        let relevant = mask.is_none_or(|m| m.is_relevant(idx));
        let arg = if relevant {
            args.get(idx).unwrap_or(&SpecArg::Dynamic)
        } else {
            &SpecArg::Dynamic
        };
        match arg {
            SpecArg::Dynamic => h.write_tag(0),
            SpecArg::Const(val) => {
                h.write_tag(1);
                hash_const_val(&mut h, val, Some(interner));
            }
            SpecArg::Refined(d) => {
                h.write_tag(2);
                h.write_digest(*d);
            }
            SpecArg::Closure(def) => {
                h.write_tag(3);
                h.write_u32(def.0);
            }
        }
    }
    h.finish()
}

/// Settled Level-2 residual specialization stored inside [`MixResidualCache`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CachedResidual {
    /// Deduplicated canonical specialization handle shared across identical residuals.
    pub canonical_id: CanonicalSpecId,
    /// Post-fold α-invariant BLAKE3 content hash (`CanonicalSpecHash`).
    pub canonical_hash: CanonicalSpecHash,
    /// Emitted specialized [`FuncId`] inside the residual module.
    pub specialized_func: FuncId,
    /// Original parameter indices that survived dead-parameter elimination.
    pub surviving_params: Vec<usize>,
    /// Direct constant result when the specialized body folded to a pure constant.
    pub folded_const: Option<ConstVal>,
    /// Deterministic byte footprint charged against `StageLimits::mem_limit_bytes`.
    pub estimated_bytes: usize,
    /// Number of cache lookups satisfied by this entry.
    pub hit_count: u64,
}

/// Deterministic telemetry counters for [`MixResidualCache`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct MixCacheTelemetry {
    /// Direct Level-1 hits on [`MixL1Key`].
    pub l1_hits: u64,
    /// Level-2 post-fold canonical sharing hits on [`CanonicalSpecHash`].
    pub l2_hits: u64,
    /// Level-1 lookup misses requiring specialization.
    pub misses: u64,
    /// Deterministic FIFO evictions performed to stay within `mem_limit_bytes`.
    pub evictions: u64,
    /// Current tracked memory footprint in bytes.
    pub total_bytes: usize,
    /// Current active Level-1 key bindings.
    pub l1_entries: usize,
    /// Current active Level-2 canonical residual entries.
    pub l2_entries: usize,
}

/// Insertion payload for [`MixResidualCache::insert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheInsertRequest {
    /// Level-1 pre-evaluation key.
    pub key: MixL1Key,
    /// Level-2 post-fold canonical hash.
    pub canonical_hash: CanonicalSpecHash,
    /// Emitted specialized function handle.
    pub specialized_func: FuncId,
    /// Surviving dynamic parameter indices.
    pub surviving_params: Vec<usize>,
    /// Settled pure constant return value, if the body collapsed completely.
    pub folded_const: Option<ConstVal>,
    /// Deterministic byte cost charged against `mem_limit_bytes`.
    pub estimated_bytes: usize,
}

/// Two-level content-addressed BLAKE3 residual cache with `O(1)` zero-allocation
/// lookup and deterministic FIFO eviction under `StageLimits::mem_limit_bytes`.
#[derive(Clone, Debug)]
pub struct MixResidualCache {
    l1: FastHashMap<MixL1Key, CanonicalSpecHash>,
    l1_order: VecDeque<MixL1Key>,
    l2: FastHashMap<CanonicalSpecHash, CachedResidual>,
    l2_refs: FastHashMap<CanonicalSpecHash, usize>,
    next_shared_id: u32,
    mem_limit_bytes: usize,
    total_bytes: usize,
    telemetry: MixCacheTelemetry,
}

impl Default for MixResidualCache {
    fn default() -> Self {
        Self::new(StageLimits::default().mem_limit_bytes)
    }
}

impl MixResidualCache {
    /// Creates an empty cache governed strictly by `mem_limit_bytes` (`M`).
    #[must_use]
    pub fn new(mem_limit_bytes: usize) -> Self {
        Self {
            l1: FastHashMap::default(),
            l1_order: VecDeque::new(),
            l2: FastHashMap::default(),
            l2_refs: FastHashMap::default(),
            next_shared_id: 0,
            mem_limit_bytes,
            total_bytes: 0,
            telemetry: MixCacheTelemetry::default(),
        }
    }

    /// Creates an empty cache sized to `limits.mem_limit_bytes`.
    #[must_use]
    pub fn with_limits(limits: StageLimits) -> Self {
        Self::new(limits.mem_limit_bytes)
    }

    /// Returns the configured memory cap `M` in bytes.
    #[inline]
    #[must_use]
    pub const fn mem_limit_bytes(&self) -> usize {
        self.mem_limit_bytes
    }

    /// Strictly `O(1)` zero-allocation read-only Level-1 lookup.
    #[inline]
    #[must_use]
    pub fn peek_l1(&self, key: &MixL1Key) -> Option<&CachedResidual> {
        let hash = self.l1.get(key)?;
        self.l2.get(hash)
    }

    /// Strictly `O(1)` zero-allocation Level-1 lookup updating hit/miss telemetry.
    #[inline]
    pub fn lookup_l1(&mut self, key: &MixL1Key) -> Option<&CachedResidual> {
        if let Some(&hash) = self.l1.get(key) {
            self.telemetry.l1_hits = self.telemetry.l1_hits.saturating_add(1);
            if let Some(entry) = self.l2.get_mut(&hash) {
                entry.hit_count = entry.hit_count.saturating_add(1);
            }
            return self.l2.get(&hash);
        }
        self.telemetry.misses = self.telemetry.misses.saturating_add(1);
        None
    }

    /// Strictly `O(1)` zero-allocation Level-2 lookup by [`CanonicalSpecHash`].
    #[inline]
    #[must_use]
    pub fn lookup_l2(&self, hash: CanonicalSpecHash) -> Option<&CachedResidual> {
        self.l2.get(&hash)
    }

    /// Inserts or merges a specialized residual entry under exact `M` accounting.
    pub fn insert(&mut self, req: CacheInsertRequest) -> Result<CanonicalSpecId, StageError> {
        let entry_bytes = req.estimated_bytes.max(1);
        if self.l1.get(&req.key).copied() == Some(req.canonical_hash)
            && let Some(existing) = self.l2.get_mut(&req.canonical_hash)
        {
            self.telemetry.l2_hits = self.telemetry.l2_hits.saturating_add(1);
            existing.hit_count = existing.hit_count.saturating_add(1);
            return Ok(existing.canonical_id);
        }
        if self.live_need(req.canonical_hash, entry_bytes) > self.mem_limit_bytes {
            return Err(StageError::MemoryLimitExceeded {
                limit: self.mem_limit_bytes,
            });
        }
        if self.l1.contains_key(&req.key) {
            self.unlink_l1_key(&req.key);
        }
        loop {
            let need = self.live_need(req.canonical_hash, entry_bytes);
            if need > self.mem_limit_bytes {
                self.sync_telemetry_sizes();
                return Err(StageError::MemoryLimitExceeded {
                    limit: self.mem_limit_bytes,
                });
            }
            if self.total_bytes.saturating_add(need) <= self.mem_limit_bytes {
                break;
            }
            if !self.evict_oldest_l1() {
                self.sync_telemetry_sizes();
                return Err(StageError::MemoryLimitExceeded {
                    limit: self.mem_limit_bytes,
                });
            }
        }
        let cid = self.insert_or_share_l2(&req, entry_bytes);
        self.l1.insert(req.key, req.canonical_hash);
        self.l1_order.push_back(req.key);
        *self.l2_refs.entry(req.canonical_hash).or_insert(0) += 1;
        self.total_bytes = self.total_bytes.saturating_add(L1_LINK_OVERHEAD_BYTES);
        self.sync_telemetry_sizes();
        Ok(cid)
    }

    fn live_need(&self, hash: CanonicalSpecHash, entry_bytes: usize) -> usize {
        let l2_extra = if self.l2.contains_key(&hash) {
            0
        } else {
            entry_bytes
        };
        L1_LINK_OVERHEAD_BYTES.saturating_add(l2_extra)
    }

    fn insert_or_share_l2(
        &mut self,
        req: &CacheInsertRequest,
        entry_bytes: usize,
    ) -> CanonicalSpecId {
        if let Some(existing) = self.l2.get_mut(&req.canonical_hash) {
            self.telemetry.l2_hits = self.telemetry.l2_hits.saturating_add(1);
            existing.hit_count = existing.hit_count.saturating_add(1);
            return existing.canonical_id;
        }
        let cid = CanonicalSpecId::Shared(self.next_shared_id);
        self.next_shared_id = self.next_shared_id.saturating_add(1);
        self.l2.insert(
            req.canonical_hash,
            CachedResidual {
                canonical_id: cid,
                canonical_hash: req.canonical_hash,
                specialized_func: req.specialized_func,
                surviving_params: req.surviving_params.clone(),
                folded_const: req.folded_const.clone(),
                estimated_bytes: entry_bytes,
                hit_count: 0,
            },
        );
        self.total_bytes = self.total_bytes.saturating_add(entry_bytes);
        cid
    }

    fn unlink_l1_key(&mut self, key: &MixL1Key) {
        if let Some(old_hash) = self.l1.remove(key) {
            self.total_bytes = self.total_bytes.saturating_sub(L1_LINK_OVERHEAD_BYTES);
            if let Some(pos) = self.l1_order.iter().position(|k| k == key) {
                let _ = self.l1_order.remove(pos);
            }
            self.decrement_l2_ref(old_hash);
        }
    }

    fn evict_oldest_l1(&mut self) -> bool {
        let Some(oldest) = self.l1_order.pop_front() else {
            return false;
        };
        if let Some(hash) = self.l1.remove(&oldest) {
            self.total_bytes = self.total_bytes.saturating_sub(L1_LINK_OVERHEAD_BYTES);
            self.telemetry.evictions = self.telemetry.evictions.saturating_add(1);
            self.decrement_l2_ref(hash);
            self.sync_telemetry_sizes();
            return true;
        }
        false
    }

    fn decrement_l2_ref(&mut self, hash: CanonicalSpecHash) {
        let drop_l2 = if let Some(rc) = self.l2_refs.get_mut(&hash) {
            *rc = rc.saturating_sub(1);
            *rc == 0
        } else {
            false
        };
        if drop_l2 {
            let _ = self.l2_refs.remove(&hash);
            if let Some(evicted) = self.l2.remove(&hash) {
                self.total_bytes = self.total_bytes.saturating_sub(evicted.estimated_bytes);
            }
        }
    }

    fn sync_telemetry_sizes(&mut self) {
        self.telemetry.total_bytes = self.total_bytes;
        self.telemetry.l1_entries = self.l1.len();
        self.telemetry.l2_entries = self.l2.len();
    }

    /// Seeds Level-2 entries from an existing [`SpecDedupTable`].
    pub fn absorb_spec_dedup(
        &mut self,
        table: &SpecDedupTable,
        bta_digest: Digest,
        limits: StageLimits,
    ) -> Result<usize, StageError> {
        let mut imported = 0usize;
        for entry in table.shared_entries() {
            let Some(fid) = entry.zir_func else {
                continue;
            };
            let est = 128usize.saturating_add(entry.surviving_params.len().saturating_mul(16));
            for key in &entry.merged_keys {
                let l1_key = MixL1Key {
                    func: fid,
                    def: Some(key.def),
                    args_hash: key.args_hash,
                    bta_digest,
                    limits,
                };
                let _ = self.insert(CacheInsertRequest {
                    key: l1_key,
                    canonical_hash: entry.hash,
                    specialized_func: fid,
                    surviving_params: entry.surviving_params.clone(),
                    folded_const: None,
                    estimated_bytes: est,
                })?;
                imported += 1;
            }
        }
        Ok(imported)
    }

    /// Returns a snapshot of deterministic cache telemetry.
    #[inline]
    #[must_use]
    pub const fn telemetry(&self) -> MixCacheTelemetry {
        self.telemetry
    }
    /// Returns the active Level-1 entry count.
    #[inline]
    #[must_use]
    pub fn len_l1(&self) -> usize {
        self.l1.len()
    }
    /// Returns the active Level-2 canonical entry count.
    #[inline]
    #[must_use]
    pub fn len_l2(&self) -> usize {
        self.l2.len()
    }
    /// Returns `true` when the cache holds zero entries.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.l1.is_empty() && self.l2.is_empty()
    }

    /// Empties all cached entries and resets tracked bytes while retaining `mem_limit_bytes`.
    pub fn clear(&mut self) {
        self.l1.clear();
        self.l1_order.clear();
        self.l2.clear();
        self.l2_refs.clear();
        self.total_bytes = 0;
        self.sync_telemetry_sizes();
    }

    /// Computes a canonical, insertion-order-independent BLAKE3 digest of live cache state.
    #[must_use]
    pub fn state_digest(&self) -> Digest {
        let mut l2_sorted: Vec<(CanonicalSpecHash, &CachedResidual)> =
            self.l2.iter().map(|(&h, e)| (h, e)).collect();
        l2_sorted.sort_unstable_by_key(|(h, _)| *h);
        let mut l1_sorted: Vec<(Digest, CanonicalSpecHash)> =
            self.l1.iter().map(|(k, &h)| (k.digest(), h)).collect();
        l1_sorted.sort_unstable();

        let mut h = Hasher::new(Domain::Value);
        h.write_tag(DOM_MIX_CACHE_STATE);
        h.write_u64(self.mem_limit_bytes as u64);
        h.write_u64(self.total_bytes as u64);
        h.write_u64(self.telemetry.l1_hits);
        h.write_u64(self.telemetry.l2_hits);
        h.write_u64(self.telemetry.misses);
        h.write_u64(self.telemetry.evictions);
        h.write_u64(l2_sorted.len() as u64);
        for (ch, entry) in l2_sorted {
            h.write_digest(ch.as_digest());
            let (tag, id) = match entry.canonical_id {
                CanonicalSpecId::Base(d) => (0u8, d.0),
                CanonicalSpecId::Shared(s) => (1u8, s),
            };
            h.write_tag(tag);
            h.write_u32(id);
            h.write_u64(entry.surviving_params.len() as u64);
            for &p in &entry.surviving_params {
                h.write_u64(p as u64);
            }
            h.write_u64(entry.estimated_bytes as u64);
        }
        h.write_u64(l1_sorted.len() as u64);
        for (kd, ch) in l1_sorted {
            h.write_digest(kd);
            h.write_digest(ch.as_digest());
        }
        h.finish()
    }
}
