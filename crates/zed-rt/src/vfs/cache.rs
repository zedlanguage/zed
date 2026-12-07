//! Bounded `O(log K)` LRU transient decompression cache (`VfsSliceCache`) keyed by
//! `(parent_slice_identity, entry_path)` for both in-memory slices and
//! Perceus-RC temporary spill files.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, PoisonError};

use super::budget::VfsResourceTracker;
use super::slice::{SliceBackingKind, VfsSlice};

/// Deterministic cache key uniquely identifying a container entry.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct VfsCacheKey {
    /// BLAKE3 identity digest of the parent container slice.
    pub parent_id: [u8; 32],
    /// Canonical normalized entry path inside that parent container.
    pub entry_path: String,
}

impl VfsCacheKey {
    /// Constructs a cache key for `entry_path` inside container slice `parent`.
    #[must_use]
    pub fn new(parent: &VfsSlice, entry_path: &str) -> Self {
        Self {
            parent_id: parent.slice_identity(),
            entry_path: entry_path.to_owned(),
        }
    }
}

/// Snapshot of bounded LRU cache occupancy.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VfsCacheStats {
    /// Number of cached in-memory slices.
    pub mem_entries: usize,
    /// Aggregate bytes currently retained in the in-memory LRU cache.
    pub mem_bytes: u64,
    /// Number of cached spill-file handles.
    pub spill_entries: usize,
    /// Aggregate bytes currently referenced by cached spill-file handles.
    pub spill_bytes: u64,
}

#[derive(Debug)]
struct CachedEntry {
    slice: VfsSlice,
    last_used: u64,
}

#[derive(Debug)]
struct CacheTier {
    cap_bytes: u64,
    used_bytes: u64,
    map: BTreeMap<VfsCacheKey, CachedEntry>,
    lru: BTreeMap<u64, VfsCacheKey>,
}

impl CacheTier {
    fn new(cap_bytes: u64) -> Self {
        Self {
            cap_bytes,
            used_bytes: 0,
            map: BTreeMap::new(),
            lru: BTreeMap::new(),
        }
    }

    fn get_and_touch(&mut self, key: &VfsCacheKey, tick: u64) -> Option<VfsSlice> {
        let entry = self.map.get_mut(key)?;
        self.lru.remove(&entry.last_used);
        entry.last_used = tick;
        self.lru.insert(tick, key.clone());
        Some(entry.slice.clone())
    }

    fn pop_oldest(&mut self, tracker: &VfsResourceTracker) -> Option<VfsSlice> {
        let (_, victim_key) = self.lru.pop_first()?;
        let removed = self.map.remove(&victim_key)?;
        self.used_bytes = self.used_bytes.saturating_sub(removed.slice.len());
        tracker.record_cache_eviction();
        Some(removed.slice)
    }

    fn insert(
        &mut self,
        key: VfsCacheKey,
        slice: VfsSlice,
        tick: u64,
        tracker: &VfsResourceTracker,
        evicted: &mut Vec<VfsSlice>,
    ) {
        let len = slice.len();
        if len > self.cap_bytes {
            return;
        }
        if let Some(prev) = self.map.remove(&key) {
            self.lru.remove(&prev.last_used);
            self.used_bytes = self.used_bytes.saturating_sub(prev.slice.len());
            evicted.push(prev.slice);
        }
        while self.used_bytes.saturating_add(len) > self.cap_bytes {
            let Some(old) = self.pop_oldest(tracker) else {
                break;
            };
            evicted.push(old);
        }
        self.used_bytes = self.used_bytes.saturating_add(len);
        self.lru.insert(tick, key.clone());
        self.map.insert(
            key,
            CachedEntry {
                slice,
                last_used: tick,
            },
        );
    }

    fn drain_all(&mut self, evicted: &mut Vec<VfsSlice>) {
        self.lru.clear();
        self.used_bytes = 0;
        let old = std::mem::take(&mut self.map);
        for (_, entry) in old {
            evicted.push(entry.slice);
        }
    }
}

#[derive(Debug)]
struct CacheInner {
    clock: u64,
    mem: CacheTier,
    spill: CacheTier,
}

/// Thread-safe bounded `O(log K)` LRU cache storing transient decompressed [`VfsSlice`]s.
///
/// Clearing, evicting, or dropping this cache releases its [`Arc`] references
/// strictly outside the internal mutex so Perceus deterministically drops any
/// unreferenced RAM buffers or unlinks unreferenced temporary spill files.
#[derive(Clone, Debug)]
pub struct VfsSliceCache {
    inner: Arc<Mutex<CacheInner>>,
}

impl VfsSliceCache {
    /// Creates a new cache bounded by `max_mem_bytes` and `max_spill_bytes`.
    #[must_use]
    pub fn new(max_mem_bytes: u64, max_spill_bytes: u64) -> Self {
        Self {
            inner: Arc::new(Mutex::new(CacheInner {
                clock: 0,
                mem: CacheTier::new(max_mem_bytes),
                spill: CacheTier::new(max_spill_bytes),
            })),
        }
    }

    /// Returns a snapshot of current cache occupancy.
    #[must_use]
    pub fn stats(&self) -> VfsCacheStats {
        let g = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
        VfsCacheStats {
            mem_entries: g.mem.map.len(),
            mem_bytes: g.mem.used_bytes,
            spill_entries: g.spill.map.len(),
            spill_bytes: g.spill.used_bytes,
        }
    }

    /// Looks up `key` in either the in-memory or spill cache in `O(log K)`, updating its LRU tick.
    #[must_use]
    pub fn get(&self, key: &VfsCacheKey, tracker: &VfsResourceTracker) -> Option<VfsSlice> {
        let mut g = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
        g.clock = g.clock.saturating_add(1);
        let tick = g.clock;
        if let Some(slice) = g.mem.get_and_touch(key, tick) {
            tracker.record_cache_hit();
            return Some(slice);
        }
        if let Some(slice) = g.spill.get_and_touch(key, tick) {
            tracker.record_cache_hit();
            return Some(slice);
        }
        tracker.record_cache_miss();
        None
    }

    /// Inserts a materialized [`VfsSlice`] into the appropriate bounded `O(log K)` LRU tier,
    /// evicting least-recently-used entries until the tier budget holds.
    pub fn insert(&self, key: VfsCacheKey, slice: VfsSlice, tracker: &VfsResourceTracker) {
        let mut evicted = Vec::new();
        {
            let mut guard = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
            let g = &mut *guard;
            g.clock = g.clock.saturating_add(1);
            let tick = g.clock;
            match slice.backing_kind() {
                SliceBackingKind::Bytes => g.mem.insert(key, slice, tick, tracker, &mut evicted),
                SliceBackingKind::SpillFile => {
                    g.spill.insert(key, slice, tick, tracker, &mut evicted);
                }
                SliceBackingKind::File => {}
            }
        }
        drop(evicted);
    }

    /// Evicts oldest cached spill entries one-by-one (dropping their Perceus handles
    /// strictly outside the mutex) until `live_spill_bytes + incoming_bytes <= max_spill_bytes`
    /// and `open_fds < max_open_fds`, or until no cached spill entries remain.
    pub fn evict_spill_for(
        &self,
        incoming_bytes: u64,
        max_spill_bytes: u64,
        max_open_fds: u64,
        tracker: &VfsResourceTracker,
    ) {
        loop {
            let st = tracker.snapshot();
            let bytes_ok = st.live_spill_bytes.saturating_add(incoming_bytes) <= max_spill_bytes;
            let fds_ok = st.open_fds < max_open_fds;
            if bytes_ok && fds_ok {
                break;
            }
            let victim = {
                let mut g = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
                g.spill.pop_oldest(tracker)
            };
            let Some(slice) = victim else {
                break;
            };
            drop(slice);
        }
    }

    /// Drops all cached slice references immediately outside the mutex, allowing Perceus
    /// to release unreferenced RAM buffers and unlink unreferenced temporary spill files.
    pub fn clear(&self) {
        let mut evicted = Vec::new();
        {
            let mut g = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
            g.mem.drain_all(&mut evicted);
            g.spill.drain_all(&mut evicted);
        }
        drop(evicted);
    }
}
