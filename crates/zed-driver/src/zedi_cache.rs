//! Global bounded-LRU content-addressed `$ZED_CACHE_DIR` store & `.zedi` cutoff planner (`§9.2` / `§10.2`).
//!
//! Provides:
//! 1. Deterministic `$ZED_CACHE_DIR` resolution (with zero hardcoded home paths) and `--no-cache` bypass.
//! 2. Crash-safe atomic write-temp-then-rename publication of `.zedi` summaries.
//! 3. `O(1)` warm lookups and deterministic LRU eviction enforcing `max_bytes` and `max_entries`.
//! 4. `O(edited_units)` incremental workspace cutoff planning when private-body edits preserve
//!    `interface_hash`, propagating invalidation strictly to transitive dependents on signature changes.

use std::collections::{BTreeSet, VecDeque};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_hash::{Digest, Domain, FxHashMap, FxHashSet, Hasher};

use crate::zedi_codec::{
    ZediCodecError, ZediDepDigest, ZediSummary, ZediUnitInput, build_zedi_summary, decode_zedi,
    encode_zedi, interface_cutoff_unchanged,
};

/// Environment variable overriding the global `.zedi` disk cache directory.
pub const ENV_ZED_CACHE_DIR: &str = "ZED_CACHE_DIR";
/// Secondary XDG cache root environment variable.
const ENV_XDG_CACHE_HOME: &str = "XDG_CACHE_HOME";
/// Default disk budget for cached `.zedi` artifacts (`256 MiB`).
pub const DEFAULT_ZEDI_MAX_BYTES: u64 = 256 * 1024 * 1024;
/// Default maximum number of cached `.zedi` entries.
pub const DEFAULT_ZEDI_MAX_ENTRIES: usize = 4096;
/// Versioned subdirectory under the cache root holding `.zedi` frames.
pub const ZEDI_SUBDIR: &str = "zedi_v1";
/// File extension for serialized `.zedi` summaries.
pub const ZEDI_EXT: &str = ".zedi";
/// Prefix used for atomic staging temp files before rename publication.
const ZEDI_TMP_PREFIX: &str = ".tmp-zedi-";
/// Domain sub-tag for cache key derivation.
const TAG_CACHE_KEY: u8 = 0x41;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Configuration for [`ZediDiskCache`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZediCacheConfig {
    /// Root directory containing `zedi_v1/`.
    pub root: PathBuf,
    /// Maximum total bytes retained on disk before LRU eviction.
    pub max_bytes: u64,
    /// Maximum number of `.zedi` entries retained before LRU eviction.
    pub max_entries: usize,
    /// When `true` (`--no-cache`), all lookups miss with [`ZediMissReason::Bypassed`]
    /// and writes are skipped without touching disk.
    pub no_cache: bool,
}

impl ZediCacheConfig {
    /// Constructs a cache configuration with explicit `root` and default caps.
    pub fn with_root(root: PathBuf, no_cache: bool) -> Self {
        Self {
            root,
            max_bytes: DEFAULT_ZEDI_MAX_BYTES,
            max_entries: DEFAULT_ZEDI_MAX_ENTRIES,
            no_cache,
        }
    }

    /// Resolves cache root from `ZED_CACHE_DIR`, then `XDG_CACHE_HOME/zed`, falling back
    /// to `<temp_dir>/zed-cache`.
    pub fn from_env(no_cache: bool) -> Self {
        let root = resolve_cache_root_from_pairs(
            std::env::var_os(ENV_ZED_CACHE_DIR).map(PathBuf::from),
            std::env::var_os(ENV_XDG_CACHE_HOME).map(PathBuf::from),
            std::env::temp_dir(),
        );
        Self::with_root(root, no_cache)
    }
}

/// Pure cache-root resolver accepting explicit environment values for deterministic testing.
pub fn resolve_cache_root_from_pairs(
    zed_cache_dir: Option<PathBuf>,
    xdg_cache_home: Option<PathBuf>,
    fallback_temp_dir: PathBuf,
) -> PathBuf {
    if let Some(dir) = zed_cache_dir.filter(|p| !p.as_os_str().is_empty()) {
        return dir;
    }
    if let Some(xdg) = xdg_cache_home.filter(|p| !p.as_os_str().is_empty()) {
        return xdg.join("zed");
    }
    fallback_temp_dir.join("zed-cache")
}

/// Computes the deterministic content-addressed lookup key for a compiled unit artifact.
pub fn compute_zedi_cache_key(
    unit_path: &str,
    abi_tag: &str,
    source_digest: Digest,
    deps: &[ZediDepDigest],
) -> Digest {
    let mut sorted_deps: Vec<&ZediDepDigest> = deps.iter().collect();
    sorted_deps.sort_by(|a, b| a.unit.cmp(&b.unit));
    let mut h = Hasher::new(Domain::Module);
    h.write_tag(TAG_CACHE_KEY);
    h.write_str(unit_path);
    h.write_str(abi_tag);
    h.write_digest(source_digest);
    h.write_u32(sorted_deps.len() as u32);
    for dep in sorted_deps {
        h.write_str(&dep.unit);
        h.write_digest(dep.interface_hash);
    }
    h.finish()
}

/// Reason a [`ZediDiskCache::get`] lookup did not return a cached summary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZediMissReason {
    /// Cache was disabled via `--no-cache`.
    Bypassed,
    /// Key was not present in the cache.
    NotFound,
    /// On-disk `.zedi` payload failed integrity/format verification and was evicted.
    Corrupt(ZediCodecError),
    /// Filesystem read error (treated fail-closed as a cache miss).
    IoError,
}

/// Outcome of a [`ZediDiskCache::get`] lookup.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZediCacheLookup {
    /// Verified `.zedi` cache hit.
    Hit(ZediSummary),
    /// Cache miss with diagnostic reason.
    Miss(ZediMissReason),
}

/// Summary statistics of the bounded-LRU cache state.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ZediCacheStats {
    /// Live entries currently tracked.
    pub entry_count: usize,
    /// Total bytes across all live entries.
    pub total_bytes: u64,
    /// Entries evicted during the last `put` (or cumulative for index operations).
    pub evicted_entries: usize,
    /// Bytes reclaimed during the last `put` (or cumulative for index operations).
    pub evicted_bytes: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LruSlot {
    bytes: u64,
    tick: u64,
}

/// Pure deterministic bounded-LRU index shared in lockstep with `zed/selfhost/driver/zedi_cache.zed`.
#[derive(Clone, Debug)]
pub struct ZediLruIndex {
    max_bytes: u64,
    max_entries: usize,
    tick: u64,
    total_bytes: u64,
    slots: FxHashMap<Digest, LruSlot>,
    order: BTreeSet<(u64, Digest)>,
}

impl ZediLruIndex {
    /// Creates an empty bounded-LRU index with `max_bytes` and `max_entries` caps.
    pub fn new(max_bytes: u64, max_entries: usize) -> Self {
        Self {
            max_bytes,
            max_entries,
            tick: 0,
            total_bytes: 0,
            slots: FxHashMap::default(),
            order: BTreeSet::new(),
        }
    }

    /// Returns `true` if `key` is currently indexed (`O(1)`).
    pub fn contains(&self, key: &Digest) -> bool {
        self.slots.contains_key(key)
    }

    /// Marks `key` as most-recently-used. Short-circuits in `O(1)` if already MRU.
    pub fn touch(&mut self, key: Digest) -> bool {
        let Some(slot) = self.slots.get_mut(&key) else {
            return false;
        };
        if slot.tick == self.tick {
            return true;
        }
        let old_tick = slot.tick;
        self.tick = self.tick.saturating_add(1);
        slot.tick = self.tick;
        self.order.remove(&(old_tick, key));
        self.order.insert((self.tick, key));
        true
    }

    /// Removes `key` from the index, returning its byte size if present.
    pub fn remove(&mut self, key: &Digest) -> Option<u64> {
        let slot = self.slots.remove(key)?;
        self.order.remove(&(slot.tick, *key));
        self.total_bytes = self.total_bytes.saturating_sub(slot.bytes);
        Some(slot.bytes)
    }

    /// Inserts or updates `key` with `bytes`, evicting least-recently-used keys until
    /// `total_bytes <= max_bytes` and `entry_count <= max_entries`.
    ///
    /// Returns the deterministically ordered list of evicted keys and bytes freed.
    pub fn insert_and_evict(&mut self, key: Digest, bytes: u64) -> Vec<(Digest, u64)> {
        if let Some(prev) = self.slots.remove(&key) {
            self.order.remove(&(prev.tick, key));
            self.total_bytes = self.total_bytes.saturating_sub(prev.bytes);
        }
        if self.max_entries == 0 || bytes > self.max_bytes {
            return vec![(key, bytes)];
        }
        self.tick = self.tick.saturating_add(1);
        self.slots.insert(
            key,
            LruSlot {
                bytes,
                tick: self.tick,
            },
        );
        self.order.insert((self.tick, key));
        self.total_bytes = self.total_bytes.saturating_add(bytes);

        let mut evicted = Vec::new();
        while self.total_bytes > self.max_bytes || self.slots.len() > self.max_entries {
            let Some(&(oldest_tick, oldest_key)) = self.order.iter().next() else {
                break;
            };
            self.order.remove(&(oldest_tick, oldest_key));
            if let Some(slot) = self.slots.remove(&oldest_key) {
                self.total_bytes = self.total_bytes.saturating_sub(slot.bytes);
                evicted.push((oldest_key, slot.bytes));
            }
        }
        evicted
    }

    /// Returns current entry count and total byte usage.
    pub fn stats(&self) -> ZediCacheStats {
        ZediCacheStats {
            entry_count: self.slots.len(),
            total_bytes: self.total_bytes,
            evicted_entries: 0,
            evicted_bytes: 0,
        }
    }
}

/// Content-addressed, bounded-LRU on-disk `.zedi` cache with atomic publication.
#[derive(Debug)]
pub struct ZediDiskCache {
    config: ZediCacheConfig,
    store_dir: PathBuf,
    index: ZediLruIndex,
}

impl ZediDiskCache {
    /// Opens or initializes the `.zedi` disk cache at `config.root/zedi_v1`.
    pub fn open(config: ZediCacheConfig) -> io::Result<Self> {
        let store_dir = config.root.join(ZEDI_SUBDIR);
        let mut index = ZediLruIndex::new(config.max_bytes, config.max_entries);
        if !config.no_cache {
            fs::create_dir_all(&store_dir)?;
            let mut existing: Vec<(Digest, u64)> = Vec::new();
            for entry in fs::read_dir(&store_dir)? {
                let entry = entry?;
                let name = entry.file_name();
                let Some(name_str) = name.to_str() else {
                    continue;
                };
                if name_str.starts_with(ZEDI_TMP_PREFIX) {
                    let _ = fs::remove_file(entry.path());
                    continue;
                }
                let Some(hex) = name_str.strip_suffix(ZEDI_EXT) else {
                    continue;
                };
                if let Ok(key) = Digest::from_hex(hex) {
                    let len = entry.metadata().map(|m| m.len()).unwrap_or(0);
                    existing.push((key, len));
                }
            }
            existing.sort_by_key(|a| a.0);
            for (key, len) in existing {
                for (evicted_key, _) in index.insert_and_evict(key, len) {
                    let _ = fs::remove_file(entry_path(&store_dir, evicted_key));
                }
            }
        }
        Ok(Self {
            config,
            store_dir,
            index,
        })
    }

    /// Returns the active cache configuration.
    pub fn config(&self) -> &ZediCacheConfig {
        &self.config
    }

    /// Returns current cache occupancy statistics.
    pub fn stats(&self) -> ZediCacheStats {
        self.index.stats()
    }

    /// Looks up `key` in the disk cache (`O(1)` index probe + fail-closed BLAKE3 decode).
    ///
    /// Corrupt or tampered `.zedi` files are immediately deleted and reported as
    /// [`ZediMissReason::Corrupt`].
    pub fn get(&mut self, key: Digest) -> ZediCacheLookup {
        if self.config.no_cache {
            return ZediCacheLookup::Miss(ZediMissReason::Bypassed);
        }
        if !self.index.contains(&key) {
            return ZediCacheLookup::Miss(ZediMissReason::NotFound);
        }
        let path = entry_path(&self.store_dir, key);
        let bytes = match fs::read(&path) {
            Ok(b) => b,
            Err(_) => {
                self.index.remove(&key);
                return ZediCacheLookup::Miss(ZediMissReason::IoError);
            }
        };
        match decode_zedi(&bytes) {
            Ok(summary) => {
                self.index.touch(key);
                ZediCacheLookup::Hit(summary)
            }
            Err(err) => {
                let _ = fs::remove_file(&path);
                self.index.remove(&key);
                ZediCacheLookup::Miss(ZediMissReason::Corrupt(err))
            }
        }
    }

    /// Atomically publishes `summary` under `key` (write-temp-then-rename) and enforces
    /// deterministic LRU eviction against `max_bytes` and `max_entries`.
    pub fn put(&mut self, key: Digest, summary: &ZediSummary) -> io::Result<ZediCacheStats> {
        if self.config.no_cache {
            return Ok(self.index.stats());
        }
        let frame = encode_zedi(summary);
        let frame_len = frame.len() as u64;
        if self.config.max_entries == 0 || frame_len > self.config.max_bytes {
            return Ok(self.index.stats());
        }

        let target = entry_path(&self.store_dir, key);
        let seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let tmp = self.store_dir.join(format!(
            "{ZEDI_TMP_PREFIX}{}-{}-{seq}",
            key.to_short_hex(),
            std::process::id()
        ));
        fs::write(&tmp, &frame)?;
        fs::rename(&tmp, &target)?;

        let evicted = self.index.insert_and_evict(key, frame_len);
        let mut evicted_bytes = 0u64;
        for (ev_key, bytes) in &evicted {
            evicted_bytes = evicted_bytes.saturating_add(*bytes);
            if *ev_key != key {
                let _ = fs::remove_file(entry_path(&self.store_dir, *ev_key));
            }
        }
        let mut st = self.index.stats();
        st.evicted_entries = evicted.len();
        st.evicted_bytes = evicted_bytes;
        Ok(st)
    }

    /// Returns the on-disk path for a cached `key` (for testing/diagnostics).
    pub fn path_for(&self, key: Digest) -> PathBuf {
        entry_path(&self.store_dir, key)
    }
}

fn entry_path(store_dir: &Path, key: Digest) -> PathBuf {
    store_dir.join(format!("{}{ZEDI_EXT}", key.to_hex()))
}

/// Result of an incremental `.zedi` interface-hash cutoff rebuild pass.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ZediRebuildPlan {
    /// Units whose implementation was recompiled/re-summarized.
    pub recompiled_units: Vec<String>,
    /// Units whose `interface_hash` was unchanged, cutting off downstream propagation.
    pub cutoff_units: Vec<String>,
    /// Transitive downstream dependents invalidated due to an `interface_hash` change.
    pub invalidated_dependents: Vec<String>,
}

/// Workspace-level `.zedi` interface-hash cutoff tracker with `O(edited_units)` private-body cutoffs.
#[derive(Clone, Debug, Default)]
pub struct ZediWorkspaceCutoff {
    summaries: FxHashMap<String, ZediSummary>,
    dependents: FxHashMap<String, Vec<String>>,
}

impl ZediWorkspaceCutoff {
    /// Creates an empty cutoff tracker.
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers a compiled unit summary and records reverse dependency edges.
    pub fn register_unit(&mut self, summary: ZediSummary) {
        let unit = summary.unit_path.clone();
        for dep in &summary.deps {
            let rev = self.dependents.entry(dep.unit.clone()).or_default();
            if !rev.contains(&unit) {
                rev.push(unit.clone());
            }
        }
        self.summaries.insert(unit, summary);
    }

    /// Returns the currently stored [`ZediSummary`] for `unit_path`, if any.
    pub fn summary(&self, unit_path: &str) -> Option<&ZediSummary> {
        self.summaries.get(unit_path)
    }

    /// Applies updated unit inputs and computes the minimal incremental rebuild cone.
    ///
    /// - Private-body edits preserve `interface_hash` -> `0` downstream dependents invalidated
    ///   (`O(edited_units)` work, independent of total workspace size).
    /// - Public-signature/effect/cap edits change `interface_hash` -> strictly propagates to
    ///   reachable transitive dependents.
    pub fn apply_edits(&mut self, edits: &[ZediUnitInput]) -> ZediRebuildPlan {
        let mut plan = ZediRebuildPlan::default();
        let mut frontier = VecDeque::new();
        let mut visited: FxHashSet<String> = FxHashSet::default();

        for input in edits {
            let next = build_zedi_summary(input);
            let unchanged = self
                .summaries
                .get(&input.unit_path)
                .is_some_and(|prev| interface_cutoff_unchanged(prev, &next));
            plan.recompiled_units.push(input.unit_path.clone());
            visited.insert(input.unit_path.clone());
            if unchanged {
                plan.cutoff_units.push(input.unit_path.clone());
            } else if let Some(revs) = self.dependents.get(&input.unit_path) {
                for dep_unit in revs {
                    if visited.insert(dep_unit.clone()) {
                        frontier.push_back(dep_unit.clone());
                    }
                }
            }
            self.summaries.insert(input.unit_path.clone(), next);
        }

        while let Some(unit) = frontier.pop_front() {
            plan.invalidated_dependents.push(unit.clone());
            if let Some(revs) = self.dependents.get(&unit) {
                for dep_unit in revs {
                    if visited.insert(dep_unit.clone()) {
                        frontier.push_back(dep_unit.clone());
                    }
                }
            }
        }
        plan.invalidated_dependents.sort();
        plan
    }
}
