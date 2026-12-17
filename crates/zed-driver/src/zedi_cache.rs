//! Global bounded-LRU content-addressed `$ZED_CACHE_DIR` store & `.zedi` cutoff planner (`§9.2` / `§10.2`).
//!
//! Deterministic `$ZED_CACHE_DIR` resolution, crash-safe exclusive atomic publication,
//! `O(1)` bounded-LRU lookups/eviction, and `O(edited_units)` interface-hash cutoff planning.

use std::collections::{BTreeSet, VecDeque};
use std::fs::{self, OpenOptions};
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_hash::{Digest, Domain, FxHashMap, FxHashSet, Hasher};

use crate::zedi_codec::{
    ZEDI_MAX_FRAME_BYTES, ZediCodecError, ZediDepDigest, ZediSummary, ZediUnitInput,
    build_zedi_summary, decode_zedi, encode_zedi, interface_cutoff_unchanged,
};

/// Environment variable overriding the global `.zedi` disk cache directory.
pub const ENV_ZED_CACHE_DIR: &str = "ZED_CACHE_DIR";
const ENV_XDG_CACHE_HOME: &str = "XDG_CACHE_HOME";
/// Default disk budget for cached `.zedi` artifacts (`256 MiB`).
pub const DEFAULT_ZEDI_MAX_BYTES: u64 = 256 * 1024 * 1024;
/// Default maximum number of cached `.zedi` entries.
pub const DEFAULT_ZEDI_MAX_ENTRIES: usize = 4096;
/// Versioned subdirectory under the cache root holding `.zedi` frames.
pub const ZEDI_SUBDIR: &str = "zedi_v1";
/// File extension for serialized `.zedi` summaries.
pub const ZEDI_EXT: &str = ".zedi";
const ZEDI_TMP_PREFIX: &str = ".tmp-zedi-";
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
    /// When `true` (`--no-cache`), lookups miss as `Bypassed` and writes skip disk.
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

    /// Resolves cache root from `ZED_CACHE_DIR`, `XDG_CACHE_HOME/zed`, or `<temp_dir>/zed-cache`.
    pub fn from_env(no_cache: bool) -> Self {
        let z = std::env::var_os(ENV_ZED_CACHE_DIR).map(PathBuf::from);
        let x = std::env::var_os(ENV_XDG_CACHE_HOME).map(PathBuf::from);
        Self::with_root(
            resolve_cache_root_from_pairs(z, x, std::env::temp_dir()),
            no_cache,
        )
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
struct LruSlot(u64, u64);

/// Pure deterministic bounded-LRU index shared in lockstep with `zed/selfhost/driver/zedi_cache.zed`.
#[derive(Clone, Debug, Default)]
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
            ..Self::default()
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
        if slot.1 == self.tick {
            return true;
        }
        let old_tick = slot.1;
        self.tick = self.tick.saturating_add(1);
        slot.1 = self.tick;
        self.order.remove(&(old_tick, key));
        self.order.insert((self.tick, key));
        true
    }

    /// Removes `key` from the index, returning its byte size if present.
    pub fn remove(&mut self, key: &Digest) -> Option<u64> {
        let s = self.slots.remove(key)?;
        self.order.remove(&(s.1, *key));
        self.total_bytes = self.total_bytes.saturating_sub(s.0);
        Some(s.0)
    }

    /// Inserts/updates `key` with `bytes`, evicting LRU entries to enforce caps.
    pub fn insert_and_evict(&mut self, key: Digest, bytes: u64) -> Vec<(Digest, u64)> {
        let _ = self.remove(&key);
        if self.max_entries == 0 || bytes > self.max_bytes {
            return vec![(key, bytes)];
        }
        self.tick = self.tick.saturating_add(1);
        self.slots.insert(key, LruSlot(bytes, self.tick));
        self.order.insert((self.tick, key));
        self.total_bytes = self.total_bytes.saturating_add(bytes);

        let mut evicted = Vec::new();
        while self.total_bytes > self.max_bytes || self.slots.len() > self.max_entries {
            let Some(&(oldest_tick, oldest_key)) = self.order.iter().next() else {
                break;
            };
            self.order.remove(&(oldest_tick, oldest_key));
            if let Some(slot) = self.slots.remove(&oldest_key) {
                self.total_bytes = self.total_bytes.saturating_sub(slot.0);
                evicted.push((oldest_key, slot.0));
            }
        }
        evicted
    }

    /// Returns current entry count and total byte usage.
    pub fn stats(&self) -> ZediCacheStats {
        ZediCacheStats {
            entry_count: self.slots.len(),
            total_bytes: self.total_bytes,
            ..ZediCacheStats::default()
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
            let mut existing = Vec::new();
            for entry in fs::read_dir(&store_dir)? {
                let entry = entry?;
                let name = entry.file_name();
                let Some(s) = name.to_str() else { continue };
                if s.starts_with(ZEDI_TMP_PREFIX) {
                    let _ = fs::remove_file(entry.path());
                } else if let Some(hex) = s.strip_suffix(ZEDI_EXT)
                    && entry.file_type().is_ok_and(|ft| ft.is_file())
                    && let Ok(key) = Digest::from_hex(hex)
                {
                    existing.push((key, entry.metadata().map(|m| m.len()).unwrap_or(0)));
                }
            }
            existing.sort_by_key(|a| a.0);
            for (key, len) in existing {
                index
                    .insert_and_evict(key, len)
                    .into_iter()
                    .for_each(|(ek, _)| _ = fs::remove_file(entry_path(&store_dir, ek)));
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

    /// Looks up `key` (`O(1)` index probe + fail-closed BLAKE3 decode; evicts corrupt files).
    pub fn get(&mut self, key: Digest) -> ZediCacheLookup {
        if self.config.no_cache {
            return ZediCacheLookup::Miss(ZediMissReason::Bypassed);
        }
        if !self.index.contains(&key) {
            return ZediCacheLookup::Miss(ZediMissReason::NotFound);
        }
        let path = entry_path(&self.store_dir, key);
        let bytes = match read_verified_cache_file(&path) {
            Ok(b) => b,
            Err(reason) => {
                self.index.remove(&key);
                return ZediCacheLookup::Miss(reason);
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

    /// Atomically publishes `summary` under `key` and enforces bounded-LRU eviction.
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
        write_exclusive_and_publish(&self.store_dir, key, &frame, &target)?;

        let evicted = self.index.insert_and_evict(key, frame_len);
        let mut st = self.index.stats();
        st.evicted_entries = evicted.len();
        for (ev_key, bytes) in evicted {
            st.evicted_bytes = st.evicted_bytes.saturating_add(bytes);
            if ev_key != key {
                let _ = fs::remove_file(entry_path(&self.store_dir, ev_key));
            }
        }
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

fn read_verified_cache_file(path: &Path) -> Result<Vec<u8>, ZediMissReason> {
    let meta = fs::symlink_metadata(path).map_err(|_| ZediMissReason::IoError)?;
    if !meta.file_type().is_file() {
        let _ = fs::remove_file(path);
        return Err(ZediMissReason::IoError);
    }
    if meta.len() > ZEDI_MAX_FRAME_BYTES as u64 {
        let _ = fs::remove_file(path);
        return Err(ZediMissReason::Corrupt(ZediCodecError::FrameTooLarge(
            usize::try_from(meta.len()).unwrap_or(usize::MAX),
        )));
    }
    fs::read(path).map_err(|_| ZediMissReason::IoError)
}

struct ZediTmpGuard(Option<PathBuf>);
impl Drop for ZediTmpGuard {
    fn drop(&mut self) {
        let _ = self.0.take().map(fs::remove_file);
    }
}

fn write_exclusive_and_publish(
    dir: &Path,
    key: Digest,
    frame: &[u8],
    dst: &Path,
) -> io::Result<()> {
    let (short, pid) = (key.to_short_hex(), std::process::id());
    for _ in 0..64 {
        let seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let tmp = dir.join(format!("{ZEDI_TMP_PREFIX}{short}-{pid}-{seq}"));
        match OpenOptions::new().write(true).create_new(true).open(&tmp) {
            Ok(mut f) => {
                let mut g = ZediTmpGuard(Some(tmp.clone()));
                f.write_all(frame)?;
                drop(f);
                fs::rename(&tmp, dst)?;
                g.0 = None;
                return Ok(());
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    Err(io::Error::new(
        io::ErrorKind::AlreadyExists,
        "zedi temp collision",
    ))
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
    dependents: FxHashMap<String, FxHashSet<String>>,
}

impl ZediWorkspaceCutoff {
    /// Creates an empty cutoff tracker.
    pub fn new() -> Self {
        Self::default()
    }

    fn sync_reverse_deps(
        &mut self,
        unit: &str,
        prev: Option<&ZediSummary>,
        deps: &[ZediDepDigest],
    ) {
        for dep in prev.into_iter().flat_map(|old| &old.deps) {
            if let Some(revs) = self.dependents.get_mut(&dep.unit) {
                revs.remove(unit);
                if revs.is_empty() {
                    self.dependents.remove(&dep.unit);
                }
            }
        }
        for dep in deps {
            self.dependents
                .entry(dep.unit.clone())
                .or_default()
                .insert(unit.to_owned());
        }
    }

    /// Registers a compiled unit summary and synchronizes reverse dependency edges.
    pub fn register_unit(&mut self, summary: ZediSummary) {
        let unit = summary.unit_path.clone();
        let prev = self.summaries.get(&unit).cloned();
        self.sync_reverse_deps(&unit, prev.as_ref(), &summary.deps);
        self.summaries.insert(unit, summary);
    }

    /// Returns the currently stored [`ZediSummary`] for `unit_path`, if any.
    pub fn summary(&self, unit_path: &str) -> Option<&ZediSummary> {
        self.summaries.get(unit_path)
    }

    /// Applies updated unit inputs and computes the minimal incremental rebuild cone.
    pub fn apply_edits(&mut self, edits: &[ZediUnitInput]) -> ZediRebuildPlan {
        let (mut plan, mut frontier, mut visited, mut changed) = (
            ZediRebuildPlan::default(),
            VecDeque::new(),
            FxHashSet::default(),
            Vec::new(),
        );
        for input in edits {
            let next = build_zedi_summary(input);
            let prev = self.summaries.insert(input.unit_path.clone(), next.clone());
            self.sync_reverse_deps(&input.unit_path, prev.as_ref(), &next.deps);
            plan.recompiled_units.push(input.unit_path.clone());
            visited.insert(input.unit_path.clone());
            if prev
                .as_ref()
                .is_some_and(|p| interface_cutoff_unchanged(p, &next))
            {
                plan.cutoff_units.push(input.unit_path.clone());
            } else {
                changed.push(input.unit_path.clone());
            }
        }
        let push_revs = |u: &str, vis: &mut FxHashSet<String>, q: &mut VecDeque<String>| {
            for d in self.dependents.get(u).into_iter().flatten() {
                if vis.insert(d.clone()) {
                    q.push_back(d.clone());
                }
            }
        };
        for u in &changed {
            push_revs(u, &mut visited, &mut frontier);
        }
        while let Some(unit) = frontier.pop_front() {
            plan.invalidated_dependents.push(unit.clone());
            push_revs(&unit, &mut visited, &mut frontier);
        }
        plan.invalidated_dependents.sort();
        plan
    }
}
