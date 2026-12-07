//! Exact Perceus resource lifecycle tracking, capability-isolated [`TempDirCap`],
//! cost-driven [`VfsCachePolicy`], and shared cumulative [`NestedInflationAllowance`].

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use super::error::{AccessHint, VfsError};

/// Minimum uncompressed byte floor below which compression ratio caps do not false-trigger
/// on tiny legitimately compressible entries (e.g., 20-byte ASCII headers).
const RATIO_CHECK_MIN_UNCOMPRESSED: u64 = 4096;

/// Snapshot of deterministic Perceus FD, spill-file, zero-copy, and cache telemetry.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VfsResourceStats {
    /// Currently open OS file descriptors (host files + active spill files).
    pub open_fds: u64,
    /// Peak simultaneously open OS file descriptors observed.
    pub peak_open_fds: u64,
    /// Cumulative OS file descriptors opened.
    pub total_fds_opened: u64,
    /// Cumulative OS file descriptors deterministically closed via `Drop`.
    pub total_fds_closed: u64,
    /// Currently live temporary spill files on disk.
    pub live_spill_files: u64,
    /// Cumulative temporary spill files created.
    pub total_spill_files_created: u64,
    /// Cumulative temporary spill files unlinked via `Drop`.
    pub total_spill_files_unlinked: u64,
    /// Total bytes currently occupied by live spill files on disk.
    pub live_spill_bytes: u64,
    /// Cumulative zero-copy `VfsSlice` views created (`subslice` + stored entries).
    pub zero_copy_slices_created: u64,
    /// Cumulative bytes materialized into transient in-memory buffers.
    pub bytes_copied_to_mem: u64,
    /// Cumulative bytes streamed into temporary spill files.
    pub bytes_spilled_to_disk: u64,
    /// Cumulative stream decompression invocations executed.
    pub decompression_count: u64,
    /// Cumulative transient cache hits.
    pub cache_hits: u64,
    /// Cumulative transient cache misses.
    pub cache_misses: u64,
    /// Cumulative transient cache LRU evictions.
    pub cache_evictions: u64,
}

#[derive(Debug, Default)]
struct TrackerInner {
    open_fds: AtomicU64,
    peak_open_fds: AtomicU64,
    total_fds_opened: AtomicU64,
    total_fds_closed: AtomicU64,
    live_spill_files: AtomicU64,
    total_spill_files_created: AtomicU64,
    total_spill_files_unlinked: AtomicU64,
    live_spill_bytes: AtomicU64,
    zero_copy_slices_created: AtomicU64,
    bytes_copied_to_mem: AtomicU64,
    bytes_spilled_to_disk: AtomicU64,
    decompression_count: AtomicU64,
    cache_hits: AtomicU64,
    cache_misses: AtomicU64,
    cache_evictions: AtomicU64,
}

/// Shared lock-free Perceus lifecycle counter for all FDs, slices, caches, and spill files.
#[derive(Clone, Debug, Default)]
pub struct VfsResourceTracker {
    inner: Arc<TrackerInner>,
}

impl VfsResourceTracker {
    /// Creates a fresh zeroed tracker with no hidden global state.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Captures a point-in-time snapshot of all lifecycle counters.
    #[must_use]
    pub fn snapshot(&self) -> VfsResourceStats {
        let i = &self.inner;
        VfsResourceStats {
            open_fds: i.open_fds.load(Ordering::Acquire),
            peak_open_fds: i.peak_open_fds.load(Ordering::Acquire),
            total_fds_opened: i.total_fds_opened.load(Ordering::Acquire),
            total_fds_closed: i.total_fds_closed.load(Ordering::Acquire),
            live_spill_files: i.live_spill_files.load(Ordering::Acquire),
            total_spill_files_created: i.total_spill_files_created.load(Ordering::Acquire),
            total_spill_files_unlinked: i.total_spill_files_unlinked.load(Ordering::Acquire),
            live_spill_bytes: i.live_spill_bytes.load(Ordering::Acquire),
            zero_copy_slices_created: i.zero_copy_slices_created.load(Ordering::Acquire),
            bytes_copied_to_mem: i.bytes_copied_to_mem.load(Ordering::Acquire),
            bytes_spilled_to_disk: i.bytes_spilled_to_disk.load(Ordering::Acquire),
            decompression_count: i.decompression_count.load(Ordering::Acquire),
            cache_hits: i.cache_hits.load(Ordering::Acquire),
            cache_misses: i.cache_misses.load(Ordering::Acquire),
            cache_evictions: i.cache_evictions.load(Ordering::Acquire),
        }
    }

    pub(crate) fn try_reserve_fd(&self, max_open_fds: u64) -> Result<(), VfsError> {
        let mut cur = self.inner.open_fds.load(Ordering::Acquire);
        loop {
            let next = cur.saturating_add(1);
            if next > max_open_fds {
                return Err(VfsError::BudgetExceeded {
                    kind: "max_open_fds",
                    limit: max_open_fds,
                    attempted: next,
                });
            }
            match self.inner.open_fds.compare_exchange_weak(
                cur,
                next,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    self.inner.total_fds_opened.fetch_add(1, Ordering::Relaxed);
                    self.update_peak_fds(next);
                    return Ok(());
                }
                Err(obs) => cur = obs,
            }
        }
    }

    pub(crate) fn rollback_fd_reservation(&self) {
        self.inner.open_fds.fetch_sub(1, Ordering::AcqRel);
        self.inner.total_fds_opened.fetch_sub(1, Ordering::Relaxed);
    }

    pub(crate) fn record_fd_close(&self) {
        self.inner.open_fds.fetch_sub(1, Ordering::AcqRel);
        self.inner.total_fds_closed.fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn try_reserve_spill_bytes(
        &self,
        delta: u64,
        max_spill_bytes: u64,
    ) -> Result<(), VfsError> {
        let mut cur = self.inner.live_spill_bytes.load(Ordering::Acquire);
        loop {
            let next = cur.saturating_add(delta);
            if next > max_spill_bytes {
                return Err(VfsError::BudgetExceeded {
                    kind: "max_spill_bytes",
                    limit: max_spill_bytes,
                    attempted: next,
                });
            }
            match self.inner.live_spill_bytes.compare_exchange_weak(
                cur,
                next,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    self.inner
                        .bytes_spilled_to_disk
                        .fetch_add(delta, Ordering::Relaxed);
                    return Ok(());
                }
                Err(obs) => cur = obs,
            }
        }
    }

    pub(crate) fn rollback_spill_bytes(&self, bytes: u64) {
        self.inner
            .live_spill_bytes
            .fetch_sub(bytes, Ordering::AcqRel);
    }

    pub(crate) fn record_spill_file_ready(&self) {
        self.inner.live_spill_files.fetch_add(1, Ordering::AcqRel);
        self.inner
            .total_spill_files_created
            .fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn record_spill_dropped(&self, bytes: u64) {
        self.inner.live_spill_files.fetch_sub(1, Ordering::AcqRel);
        self.inner
            .total_spill_files_unlinked
            .fetch_add(1, Ordering::Relaxed);
        self.inner
            .live_spill_bytes
            .fetch_sub(bytes, Ordering::AcqRel);
        self.record_fd_close();
    }

    /// Records creation of an `O(1)` zero-copy slice (callable by custom container drivers).
    pub fn record_zero_copy_slice(&self) {
        self.inner
            .zero_copy_slices_created
            .fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn record_mem_copy(&self, bytes: u64) {
        self.inner
            .bytes_copied_to_mem
            .fetch_add(bytes, Ordering::Relaxed);
    }

    pub(crate) fn record_decompression(&self) {
        self.inner
            .decompression_count
            .fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn record_cache_hit(&self) {
        self.inner.cache_hits.fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn record_cache_miss(&self) {
        self.inner.cache_misses.fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn record_cache_eviction(&self) {
        self.inner.cache_evictions.fetch_add(1, Ordering::Relaxed);
    }

    fn update_peak_fds(&self, observed: u64) {
        let mut peak = self.inner.peak_open_fds.load(Ordering::Relaxed);
        while observed > peak {
            match self.inner.peak_open_fds.compare_exchange_weak(
                peak,
                observed,
                Ordering::AcqRel,
                Ordering::Relaxed,
            ) {
                Ok(_) => break,
                Err(cur) => peak = cur,
            }
        }
    }
}

/// Hard safety limits enforced across an entire nested VFS mount tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InflationBudgetConfig {
    /// Maximum cumulative decompressed bytes across the mount tree.
    pub max_total_inflated_bytes: u64,
    /// Maximum allowed uncompressed-to-compressed ratio for entries `> 4 KiB`.
    pub max_compression_ratio: u64,
    /// Maximum allowed nested container mount depth (`outer.zip!/inner.zip!/...`).
    pub max_nesting_depth: u32,
    /// Maximum simultaneously open OS file descriptors across the mount tree.
    pub max_open_fds: u64,
    /// Maximum directory/archive entries parsed from a single container.
    pub max_entries_per_container: usize,
}

impl Default for InflationBudgetConfig {
    fn default() -> Self {
        Self {
            max_total_inflated_bytes: 64 * 1024 * 1024,
            max_compression_ratio: 100,
            max_nesting_depth: 16,
            max_open_fds: 256,
            max_entries_per_container: 100_000,
        }
    }
}

#[derive(Debug)]
struct AllowanceShared {
    config: InflationBudgetConfig,
    total_inflated_bytes: AtomicU64,
}

/// Shared cumulative anti-zip-bomb and depth budget across a nested mount hierarchy.
#[derive(Clone, Debug)]
pub struct NestedInflationAllowance {
    shared: Arc<AllowanceShared>,
    depth: u32,
}

impl NestedInflationAllowance {
    /// Creates a new root allowance (`depth == 0`) with `config`.
    #[must_use]
    pub fn new(config: InflationBudgetConfig) -> Self {
        Self {
            shared: Arc::new(AllowanceShared {
                config,
                total_inflated_bytes: AtomicU64::new(0),
            }),
            depth: 0,
        }
    }

    /// Returns the configured budget limits.
    #[must_use]
    pub fn config(&self) -> InflationBudgetConfig {
        self.shared.config
    }

    /// Returns the current nesting depth (`0` for root mount).
    #[must_use]
    pub const fn depth(&self) -> u32 {
        self.depth
    }

    /// Returns cumulative decompressed bytes accounted across the entire mount tree.
    #[must_use]
    pub fn total_inflated_bytes(&self) -> u64 {
        self.shared.total_inflated_bytes.load(Ordering::Acquire)
    }

    /// Enters one nested container level, failing closed when `max_nesting_depth` is exceeded.
    pub fn enter_nested(&self) -> Result<Self, VfsError> {
        let next = self.depth.saturating_add(1);
        if next > self.shared.config.max_nesting_depth {
            return Err(VfsError::BudgetExceeded {
                kind: "max_nesting_depth",
                limit: u64::from(self.shared.config.max_nesting_depth),
                attempted: u64::from(next),
            });
        }
        Ok(Self {
            shared: Arc::clone(&self.shared),
            depth: next,
        })
    }

    /// Checks declared entry ratio up front before allocating or streaming.
    pub fn check_declared_ratio(&self, uncompressed: u64, compressed: u64) -> Result<(), VfsError> {
        if uncompressed <= RATIO_CHECK_MIN_UNCOMPRESSED {
            return Ok(());
        }
        let denom = compressed.max(1);
        let max_allowed = denom.saturating_mul(self.shared.config.max_compression_ratio);
        if uncompressed > max_allowed {
            let ratio = uncompressed / denom;
            return Err(VfsError::BudgetExceeded {
                kind: "max_compression_ratio",
                limit: self.shared.config.max_compression_ratio,
                attempted: ratio,
            });
        }
        Ok(())
    }

    /// Atomically reserves `delta` decompressed bytes against the shared tree cap and
    /// checks the running output-vs-compressed ratio.
    pub fn reserve_inflated_bytes(
        &self,
        delta: u64,
        entry_inflated_so_far: u64,
        compressed_size: u64,
    ) -> Result<(), VfsError> {
        let entry_total = entry_inflated_so_far.saturating_add(delta);
        self.check_declared_ratio(entry_total, compressed_size)?;
        let limit = self.shared.config.max_total_inflated_bytes;
        let mut cur = self.shared.total_inflated_bytes.load(Ordering::Acquire);
        loop {
            let next = cur.saturating_add(delta);
            if next > limit {
                return Err(VfsError::BudgetExceeded {
                    kind: "max_total_inflated_bytes",
                    limit,
                    attempted: next,
                });
            }
            match self.shared.total_inflated_bytes.compare_exchange_weak(
                cur,
                next,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return Ok(()),
                Err(obs) => cur = obs,
            }
        }
    }
}

/// Capability token granting isolated spill-file creation strictly inside one directory.
#[derive(Clone, Debug)]
pub struct TempDirCap {
    dir: Arc<PathBuf>,
    seq: Arc<AtomicU64>,
}

impl TempDirCap {
    /// Creates a capability scoped strictly to the existing directory `dir`.
    pub fn from_dir(dir: &Path) -> Result<Self, VfsError> {
        let canon = std::fs::canonicalize(dir).map_err(VfsError::from_io)?;
        if !canon.is_dir() {
            return Err(VfsError::UnsafePath {
                path: dir.display().to_string(),
                reason: "TempDirCap target is not a directory".to_owned(),
            });
        }
        Ok(Self {
            dir: Arc::new(canon),
            seq: Arc::new(AtomicU64::new(0)),
        })
    }

    /// Returns the canonicalized spill directory path.
    #[must_use]
    pub fn dir(&self) -> &Path {
        self.dir.as_path()
    }

    pub(crate) fn next_spill_path(&self) -> PathBuf {
        let n = self.seq.fetch_add(1, Ordering::Relaxed);
        let id = Arc::as_ptr(&self.seq).addr();
        let pid = std::process::id();
        self.dir.join(format!("zed-vfs-spill-{pid}-{id:x}-{n}.tmp"))
    }
}

/// Materialization plan chosen by [`VfsCachePolicy::decide_materialization`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MaterializationPlan {
    /// Stored uncompressed entry: `O(1)` zero-copy [`super::VfsSlice`] directly over parent backing.
    ZeroCopySlice,
    /// Compressed entry read once: direct bounded-memory streaming decompression.
    StreamDirect,
    /// Small reused/random-access compressed entry: decompress once into bounded LRU RAM cache.
    TransientMemCache,
    /// Large reused/random-access compressed entry: stream once into Perceus-RC temp spill file.
    SpillTempFile,
}

/// Cost-driven decision policy governing zero-copy slicing, transient RAM caching, and disk spill.
#[derive(Clone, Debug)]
pub struct VfsCachePolicy {
    /// Maximum uncompressed byte size eligible for transient in-memory caching.
    pub mem_cache_threshold: u64,
    /// Maximum aggregate bytes retained in [`super::VfsSliceCache`].
    pub max_mem_cache_bytes: u64,
    /// Maximum aggregate bytes permitted in live temporary spill files.
    pub max_spill_bytes: u64,
    /// Optional capability authorizing isolated temporary spill files.
    pub temp_dir_cap: Option<TempDirCap>,
}

impl Default for VfsCachePolicy {
    fn default() -> Self {
        Self {
            mem_cache_threshold: 256 * 1024,
            max_mem_cache_bytes: 16 * 1024 * 1024,
            max_spill_bytes: 128 * 1024 * 1024,
            temp_dir_cap: None,
        }
    }
}

impl VfsCachePolicy {
    /// Selects the materialization strategy for an entry given its compression,
    /// declared uncompressed length, and caller [`AccessHint`].
    pub fn decide_materialization(
        &self,
        entry_path: &str,
        is_stored: bool,
        uncompressed_size: u64,
        hint: AccessHint,
    ) -> Result<MaterializationPlan, VfsError> {
        if is_stored {
            return Ok(MaterializationPlan::ZeroCopySlice);
        }
        let wants_materialization = match hint {
            AccessHint::SingleSequential => false,
            AccessHint::RepeatedReads { expected_reads } => expected_reads >= 2,
            AccessHint::RandomAccess | AccessHint::NestedContainer => true,
        };
        if !wants_materialization {
            return Ok(MaterializationPlan::StreamDirect);
        }
        if uncompressed_size <= self.mem_cache_threshold {
            return Ok(MaterializationPlan::TransientMemCache);
        }
        if self.temp_dir_cap.is_none() {
            return Err(VfsError::MissingTempDirCap {
                entry: entry_path.to_owned(),
                required_bytes: uncompressed_size,
            });
        }
        if uncompressed_size > self.max_spill_bytes {
            return Err(VfsError::BudgetExceeded {
                kind: "max_spill_bytes",
                limit: self.max_spill_bytes,
                attempted: uncompressed_size,
            });
        }
        Ok(MaterializationPlan::SpillTempFile)
    }
}
