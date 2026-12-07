//! Container-agnostic [`VfsMount`], pluggable [`VfsContainerDriver`] &
//! [`VfsDecompressor`] traits, [`VfsDriverRegistry`], nested `!/` chain
//! resolution, and strictly iterative recursive archive walking.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

use super::budget::{
    InflationBudgetConfig, NestedInflationAllowance, VfsCachePolicy, VfsResourceTracker,
};
use super::cache::VfsSliceCache;
use super::dir_view::DirView;
use super::error::{AccessHint, VfsEntryKind, VfsEntryMeta, VfsError};
use super::fd_pool::TrackedFd;
use super::path::{normalize_entry_path, split_vfs_chain};
use super::slice::VfsSlice;
use super::tar_view::TarDriver;
use super::zip_view::ZipDriver;

/// Pluggable streaming decompressor trait allowing external codecs (`gzip`,
/// `bzip2`, `xz`, `rar`) to integrate cleanly with [`VfsMount`].
pub trait VfsDecompressor: Send + Sync {
    /// Canonical codec identifier (e.g., `"gzip"`, `"bzip2"`, `"zip:method-12"`).
    fn name(&self) -> &str;

    /// Streams decompressed chunks from `src` directly into `sink`.
    fn decompress_stream(
        &self,
        src: &VfsSlice,
        sink: &mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
    ) -> Result<(), VfsError>;

    /// Streams decompressed chunks from `src` into `sink` while enforcing
    /// caller-supplied output-byte and expansion-ratio bounds before allocating.
    fn decompress_stream_bounded(
        &self,
        src: &VfsSlice,
        _max_out_bytes: u64,
        _max_ratio: u64,
        sink: &mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
    ) -> Result<(), VfsError> {
        self.decompress_stream(src, sink)
    }
}

/// Pluggable container driver trait recognizing and mounting archive formats
/// over any immutable [`VfsSlice`].
pub trait VfsContainerDriver: Send + Sync {
    /// Short canonical format name (`"zip"`, `"tar"`, `"rar"`, etc.).
    fn format_name(&self) -> &'static str;

    /// Cheap header/footer probe returning `true` when `slice` is a valid container.
    fn sniff(&self, slice: &VfsSlice) -> bool;

    /// Mounts `slice` as a read-only [`VfsMountedContainer`].
    fn open_container(
        &self,
        slice: VfsSlice,
        ctx: &VfsMountContext,
    ) -> Result<Box<dyn VfsMountedContainer>, VfsError>;
}

/// Uniform read-only interface implemented by host directories, `.zip`, `.tar`,
/// and any third-party mounted container.
pub trait VfsMountedContainer: Send + Sync {
    /// Short format name (`"dir"`, `"zip"`, `"tar"`, etc.).
    fn format_name(&self) -> &'static str;

    /// Returns all entries in canonical sorted path order.
    fn list_entries(&self) -> &[VfsEntryMeta];

    /// Opens `path` according to `hint`, returning an immutable [`VfsSlice`].
    fn open_entry(
        &self,
        path: &str,
        hint: AccessHint,
        ctx: &VfsMountContext,
    ) -> Result<VfsSlice, VfsError>;

    /// Streams `path` sequentially into `sink` in `O(1)` stack memory without
    /// buffering the full payload when supported by the container format.
    fn stream_entry(
        &self,
        path: &str,
        ctx: &VfsMountContext,
        sink: &mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
    ) -> Result<u64, VfsError> {
        let slice = self.open_entry(path, AccessHint::SingleSequential, ctx)?;
        let mut buf = [0u8; 8 * 1024];
        let mut pos = 0u64;
        while pos < slice.len() {
            let take = (slice.len() - pos).min(buf.len() as u64) as usize;
            slice.read_exact_at(pos, &mut buf[..take])?;
            sink(&buf[..take])?;
            pos += take as u64;
        }
        Ok(pos)
    }
}

/// Extensible registry of container drivers and stream decompressors.
#[derive(Default)]
pub struct VfsDriverRegistry {
    drivers: Vec<Arc<dyn VfsContainerDriver>>,
    decompressors: BTreeMap<String, Arc<dyn VfsDecompressor>>,
}

impl std::fmt::Debug for VfsDriverRegistry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("VfsDriverRegistry")
            .field("drivers", &self.drivers.len())
            .field("decompressors", &self.decompressors.len())
            .finish()
    }
}

impl VfsDriverRegistry {
    /// Creates a registry pre-populated with built-in ZIP, TAR, compressed TAR,
    /// RAR, and ZIP bzip2 codec drivers.
    #[must_use]
    pub fn with_builtins() -> Self {
        let mut reg = Self::default();
        reg.register_driver(Arc::new(ZipDriver));
        reg.register_driver(Arc::new(TarDriver));
        super::archive_bridge::register_codec_bridges(&mut reg);
        reg
    }

    /// Registers an additional [`VfsContainerDriver`] (e.g., `.rar` or `.tar.gz`).
    pub fn register_driver(&mut self, driver: Arc<dyn VfsContainerDriver>) {
        self.drivers.push(driver);
    }

    /// Registers a pluggable [`VfsDecompressor`] by its canonical name.
    pub fn register_decompressor(&mut self, decompressor: Arc<dyn VfsDecompressor>) {
        self.decompressors
            .insert(decompressor.name().to_owned(), decompressor);
    }

    /// Looks up a registered decompressor by canonical codec name.
    #[must_use]
    pub fn decompressor(&self, name: &str) -> Option<&dyn VfsDecompressor> {
        self.decompressors.get(name).map(Arc::as_ref)
    }

    /// Finds the first registered driver whose [`VfsContainerDriver::sniff`] matches `slice`.
    #[must_use]
    pub fn sniff_driver(&self, slice: &VfsSlice) -> Option<&dyn VfsContainerDriver> {
        self.drivers
            .iter()
            .find(|d| d.sniff(slice))
            .map(Arc::as_ref)
    }
}

/// Explicitly owned VFS mount context (zero hidden globals).
#[derive(Clone, Debug)]
pub struct VfsMountContext {
    /// Perceus FD, spill, cache, and zero-copy telemetry tracker.
    pub tracker: VfsResourceTracker,
    /// Shared cumulative anti-zip-bomb & nesting-depth budget.
    pub allowance: NestedInflationAllowance,
    /// Cost-driven materialization policy (`mem_cache_threshold`, `TempDirCap`, etc.).
    pub policy: VfsCachePolicy,
    /// Bounded LRU transient decompression cache.
    pub cache: VfsSliceCache,
    /// Pluggable container driver & decompressor registry.
    pub registry: Arc<VfsDriverRegistry>,
}

impl VfsMountContext {
    /// Builds a fresh mount context with default budgets, built-in drivers, and empty cache.
    #[must_use]
    pub fn new(policy: VfsCachePolicy, budget: InflationBudgetConfig) -> Self {
        let cache = VfsSliceCache::new(policy.max_mem_cache_bytes, policy.max_spill_bytes);
        Self {
            tracker: VfsResourceTracker::new(),
            allowance: NestedInflationAllowance::new(budget),
            policy,
            cache,
            registry: Arc::new(VfsDriverRegistry::with_builtins()),
        }
    }

    /// Replaces the driver/decompressor registry (e.g., to attach external codecs).
    #[must_use]
    pub fn with_registry(mut self, registry: VfsDriverRegistry) -> Self {
        self.registry = Arc::new(registry);
        self
    }

    /// Returns a derived context stepped one nesting level deeper under the same shared budget.
    pub fn enter_nested(&self) -> Result<Self, VfsError> {
        let allowance = self.allowance.enter_nested()?;
        Ok(Self {
            tracker: self.tracker.clone(),
            allowance,
            policy: self.policy.clone(),
            cache: self.cache.clone(),
            registry: Arc::clone(&self.registry),
        })
    }
}

/// Entry yielded by [`VfsMount::walk_recursive`] across nested archive boundaries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VfsWalkEntry {
    /// Virtual path chain using `!/` for container boundaries (e.g. `inner.zip!/hello.txt`).
    pub virtual_path: String,
    /// Container nesting depth (`0` for root mount entries).
    pub depth: u32,
    /// Underlying entry metadata.
    pub meta: VfsEntryMeta,
}

/// Container-agnostic read-only VFS mount handle.
pub struct VfsMount {
    inner: Box<dyn VfsMountedContainer>,
    ctx: VfsMountContext,
}

impl std::fmt::Debug for VfsMount {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("VfsMount")
            .field("format", &self.inner.format_name())
            .field("entries", &self.inner.list_entries().len())
            .field("depth", &self.ctx.allowance.depth())
            .finish()
    }
}

impl VfsMount {
    /// Mounts a host filesystem path: either a host directory ([`DirView`]) or
    /// any archive file recognized by [`VfsDriverRegistry`] backed by a Perceus
    /// [`TrackedFd`].
    pub fn open_path(path: &Path, ctx: VfsMountContext) -> Result<Self, VfsError> {
        let meta = std::fs::metadata(path).map_err(VfsError::from_io)?;
        if meta.is_dir() {
            let dir = DirView::open(path, ctx.allowance.config().max_entries_per_container)?;
            return Ok(Self {
                inner: Box::new(dir),
                ctx,
            });
        }
        let fd = TrackedFd::open(path, &ctx.tracker, ctx.allowance.config().max_open_fds)?;
        let slice = VfsSlice::from_file(fd);
        Self::open_slice(slice, ctx)
    }

    /// Mounts any immutable [`VfsSlice`] using the first matching driver in `ctx.registry`.
    pub fn open_slice(slice: VfsSlice, ctx: VfsMountContext) -> Result<Self, VfsError> {
        let Some(driver) = ctx.registry.sniff_driver(&slice) else {
            return Err(VfsError::NotAContainer {
                detail: format!("no registered driver matched {}-byte slice", slice.len()),
            });
        };
        let inner = driver.open_container(slice, &ctx)?;
        Ok(Self { inner, ctx })
    }

    /// Returns the mounted container format name (`"dir"`, `"zip"`, `"tar"`, ...).
    #[must_use]
    pub fn format_name(&self) -> &'static str {
        self.inner.format_name()
    }

    /// Returns this mount's shared context.
    #[must_use]
    pub const fn context(&self) -> &VfsMountContext {
        &self.ctx
    }

    /// Returns all entries in canonical sorted path order.
    #[must_use]
    pub fn entries(&self) -> &[VfsEntryMeta] {
        self.inner.list_entries()
    }

    /// Looks up metadata for normalized `path` in `O(log N)` binary search.
    #[must_use]
    pub fn get_entry(&self, path: &str) -> Option<&VfsEntryMeta> {
        let norm = normalize_entry_path(path).ok()?;
        let list = self.inner.list_entries();
        let idx = list
            .binary_search_by(|e| e.path.as_str().cmp(norm.as_str()))
            .ok()?;
        list.get(idx)
    }

    /// Opens an entry inside this container using `hint`, returning an immutable [`VfsSlice`].
    pub fn open_entry(&self, path: &str, hint: AccessHint) -> Result<VfsSlice, VfsError> {
        self.inner.open_entry(path, hint, &self.ctx)
    }

    /// Streams an entry sequentially into `sink` with `O(1)` memory overhead.
    pub fn stream_entry(
        &self,
        path: &str,
        sink: &mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
    ) -> Result<u64, VfsError> {
        self.inner.stream_entry(path, &self.ctx, sink)
    }

    /// Mounts an entry inside this container as a nested [`VfsMount`], stepping
    /// the shared [`NestedInflationAllowance`] depth and opening the entry with
    /// [`AccessHint::NestedContainer`].
    pub fn open_nested_mount(&self, entry_path: &str) -> Result<Self, VfsError> {
        let child_ctx = self.ctx.enter_nested()?;
        let child_slice =
            self.inner
                .open_entry(entry_path, AccessHint::NestedContainer, &child_ctx)?;
        Self::open_slice(child_slice, child_ctx)
    }

    /// Resolves a nested `!/` path chain (`inner.zip!/nested.tar!/hello.txt`)
    /// iteratively from this mount, opening the final leaf with `leaf_hint`.
    pub fn resolve_chain(&self, chain: &str, leaf_hint: AccessHint) -> Result<VfsSlice, VfsError> {
        let segments = split_vfs_chain(chain)?;
        if segments.len() == 1 {
            return self.open_entry(segments[0], leaf_hint);
        }
        let mut current = self.open_nested_mount(segments[0])?;
        for seg in &segments[1..segments.len() - 1] {
            current = current.open_nested_mount(seg)?;
        }
        current.open_entry(segments[segments.len() - 1], leaf_hint)
    }

    /// Performs a strictly iterative recursive walk across nested containers up to
    /// `max_depth`, returning all discovered entries sorted by virtual path.
    pub fn walk_recursive(&self, max_depth: u32) -> Result<Vec<VfsWalkEntry>, VfsError> {
        let mut results: Vec<VfsWalkEntry> = Vec::new();
        let mut stack: Vec<(Option<Self>, String, u32)> = vec![(None, String::new(), 0)];
        let walk_cap = self.ctx.allowance.config().max_entries_per_container;
        let remaining = self
            .ctx
            .allowance
            .config()
            .max_nesting_depth
            .saturating_sub(self.ctx.allowance.depth());
        let effective_max = max_depth.min(remaining);

        while let Some((mount_opt, prefix, depth)) = stack.pop() {
            let mount_ref = mount_opt.as_ref().unwrap_or(self);
            for meta in mount_ref.entries() {
                if results.len() >= walk_cap {
                    return Err(VfsError::BudgetExceeded {
                        kind: "max_walk_entries",
                        limit: walk_cap as u64,
                        attempted: results.len() as u64 + 1,
                    });
                }
                let vpath = if prefix.is_empty() {
                    meta.path.clone()
                } else {
                    format!("{prefix}!/{}", meta.path)
                };
                results.push(VfsWalkEntry {
                    virtual_path: vpath.clone(),
                    depth,
                    meta: meta.clone(),
                });
                if meta.kind == VfsEntryKind::File
                    && depth < effective_max
                    && should_probe_nested(meta)
                {
                    let child_ctx = mount_ref.ctx.enter_nested()?;
                    match mount_ref.inner.open_entry(
                        &meta.path,
                        AccessHint::NestedContainer,
                        &child_ctx,
                    ) {
                        Ok(probe_slice) => {
                            if child_ctx.registry.sniff_driver(&probe_slice).is_some() {
                                let child_mount = Self::open_slice(probe_slice, child_ctx)?;
                                stack.push((Some(child_mount), vpath, depth + 1));
                            }
                        }
                        Err(
                            err @ (VfsError::BudgetExceeded { .. }
                            | VfsError::UnsafePath { .. }
                            | VfsError::CorruptChecksum { .. }),
                        ) => return Err(err),
                        Err(_) => {}
                    }
                }
            }
        }
        results.sort_by(|a, b| a.virtual_path.cmp(&b.virtual_path));
        Ok(results)
    }
}

fn should_probe_nested(meta: &VfsEntryMeta) -> bool {
    if meta.is_zero_copy_eligible {
        return true;
    }
    let lower = meta.path.to_ascii_lowercase();
    lower.ends_with(".zip")
        || lower.ends_with(".jar")
        || lower.ends_with(".whl")
        || lower.ends_with(".tar")
        || lower.ends_with(".tar.gz")
        || lower.ends_with(".tgz")
        || lower.ends_with(".tar.bz2")
        || lower.ends_with(".tbz2")
        || lower.ends_with(".tar.xz")
        || lower.ends_with(".txz")
        || lower.ends_with(".rar")
}
