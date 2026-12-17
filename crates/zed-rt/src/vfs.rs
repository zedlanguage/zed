//! Container-agnostic Perceus Virtual Filesystem
//! (`design/03-03 §Container-Agnostic Virtual Filesystem`).
//!
//! Mounts host directories, `.zip` archives (stored + RFC 1951 DEFLATE + ZIP64 +
//! data descriptors), `.tar` archives (ustar / PAX / GNU long names), in-memory
//! byte blobs, and pluggable third-party containers/decompressors behind a
//! uniform, immutable, parallel-safe read-only [`VfsSlice`] abstraction governed
//! purely by exact Perceus reference counting for open OS file descriptors,
//! transient decompression caches, and temporary spill files.

#![forbid(unsafe_code)]

mod archive_bridge;
pub mod budget;
pub mod cache;
pub mod container;
#[cfg(test)]
mod cov_tests;
pub mod deflate;
pub mod dir_view;
pub mod error;
pub mod fd_pool;
pub mod path;
pub mod slice;
pub mod tar_view;
mod zip_parse;
pub mod zip_view;

pub use budget::{
    InflationBudgetConfig, MaterializationPlan, NestedInflationAllowance, TempDirCap,
    VfsCachePolicy, VfsResourceStats, VfsResourceTracker,
};
pub use cache::{VfsCacheKey, VfsCacheStats, VfsSliceCache};
pub use container::{
    VfsContainerDriver, VfsDecompressor, VfsDriverRegistry, VfsMount, VfsMountContext,
    VfsMountedContainer, VfsWalkEntry,
};
pub use deflate::{Crc32Hasher, crc32_ieee, inflate_deflate_streaming};
pub use dir_view::DirView;
pub use error::{AccessHint, CompressionCodec, VfsEntryKind, VfsEntryMeta, VfsError};
pub use fd_pool::{TrackedFd, TrackedSpillFd};
pub use path::{
    normalize_entry_path, normalize_vfs_path, resolve_host_path_confined, split_vfs_chain,
};
pub use slice::{SliceBacking, SliceBackingKind, VfsSlice};
pub use tar_view::{TarDriver, TarView};
pub use zip_view::{ZipDriver, ZipView};
