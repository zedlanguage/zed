//! Core error, access-hint, compression-codec, and entry metadata types for [`super`].

#![forbid(unsafe_code)]

use thiserror::Error;

/// Fail-closed error returned by all VFS mount, slice, decompression, and safety operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum VfsError {
    /// Host filesystem or OS `pread` / temp-file I/O error.
    #[error("VFS I/O error: {detail}")]
    Io {
        /// Human-readable OS error description.
        detail: String,
    },
    /// Path traversal (`..`), absolute path, NUL byte, or symlink escape rejected.
    #[error("unsafe VFS path `{path}`: {reason}")]
    UnsafePath {
        /// Offending raw path.
        path: String,
        /// Exact safety violation reason.
        reason: String,
    },
    /// Sub-slice or random-access read fell outside `[0, slice_len]`.
    #[error("VFS slice bounds violation: offset={offset} len={len} > slice_len={slice_len}")]
    OutOfBounds {
        /// Requested byte offset.
        offset: u64,
        /// Requested byte length.
        len: u64,
        /// Actual byte length of the backing slice.
        slice_len: u64,
    },
    /// Requested virtual path does not exist inside the mounted container.
    #[error("VFS entry not found: `{path}`")]
    EntryNotFound {
        /// Normalized path that was not present.
        path: String,
    },
    /// Operation required a file entry but encountered a directory entry.
    #[error("VFS entry `{path}` is not a regular file")]
    NotAFile {
        /// Entry path.
        path: String,
    },
    /// No registered [`super::VfsContainerDriver`] recognized the slice header.
    #[error("VFS target is not a recognized container: {detail}")]
    NotAContainer {
        /// Failure context.
        detail: String,
    },
    /// Malformed or truncated archive header or directory record.
    #[error("corrupt {format} container: {detail}")]
    CorruptContainer {
        /// Container format label (`zip`, `tar`, etc.).
        format: &'static str,
        /// Structural error detail.
        detail: String,
    },
    /// CRC-32 or header checksum mismatch on an archive entry.
    #[error("corrupt checksum on `{entry}`: expected 0x{expected:08x}, got 0x{actual:08x}")]
    CorruptChecksum {
        /// Entry path.
        entry: String,
        /// Expected checksum value.
        expected: u32,
        /// Observed checksum value.
        actual: u32,
    },
    /// Compression method or container feature has no registered handler.
    #[error("unsupported {format} compression method `{method}`")]
    UnsupportedMethod {
        /// Container format label.
        format: &'static str,
        /// Unsupported method description.
        method: String,
    },
    /// Cumulative inflation bytes, compression ratio, nesting depth, or open FD cap exceeded.
    #[error("VFS safety budget `{kind}` exceeded: attempted {attempted} > limit {limit}")]
    BudgetExceeded {
        /// Exact budget category (`max_total_inflated_bytes`, `max_compression_ratio`, etc.).
        kind: &'static str,
        /// Configured hard limit.
        limit: u64,
        /// Observed/attempted count.
        attempted: u64,
    },
    /// Large reused compressed entry required disk spill, but no [`super::TempDirCap`] was granted.
    #[error("missing TempDirCap to spill entry `{entry}` ({required_bytes} bytes)")]
    MissingTempDirCap {
        /// Entry path requiring spill.
        entry: String,
        /// Uncompressed byte length exceeding `mem_cache_threshold`.
        required_bytes: u64,
    },
    /// Stream decompression failed due to corrupt bitstream or codec error.
    #[error("decompression failed ({codec}): {detail}")]
    DecompressFailed {
        /// Codec name (`deflate`, etc.).
        codec: String,
        /// Bitstream error detail.
        detail: String,
    },
}

impl VfsError {
    /// Converts a `std::io::Error` into [`Self::Io`].
    #[must_use]
    pub fn from_io(err: std::io::Error) -> Self {
        Self::Io {
            detail: err.to_string(),
        }
    }
}

/// Kind of a virtual filesystem entry inside a mounted container.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VfsEntryKind {
    /// Regular readable byte payload.
    File,
    /// Directory namespace node.
    Directory,
}

/// Compression encoding declared for a container entry.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CompressionCodec {
    /// Uncompressed stored bytes (eligible for `O(1)` zero-copy sub-slicing).
    Stored,
    /// RFC 1951 raw DEFLATE (ZIP method 8).
    Deflate,
    /// Named pluggable codec resolved through [`super::VfsDriverRegistry`].
    Named(String),
}

impl CompressionCodec {
    /// Returns `true` when the entry is stored uncompressed.
    #[must_use]
    pub const fn is_stored(&self) -> bool {
        matches!(self, Self::Stored)
    }
}

/// Caller-supplied access pattern hint guiding transient caching vs. streaming vs. temp-file spill.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AccessHint {
    /// Read once sequentially in bounded streaming memory (`cache_inserts == 0`, `spills == 0`).
    SingleSequential,
    /// Expected to be read multiple times (`expected_reads >= 2` activates cache/spill).
    RepeatedReads {
        /// Predicted read count.
        expected_reads: u32,
    },
    /// Requires repeated stateless random-access `read_at` calls.
    RandomAccess,
    /// Entry will be mounted as a nested container requiring random seeks into headers/entries.
    NestedContainer,
}

/// Container-agnostic metadata record for a single virtual entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VfsEntryMeta {
    /// Canonical relative `/`-separated path inside the mount.
    pub path: String,
    /// File or directory kind.
    pub kind: VfsEntryKind,
    /// Logical uncompressed byte length.
    pub uncompressed_size: u64,
    /// Stored byte length in the parent container.
    pub compressed_size: u64,
    /// Compression encoding.
    pub compression: CompressionCodec,
    /// Declared CRC-32 checksum when provided by the container format.
    pub crc32: Option<u32>,
    /// Whether opening this entry produces an `O(1)` zero-copy [`super::VfsSlice`].
    pub is_zero_copy_eligible: bool,
}
