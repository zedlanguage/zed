//! Zero-copy immutable [`VfsSlice`] backed by in-memory bytes, Perceus-RC OS
//! files ([`TrackedFd`]), or capability-isolated temporary spill files
//! ([`TrackedSpillFd`]) with deterministic idempotent `close_once` / `Drop`
//! lifecycle and stateless parallel-safe `read_at` (`pread`).

#![forbid(unsafe_code)]

use std::path::Path;
use std::sync::Arc;

use super::error::VfsError;
use super::fd_pool::{TrackedFd, TrackedSpillFd};

/// Discriminant identifying the backing storage of a [`VfsSlice`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SliceBackingKind {
    /// Immutable in-memory byte slice.
    Bytes,
    /// Perceus-tracked host OS file handle.
    File,
    /// Perceus-tracked temporary spill file handle.
    SpillFile,
}

/// Reference-counted immutable storage backing a [`VfsSlice`].
#[derive(Clone, Debug)]
pub enum SliceBacking {
    /// Immutable in-memory bytes (zero syscalls).
    Bytes {
        /// Shared immutable byte buffer.
        data: Arc<[u8]>,
        /// Deterministic BLAKE3 content identity.
        content_id: [u8; 32],
    },
    /// Perceus-RC host OS file handle.
    File(Arc<TrackedFd>),
    /// Perceus-RC temporary spill file handle.
    SpillFile(Arc<TrackedSpillFd>),
}

/// Immutable, parallel-safe, zero-copy random-access byte window over any VFS backing.
#[derive(Clone, Debug)]
pub struct VfsSlice {
    backing: SliceBacking,
    offset: u64,
    len: u64,
}

impl VfsSlice {
    /// Wraps owned bytes in an immutable in-memory [`VfsSlice`].
    #[must_use]
    pub fn from_bytes(bytes: Vec<u8>) -> Self {
        let data: Arc<[u8]> = Arc::from(bytes);
        Self::from_arc_bytes(data)
    }

    /// Wraps shared immutable bytes in an in-memory [`VfsSlice`].
    #[must_use]
    pub fn from_arc_bytes(data: Arc<[u8]>) -> Self {
        let mut h = blake3::Hasher::new();
        h.update(b"zed.vfs.bytes.v1");
        h.update(&data);
        let len = data.len() as u64;
        Self {
            backing: SliceBacking::Bytes {
                data,
                content_id: *h.finalize().as_bytes(),
            },
            offset: 0,
            len,
        }
    }

    /// Wraps a Perceus-tracked host OS file handle as a full-file [`VfsSlice`].
    #[must_use]
    pub fn from_file(fd: Arc<TrackedFd>) -> Self {
        let len = fd.len();
        Self {
            backing: SliceBacking::File(fd),
            offset: 0,
            len,
        }
    }

    /// Wraps a Perceus-tracked temporary spill file handle as a [`VfsSlice`].
    #[must_use]
    pub fn from_spill(fd: Arc<TrackedSpillFd>) -> Self {
        let len = fd.len();
        Self {
            backing: SliceBacking::SpillFile(fd),
            offset: 0,
            len,
        }
    }

    /// Returns byte offset inside the underlying backing storage.
    #[must_use]
    pub const fn offset(&self) -> u64 {
        self.offset
    }

    /// Returns logical byte length of this slice window.
    #[must_use]
    pub const fn len(&self) -> u64 {
        self.len
    }

    /// Returns `true` when `self.len() == 0`.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the backing storage category.
    #[must_use]
    pub const fn backing_kind(&self) -> SliceBackingKind {
        match self.backing {
            SliceBacking::Bytes { .. } => SliceBackingKind::Bytes,
            SliceBacking::File(_) => SliceBackingKind::File,
            SliceBacking::SpillFile(_) => SliceBackingKind::SpillFile,
        }
    }

    /// Returns the underlying spill file path if this slice is backed by a spill file.
    #[must_use]
    pub fn spill_path(&self) -> Option<&Path> {
        match &self.backing {
            SliceBacking::SpillFile(fd) => Some(fd.spill_path()),
            SliceBacking::Bytes { .. } | SliceBacking::File(_) => None,
        }
    }

    /// Returns `true` when an underlying OS file or spill handle has been explicitly closed.
    #[must_use]
    pub fn is_backing_closed(&self) -> bool {
        match &self.backing {
            SliceBacking::Bytes { .. } => false,
            SliceBacking::File(fd) => fd.is_closed(),
            SliceBacking::SpillFile(fd) => fd.is_closed(),
        }
    }

    /// Idempotently closes an underlying OS file or spill handle at most once.
    ///
    /// Returns `true` iff this call closed the backing handle; returns `false`
    /// for in-memory slices or handles already closed earlier.
    pub fn close_backing_once(&self) -> bool {
        match &self.backing {
            SliceBacking::Bytes { .. } => false,
            SliceBacking::File(fd) => fd.close_once(),
            SliceBacking::SpillFile(fd) => fd.close_once(),
        }
    }

    /// Default non-closing error handler delegating to the underlying Perceus handle
    /// (`design/05-09 §1.1`) so shared sibling slices remain valid.
    pub fn on_error(&self, err: &VfsError) {
        match &self.backing {
            SliceBacking::Bytes { .. } => {}
            SliceBacking::File(fd) => fd.on_error(err),
            SliceBacking::SpillFile(fd) => fd.on_error(err),
        }
    }

    /// Returns the current strong reference count of the shared backing handle.
    #[must_use]
    pub fn strong_count(&self) -> usize {
        match &self.backing {
            SliceBacking::Bytes { data, .. } => Arc::strong_count(data),
            SliceBacking::File(fd) => Arc::strong_count(fd),
            SliceBacking::SpillFile(fd) => Arc::strong_count(fd),
        }
    }

    /// Returns a deterministic BLAKE3 identity digest for `(backing, offset, len)`.
    #[must_use]
    pub fn slice_identity(&self) -> [u8; 32] {
        let base_id = match &self.backing {
            SliceBacking::Bytes { content_id, .. } => *content_id,
            SliceBacking::File(fd) => fd.content_id(),
            SliceBacking::SpillFile(fd) => fd.content_id(),
        };
        let mut h = blake3::Hasher::new();
        h.update(b"zed.vfs.slice.v1");
        h.update(&base_id);
        h.update(&self.offset.to_le_bytes());
        h.update(&self.len.to_le_bytes());
        *h.finalize().as_bytes()
    }

    /// Creates an `O(1)` zero-copy bounds-checked child window directly over the
    /// same shared backing (`bytes_copied == 0`, zero syscalls, zero heap allocations).
    pub fn subslice(&self, rel_offset: u64, sub_len: u64) -> Result<Self, VfsError> {
        let Some(rel_end) = rel_offset.checked_add(sub_len) else {
            return Err(VfsError::OutOfBounds {
                offset: rel_offset,
                len: sub_len,
                slice_len: self.len,
            });
        };
        if rel_end > self.len {
            return Err(VfsError::OutOfBounds {
                offset: rel_offset,
                len: sub_len,
                slice_len: self.len,
            });
        }
        let abs_offset = self
            .offset
            .checked_add(rel_offset)
            .ok_or(VfsError::OutOfBounds {
                offset: rel_offset,
                len: sub_len,
                slice_len: self.len,
            })?;
        Ok(Self {
            backing: self.backing.clone(),
            offset: abs_offset,
            len: sub_len,
        })
    }

    /// Stateless parallel-safe random-access read at `rel_pos` into `out`,
    /// returning the number of bytes read (`0` at or beyond EOF).
    pub fn read_at(&self, rel_pos: u64, out: &mut [u8]) -> Result<usize, VfsError> {
        if out.is_empty() || rel_pos >= self.len {
            return Ok(0);
        }
        let avail = self.len - rel_pos;
        let want = avail.min(out.len() as u64) as usize;
        let abs_pos = self.offset.saturating_add(rel_pos);
        match &self.backing {
            SliceBacking::Bytes { data, .. } => {
                let start = abs_pos as usize;
                let end = start + want;
                out[..want].copy_from_slice(&data[start..end]);
                Ok(want)
            }
            SliceBacking::File(fd) => fd.read_at_loop(abs_pos, &mut out[..want]),
            SliceBacking::SpillFile(fd) => fd.read_at_loop(abs_pos, &mut out[..want]),
        }
    }

    /// Reads exactly `out.len()` bytes starting at `rel_pos`, failing closed with
    /// [`VfsError::OutOfBounds`] if fewer bytes remain.
    pub fn read_exact_at(&self, rel_pos: u64, out: &mut [u8]) -> Result<(), VfsError> {
        let Some(end) = rel_pos.checked_add(out.len() as u64) else {
            return Err(VfsError::OutOfBounds {
                offset: rel_pos,
                len: out.len() as u64,
                slice_len: self.len,
            });
        };
        if end > self.len {
            return Err(VfsError::OutOfBounds {
                offset: rel_pos,
                len: out.len() as u64,
                slice_len: self.len,
            });
        }
        let n = self.read_at(rel_pos, out)?;
        if n != out.len() {
            return Err(VfsError::OutOfBounds {
                offset: rel_pos,
                len: out.len() as u64,
                slice_len: self.len,
            });
        }
        Ok(())
    }

    /// Materializes the entire slice into a `Vec<u8>`, enforcing `max_bytes`.
    pub fn read_all(&self, max_bytes: u64) -> Result<Vec<u8>, VfsError> {
        if self.len > max_bytes {
            return Err(VfsError::BudgetExceeded {
                kind: "read_all_limit",
                limit: max_bytes,
                attempted: self.len,
            });
        }
        let mut buf = vec![0u8; self.len as usize];
        self.read_exact_at(0, &mut buf)?;
        Ok(buf)
    }
}
