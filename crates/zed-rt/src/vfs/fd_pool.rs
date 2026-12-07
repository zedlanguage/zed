//! Perceus reference-counted OS file handles ([`TrackedFd`]) and capability-isolated
//! temporary spill file handles ([`TrackedSpillFd`]) with deterministic idempotent
//! `close_once` latches and non-closing default `on_error` hooks (`design/05-09 §1.1`).

#![forbid(unsafe_code)]

use std::fs::{File, Metadata, OpenOptions};
use std::io::{BufWriter, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, PoisonError, RwLock};

use super::budget::{TempDirCap, VfsResourceTracker};
use super::error::VfsError;

const SPILL_BUF_CAPACITY: usize = 16 * 1024;
#[cfg(target_os = "linux")]
const O_NONBLOCK_FLAG: i32 = 0o4000;
#[cfg(not(target_os = "linux"))]
const O_NONBLOCK_FLAG: i32 = 0x0004;
type SpillSink<'a> = &'a mut (dyn FnMut(&[u8]) -> Result<(), VfsError> + 'a);
type SpillProducer<'a> = dyn FnMut(SpillSink<'_>) -> Result<(), VfsError> + 'a;

/// Perceus reference-counted host OS file handle.
///
/// Opens under `max_open_fds` budget and deterministically closes the OS file
/// descriptor via an idempotent [`Self::close_once`] latch either on explicit
/// early close or inside [`Drop`] when the final [`Arc<TrackedFd>`] reaches `rc == 0`.
#[derive(Debug)]
pub struct TrackedFd {
    file: RwLock<Option<File>>,
    closed: AtomicBool,
    len: u64,
    content_id: [u8; 32],
    tracker: VfsResourceTracker,
}

impl TrackedFd {
    /// Opens `path` read-only, enforcing `max_open_fds` before calling `File::open`.
    pub fn open(
        path: &Path,
        tracker: &VfsResourceTracker,
        max_open_fds: u64,
    ) -> Result<Arc<Self>, VfsError> {
        tracker.try_reserve_fd(max_open_fds)?;
        let file = match File::open(path) {
            Ok(f) => f,
            Err(err) => {
                tracker.rollback_fd_reservation();
                return Err(VfsError::from_io(err));
            }
        };
        let meta = match file.metadata() {
            Ok(m) => m,
            Err(err) => {
                drop(file);
                tracker.record_fd_close();
                return Err(VfsError::from_io(err));
            }
        };
        Ok(Self::finish_open(file, &meta, path, tracker))
    }

    /// Opens `path` non-blocking, verifies that the opened descriptor refers to a
    /// regular file whose resolved kernel fd path remains strictly beneath `root_canon`,
    /// and rolls back the FD budget on any violation.
    pub fn open_confined(
        root_canon: &Path,
        path: &Path,
        tracker: &VfsResourceTracker,
        max_open_fds: u64,
    ) -> Result<Arc<Self>, VfsError> {
        tracker.try_reserve_fd(max_open_fds)?;
        let file = match OpenOptions::new()
            .read(true)
            .custom_flags(O_NONBLOCK_FLAG)
            .open(path)
        {
            Ok(f) => f,
            Err(err) => {
                tracker.rollback_fd_reservation();
                return Err(VfsError::from_io(err));
            }
        };
        let meta = match verify_confined_file(&file, root_canon, path) {
            Ok(m) => m,
            Err(err) => {
                drop(file);
                tracker.record_fd_close();
                return Err(err);
            }
        };
        Ok(Self::finish_open(file, &meta, path, tracker))
    }

    fn finish_open(
        file: File,
        meta: &Metadata,
        path: &Path,
        tracker: &VfsResourceTracker,
    ) -> Arc<Self> {
        let len = meta.len();
        let mut h = blake3::Hasher::new();
        h.update(b"zed.vfs.fd.v1");
        h.update(path.to_string_lossy().as_bytes());
        h.update(&len.to_le_bytes());
        h.update(&meta.dev().to_le_bytes());
        h.update(&meta.ino().to_le_bytes());
        h.update(&meta.mtime().to_le_bytes());
        h.update(&meta.mtime_nsec().to_le_bytes());
        Arc::new(Self {
            file: RwLock::new(Some(file)),
            closed: AtomicBool::new(false),
            len,
            content_id: *h.finalize().as_bytes(),
            tracker: tracker.clone(),
        })
    }

    /// Returns total byte length of the underlying OS file.
    #[must_use]
    pub const fn len(&self) -> u64 {
        self.len
    }

    /// Returns `true` when the file is 0 bytes long.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the deterministic backing identity hash.
    #[must_use]
    pub const fn content_id(&self) -> [u8; 32] {
        self.content_id
    }

    /// Returns `true` if [`Self::close_once`] has already closed this handle.
    #[must_use]
    pub fn is_closed(&self) -> bool {
        self.closed.load(Ordering::Acquire)
    }

    /// Idempotently closes the OS file descriptor at most once.
    ///
    /// Returns `true` on the single call that transitions the handle from open
    /// to closed and `false` on all subsequent calls (including [`Drop`]).
    pub fn close_once(&self) -> bool {
        if self.closed.swap(true, Ordering::AcqRel) {
            return false;
        }
        let handle = self
            .file
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
        drop(handle);
        self.tracker.record_fd_close();
        true
    }

    /// Default non-closing error handler (`design/05-09 §1.1`).
    ///
    /// Leaves the OS file descriptor open so shared sibling slices remain readable
    /// until their final Perceus `rc == 0` drop.
    pub fn on_error(&self, _err: &VfsError) {}

    /// Invokes a caller-supplied error policy hook, which may opt into calling
    /// [`Self::close_once`] idempotently without risking double-close on [`Drop`].
    pub fn on_error_with<F>(&self, err: &VfsError, hook: F)
    where
        F: FnOnce(&Self, &VfsError),
    {
        hook(self, err);
    }

    pub(crate) fn read_at_loop(&self, mut pos: u64, mut dst: &mut [u8]) -> Result<usize, VfsError> {
        let guard = self.file.read().unwrap_or_else(PoisonError::into_inner);
        let Some(ref file) = *guard else {
            return Err(VfsError::Io {
                detail: "file handle already closed".to_owned(),
            });
        };
        let mut total = 0usize;
        while !dst.is_empty() {
            let n = file.read_at(dst, pos).map_err(VfsError::from_io)?;
            if n == 0 {
                break;
            }
            total += n;
            pos = pos.saturating_add(n as u64);
            dst = &mut dst[n..];
        }
        Ok(total)
    }
}

impl Drop for TrackedFd {
    fn drop(&mut self) {
        let _ = self.close_once();
    }
}

/// Perceus reference-counted temporary spill file created strictly inside [`TempDirCap`].
///
/// Deterministically closes the OS `File` AND unlinks the spill file from disk via
/// an idempotent [`Self::close_once`] latch either on explicit close or inside [`Drop`]
/// when the final [`Arc<TrackedSpillFd>`] reaches `rc == 0`.
#[derive(Debug)]
pub struct TrackedSpillFd {
    file: RwLock<Option<File>>,
    closed: AtomicBool,
    path: PathBuf,
    len: u64,
    content_id: [u8; 32],
    tracker: VfsResourceTracker,
}

impl TrackedSpillFd {
    /// Creates an exclusive spill file inside `cap`, streams chunks produced by
    /// `producer` into disk in bounded `16 KiB` buffers while atomically enforcing
    /// `max_spill_bytes`, and returns a read-ready Perceus-tracked handle.
    pub fn create_streaming<F>(
        cap: &TempDirCap,
        tracker: &VfsResourceTracker,
        max_open_fds: u64,
        max_spill_bytes: u64,
        mut producer: F,
    ) -> Result<Arc<Self>, VfsError>
    where
        F: FnMut(&mut dyn FnMut(&[u8]) -> Result<(), VfsError>) -> Result<(), VfsError>,
    {
        Self::create_streaming_dyn(cap, tracker, max_open_fds, max_spill_bytes, &mut producer)
    }

    fn create_streaming_dyn(
        cap: &TempDirCap,
        tracker: &VfsResourceTracker,
        max_open_fds: u64,
        max_spill_bytes: u64,
        producer: &mut SpillProducer<'_>,
    ) -> Result<Arc<Self>, VfsError> {
        tracker.try_reserve_fd(max_open_fds)?;
        let (file, spill_path) = match create_spill_file(cap) {
            Ok(pair) => pair,
            Err(err) => {
                tracker.rollback_fd_reservation();
                return Err(err);
            }
        };

        let mut writer = BufWriter::with_capacity(SPILL_BUF_CAPACITY, file);
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"zed.vfs.spill.v1");
        let mut written = 0u64;

        let res = {
            let mut sink = |chunk: &[u8]| -> Result<(), VfsError> {
                let delta = chunk.len() as u64;
                tracker.try_reserve_spill_bytes(delta, max_spill_bytes)?;
                if let Err(err) = writer.write_all(chunk) {
                    tracker.rollback_spill_bytes(delta);
                    return Err(VfsError::from_io(err));
                }
                hasher.update(chunk);
                written = written.saturating_add(delta);
                Ok(())
            };
            producer(&mut sink)
        };

        let flushed = match res {
            Ok(()) => match writer.into_inner() {
                Ok(f) => Ok(f),
                Err(e) => Err(VfsError::from_io(e.into_error())),
            },
            Err(err) => {
                drop(writer);
                Err(err)
            }
        };
        let file = match flushed {
            Ok(f) => f,
            Err(err) => {
                let _ = std::fs::remove_file(&spill_path);
                tracker.rollback_spill_bytes(written);
                tracker.record_fd_close();
                return Err(err);
            }
        };
        tracker.record_spill_file_ready();
        Ok(Arc::new(Self {
            file: RwLock::new(Some(file)),
            closed: AtomicBool::new(false),
            path: spill_path,
            len: written,
            content_id: *hasher.finalize().as_bytes(),
            tracker: tracker.clone(),
        }))
    }

    /// Returns the spill file's on-disk path (for lifecycle verification).
    #[must_use]
    pub fn spill_path(&self) -> &Path {
        &self.path
    }

    /// Returns total spilled byte length.
    #[must_use]
    pub const fn len(&self) -> u64 {
        self.len
    }

    /// Returns `true` when 0 bytes were spilled.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the deterministic BLAKE3 identity hash of the spilled content.
    #[must_use]
    pub const fn content_id(&self) -> [u8; 32] {
        self.content_id
    }

    /// Returns `true` if [`Self::close_once`] has already closed & unlinked this spill file.
    #[must_use]
    pub fn is_closed(&self) -> bool {
        self.closed.load(Ordering::Acquire)
    }

    /// Idempotently closes the OS file descriptor and unlinks the temporary spill
    /// file from disk at most once.
    ///
    /// Returns `true` on the single call that performs close+unlink and `false` on
    /// all subsequent calls (including [`Drop`]).
    pub fn close_once(&self) -> bool {
        if self.closed.swap(true, Ordering::AcqRel) {
            return false;
        }
        let handle = self
            .file
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
        drop(handle);
        let _ = std::fs::remove_file(&self.path);
        self.tracker.record_spill_dropped(self.len);
        true
    }

    /// Default non-closing error handler (`design/05-09 §1.1`).
    ///
    /// Leaves the spill file open and on disk so shared sibling slices remain readable
    /// until their final Perceus `rc == 0` drop.
    pub fn on_error(&self, _err: &VfsError) {}

    /// Invokes a caller-supplied error policy hook, which may opt into calling
    /// [`Self::close_once`] idempotently without risking double-close or double-unlink.
    pub fn on_error_with<F>(&self, err: &VfsError, hook: F)
    where
        F: FnOnce(&Self, &VfsError),
    {
        hook(self, err);
    }

    pub(crate) fn read_at_loop(&self, mut pos: u64, mut dst: &mut [u8]) -> Result<usize, VfsError> {
        let guard = self.file.read().unwrap_or_else(PoisonError::into_inner);
        let Some(ref file) = *guard else {
            return Err(VfsError::Io {
                detail: "spill file already closed".to_owned(),
            });
        };
        let mut total = 0usize;
        while !dst.is_empty() {
            let n = file.read_at(dst, pos).map_err(VfsError::from_io)?;
            if n == 0 {
                break;
            }
            total += n;
            pos = pos.saturating_add(n as u64);
            dst = &mut dst[n..];
        }
        Ok(total)
    }
}

impl Drop for TrackedSpillFd {
    fn drop(&mut self) {
        let _ = self.close_once();
    }
}

fn verify_confined_file(file: &File, root_canon: &Path, path: &Path) -> Result<Metadata, VfsError> {
    let meta = file.metadata().map_err(VfsError::from_io)?;
    if !meta.file_type().is_file() {
        return Err(VfsError::UnsafePath {
            path: path.display().to_string(),
            reason: "not a regular file".to_owned(),
        });
    }
    let fd_link = format!("/proc/self/fd/{}", file.as_raw_fd());
    let resolved = std::fs::read_link(&fd_link).map_err(VfsError::from_io)?;
    if !resolved.starts_with(root_canon) {
        return Err(VfsError::UnsafePath {
            path: path.display().to_string(),
            reason: "opened file escapes mounted root".to_owned(),
        });
    }
    Ok(meta)
}

fn create_spill_file(cap: &TempDirCap) -> Result<(File, PathBuf), VfsError> {
    for attempt in 0..8 {
        let spill_path = cap.next_spill_path();
        match OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&spill_path)
        {
            Ok(f) => return Ok((f, spill_path)),
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists && attempt < 7 => {}
            Err(err) => return Err(VfsError::from_io(err)),
        }
    }
    Err(VfsError::Io {
        detail: "spill file creation retries exhausted".to_owned(),
    })
}
