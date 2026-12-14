//! Deterministic in-memory byte journal (test double) and real atomic
//! filesystem journal (`snapshot.zdb` + `wal.zdb` with temp-file + `sync_all` +
//! atomic `rename`) (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};

use super::backend_sandbox::{
    SandboxedStoreDir, no_follow_cleanup_tmp, no_follow_create_tmp, no_follow_open_read,
    no_follow_open_wal,
};
use super::error::PersistError;

const SNAPSHOT_FILE: &str = "snapshot.zdb";
const SNAPSHOT_TMP: &str = "snapshot.zdb.tmp";
const WAL_FILE: &str = "wal.zdb";
const WAL_TMP: &str = "wal.zdb.tmp";

/// Policy for handling an incomplete trailing WAL frame left by a crash during append.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum RecoveryMode {
    /// Fail closed on any truncated WAL frame (`PersistError::TruncatedWalFrame`).
    #[default]
    Strict,
    /// Recover to the last complete BLAKE3-verified commit frame and truncate torn trailing bytes.
    TruncateTornTail,
}

/// Deterministic in-memory byte journal exercising the exact same binary snapshot
/// and WAL codecs, BLAKE3 page checksums, and recovery logic as atomic file persistence.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemoryJournal {
    snapshot_bytes: Option<Vec<u8>>,
    wal_bytes: Vec<u8>,
    sync_count: u64,
    fail_next_write: bool,
    fail_wal_reset_after_snapshot: bool,
}

impl MemoryJournal {
    /// Creates an empty deterministic memory journal.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            snapshot_bytes: None,
            wal_bytes: Vec::new(),
            sync_count: 0,
            fail_next_write: false,
            fail_wal_reset_after_snapshot: false,
        }
    }

    /// Number of durable sync barriers performed on this journal.
    #[must_use]
    pub const fn sync_count(&self) -> u64 {
        self.sync_count
    }

    /// Current snapshot byte length (`0` if no snapshot exists).
    #[must_use]
    pub fn snapshot_len(&self) -> usize {
        self.snapshot_bytes.as_ref().map_or(0, Vec::len)
    }

    /// Current WAL byte length.
    #[must_use]
    pub fn wal_len(&self) -> usize {
        self.wal_bytes.len()
    }

    /// Injects a single deterministic I/O failure on the next WAL or snapshot write.
    pub fn inject_next_write_failure(&mut self) {
        self.fail_next_write = true;
    }

    /// Injects a deterministic I/O failure after writing snapshot bytes but before
    /// resetting the WAL (mirroring a crash/failure between the two atomic file renames).
    pub fn inject_wal_reset_failure_after_snapshot(&mut self) {
        self.fail_wal_reset_after_snapshot = true;
    }

    /// Flips all bits of `snapshot_bytes[offset]` for negative corruption testing.
    pub fn corrupt_snapshot_byte(&mut self, offset: usize) -> bool {
        if let Some(buf) = self.snapshot_bytes.as_mut()
            && let Some(b) = buf.get_mut(offset)
        {
            *b ^= 0xFF;
            return true;
        }
        false
    }

    /// Flips all bits of `wal_bytes[offset]` for negative corruption testing.
    pub fn corrupt_wal_byte(&mut self, offset: usize) -> bool {
        if let Some(b) = self.wal_bytes.get_mut(offset) {
            *b ^= 0xFF;
            return true;
        }
        false
    }

    /// Truncates the WAL buffer to `new_len` bytes to simulate a mid-append crash.
    pub fn truncate_wal(&mut self, new_len: usize) {
        self.wal_bytes.truncate(new_len);
    }

    /// Appends arbitrary trailing bytes to simulate a torn append tail.
    pub fn append_raw_wal_bytes(&mut self, tail: &[u8]) {
        self.wal_bytes.extend_from_slice(tail);
    }

    fn take_injected_fault(&mut self, op: &str) -> Result<(), PersistError> {
        if self.fail_next_write {
            self.fail_next_write = false;
            return Err(PersistError::Io {
                op: op.to_owned(),
                path: "<memory>".to_owned(),
                detail: "injected deterministic write failure".to_owned(),
            });
        }
        Ok(())
    }
}

/// Real filesystem journal with temp-file + `sync_all` + atomic `rename` durability.
#[derive(Clone, Debug)]
pub(crate) struct FileJournal {
    dir: PathBuf,
    sandbox: Option<SandboxedStoreDir>,
    sync_count: u64,
}

impl FileJournal {
    pub(crate) fn open_dir(dir: &Path) -> Result<Self, PersistError> {
        map_io(fs::create_dir_all(dir), "create_dir_all", dir)?;
        Ok(Self {
            dir: dir.to_path_buf(),
            sandbox: None,
            sync_count: 0,
        })
    }

    pub(crate) fn from_sandbox(sandbox: SandboxedStoreDir) -> Self {
        let dir = sandbox.canon_dir().to_path_buf();
        Self {
            dir,
            sandbox: Some(sandbox),
            sync_count: 0,
        }
    }

    pub(crate) fn cleanup_stale_temps(&self) -> Result<(), PersistError> {
        for name in [SNAPSHOT_TMP, WAL_TMP] {
            if let Some(sb) = &self.sandbox {
                sb.cleanup_tmp(name)?;
            } else {
                no_follow_cleanup_tmp(&self.dir.join(name))?;
            }
        }
        Ok(())
    }

    fn read_snapshot(&self) -> Result<Option<Vec<u8>>, PersistError> {
        match &self.sandbox {
            Some(sb) => sb.read_file(SNAPSHOT_FILE),
            None => no_follow_open_read(&self.dir.join(SNAPSHOT_FILE)),
        }
    }

    fn read_wal(&self) -> Result<Option<Vec<u8>>, PersistError> {
        match &self.sandbox {
            Some(sb) => sb.read_file(WAL_FILE),
            None => no_follow_open_read(&self.dir.join(WAL_FILE)),
        }
    }

    fn write_atomic(
        &mut self,
        tmp_name: &str,
        dst_name: &str,
        data: &[u8],
    ) -> Result<(), PersistError> {
        if let Some(sb) = &self.sandbox {
            sb.write_atomic(tmp_name, dst_name, data)?;
        } else {
            let tmp = self.dir.join(tmp_name);
            let dst = self.dir.join(dst_name);
            let write_res = write_and_rename(&tmp, &dst, data, &self.dir);
            if write_res.is_err() {
                let _ = no_follow_cleanup_tmp(&tmp);
            }
            write_res?;
        }
        self.sync_count = self.sync_count.saturating_add(1);
        Ok(())
    }

    fn wal_target_path(&self) -> Result<PathBuf, PersistError> {
        if let Some(sb) = &self.sandbox {
            sb.verify_dir()?;
        }
        Ok(self.dir.join(WAL_FILE))
    }

    fn append_wal(&mut self, frame: &[u8]) -> Result<(), PersistError> {
        let path = self.wal_target_path()?;
        let (mut file, prev_len) = no_follow_open_wal(&path, true)?;
        if let Err(e) = file.write_all(frame).and_then(|()| file.sync_all()) {
            let rb = file.set_len(prev_len).and_then(|()| file.sync_all());
            let op = rollback_append_op(rb.is_ok());
            return Err(io_err(op, &path, &e));
        }
        self.sync_count = self.sync_count.saturating_add(1);
        Ok(())
    }

    fn truncate_wal(&mut self, valid_len: usize) -> Result<(), PersistError> {
        let path = self.wal_target_path()?;
        let (file, _) = no_follow_open_wal(&path, false)?;
        map_io(
            file.set_len(valid_len as u64)
                .and_then(|()| file.sync_all()),
            "truncate_wal",
            &path,
        )?;
        self.sync_count = self.sync_count.saturating_add(1);
        Ok(())
    }
}

/// Closed storage backend uniting the deterministic memory double and atomic file journal.
#[derive(Clone, Debug)]
pub(crate) enum StorageBackend {
    Memory(MemoryJournal),
    File(Box<FileJournal>),
}

impl StorageBackend {
    pub(crate) fn read_snapshot(&self) -> Result<Option<Vec<u8>>, PersistError> {
        match self {
            Self::Memory(m) => Ok(m.snapshot_bytes.clone()),
            Self::File(f) => f.read_snapshot(),
        }
    }

    pub(crate) fn read_wal(&self) -> Result<Option<Vec<u8>>, PersistError> {
        match self {
            Self::Memory(m) => {
                if m.wal_bytes.is_empty() {
                    Ok(None)
                } else {
                    Ok(Some(m.wal_bytes.clone()))
                }
            }
            Self::File(f) => f.read_wal(),
        }
    }

    pub(crate) fn write_snapshot_and_reset_wal(
        &mut self,
        snapshot: Vec<u8>,
        wal_header: Vec<u8>,
    ) -> Result<(), PersistError> {
        match self {
            Self::Memory(m) => {
                m.take_injected_fault("write_snapshot")?;
                m.snapshot_bytes = Some(snapshot);
                m.sync_count = m.sync_count.saturating_add(1);
                if m.fail_wal_reset_after_snapshot {
                    m.fail_wal_reset_after_snapshot = false;
                    return Err(PersistError::Io {
                        op: "write_wal_reset".to_owned(),
                        path: "<memory>".to_owned(),
                        detail: "injected deterministic WAL reset failure after snapshot"
                            .to_owned(),
                    });
                }
                m.wal_bytes = wal_header;
                Ok(())
            }
            Self::File(f) => {
                f.write_atomic(SNAPSHOT_TMP, SNAPSHOT_FILE, &snapshot)?;
                f.write_atomic(WAL_TMP, WAL_FILE, &wal_header)?;
                Ok(())
            }
        }
    }

    pub(crate) fn write_wal_header(&mut self, wal_header: Vec<u8>) -> Result<(), PersistError> {
        match self {
            Self::Memory(m) => {
                m.take_injected_fault("write_wal_header")?;
                m.wal_bytes = wal_header;
                m.sync_count = m.sync_count.saturating_add(1);
                Ok(())
            }
            Self::File(f) => f.write_atomic(WAL_TMP, WAL_FILE, &wal_header),
        }
    }

    pub(crate) fn append_wal_frame(&mut self, frame: &[u8]) -> Result<(), PersistError> {
        match self {
            Self::Memory(m) => {
                m.take_injected_fault("append_wal")?;
                m.wal_bytes.extend_from_slice(frame);
                m.sync_count = m.sync_count.saturating_add(1);
                Ok(())
            }
            Self::File(f) => f.append_wal(frame),
        }
    }

    pub(crate) fn truncate_wal_to(&mut self, valid_len: usize) -> Result<(), PersistError> {
        match self {
            Self::Memory(m) => {
                m.wal_bytes.truncate(valid_len);
                m.sync_count = m.sync_count.saturating_add(1);
                Ok(())
            }
            Self::File(f) => f.truncate_wal(valid_len),
        }
    }

    pub(crate) fn cleanup_stale_temps(&self) -> Result<(), PersistError> {
        match self {
            Self::Memory(_) => Ok(()),
            Self::File(f) => f.cleanup_stale_temps(),
        }
    }

    pub(crate) const fn sync_count(&self) -> u64 {
        match self {
            Self::Memory(m) => m.sync_count,
            Self::File(f) => f.sync_count,
        }
    }
}

fn write_and_rename(tmp: &Path, dst: &Path, data: &[u8], dir: &Path) -> Result<(), PersistError> {
    let mut file = no_follow_create_tmp(tmp)?;
    map_io(
        file.write_all(data).and_then(|()| file.sync_all()),
        "write_tmp",
        tmp,
    )?;
    drop(file);
    map_io(fs::rename(tmp, dst), "atomic_rename", dst)?;
    if let Ok(dir_file) = File::open(dir) {
        let _ = dir_file.sync_all();
    }
    Ok(())
}

pub(super) fn map_io<T>(res: std::io::Result<T>, op: &str, path: &Path) -> Result<T, PersistError> {
    match res {
        Ok(v) => Ok(v),
        Err(e) => Err(io_err(op, path, &e)),
    }
}

pub(super) const fn rollback_append_op(rollback_ok: bool) -> &'static str {
    if rollback_ok {
        "append_wal"
    } else {
        "append_wal_rollback_failed"
    }
}

pub(super) fn io_err(op: &str, path: &Path, err: &std::io::Error) -> PersistError {
    PersistError::Io {
        op: op.to_owned(),
        path: path.display().to_string(),
        detail: err.to_string(),
    }
}
