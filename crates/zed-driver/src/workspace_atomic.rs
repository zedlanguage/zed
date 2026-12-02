//! Bounded-length sibling temporary files and two-phase atomic multi-file
//! publishing with rollback for `zedc edit` and workspace writes.

use std::collections::BTreeSet;
use std::fs::{self, File, OpenOptions, Permissions};
use std::io::{ErrorKind, Write as _};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::{DriverError, io_err};

static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempFileGuard {
    path: PathBuf,
    armed: bool,
}

impl TempFileGuard {
    const fn new(path: PathBuf) -> Self {
        Self { path, armed: true }
    }

    const fn disarm(&mut self) {
        self.armed = false;
    }
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        if self.armed {
            let _ = fs::remove_file(&self.path);
        }
    }
}

struct StagedWrite<'a> {
    dest: &'a Path,
    staged: TempFileGuard,
    backup: Option<TempFileGuard>,
}

fn temp_parent_dir(path: &Path) -> &Path {
    path.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
}

fn sync_dir(dir: &Path) {
    if let Ok(d) = File::open(dir) {
        let _ = d.sync_all();
    }
}

fn create_unique_dir_temp(
    path: &Path,
    prefix: &str,
    attempts: u32,
    next_seq: &AtomicU64,
) -> Result<(PathBuf, File), DriverError> {
    let dir = temp_parent_dir(path);
    let pid = std::process::id();
    for _ in 0..attempts {
        let seq = next_seq.fetch_add(1, Ordering::Relaxed);
        let tmp_path = dir.join(format!("{prefix}{pid}-{seq:016x}.tmp"));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
        {
            Ok(file) => return Ok((tmp_path, file)),
            Err(err) if err.kind() == ErrorKind::AlreadyExists => continue,
            Err(err) => return Err(io_err(err)),
        }
    }
    Err(DriverError::Io(format!(
        "could not allocate unique temp file beside `{}`",
        path.display()
    )))
}

#[cfg(test)]
pub(crate) fn create_unique_sibling_temp_with(
    path: &Path,
    attempts: u32,
    next_seq: &AtomicU64,
) -> Result<(PathBuf, File), DriverError> {
    create_unique_dir_temp(path, ".zedc-tmp-", attempts, next_seq)
}

fn write_temp_file(
    dest: &Path,
    prefix: &str,
    bytes: &[u8],
    perms: Option<Permissions>,
) -> Result<TempFileGuard, DriverError> {
    let (tmp_path, mut file) = create_unique_dir_temp(dest, prefix, 1024, &ATOMIC_TMP_SEQ)?;
    let guard = TempFileGuard::new(tmp_path);
    if let Some(p) = perms {
        file.set_permissions(p).map_err(io_err)?;
    }
    file.write_all(bytes).map_err(io_err)?;
    file.sync_all().map_err(io_err)?;
    drop(file);
    Ok(guard)
}

/// Atomically writes `bytes` to `path` via an exclusively created bounded-length
/// sibling temp file (`create_new(true)`), preserving existing permissions,
/// flushing via `sync_all`, replacing via `fs::rename`, and removing the temp
/// file on any failure.
pub fn atomic_write_file(path: &Path, bytes: &[u8]) -> Result<(), DriverError> {
    let existing_perms = fs::metadata(path).ok().map(|m| m.permissions());
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(io_err)?;
    }
    let mut staged = write_temp_file(path, ".zedc-tmp-", bytes, existing_perms)?;
    fs::rename(&staged.path, path).map_err(io_err)?;
    staged.disarm();
    sync_dir(temp_parent_dir(path));
    Ok(())
}

/// Atomically publishes every `(path, bytes)` entry in `files` by staging and
/// fsyncing all new contents and same-directory backups before publishing any
/// destination, rolling back all already-published files if any rename fails.
pub(crate) fn atomic_write_batch(files: &[(&Path, &[u8])]) -> Result<(), DriverError> {
    if files.len() == 1 {
        return atomic_write_file(files[0].0, files[0].1);
    }
    atomic_write_batch_with_rename(files, |src, dst| fs::rename(src, dst).map_err(io_err))
}

pub(crate) fn atomic_write_batch_with_rename<F>(
    files: &[(&Path, &[u8])],
    mut rename_fn: F,
) -> Result<(), DriverError>
where
    F: FnMut(&Path, &Path) -> Result<(), DriverError>,
{
    if files.is_empty() {
        return Ok(());
    }
    let mut staged = stage_batch(files)?;
    let mut published = Vec::with_capacity(staged.len());
    for (idx, item) in staged.iter_mut().enumerate() {
        match rename_fn(&item.staged.path, item.dest) {
            Ok(()) => {
                item.staged.disarm();
                published.push(idx);
            }
            Err(err) => {
                rollback_published(&mut staged, &published);
                sync_parent_dirs(&staged);
                return Err(err);
            }
        }
    }
    sync_parent_dirs(&staged);
    Ok(())
}

fn stage_batch<'a>(files: &[(&'a Path, &[u8])]) -> Result<Vec<StagedWrite<'a>>, DriverError> {
    let mut out = Vec::with_capacity(files.len());
    for &(dest, bytes) in files {
        if let Some(parent) = dest.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent).map_err(io_err)?;
        }
        let (backup, existing_perms) = match fs::metadata(dest) {
            Ok(meta) => {
                let perms = meta.permissions();
                let orig = fs::read(dest).map_err(io_err)?;
                let bak = write_temp_file(dest, ".zedc-bak-", &orig, Some(perms.clone()))?;
                (Some(bak), Some(perms))
            }
            Err(_) => (None, None),
        };
        let staged = write_temp_file(dest, ".zedc-tmp-", bytes, existing_perms)?;
        out.push(StagedWrite {
            dest,
            staged,
            backup,
        });
    }
    Ok(out)
}

fn rollback_published(staged: &mut [StagedWrite<'_>], published: &[usize]) {
    for &idx in published.iter().rev() {
        let item = &mut staged[idx];
        if let Some(bak) = item.backup.as_mut() {
            if fs::rename(&bak.path, item.dest).is_ok() {
                bak.disarm();
            }
        } else {
            let _ = fs::remove_file(item.dest);
        }
    }
}

fn sync_parent_dirs(staged: &[StagedWrite<'_>]) {
    let mut dirs = BTreeSet::new();
    for item in staged {
        dirs.insert(temp_parent_dir(item.dest).to_path_buf());
    }
    for dir in dirs {
        sync_dir(&dir);
    }
}

#[cfg(test)]
mod tests {
    use std::os::unix::fs::PermissionsExt as _;

    use super::*;
    use crate::oracle::TempDirGuard;

    #[test]
    fn batch_rolls_back_existing_and_new_files_on_injected_publish_failure() {
        let tmp = TempDirGuard::new("atomic_batch").unwrap();
        let existing = tmp.dir.join("existing.zed");
        let created = tmp.dir.join("created.zed");
        let third = tmp.dir.join("third.zed");
        fs::write(&existing, b"orig_a\n").unwrap();
        fs::set_permissions(&existing, Permissions::from_mode(0o640)).unwrap();
        fs::write(&third, b"orig_c\n").unwrap();

        // Empty batch is a clean no-op.
        atomic_write_batch(&[]).unwrap();

        let mut calls = 0usize;
        let err = atomic_write_batch_with_rename(
            &[
                (existing.as_path(), b"new_a\n"),
                (created.as_path(), b"new_b\n"),
                (third.as_path(), b"new_c\n"),
            ],
            |src, dst| {
                calls += 1;
                if calls == 3 {
                    return Err(DriverError::Io("injected publish failure".to_owned()));
                }
                fs::rename(src, dst).map_err(io_err)
            },
        );
        assert!(err.is_err());
        assert_eq!(fs::read_to_string(&existing).unwrap(), "orig_a\n");
        assert_eq!(
            fs::metadata(&existing).unwrap().permissions().mode() & 0o777,
            0o640
        );
        assert!(!created.exists());
        assert_eq!(fs::read_to_string(&third).unwrap(), "orig_c\n");

        let leftovers: Vec<_> = fs::read_dir(&tmp.dir)
            .unwrap()
            .filter_map(Result::ok)
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .filter(|n| n.contains(".zedc-tmp-") || n.contains(".zedc-bak-"))
            .collect();
        assert!(leftovers.is_empty(), "leftover temp files: {leftovers:?}");

        // Clean multi-file commit succeeds and leaves zero backup/temp files.
        atomic_write_batch(&[
            (existing.as_path(), b"final_a\n"),
            (third.as_path(), b"final_c\n"),
        ])
        .unwrap();
        assert_eq!(fs::read_to_string(&existing).unwrap(), "final_a\n");
        assert_eq!(fs::read_to_string(&third).unwrap(), "final_c\n");

        // Phase-1 staging error paths: unreadable existing file, read-only dir, and file-as-parent.
        fs::set_permissions(&existing, Permissions::from_mode(0o000)).unwrap();
        let unreadable = atomic_write_batch(&[(existing.as_path(), b"x"), (third.as_path(), b"y")]);
        fs::set_permissions(&existing, Permissions::from_mode(0o644)).unwrap();
        assert!(unreadable.is_err());

        let ro_dir = tmp.dir.join("ro_dir");
        fs::create_dir_all(&ro_dir).unwrap();
        let ro_a = ro_dir.join("a.zed");
        let ro_b = ro_dir.join("b.zed");
        fs::write(&ro_a, b"a").unwrap();
        fs::set_permissions(&ro_dir, Permissions::from_mode(0o555)).unwrap();
        let ro_res = atomic_write_batch(&[(ro_a.as_path(), b"a2"), (ro_b.as_path(), b"b2")]);
        let ro_new = atomic_write_batch(&[
            (ro_dir.join("n1.zed").as_path(), b"1"),
            (ro_dir.join("n2.zed").as_path(), b"2"),
        ]);
        fs::set_permissions(&ro_dir, Permissions::from_mode(0o755)).unwrap();
        assert!(ro_res.is_err());
        assert!(ro_new.is_err());

        let bad_parent = existing.join("child.zed");
        assert!(
            atomic_write_batch(&[(bad_parent.as_path(), b"1"), (third.as_path(), b"2")]).is_err()
        );
        sync_dir(&tmp.dir.join("missing_sync_dir"));
    }
}
