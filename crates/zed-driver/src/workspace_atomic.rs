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
    let existing_perms = match fs::metadata(path) {
        Ok(meta) => Some(meta.permissions()),
        Err(err) if err.kind() == ErrorKind::NotFound => None,
        Err(err) => return Err(io_err(err)),
    };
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
    rename_fn: F,
) -> Result<(), DriverError>
where
    F: FnMut(&Path, &Path) -> Result<(), DriverError>,
{
    atomic_write_batch_with_renames(files, rename_fn, |src, dst| {
        fs::rename(src, dst).map_err(io_err)
    })
}

fn atomic_write_batch_with_renames<F, R>(
    files: &[(&Path, &[u8])],
    mut publish_rename: F,
    mut rollback_rename: R,
) -> Result<(), DriverError>
where
    F: FnMut(&Path, &Path) -> Result<(), DriverError>,
    R: FnMut(&Path, &Path) -> Result<(), DriverError>,
{
    if files.is_empty() {
        return Ok(());
    }
    let mut staged = stage_batch(files)?;
    let mut published = Vec::with_capacity(staged.len());
    for (idx, item) in staged.iter_mut().enumerate() {
        match publish_rename(&item.staged.path, item.dest) {
            Ok(()) => {
                item.staged.disarm();
                published.push(idx);
            }
            Err(err) => {
                let rb_failures = rollback_published(&mut staged, &published, &mut rollback_rename);
                sync_parent_dirs(&staged);
                return Err(combine_rollback_error(err, &rb_failures));
            }
        }
    }
    sync_parent_dirs(&staged);
    Ok(())
}

fn stage_batch<'a>(files: &[(&'a Path, &[u8])]) -> Result<Vec<StagedWrite<'a>>, DriverError> {
    stage_batch_with_meta(files, |p| fs::metadata(p))
}

fn stage_batch_with_meta<'a, M>(
    files: &[(&'a Path, &[u8])],
    mut meta_fn: M,
) -> Result<Vec<StagedWrite<'a>>, DriverError>
where
    M: FnMut(&Path) -> std::io::Result<fs::Metadata>,
{
    let mut out = Vec::with_capacity(files.len());
    for &(dest, bytes) in files {
        if let Some(parent) = dest.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent).map_err(io_err)?;
        }
        let (backup, existing_perms) = match meta_fn(dest) {
            Ok(meta) => {
                let perms = meta.permissions();
                let orig = fs::read(dest).map_err(io_err)?;
                let bak = write_temp_file(dest, ".zedc-bak-", &orig, Some(perms.clone()))?;
                (Some(bak), Some(perms))
            }
            Err(err) if err.kind() == ErrorKind::NotFound => (None, None),
            Err(err) => return Err(io_err(err)),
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

fn rollback_published<R>(
    staged: &mut [StagedWrite<'_>],
    published: &[usize],
    rollback_rename: &mut R,
) -> Vec<String>
where
    R: FnMut(&Path, &Path) -> Result<(), DriverError>,
{
    let mut failures = Vec::new();
    for &idx in published.iter().rev() {
        let item = &mut staged[idx];
        if let Some(bak) = item.backup.as_mut() {
            match rollback_rename(&bak.path, item.dest) {
                Ok(()) => bak.disarm(),
                Err(rb_err) => {
                    // Preserve the backup file on disk instead of deleting it on drop.
                    bak.disarm();
                    failures.push(format!(
                        "rollback failed for `{}` ({rb_err}); backup preserved at `{}`",
                        item.dest.display(),
                        bak.path.display()
                    ));
                }
            }
        } else if let Err(err) = fs::remove_file(item.dest)
            && err.kind() != ErrorKind::NotFound
        {
            failures.push(format!(
                "rollback failed to remove new file `{}`: {err}",
                item.dest.display()
            ));
        }
    }
    failures
}

fn combine_rollback_error(publish_err: DriverError, rb_failures: &[String]) -> DriverError {
    if rb_failures.is_empty() {
        return publish_err;
    }
    DriverError::Io(format!("{publish_err}; {}", rb_failures.join("; ")))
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
    fn reports_failed_removal_of_new_file_during_rollback() {
        let tmp = TempDirGuard::new("rollback_unlink").unwrap();
        let parent = tmp.dir.join("first");
        fs::create_dir(&parent).unwrap();
        let created = parent.join("new.zed");
        let second = tmp.dir.join("second.zed");
        let result = atomic_write_batch_with_rename(
            &[
                (created.as_path(), b"published"),
                (second.as_path(), b"unused"),
            ],
            |src, dst| {
                if dst == second {
                    fs::set_permissions(&parent, Permissions::from_mode(0o555)).map_err(io_err)?;
                    return Err(DriverError::Io("injected publish failure".to_owned()));
                }
                fs::rename(src, dst).map_err(io_err)
            },
        );
        fs::set_permissions(&parent, Permissions::from_mode(0o755)).unwrap();
        assert_eq!(fs::read(&created).unwrap(), b"published");
        let msg = result.unwrap_err().to_string();
        assert!(msg.contains("injected publish failure"), "{msg}");
        assert!(msg.contains("rollback failed to remove new file"), "{msg}");
        assert!(msg.contains(&created.display().to_string()), "{msg}");
    }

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

        // Non-NotFound `metadata` error in a WRITABLE directory must propagate the
        // exact metadata failure before staging any temp file, and `atomic_write_file`
        // must likewise propagate non-NotFound metadata errors.
        let meta_target = tmp.dir.join("meta_target.zed");
        fs::write(&meta_target, b"keep_meta\n").unwrap();
        let inj_err = stage_batch_with_meta(&[(meta_target.as_path(), b"overwrite")], |_| {
            Err(std::io::Error::new(
                ErrorKind::PermissionDenied,
                "injected metadata EACCES",
            ))
        })
        .err()
        .expect("injected metadata error must propagate")
        .to_string();
        assert!(inj_err.contains("injected metadata EACCES"), "{inj_err}");
        assert_eq!(fs::read_to_string(&meta_target).unwrap(), "keep_meta\n");

        let no_exec_dir = tmp.dir.join("no_exec");
        fs::create_dir_all(&no_exec_dir).unwrap();
        let hidden = no_exec_dir.join("secret.zed");
        fs::write(&hidden, b"keep_me\n").unwrap();
        fs::set_permissions(&no_exec_dir, Permissions::from_mode(0o000)).unwrap();
        let single_meta_err = atomic_write_file(&hidden, b"overwrite");
        let meta_err =
            atomic_write_batch(&[(hidden.as_path(), b"overwrite"), (third.as_path(), b"y")]);
        fs::set_permissions(&no_exec_dir, Permissions::from_mode(0o755)).unwrap();
        assert!(single_meta_err.is_err());
        assert!(meta_err.is_err());
        assert_eq!(fs::read_to_string(&hidden).unwrap(), "keep_me\n");

        // Double-failure (publish failure + rollback restore failure): backup MUST remain
        // intact on disk and error MUST report the preserved backup path.
        let mut pub_calls = 0usize;
        let double_err = atomic_write_batch_with_renames(
            &[
                (existing.as_path(), b"broken_a\n"),
                (third.as_path(), b"broken_c\n"),
            ],
            |src, dst| {
                pub_calls += 1;
                if pub_calls == 2 {
                    return Err(DriverError::Io("injected publish failure 2".to_owned()));
                }
                fs::rename(src, dst).map_err(io_err)
            },
            |_bak, _dst| Err(DriverError::Io("injected rollback failure".to_owned())),
        )
        .unwrap_err();
        let msg = double_err.to_string();
        assert!(msg.contains("injected publish failure 2"), "msg={msg}");
        assert!(msg.contains("rollback failed"), "msg={msg}");
        assert!(msg.contains(".zedc-bak-"), "msg={msg}");
        let preserved_baks: Vec<PathBuf> = fs::read_dir(&tmp.dir)
            .unwrap()
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| {
                p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.contains(".zedc-bak-"))
            })
            .collect();
        assert_eq!(preserved_baks.len(), 1, "baks={preserved_baks:?}");
        assert_eq!(fs::read_to_string(&preserved_baks[0]).unwrap(), "final_a\n");
        fs::remove_file(&preserved_baks[0]).unwrap();
    }
}
