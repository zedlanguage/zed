//! Filesystem package-root discovery, unit path mapping, and manifest loading
//! helpers backing [`crate::workspace_loader`].

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Write as _};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_diag::DiagBag;
use zed_hash::{Domain, Hasher};
use zed_resolve::{PackageManifest, is_valid_zed_name, parse_manifest};
use zed_span::{FileId, SourceMap};

use crate::workspace_diags::manifest_error_to_doc;
use crate::{DriverError, io_err};

static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Advisory exclusive file lock guard backed by a canonical-path-keyed lockfile
/// in `std::env::temp_dir()`, ensuring concurrent writers contend on a single
/// stable inode across atomic `rename()` replacements without polluting user
/// package directories.
pub(crate) struct FileLockGuard {
    _file: File,
}

/// Acquires an exclusive blocking advisory lock for `path`.
pub(crate) fn acquire_path_lock(path: &Path) -> Result<FileLockGuard, DriverError> {
    let key = canonical_lock_key(path);
    let mut hasher = Hasher::new(Domain::Source);
    hasher.write_str("zedc_path_lock_v1");
    hasher.write_str(&key);
    let hex = hasher.finish().to_hex();
    let lock_path = std::env::temp_dir().join(format!("zedc-lock-{}.lock", &hex[..32]));
    let file = OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(&lock_path)
        .map_err(io_err)?;
    file.lock().map_err(io_err)?;
    Ok(FileLockGuard { _file: file })
}

/// Acquires exclusive advisory locks for `paths` in canonical sorted order to
/// prevent lock-ordering deadlocks across multi-file edits.
pub(crate) fn acquire_sorted_path_locks(
    paths: &[PathBuf],
) -> Result<Vec<FileLockGuard>, DriverError> {
    let mut keyed: Vec<(String, &Path)> = paths
        .iter()
        .map(|p| (canonical_lock_key(p), p.as_path()))
        .collect();
    keyed.sort_by(|a, b| a.0.cmp(&b.0));
    keyed.dedup_by(|a, b| a.0 == b.0);
    let mut guards = Vec::with_capacity(keyed.len());
    for (_, p) in keyed {
        guards.push(acquire_path_lock(p)?);
    }
    Ok(guards)
}

fn canonical_lock_key(path: &Path) -> String {
    if let Ok(c) = fs::canonicalize(path) {
        return c.to_string_lossy().into_owned();
    }
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty())
        && let Ok(cparent) = fs::canonicalize(parent)
        && let Some(name) = path.file_name()
    {
        return cparent.join(name).to_string_lossy().into_owned();
    }
    if path.is_absolute() {
        return path.to_string_lossy().into_owned();
    }
    let full = match std::env::current_dir() {
        Ok(cwd) => cwd.join(path),
        Err(_) => path.to_path_buf(),
    };
    full.to_string_lossy().into_owned()
}

struct TempFileGuard {
    path: Option<PathBuf>,
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        if let Some(p) = self.path.take() {
            let _ = fs::remove_file(p);
        }
    }
}

/// Atomically writes `bytes` to `path` via an exclusively created sibling temp
/// file (`create_new(true)`), preserving existing file permissions, flushing
/// via `sync_all`, replacing via `fs::rename`, and removing the temp file on
/// any failure.
pub fn atomic_write_file(path: &Path, bytes: &[u8]) -> Result<(), DriverError> {
    let existing_perms = fs::metadata(path).ok().map(|m| m.permissions());
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(io_err)?;
    }
    let (tmp_path, mut file) = create_unique_sibling_temp(path)?;
    let mut guard = TempFileGuard {
        path: Some(tmp_path.clone()),
    };
    if let Some(perms) = existing_perms {
        file.set_permissions(perms).map_err(io_err)?;
    }
    file.write_all(bytes).map_err(io_err)?;
    file.sync_all().map_err(io_err)?;
    drop(file);
    fs::rename(&tmp_path, path).map_err(io_err)?;
    guard.path = None;
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty())
        && let Ok(dir) = File::open(parent)
    {
        let _ = dir.sync_all();
    }
    Ok(())
}

fn create_unique_sibling_temp(path: &Path) -> Result<(PathBuf, File), DriverError> {
    create_unique_sibling_temp_with(path, 1024, &ATOMIC_TMP_SEQ)
}

pub(crate) fn create_unique_sibling_temp_with(
    path: &Path,
    attempts: u32,
    next_seq: &AtomicU64,
) -> Result<(PathBuf, File), DriverError> {
    let pid = std::process::id();
    for _ in 0..attempts {
        let seq = next_seq.fetch_add(1, Ordering::Relaxed);
        let mut tmp = path.as_os_str().to_os_string();
        tmp.push(format!(".zedc-tmp-{pid}-{seq}.tmp"));
        let tmp_path = PathBuf::from(tmp);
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

/// Walks upward from `start` to locate the nearest directory containing `zed.manifest`.
#[must_use]
pub fn discover_package_root(start: &Path) -> Option<PathBuf> {
    let mut cur = if start.is_dir() {
        start.to_path_buf()
    } else {
        start.parent()?.to_path_buf()
    };
    loop {
        if cur.join("zed.manifest").is_file() {
            return Some(cur);
        }
        if !cur.pop() {
            return None;
        }
    }
}

/// Maps a `.zed` file path under `root` to its validated dotted unit path segments.
pub fn unit_path_from_file(root: &Path, file: &Path) -> Result<Vec<String>, String> {
    let rel = file.strip_prefix(root).map_err(|_| {
        format!(
            "`{}` is outside package root `{}`",
            file.display(),
            root.display()
        )
    })?;
    let mut segs = Vec::new();
    let comps: Vec<_> = rel.components().collect();
    if comps.is_empty() {
        return Err(format!("empty unit path for `{}`", file.display()));
    }
    for (idx, comp) in comps.iter().enumerate() {
        let part = comp.as_os_str().to_string_lossy();
        let name = if idx + 1 == comps.len() {
            part.strip_suffix(".zed").unwrap_or(&part)
        } else {
            &part
        };
        if !is_valid_zed_name(name) {
            return Err(format!(
                "invalid unit path segment `{name}` in `{}`",
                file.display()
            ));
        }
        segs.push(name.to_owned());
    }
    Ok(segs)
}

/// Computes the filesystem path `<root>/<seg0>/<seg1>.zed` for a dotted unit path.
#[must_use]
pub fn resolve_unit_file(root: &Path, segs: &[String]) -> PathBuf {
    let mut p = root.to_path_buf();
    for (idx, seg) in segs.iter().enumerate() {
        if idx + 1 == segs.len() {
            p.push(format!("{seg}.zed"));
        } else {
            p.push(seg);
        }
    }
    p
}

pub(crate) type LoadedManifest = (Option<PackageManifest>, Option<FileId>, Option<String>);

pub(crate) fn load_root_manifest(
    package_root: Option<&Path>,
    sources: &mut SourceMap,
    diagnostics: &mut DiagBag,
) -> Result<LoadedManifest, DriverError> {
    let Some(root) = package_root else {
        return Ok((None, None, None));
    };
    let manifest_path = root.join("zed.manifest");
    let text = fs::read_to_string(&manifest_path).map_err(io_err)?;
    let fid = sources
        .add_file_raw(manifest_path.display().to_string(), &text)
        .map_err(io_err)?;
    match parse_manifest(fid, &text) {
        Ok(m) => Ok((Some(m), Some(fid), Some(text))),
        Err(errs) => {
            for e in &errs {
                diagnostics.push(manifest_error_to_doc(e));
            }
            Ok((None, Some(fid), Some(text)))
        }
    }
}

pub(crate) fn record_dependency_package(
    root_pkg: Option<&Path>,
    unit_pkg_root: &Path,
    dep_roots: &mut BTreeMap<String, PathBuf>,
    dep_manifests: &mut BTreeMap<PathBuf, PackageManifest>,
    sources: &mut SourceMap,
    diagnostics: &mut DiagBag,
) -> Result<(), DriverError> {
    if let Some(root) = root_pkg
        && let Ok(rel_pkg) = unit_pkg_root.strip_prefix(root)
    {
        let dep_key = rel_pkg
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join(".");
        if !dep_key.is_empty() {
            dep_roots.insert(dep_key, unit_pkg_root.to_path_buf());
        }
    }
    if !dep_manifests.contains_key(unit_pkg_root) {
        let dep_mpath = unit_pkg_root.join("zed.manifest");
        let dsrc = fs::read_to_string(&dep_mpath).map_err(io_err)?;
        let dfid = sources
            .add_file_raw(dep_mpath.display().to_string(), &dsrc)
            .map_err(io_err)?;
        match parse_manifest(dfid, &dsrc) {
            Ok(dm) => {
                dep_manifests.insert(unit_pkg_root.to_path_buf(), dm);
            }
            Err(errs) => {
                for e in &errs {
                    diagnostics.push(manifest_error_to_doc(e));
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn compute_entry_unit_path(
    package_root: Option<&Path>,
    abs_entry: &Path,
) -> Vec<String> {
    if let Some(root) = package_root
        && let Ok(segs) = unit_path_from_file(root, abs_entry)
    {
        return segs;
    }
    let stem = abs_entry
        .file_stem()
        .map_or_else(|| "main".to_owned(), |s| s.to_string_lossy().into_owned());
    vec![stem]
}

pub(crate) fn discover_all_zed_units(root: &Path) -> Vec<String> {
    let mut found = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            let path = entry.path();
            if ft.is_dir() {
                stack.push(path);
            } else if ft.is_file()
                && path.extension().is_some_and(|e| e == "zed")
                && let Ok(segs) = unit_path_from_file(root, &path)
            {
                found.push(segs.join("."));
            }
        }
    }
    found.sort();
    found
}

pub(crate) fn find_ident_offset(slice: &str, ident: &str) -> Option<usize> {
    let mut offset = 0usize;
    let bytes = slice.as_bytes();
    while offset < bytes.len() {
        let rel = slice[offset..].find(ident)?;
        let pos = offset + rel;
        let before_ok = pos == 0 || !is_ident_byte(bytes[pos - 1]);
        let after_pos = pos + ident.len();
        let after_ok = after_pos >= bytes.len() || !is_ident_byte(bytes[after_pos]);
        if before_ok && after_ok {
            return Some(pos);
        }
        offset = pos + 1;
    }
    None
}

const fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

pub(crate) fn push_valid_edit(
    source: &str,
    start: usize,
    end: usize,
    replacement: String,
    edits: &mut Vec<(usize, usize, String)>,
) {
    if start <= end && end <= source.len() {
        edits.push((start, end, replacement));
    }
}

pub(crate) fn apply_non_overlapping_edits(
    source: &str,
    mut edits: Vec<(usize, usize, String)>,
) -> String {
    if edits.is_empty() {
        return source.to_owned();
    }
    edits.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)));
    let extra: usize = edits.iter().map(|(_, _, r)| r.len()).sum();
    let mut out = String::with_capacity(source.len().saturating_add(extra));
    let mut cursor = 0usize;
    for (s, e, rep) in edits {
        if s < cursor {
            continue;
        }
        out.push_str(&source[cursor..s]);
        out.push_str(&rep);
        cursor = e;
    }
    out.push_str(&source[cursor..]);
    out
}

pub(crate) fn source_has_imports(source: &str) -> bool {
    let mut interner = zed_intern::Interner::new();
    let parsed = zed_syntax::parse_module(FileId(0), source, &mut interner);
    !zed_resolve::extract_all_imports_from_ast(&parsed.arena, &parsed.top_decls).is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn covers_fs_ident_and_edit_helpers() {
        assert_eq!(find_ident_offset("foo_bar foo", "foo"), Some(8));
        assert_eq!(find_ident_offset("foobar", "foo"), None);
        assert_eq!(apply_non_overlapping_edits("abc", Vec::new()), "abc");
        let patched = apply_non_overlapping_edits(
            "abcdef",
            vec![
                (1, 2, "X".to_owned()),
                (1, 4, "LONG".to_owned()),
                (2, 3, "SKIP".to_owned()),
            ],
        );
        assert_eq!(patched, "aLONGef");
        assert_eq!(
            compute_entry_unit_path(None, Path::new("/")),
            vec!["main".to_owned()]
        );
        assert!(discover_package_root(Path::new("/")).is_none());
        assert!(discover_all_zed_units(Path::new("/nonexistent_zed_dir_xyz")).is_empty());
    }
}
