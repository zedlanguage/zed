//! Per-user `0700` directory provisioning, ownership/permission validation, and
//! `O_NOFOLLOW` lockfile creation without `unsafe` code.

#![forbid(unsafe_code)]

use std::ffi::OsStr;
use std::fs::{self, File, Metadata, OpenOptions};
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_hash::Hasher;

static EUID_PROBE_SEQ: AtomicU64 = AtomicU64::new(0);
#[cfg(test)]
static SIDECAR_STAGE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Returns the current process effective UID on Unix without `unsafe` FFI, or `None` elsewhere.
#[must_use]
pub(crate) fn current_euid() -> Option<u32> {
    current_euid_from_proc(Path::new("/proc/self"))
}

#[must_use]
pub(crate) fn current_euid_from_proc(proc_self: &Path) -> Option<u32> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        if let Ok(meta) = fs::metadata(proc_self) {
            return Some(meta.uid());
        }
        probe_euid_in_dir(&std::env::temp_dir())
    }
    #[cfg(not(unix))]
    {
        let _ = proc_self;
        None
    }
}

/// Probes the effective UID by creating an exclusive `0600` temp file inside `dir`.
#[cfg(unix)]
pub(crate) fn probe_euid_in_dir(dir: &Path) -> Option<u32> {
    probe_euid_in_dir_with(dir, 16, &EUID_PROBE_SEQ)
}

#[cfg(unix)]
pub(crate) fn probe_euid_in_dir_with(
    dir: &Path,
    attempts: u32,
    seq_counter: &AtomicU64,
) -> Option<u32> {
    use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _};
    let pid = std::process::id();
    for _ in 0..attempts {
        let seq = seq_counter.fetch_add(1, Ordering::Relaxed);
        let probe = dir.join(format!(".zed-euid-probe-{pid}-{seq:016x}.tmp"));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&probe)
        {
            Ok(file) => {
                let uid = file.metadata().ok().map(|m| m.uid());
                drop(file);
                let _ = fs::remove_file(&probe);
                return uid;
            }
            Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
            Err(_) => return None,
        }
    }
    None
}

/// Creates `dir` (with `0700` permissions on Unix) if absent and verifies it is a real
/// directory owned by the current effective UID with no group or world write bits.
pub(crate) fn ensure_private_dir(dir: &Path) -> io::Result<()> {
    ensure_private_dir_for_uid(dir, current_euid())
}

pub(crate) fn ensure_private_dir_for_uid(dir: &Path, expected_uid: Option<u32>) -> io::Result<()> {
    create_dir_0700_if_missing(dir)?;
    let meta = fs::symlink_metadata(dir)?;
    if meta.file_type().is_symlink() {
        return Err(io::Error::new(
            ErrorKind::PermissionDenied,
            format!("refusing symlinked private directory `{}`", dir.display()),
        ));
    }
    if !meta.is_dir() {
        return Err(io::Error::new(
            ErrorKind::AlreadyExists,
            format!(
                "private directory path `{}` is not a directory",
                dir.display()
            ),
        ));
    }
    verify_and_tighten_dir_unix(dir, &meta, expected_uid)
}

fn create_dir_0700_if_missing(dir: &Path) -> io::Result<()> {
    if fs::symlink_metadata(dir).is_ok() {
        return Ok(());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt as _;
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(dir)
    }
    #[cfg(not(unix))]
    {
        fs::create_dir_all(dir)
    }
}

#[cfg(unix)]
fn verify_and_tighten_dir_unix(
    dir: &Path,
    meta: &Metadata,
    expected_uid: Option<u32>,
) -> io::Result<()> {
    use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
    if let Some(uid) = expected_uid
        && meta.uid() != uid
    {
        return Err(io::Error::new(
            ErrorKind::PermissionDenied,
            format!(
                "private directory `{}` is owned by uid {}, expected {uid}",
                dir.display(),
                meta.uid()
            ),
        ));
    }
    let mode = meta.permissions().mode() & 0o777;
    if (mode & 0o022) != 0 {
        return Err(io::Error::new(
            ErrorKind::PermissionDenied,
            format!(
                "refusing group/world-writable directory `{}` (mode {:04o})",
                dir.display(),
                mode
            ),
        ));
    }
    if mode != 0o700 {
        fs::set_permissions(dir, fs::Permissions::from_mode(0o700))?;
    }
    Ok(())
}

#[cfg(not(unix))]
fn verify_and_tighten_dir_unix(
    _dir: &Path,
    _meta: &Metadata,
    _expected_uid: Option<u32>,
) -> io::Result<()> {
    Ok(())
}

/// Resolves and provisions a per-user `0700` directory from `XDG_RUNTIME_DIR`,
/// `XDG_CACHE_HOME`, `HOME/.cache`, or a UID-scoped temp directory fallback.
pub(crate) fn resolve_default_private_dir(
    runtime_name: Option<&str>,
    cache_subpath: &str,
    temp_prefix: &str,
) -> io::Result<PathBuf> {
    let xdg_rt = std::env::var_os("XDG_RUNTIME_DIR");
    let xdg_cache = std::env::var_os("XDG_CACHE_HOME");
    let home = std::env::var_os("HOME");
    resolve_default_private_dir_from(
        xdg_rt.as_deref(),
        xdg_cache.as_deref(),
        home.as_deref(),
        runtime_name,
        cache_subpath,
        temp_prefix,
        &std::env::temp_dir(),
    )
}

pub(crate) fn resolve_default_private_dir_from(
    xdg_runtime: Option<&OsStr>,
    xdg_cache: Option<&OsStr>,
    home: Option<&OsStr>,
    runtime_name: Option<&str>,
    cache_subpath: &str,
    temp_prefix: &str,
    temp_base: &Path,
) -> io::Result<PathBuf> {
    if let Some(rt_sub) = runtime_name
        && let Some(base) = abs_nonempty_dir(xdg_runtime)
    {
        let cand = base.join(rt_sub);
        if ensure_private_dir(&cand).is_ok() {
            return Ok(cand);
        }
    }
    if let Some(base) = abs_nonempty_dir(xdg_cache) {
        let cand = base.join("zed").join(cache_subpath);
        if ensure_private_dir(&cand).is_ok() {
            return Ok(cand);
        }
    }
    if let Some(base) = abs_nonempty_dir(home) {
        let cand = base.join(".cache").join("zed").join(cache_subpath);
        if ensure_private_dir(&cand).is_ok() {
            return Ok(cand);
        }
    }
    let uid_tag =
        current_euid().map_or_else(|| format!("pid-{}", std::process::id()), |u| u.to_string());
    let fallback = temp_base.join(format!("{temp_prefix}-{uid_tag}"));
    ensure_private_dir(&fallback)?;
    Ok(fallback)
}

fn abs_nonempty_dir(raw: Option<&OsStr>) -> Option<PathBuf> {
    let v = raw.filter(|s| !s.is_empty())?;
    let p = PathBuf::from(v);
    p.is_absolute().then_some(p)
}

/// Verifies `path` is a non-symlink regular file owned by `expected_uid`, not
/// group/world-writable, and (when `require_exec` is set on Unix) executable.
pub(crate) fn verify_private_regular_file(path: &Path, require_exec: bool) -> io::Result<()> {
    verify_private_regular_file_for_uid(path, require_exec, current_euid())
}

pub(crate) fn verify_private_regular_file_for_uid(
    path: &Path,
    require_exec: bool,
    expected_uid: Option<u32>,
) -> io::Result<()> {
    let meta = fs::symlink_metadata(path)?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(io::Error::new(
            ErrorKind::PermissionDenied,
            format!(
                "refusing non-regular or symlinked file `{}`",
                path.display()
            ),
        ));
    }
    verify_file_meta_unix(path, &meta, require_exec, expected_uid)
}

#[cfg(unix)]
fn verify_file_meta_unix(
    path: &Path,
    meta: &Metadata,
    require_exec: bool,
    expected_uid: Option<u32>,
) -> io::Result<()> {
    use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
    if let Some(uid) = expected_uid
        && meta.uid() != uid
    {
        return Err(io::Error::new(
            ErrorKind::PermissionDenied,
            format!(
                "file `{}` is owned by uid {}, expected {uid}",
                path.display(),
                meta.uid()
            ),
        ));
    }
    let mode = meta.permissions().mode();
    if (mode & 0o022) != 0 {
        return Err(io::Error::new(
            ErrorKind::PermissionDenied,
            format!(
                "refusing group/world-writable file `{}` (mode {:04o})",
                path.display(),
                mode & 0o777
            ),
        ));
    }
    if require_exec && (mode & 0o111) == 0 {
        return Err(io::Error::new(
            ErrorKind::PermissionDenied,
            format!("file `{}` is not executable", path.display()),
        ));
    }
    Ok(())
}

#[cfg(not(unix))]
fn verify_file_meta_unix(
    _path: &Path,
    _meta: &Metadata,
    _require_exec: bool,
    _expected_uid: Option<u32>,
) -> io::Result<()> {
    Ok(())
}

/// Opens or creates an advisory lockfile with `0600` permissions and `O_NOFOLLOW`,
/// rejecting symlinks, non-files, foreign owners, and group/world-writable files.
pub(crate) fn open_lock_file_nofollow(lock_path: &Path) -> io::Result<File> {
    let euid = current_euid();
    if fs::symlink_metadata(lock_path).is_ok() {
        verify_private_regular_file_for_uid(lock_path, false, euid)?;
    }
    let mut opts = OpenOptions::new();
    opts.create(true).truncate(false).read(true).write(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        opts.mode(0o600);
        let nofollow = unix_o_nofollow();
        if nofollow != 0 {
            opts.custom_flags(nofollow);
        }
    }
    let file = opts.open(lock_path)?;
    let meta = file.metadata()?;
    verify_file_meta_unix(lock_path, &meta, false, euid)?;
    Ok(file)
}

#[cfg(unix)]
pub(crate) const fn unix_o_nofollow() -> i32 {
    #[cfg(all(
        target_os = "linux",
        any(
            target_arch = "x86_64",
            target_arch = "x86",
            target_arch = "riscv64",
            target_arch = "s390x"
        )
    ))]
    {
        0o400_000
    }
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "arm")))]
    {
        0o100_000
    }
    #[cfg(any(
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd"
    ))]
    {
        0x0100
    }
    #[cfg(not(any(
        all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "riscv64",
                target_arch = "s390x",
                target_arch = "aarch64",
                target_arch = "arm"
            )
        ),
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd"
    )))]
    {
        0
    }
}

/// Integrity and permission state of a cached compiler binary + `.blake3` sidecar.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum CachedBinaryState {
    Absent,
    Verified,
    Invalid(String),
}

/// Returns `<bin_path>.blake3` without stripping existing dots in `bin_path`.
#[must_use]
pub(crate) fn binary_sidecar_path(bin_path: &Path) -> PathBuf {
    let mut os = bin_path.as_os_str().to_os_string();
    os.push(".blake3");
    PathBuf::from(os)
}

/// Computes the domain-separated 64-hex BLAKE3 digest for a cached compiler binary.
#[must_use]
pub(crate) fn compute_binary_blake3_hex(bytes: &[u8]) -> String {
    let mut hasher = Hasher::with_domain("zed.pure_zed_be.cached_bin.v1");
    hasher.write_bytes(bytes);
    hasher.finish().to_hex()
}

/// Verifies that `bin_path` (if present) is a `0700`-compatible owner-only executable
/// regular file accompanied by a valid owner-only `.blake3` digest sidecar.
#[must_use]
pub(crate) fn check_cached_binary_state(bin_path: &Path) -> CachedBinaryState {
    match fs::symlink_metadata(bin_path) {
        Err(e) if e.kind() == ErrorKind::NotFound => return CachedBinaryState::Absent,
        Err(e) => return CachedBinaryState::Invalid(e.to_string()),
        Ok(_) => {}
    }
    if let Err(e) = verify_private_regular_file(bin_path, true) {
        return CachedBinaryState::Invalid(e.to_string());
    }
    let sidecar = binary_sidecar_path(bin_path);
    if let Err(e) = verify_private_regular_file(&sidecar, false) {
        return CachedBinaryState::Invalid(format!(
            "missing or unsafe BLAKE3 sidecar `{}`: {e}",
            sidecar.display()
        ));
    }
    let Ok(raw_digest) = fs::read_to_string(&sidecar) else {
        return CachedBinaryState::Invalid("unreadable BLAKE3 sidecar".to_owned());
    };
    let expected = raw_digest.trim();
    let Ok(bytes) = fs::read(bin_path) else {
        return CachedBinaryState::Invalid("unreadable cached binary".to_owned());
    };
    if expected.len() != 64 || compute_binary_blake3_hex(&bytes) != expected {
        return CachedBinaryState::Invalid(format!(
            "BLAKE3 digest mismatch for cached binary `{}`",
            bin_path.display()
        ));
    }
    CachedBinaryState::Verified
}

/// Hardens permissions on `staged_exe`, writes its `.blake3` sidecar, and atomically
/// publishes sidecar then binary to `final_bin`.
pub(crate) fn install_verified_cached_binary_io(
    staged_exe: &Path,
    final_bin: &Path,
) -> io::Result<()> {
    let bytes = fs::read(staged_exe)?;
    let digest = compute_binary_blake3_hex(&bytes);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(staged_exe, fs::Permissions::from_mode(0o700))?;
    }
    let staged_sidecar = binary_sidecar_path(staged_exe);
    fs::write(&staged_sidecar, format!("{digest}\n"))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&staged_sidecar, fs::Permissions::from_mode(0o600))?;
    }
    let final_sidecar = binary_sidecar_path(final_bin);
    fs::rename(&staged_sidecar, &final_sidecar)?;
    if let Err(err) = fs::rename(staged_exe, final_bin) {
        let _ = fs::remove_file(&final_sidecar);
        return Err(err);
    }
    Ok(())
}

/// Copies `src_exe` into `final_bin` with `0700` permissions and a verified `.blake3` sidecar.
#[cfg(test)]
pub(crate) fn seed_verified_cached_binary_io(src_exe: &Path, final_bin: &Path) -> io::Result<()> {
    let parent = final_bin
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    ensure_private_dir(parent)?;
    let seq = SIDECAR_STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let staged = parent.join(format!(".zed-seed-{}-{seq:016x}.tmp", std::process::id()));
    fs::copy(src_exe, &staged)?;
    let res = install_verified_cached_binary_io(&staged, final_bin);
    if res.is_err() {
        let _ = fs::remove_file(&staged);
    }
    res
}

#[cfg(test)]
#[path = "private_dir_tests.rs"]
mod tests;
