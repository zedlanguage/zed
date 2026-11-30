//! Standalone native ELF executable linking via LLVM LLD (`R1-08b` `lld-link`).
//!
//! Links an emitted [`AotObject`] `.o` against the minimal [`crate::rt_archive`]
//! `libzed_aot_rt.a` static archive with `--gc-sections` and optional `--strip-all`,
//! producing `< 1 MB` standalone native binaries containing zero compiler crates.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_OBJ_SEQ: AtomicU64 = AtomicU64::new(0);

use crate::obj_emit::AotObject;
use crate::rt_archive::{RuntimeArchiveConfig, ensure_runtime_archive};
use crate::{CodegenError, LinkerKind, io_err, link_err};

/// Configuration for [`link_executable`].
#[derive(Clone, Debug)]
pub struct LinkConfig {
    /// Destination path for the linked standalone native ELF executable.
    pub output_path: PathBuf,
    /// Strips symbol and debug sections (`-Wl,--strip-all`) for minimal `< 1 MB` binaries.
    /// Set `false` to preserve DWARF5 sections for `gimli`/`readelf` inspection.
    pub strip: bool,
    /// Linker driver strategy (`Lld` preferred when `ld.lld` is on `PATH`).
    pub linker: LinkerKind,
    /// Runtime static archive build/cache settings.
    pub archive: RuntimeArchiveConfig,
}

impl LinkConfig {
    /// Creates a default stripped LLD link configuration targeting `output_path`.
    #[must_use]
    pub fn new(output_path: impl Into<PathBuf>) -> Self {
        Self {
            output_path: output_path.into(),
            strip: true,
            linker: LinkerKind::detect(),
            archive: RuntimeArchiveConfig::default(),
        }
    }
}

/// Metadata for a linked standalone native ELF executable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkedBinary {
    /// Path to the emitted executable file on disk.
    pub path: PathBuf,
    /// Total executable size in bytes.
    pub size_bytes: u64,
    /// Linker backend used to produce the executable.
    pub linker_used: LinkerKind,
    /// Whether `--strip-all` was applied during linking.
    pub stripped: bool,
    /// Whether `libzed_aot_rt.a` was reused from cache.
    pub archive_cache_hit: bool,
}

struct TempObjGuard(PathBuf);

impl Drop for TempObjGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

pub(crate) fn ensure_parent_dir(path: &Path) -> Result<(), CodegenError> {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(io_err)?;
    }
    Ok(())
}

/// Links `obj` against the minimal standalone runtime archive into an executable
/// at `config.output_path`.
pub fn link_executable(obj: &AotObject, config: &LinkConfig) -> Result<LinkedBinary, CodegenError> {
    let archive = ensure_runtime_archive(&config.archive)?;
    ensure_parent_dir(&config.output_path)?;

    let tmp_obj = TempObjGuard(temp_object_path(&config.output_path));
    fs::write(&tmp_obj.0, &obj.bytes).map_err(io_err)?;

    let mut cmd = Command::new("cc");
    if config.linker == LinkerKind::Lld {
        cmd.arg("-fuse-ld=lld");
    }
    cmd.args(["-Wl,--gc-sections", "-Wl,--as-needed"]);
    if config.strip {
        cmd.arg("-Wl,--strip-all");
    }
    cmd.arg(&tmp_obj.0)
        .arg(&archive.archive_path)
        .args(["-lpthread", "-ldl", "-lm", "-o"])
        .arg(&config.output_path);

    let out = cmd.output().map_err(link_err)?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(link_err(format!(
            "native link failed ({}):\n{stderr}",
            out.status
        )));
    }

    let size_bytes = fs::metadata(&config.output_path).map_err(io_err)?.len();
    Ok(LinkedBinary {
        path: config.output_path.clone(),
        size_bytes,
        linker_used: config.linker,
        stripped: config.strip,
        archive_cache_hit: archive.cached_hit,
    })
}

fn temp_object_path(output: &Path) -> PathBuf {
    let seq = TMP_OBJ_SEQ.fetch_add(1, Ordering::Relaxed);
    let mut p = output.to_path_buf().into_os_string();
    p.push(format!(".{}.{seq}.o", std::process::id()));
    PathBuf::from(p)
}
