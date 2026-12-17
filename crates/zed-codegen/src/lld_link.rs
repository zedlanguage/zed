//! Standalone native ELF executable linking via LLVM LLD (`R1-08b` `lld-link`).
//!
//! Links an emitted [`AotObject`] `.o` against the minimal [`crate::rt_archive`]
//! `libzed_aot_rt.a` static archive with `--gc-sections` and optional `--strip-all`,
//! producing `< 1 MB` standalone native binaries containing zero compiler crates.

use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

pub(crate) static TMP_OBJ_SEQ: AtomicU64 = AtomicU64::new(0);

use crate::obj_emit::AotObject;
use crate::rt_archive::{RuntimeArchiveCache, RuntimeArchiveConfig, ensure_runtime_archive};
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

pub(crate) struct TempObjGuard(pub(crate) PathBuf);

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
    link_with_archive(obj, config, &archive, &[])
}

/// Links `obj` using an explicit caller-owned [`RuntimeArchiveCache`] to avoid
/// repeated source hashing and `rustc --version` probes across multiple links.
pub fn link_executable_with_cache(
    obj: &AotObject,
    config: &LinkConfig,
    cache: &mut RuntimeArchiveCache,
) -> Result<LinkedBinary, CodegenError> {
    let archive = cache.ensure(&config.archive)?;
    link_with_archive(obj, config, &archive, &[])
}

/// Links `obj` together with explicit native `.a`/`.so` libraries under the
/// Sealed Object Boundary policy (zero host `-rpath`/`DT_RUNPATH` leaks).
pub fn link_executable_with_native_libs(
    obj: &AotObject,
    config: &LinkConfig,
    native_libs: &[PathBuf],
) -> Result<LinkedBinary, CodegenError> {
    link_executable_with_native_libs_policy(
        obj,
        config,
        native_libs,
        &crate::ffi_call::CtorAuditPolicy::strict(),
    )
}

/// Links `obj` together with explicit native `.a`/`.so` libraries under the
/// Sealed Object Boundary policy and binary-level static constructor/destructor
/// ban configured by `ctor_policy`.
pub fn link_executable_with_native_libs_policy(
    obj: &AotObject,
    config: &LinkConfig,
    native_libs: &[PathBuf],
    ctor_policy: &crate::ffi_call::CtorAuditPolicy,
) -> Result<LinkedBinary, CodegenError> {
    for lib in native_libs {
        let raw = lib.to_string_lossy();
        if raw.is_empty() || raw.bytes().any(|b| b < 0x20 || b == 0x7f) {
            return Err(link_err(format!("invalid native library path `{raw}`")));
        }
        crate::ffi_call::audit_ffi_library_path(lib, ctor_policy)
            .map_err(|e| link_err(e.to_string()))?;
    }
    let archive = ensure_runtime_archive(&config.archive)?;
    link_with_archive(obj, config, &archive, native_libs)
}

#[cfg(test)]
pub(crate) fn build_link_args(
    config: &LinkConfig,
    tmp_obj: &Path,
    archive_path: &Path,
) -> Vec<OsString> {
    build_link_args_with_libs(config, tmp_obj, archive_path, &[])
}

fn build_link_args_with_libs(
    config: &LinkConfig,
    tmp_obj: &Path,
    archive_path: &Path,
    native_libs: &[PathBuf],
) -> Vec<OsString> {
    let mut args: Vec<OsString> = Vec::with_capacity(12 + native_libs.len());
    if config.linker == LinkerKind::Lld {
        args.push(OsString::from("-fuse-ld=lld"));
        args.push(OsString::from("-Wl,--icf=safe"));
    }
    args.push(OsString::from("-Wl,--gc-sections"));
    args.push(OsString::from("-Wl,--as-needed"));
    if config.strip {
        args.push(OsString::from("-Wl,--strip-all"));
        args.push(OsString::from("-Wl,--build-id=none"));
        args.push(OsString::from("-Wl,--no-eh-frame-hdr"));
        args.push(OsString::from("-Wl,-z,noseparate-code"));
    }
    args.push(safe_cc_path(tmp_obj).into_os_string());
    args.push(safe_cc_path(archive_path).into_os_string());
    for lib in native_libs {
        args.push(safe_cc_path(lib).into_os_string());
    }
    for flag in ["-lpthread", "-ldl", "-lm", "-o"] {
        args.push(OsString::from(flag));
    }
    args.push(safe_cc_path(&config.output_path).into_os_string());
    args
}

fn link_with_archive(
    obj: &AotObject,
    config: &LinkConfig,
    archive: &crate::rt_archive::RuntimeArchive,
    native_libs: &[PathBuf],
) -> Result<LinkedBinary, CodegenError> {
    ensure_parent_dir(&config.output_path)?;
    let tmp_obj = create_temp_object(&config.output_path, &obj.bytes)?;

    let mut cmd = Command::new("cc");
    cmd.args(build_link_args_with_libs(
        config,
        &tmp_obj.0,
        &archive.archive_path,
        native_libs,
    ));

    let out = cmd.output().map_err(link_err)?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(link_err(format!(
            "native link failed ({}):\n{stderr}",
            out.status
        )));
    }

    let size_bytes = fs::metadata(&config.output_path).map_err(io_err)?.len();
    verify_and_keep_linked_elf(LinkedBinary {
        path: config.output_path.clone(),
        size_bytes,
        linker_used: config.linker,
        stripped: config.strip,
        archive_cache_hit: archive.cached_hit,
    })
}

fn verify_and_keep_linked_elf(linked: LinkedBinary) -> Result<LinkedBinary, CodegenError> {
    if let Err(err) = verify_linked_elf_no_rpaths(&linked.path) {
        let _ = fs::remove_file(&linked.path);
        return Err(err);
    }
    Ok(linked)
}

fn verify_linked_elf_no_rpaths(path: &Path) -> Result<(), CodegenError> {
    let elf_bytes = fs::read(path).map_err(io_err)?;
    let rpaths = crate::ffi_call::extract_elf_rpaths(&elf_bytes)
        .map_err(|e| link_err(format!("failed auditing linked ELF rpaths: {e}")))?;
    if !rpaths.is_empty() {
        return Err(link_err(format!(
            "linked executable leaked host DT_RPATH/DT_RUNPATH entries: {}",
            rpaths.join(", ")
        )));
    }
    Ok(())
}

pub(crate) fn safe_cc_path(path: &Path) -> PathBuf {
    let bytes = path.as_os_str().as_encoded_bytes();
    if path.is_relative() && (bytes.starts_with(b"-") || bytes.starts_with(b"@")) {
        Path::new(".").join(path)
    } else {
        path.to_path_buf()
    }
}

pub(crate) fn temp_parent_dir(output: &Path) -> &Path {
    match output.parent().filter(|p| !p.as_os_str().is_empty()) {
        Some(p) => p,
        None => Path::new("."),
    }
}

pub(crate) fn create_temp_object(
    output: &Path,
    bytes: &[u8],
) -> Result<TempObjGuard, CodegenError> {
    let parent = temp_parent_dir(output);
    let pid = std::process::id();
    for _ in 0..10_000 {
        let seq = TMP_OBJ_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!("zed_link_tmp_{pid}_{seq}.o"));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(mut file) => {
                let guard = TempObjGuard(candidate);
                file.write_all(bytes).map_err(io_err)?;
                return Ok(guard);
            }
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(err) => return Err(io_err(err)),
        }
    }
    Err(io_err(std::io::Error::new(
        std::io::ErrorKind::AlreadyExists,
        "exhausted temporary object filename attempts",
    )))
}

#[cfg(test)]
mod security_tests {
    use super::*;

    #[test]
    fn safe_cc_path_guards_leading_dash_and_response_file_at() {
        assert_eq!(
            safe_cc_path(Path::new("-evil.o")),
            PathBuf::from("./-evil.o")
        );
        assert_eq!(
            safe_cc_path(Path::new("@evil.rsp")),
            PathBuf::from("./@evil.rsp")
        );
        assert_eq!(safe_cc_path(Path::new("ok.o")), PathBuf::from("ok.o"));
        assert_eq!(
            safe_cc_path(Path::new("/abs/@ok.o")),
            PathBuf::from("/abs/@ok.o")
        );
    }

    #[test]
    fn verify_linked_elf_no_rpaths_rejects_malformed_file() {
        let dir = std::env::temp_dir().join(format!("zed_lld_sec_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let bad = dir.join("not_elf.bin");
        fs::write(&bad, b"not-an-elf").unwrap();
        assert!(verify_linked_elf_no_rpaths(&bad).is_err());
        let tainted = LinkedBinary {
            path: bad.clone(),
            size_bytes: 10,
            linker_used: LinkerKind::SystemDriver,
            stripped: false,
            archive_cache_hit: false,
        };
        assert!(verify_and_keep_linked_elf(tainted).is_err());
        assert!(
            !bad.exists(),
            "tainted binary must be removed on rpath audit failure"
        );
        assert_eq!(temp_parent_dir(Path::new("bare.bin")), Path::new("."));
        let mut cfg = LinkConfig::new(dir.join("unstripped"));
        cfg.strip = false;
        cfg.linker = LinkerKind::SystemDriver;
        let args = build_link_args(&cfg, Path::new("a.o"), Path::new("rt.a"));
        assert!(!args.iter().any(|a| a == "-Wl,--strip-all"));
        assert!(ensure_parent_dir(Path::new("bare.bin")).is_ok());
        let args_lib = build_link_args_with_libs(
            &cfg,
            Path::new("a.o"),
            Path::new("rt.a"),
            &[PathBuf::from("@libfoo.a")],
        );
        assert!(args_lib.iter().any(|a| a == "./@libfoo.a"));
        let bad_obj = AotObject {
            bytes: Vec::new(),
            opt_stats: crate::OptStats::default(),
            debug_summary: crate::dwarf5::DwarfSummary::default(),
            share_stats: zed_zir::ShareStats::default(),
        };
        assert!(
            link_executable_with_native_libs(&bad_obj, &cfg, &[PathBuf::from("bad\nlib.a")])
                .is_err()
        );
        assert!(link_executable_with_native_libs(&bad_obj, &cfg, &[PathBuf::from("")]).is_err());
        let seq = TMP_OBJ_SEQ.load(Ordering::Relaxed);
        let pre = dir.join(format!("zed_link_tmp_{}_{seq}.o", std::process::id()));
        fs::write(&pre, b"taken").unwrap();
        let guard = create_temp_object(&dir.join("out"), b"obj").unwrap();
        assert!(guard.0.exists() && guard.0 != pre);
        drop(guard);
        assert!(create_temp_object(&dir.join("missing_dir/out"), b"obj").is_err());
        let missing_lib = dir.join("missing.a");
        assert!(link_executable_with_native_libs(&bad_obj, &cfg, &[missing_lib]).is_err());
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn verify_linked_elf_rejects_rpath_and_cache_link_reports_bad_obj() {
        let dir = std::env::temp_dir().join(format!("zed_lld_rpath_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let src = dir.join("m.c");
        let bin = dir.join("m_rpath");
        fs::write(&src, "int main(void) { return 0; }\n").unwrap();
        let st = Command::new("cc")
            .arg(&src)
            .args(["-Wl,-rpath,/tmp", "-o"])
            .arg(&bin)
            .status()
            .unwrap();
        assert!(st.success());
        let err = verify_linked_elf_no_rpaths(&bin).unwrap_err();
        assert!(err.to_string().contains("DT_RPATH/DT_RUNPATH"), "{err}");

        let clean_bin = dir.join("m_clean");
        let st2 = Command::new("cc")
            .arg(&src)
            .args(["-o"])
            .arg(&clean_bin)
            .status()
            .unwrap();
        assert!(st2.success());
        let ok_bin = LinkedBinary {
            path: clean_bin,
            size_bytes: 1,
            linker_used: LinkerKind::SystemDriver,
            stripped: false,
            archive_cache_hit: false,
        };
        assert!(verify_and_keep_linked_elf(ok_bin).is_ok());

        let bad_obj = AotObject {
            bytes: b"not-an-object".to_vec(),
            opt_stats: crate::OptStats::default(),
            debug_summary: crate::dwarf5::DwarfSummary::default(),
            share_stats: zed_zir::ShareStats::default(),
        };
        let cfg = LinkConfig::new(dir.join("out_bad"));
        let mut cache = RuntimeArchiveCache::default();
        assert!(link_executable_with_cache(&bad_obj, &cfg, &mut cache).is_err());
        assert!(link_executable_with_native_libs(&bad_obj, &cfg, &[]).is_err());
        let _ = fs::remove_dir_all(&dir);
    }
}
