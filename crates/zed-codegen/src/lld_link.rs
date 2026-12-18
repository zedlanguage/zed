//! Standalone native ELF executable linking via LLVM LLD (`R1-08b` `lld-link`).
//!
//! Links an emitted [`AotObject`] `.o` against the minimal [`crate::rt_archive`]
//! `libzed_aot_rt.a` static archive with `--gc-sections` and optional `--strip-all`,
//! producing `< 1 MB` standalone native binaries containing zero compiler crates.

use std::borrow::Cow;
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

fn dir_entry_usable(path: &Path) -> bool {
    match fs::symlink_metadata(path) {
        Ok(_) => path.is_dir(),
        Err(err) => err.kind() == std::io::ErrorKind::NotFound,
    }
}

fn cache_path_is_usable(ws_root: &Path) -> bool {
    let build = ws_root.join("build");
    let cargo = build.join("cargo");
    let cache = cargo.join("zed-aot-rt");
    dir_entry_usable(&build) && dir_entry_usable(&cargo) && dir_entry_usable(&cache)
}

fn resolve_ws_root(config: &RuntimeArchiveConfig, env_ws: Option<OsString>) -> PathBuf {
    if let Some(ws) = &config.workspace_root {
        return ws.clone();
    }
    if let Some(p) = env_ws.filter(|v| !v.is_empty()).map(PathBuf::from)
        && p.join("crates/zed-rt/src").is_dir()
    {
        return p;
    }
    let m = Path::new(env!("CARGO_MANIFEST_DIR"));
    m.parent().and_then(Path::parent).unwrap_or(m).to_path_buf()
}

pub(crate) fn select_fallback_cache_dir(target_dir: Option<OsString>, temp_dir: &Path) -> PathBuf {
    if let Some(base) = target_dir.filter(|v| !v.is_empty()).map(PathBuf::from) {
        let cand = base.join("zed-aot-rt");
        if dir_entry_usable(&base) && dir_entry_usable(&cand) {
            return cand;
        }
    }
    let shared = temp_dir.join("zed-aot-rt-cache");
    if dir_entry_usable(&shared) {
        return shared;
    }
    let seq = TMP_OBJ_SEQ.fetch_add(1, Ordering::Relaxed);
    temp_dir.join(format!("zed-aot-rt-cache-{}-{seq}", std::process::id()))
}

pub(crate) fn effective_archive_config(
    config: &RuntimeArchiveConfig,
) -> Cow<'_, RuntimeArchiveConfig> {
    if config.cache_dir.is_some() {
        return Cow::Borrowed(config);
    }
    let ws = resolve_ws_root(config, std::env::var_os("ZED_WORKSPACE_ROOT"));
    if cache_path_is_usable(&ws) {
        return Cow::Borrowed(config);
    }
    let td = std::env::var_os("CARGO_TARGET_DIR");
    let fallback = select_fallback_cache_dir(td, &std::env::temp_dir());
    Cow::Owned(RuntimeArchiveConfig {
        cache_dir: Some(fallback),
        workspace_root: config.workspace_root.clone(),
    })
}

/// Links `obj` against the minimal standalone runtime archive into an executable
/// at `config.output_path`.
pub fn link_executable(obj: &AotObject, config: &LinkConfig) -> Result<LinkedBinary, CodegenError> {
    let eff = effective_archive_config(&config.archive);
    let archive = ensure_runtime_archive(&eff)?;
    link_with_archive(obj, config, &archive, &[])
}

/// Links `obj` using an explicit caller-owned [`RuntimeArchiveCache`] to avoid
/// repeated source hashing and `rustc --version` probes across multiple links.
pub fn link_executable_with_cache(
    obj: &AotObject,
    config: &LinkConfig,
    cache: &mut RuntimeArchiveCache,
) -> Result<LinkedBinary, CodegenError> {
    let eff = effective_archive_config(&config.archive);
    let archive = cache.ensure(&eff)?;
    link_with_archive(obj, config, &archive, &[])
}

/// Links `obj` together with explicit native `.a`/`.so` libraries under the
/// Sealed Object Boundary policy (zero host `-rpath`/`DT_RUNPATH` leaks).
pub fn link_executable_with_native_libs(
    obj: &AotObject,
    config: &LinkConfig,
    native_libs: &[PathBuf],
) -> Result<LinkedBinary, CodegenError> {
    let strict = crate::ffi_call::CtorAuditPolicy::strict();
    link_executable_with_native_libs_policy(obj, config, native_libs, &strict)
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
    let eff = effective_archive_config(&config.archive);
    let archive = ensure_runtime_archive(&eff)?;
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
    let mut args: Vec<OsString> = Vec::with_capacity(16 + native_libs.len());
    if config.linker == LinkerKind::Lld {
        args.push(OsString::from("-fuse-ld=lld"));
        args.push(OsString::from("-Wl,--icf=safe"));
    }
    args.push(OsString::from("-Wl,--gc-sections"));
    args.push(OsString::from("-Wl,--as-needed"));
    if config.strip {
        for f in [
            "-Wl,--strip-all",
            "-Wl,--build-id=none",
            "-Wl,--no-eh-frame-hdr",
            "-Wl,-z,noseparate-code",
            "-Wl,--hash-style=gnu",
            "-Wl,-O2",
        ] {
            args.push(OsString::from(f));
        }
        if config.linker == LinkerKind::SystemDriver {
            args.push(OsString::from("-Wl,--no-ld-generated-unwind-info"));
        }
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

fn strip_elf_sections(path: &Path, sections: &[&str]) {
    let mut cmd = Command::new("objcopy");
    for sec in sections {
        cmd.arg("--remove-section").arg(sec);
    }
    let _ = cmd.arg(path).output();
}

fn link_with_archive(
    obj: &AotObject,
    config: &LinkConfig,
    archive: &crate::rt_archive::RuntimeArchive,
    native_libs: &[PathBuf],
) -> Result<LinkedBinary, CodegenError> {
    ensure_parent_dir(&config.output_path)?;
    let tmp_obj = create_temp_object(&config.output_path, &obj.bytes)?;
    if config.strip {
        strip_elf_sections(&tmp_obj.0, &[".eh_frame", ".rela.eh_frame"]);
    }
    let args = build_link_args_with_libs(config, &tmp_obj.0, &archive.archive_path, native_libs);
    let out = Command::new("cc").args(args).output().map_err(link_err)?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(link_err(format!(
            "native link failed ({}):\n{stderr}",
            out.status
        )));
    }
    if config.strip {
        let dead = [
            ".eh_frame",
            ".eh_frame_hdr",
            ".comment",
            ".note.gnu.property",
        ];
        strip_elf_sections(&config.output_path, &dead);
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
        let res = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate);
        match res {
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

    fn dummy_obj(bytes: Vec<u8>) -> AotObject {
        AotObject {
            bytes,
            opt_stats: crate::OptStats::default(),
            debug_summary: crate::dwarf5::DwarfSummary::default(),
            share_stats: zed_zir::ShareStats::default(),
        }
    }

    #[test]
    fn safe_cc_path_and_archive_cache_fallbacks() {
        for (a, b) in [
            ("-evil.o", "./-evil.o"),
            ("@evil.rsp", "./@evil.rsp"),
            ("ok.o", "ok.o"),
            ("/abs/@ok.o", "/abs/@ok.o"),
        ] {
            assert_eq!(safe_cc_path(Path::new(a)), PathBuf::from(b));
        }

        let dir = std::env::temp_dir().join(format!("zed_lld_cache_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("build")).unwrap();
        fs::create_dir_all(dir.join("crates/zed-rt/src")).unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink(dir.join("missing"), dir.join("build/cargo")).unwrap();
        #[cfg(not(unix))]
        fs::write(dir.join("build/cargo"), b"file").unwrap();

        let cfg = RuntimeArchiveConfig {
            cache_dir: None,
            workspace_root: Some(dir.clone()),
        };
        assert!(effective_archive_config(&cfg).cache_dir.is_some());
        let exp = RuntimeArchiveConfig {
            cache_dir: Some(dir.join("e")),
            workspace_root: None,
        };
        assert_eq!(effective_archive_config(&exp).cache_dir, exp.cache_dir);
        let def = RuntimeArchiveConfig::default();
        assert_eq!(
            resolve_ws_root(&def, Some(dir.clone().into_os_string())),
            dir
        );
        let _ = effective_archive_config(&def);
        let td = dir.join("td");
        let fb = select_fallback_cache_dir(Some(td.clone().into_os_string()), &dir);
        assert_eq!(fb, td.join("zed-aot-rt"));
        let blk = dir.join("zed-aot-rt-cache");
        fs::write(&blk, b"x").unwrap();
        assert_ne!(
            select_fallback_cache_dir(Some(blk.clone().into_os_string()), &dir),
            blk
        );
        fs::remove_file(&blk).unwrap();
        assert_eq!(select_fallback_cache_dir(None, &dir), blk);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn verify_linked_elf_no_rpaths_and_temp_object_guards() {
        let dir = std::env::temp_dir().join(format!("zed_lld_sec_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let bad = dir.join("not_elf.bin");
        fs::write(&bad, b"not-an-elf").unwrap();
        assert!(verify_linked_elf_no_rpaths(&bad).is_err());
        let mk = |path, size_bytes| LinkedBinary {
            path,
            size_bytes,
            linker_used: LinkerKind::SystemDriver,
            stripped: false,
            archive_cache_hit: false,
        };
        assert!(verify_and_keep_linked_elf(mk(bad.clone(), 10)).is_err());
        assert!(!bad.exists());
        assert_eq!(temp_parent_dir(Path::new("bare.bin")), Path::new("."));
        let mut cfg = LinkConfig::new(dir.join("unstripped"));
        cfg.strip = false;
        cfg.linker = LinkerKind::SystemDriver;
        let args = build_link_args(&cfg, Path::new("a.o"), Path::new("rt.a"));
        assert!(!args.iter().any(|a| a == "-Wl,--strip-all"));
        assert!(ensure_parent_dir(Path::new("bare.bin")).is_ok());
        let libs = [PathBuf::from("@libfoo.a")];
        let a2 = build_link_args_with_libs(&cfg, Path::new("a.o"), Path::new("rt.a"), &libs);
        assert!(a2.iter().any(|a| a == "./@libfoo.a"));
        let empty = dummy_obj(Vec::new());
        assert!(link_executable_with_native_libs(&empty, &cfg, &[PathBuf::from("a\nb")]).is_err());
        assert!(link_executable_with_native_libs(&empty, &cfg, &[PathBuf::from("")]).is_err());
        let seq = TMP_OBJ_SEQ.load(Ordering::Relaxed);
        let pre = dir.join(format!("zed_link_tmp_{}_{seq}.o", std::process::id()));
        fs::write(&pre, b"taken").unwrap();
        let guard = create_temp_object(&dir.join("out"), b"obj").unwrap();
        assert!(guard.0.exists() && guard.0 != pre);
        drop(guard);
        assert!(create_temp_object(&dir.join("missing_dir/out"), b"obj").is_err());
        assert!(link_executable_with_native_libs(&empty, &cfg, &[dir.join("m.a")]).is_err());
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn verify_linked_elf_rejects_rpath_and_cache_link_reports_bad_obj() {
        let dir = std::env::temp_dir().join(format!("zed_lld_rpath_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let src = dir.join("m.c");
        let bin = dir.join("m_rpath");
        fs::write(&src, "int main(void) { return 0; }\n").unwrap();
        let mut c1 = Command::new("cc");
        assert!(
            c1.arg(&src)
                .args(["-Wl,-rpath,/tmp", "-o"])
                .arg(&bin)
                .status()
                .unwrap()
                .success()
        );
        let err = verify_linked_elf_no_rpaths(&bin).unwrap_err();
        assert!(err.to_string().contains("DT_RPATH/DT_RUNPATH"));

        let obj_p = dir.join("m.o");
        let mut c2 = Command::new("cc");
        assert!(
            c2.args(["-c"])
                .arg(&src)
                .arg("-o")
                .arg(&obj_p)
                .status()
                .unwrap()
                .success()
        );
        let good_obj = dummy_obj(fs::read(&obj_p).unwrap());
        let mut good_cfg = LinkConfig::new(dir.join("m_linked"));
        good_cfg.linker = LinkerKind::SystemDriver;
        let linked = link_executable(&good_obj, &good_cfg).unwrap();
        assert!(linked.path.exists() && linked.stripped && linked.size_bytes > 0);

        let bad_obj = dummy_obj(b"not-an-object".to_vec());
        let cfg = LinkConfig::new(dir.join("out_bad"));
        let mut cache = RuntimeArchiveCache::default();
        assert!(link_executable_with_cache(&bad_obj, &cfg, &mut cache).is_err());
        assert!(link_executable_with_native_libs(&bad_obj, &cfg, &[]).is_err());
        let _ = fs::remove_dir_all(&dir);
    }
}
