//! Minimal standalone static runtime archive (`libzed_aot_rt.a`) builder and
//! content-addressed cache (`R1-08b` `rt-archive`).
//!
//! Bundles ONLY `zed-rt`, `zed-num`, `num-bigint`, and the shared C-ABI runtime
//! helpers (`rt_shims`, `rt_atoms`, `rt_arith`, `rt_cmp`) plus `zed_aot_run` —
//! ZERO compiler, kernel, ZIR, or Cranelift crates are linked.

use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_hash::{Domain, Hasher};

use crate::rt_archive_src::{ARCHIVE_RT_MODULES, render_archive_cargo_toml, render_archive_lib_rs};
use crate::{CodegenError, io_err, link_err};

static STAGE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Configuration for locating or building the standalone static runtime archive.
#[derive(Clone, Debug, Default)]
pub struct RuntimeArchiveConfig {
    /// Directory storing cached `zed-aot-rt-<hash>/libzed_aot_rt.a` artifacts.
    pub cache_dir: Option<PathBuf>,
    /// Workspace root containing `Cargo.lock` and `crates/{zed-rt,zed-num,zed-codegen}`.
    pub workspace_root: Option<PathBuf>,
}

/// Handle to a verified standalone `libzed_aot_rt.a` static archive.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeArchive {
    /// Absolute path to the cached `libzed_aot_rt.a` static archive.
    pub archive_path: PathBuf,
    /// Hex BLAKE3 cache key over runtime sources and toolchain version.
    pub cache_key: String,
    /// `true` when reused from cache without invoking `cargo`.
    pub cached_hit: bool,
}

/// Caller-owned archive lookup cache avoiding repeated `rustc --version` probes
/// and source-tree hashing across multiple links in one session.
#[derive(Clone, Debug, Default)]
pub struct RuntimeArchiveCache {
    rustc_version: Option<Vec<u8>>,
    last: Option<(PathBuf, PathBuf, RuntimeArchive)>,
}

impl RuntimeArchiveCache {
    /// Clears the memoized archive entry while keeping the cached `rustc` version.
    pub fn invalidate(&mut self) {
        self.last = None;
    }

    /// Ensures the standalone `libzed_aot_rt.a` archive exists, reusing this
    /// cache's prior lookup when workspace and cache directories match and the
    /// archive file is still present on disk.
    pub fn ensure(
        &mut self,
        config: &RuntimeArchiveConfig,
    ) -> Result<RuntimeArchive, CodegenError> {
        self.ensure_with_prebuilt(
            config,
            std::env::var_os("ZED_RT_ARCHIVE"),
            std::env::current_exe().ok(),
        )
    }

    fn ensure_with_prebuilt(
        &mut self,
        config: &RuntimeArchiveConfig,
        prebuilt_env: Option<OsString>,
        exe_path: Option<PathBuf>,
    ) -> Result<RuntimeArchive, CodegenError> {
        if let Some(prebuilt) = find_prebuilt_archive(prebuilt_env, exe_path)? {
            return Ok(prebuilt);
        }
        let (ws_root, cache_root) = resolve_archive_dirs(config);
        if let Some((ref prev_ws, ref prev_cache, ref prev_arch)) = self.last
            && *prev_ws == ws_root
            && *prev_cache == cache_root
            && is_nonempty_file(&prev_arch.archive_path)
        {
            let mut hit = prev_arch.clone();
            hit.cached_hit = true;
            return Ok(hit);
        }
        let rustc_ver = match &self.rustc_version {
            Some(v) => v.clone(),
            None => {
                let v = query_rustc_version()?;
                self.rustc_version = Some(v.clone());
                v
            }
        };
        let arch = ensure_runtime_archive_with_rustc(&ws_root, &cache_root, &rustc_ver)?;
        self.last = Some((ws_root, cache_root, arch.clone()));
        Ok(arch)
    }
}

/// Ensures the minimal standalone `libzed_aot_rt.a` archive exists and matches
/// the current runtime sources and `rustc` version, building it offline on miss.
pub fn ensure_runtime_archive(
    config: &RuntimeArchiveConfig,
) -> Result<RuntimeArchive, CodegenError> {
    RuntimeArchiveCache::default().ensure(config)
}

/// Computes the deterministic BLAKE3 cache key for `config` over the current
/// runtime sources and active `rustc --version`.
pub fn archive_cache_key(config: &RuntimeArchiveConfig) -> Result<String, CodegenError> {
    let (ws_root, _) = resolve_archive_dirs(config);
    let rustc_ver = query_rustc_version()?;
    let cargo_toml = render_archive_cargo_toml(&ws_root);
    let lib_rs = render_archive_lib_rs(&ws_root);
    compute_archive_key(&ws_root, &rustc_ver, &cargo_toml, &lib_rs)
}

fn prebuilt_archive_handle(path: PathBuf) -> Result<RuntimeArchive, CodegenError> {
    let archive_path = fs::canonicalize(&path).unwrap_or(path);
    let bytes = fs::read(&archive_path).map_err(io_err)?;
    let mut hasher = Hasher::new(Domain::Module);
    hasher.write_str("zed-aot-rt-prebuilt-v1");
    hasher.write_bytes(&bytes);
    Ok(RuntimeArchive {
        archive_path,
        cache_key: hasher.finish().to_hex(),
        cached_hit: true,
    })
}

fn find_prebuilt_archive(
    env_val: Option<OsString>,
    exe_path: Option<PathBuf>,
) -> Result<Option<RuntimeArchive>, CodegenError> {
    if let Some(val) = env_val
        && !val.is_empty()
    {
        let path = PathBuf::from(val);
        if is_nonempty_file(&path) {
            return prebuilt_archive_handle(path).map(Some);
        }
        return Err(io_err(std::io::Error::new(
            ErrorKind::NotFound,
            format!("ZED_RT_ARCHIVE missing or empty: {}", path.display()),
        )));
    }
    if let Some(exe_dir) = exe_path.as_deref().and_then(Path::parent) {
        let same_dir = exe_dir.join("libzed_aot_rt.a");
        if is_nonempty_file(&same_dir) {
            return prebuilt_archive_handle(same_dir).map(Some);
        }
        if let Some(prefix) = exe_dir.parent() {
            let lib_dir = prefix.join("lib/zed/libzed_aot_rt.a");
            if is_nonempty_file(&lib_dir) {
                return prebuilt_archive_handle(lib_dir).map(Some);
            }
        }
    }
    Ok(None)
}

fn resolve_archive_dirs(config: &RuntimeArchiveConfig) -> (PathBuf, PathBuf) {
    let ws_root = match &config.workspace_root {
        Some(p) => p.clone(),
        None => default_workspace_root(),
    };
    let cache_root = match &config.cache_dir {
        Some(p) => p.clone(),
        None => crate::rt_archive_src::env_archive_cache_dir(&ws_root),
    };
    (ws_root, cache_root)
}

fn toolchain_candidates(env_var: &str, name: &str) -> Vec<OsString> {
    let mut out = Vec::with_capacity(4);
    if let Some(val) = std::env::var_os(env_var)
        && !val.is_empty()
    {
        out.push(val);
    }
    out.push(OsString::from(name));
    if let Some(cargo_home) = std::env::var_os("CARGO_HOME")
        && !cargo_home.is_empty()
    {
        out.push(
            PathBuf::from(cargo_home)
                .join("bin")
                .join(name)
                .into_os_string(),
        );
    }
    if let Some(home) = std::env::var_os("HOME")
        && !home.is_empty()
    {
        out.push(
            PathBuf::from(home)
                .join(".cargo")
                .join("bin")
                .join(name)
                .into_os_string(),
        );
    }
    out
}

fn is_existing_bin(cand: &OsStr, name: &str) -> bool {
    let path = Path::new(cand);
    if path.components().count() > 1 {
        path.is_file()
    } else {
        std::env::var_os("PATH")
            .is_some_and(|paths| std::env::split_paths(&paths).any(|dir| dir.join(name).is_file()))
    }
}

fn resolve_toolchain_bin(env_var: &str, name: &str) -> OsString {
    toolchain_candidates(env_var, name)
        .into_iter()
        .find(|cand| is_existing_bin(cand, name))
        .unwrap_or_else(|| OsString::from(name))
}

fn query_rustc_version() -> Result<Vec<u8>, CodegenError> {
    query_rustc_version_from(&toolchain_candidates("RUSTC", "rustc"))
}

fn query_rustc_version_from(candidates: &[OsString]) -> Result<Vec<u8>, CodegenError> {
    let mut last_err = None;
    for bin in candidates {
        match Command::new(bin).arg("--version").output() {
            Ok(out) if out.status.success() => return Ok(out.stdout),
            Ok(out) => last_err = Some(std::io::Error::other(format!("rustc: {}", out.status))),
            Err(err) if err.kind() == ErrorKind::NotFound => last_err = Some(err),
            Err(err) => return Err(io_err(err)),
        }
    }
    Err(io_err(last_err.unwrap_or_else(|| {
        std::io::Error::new(ErrorKind::NotFound, "rustc not found")
    })))
}

fn ensure_runtime_archive_with_rustc(
    ws_root: &Path,
    cache_root: &Path,
    rustc_ver: &[u8],
) -> Result<RuntimeArchive, CodegenError> {
    let cargo_toml = render_archive_cargo_toml(ws_root);
    let lib_rs = render_archive_lib_rs(ws_root);
    let cache_key = compute_archive_key(ws_root, rustc_ver, &cargo_toml, &lib_rs)?;

    let final_dir = cache_root.join(format!("zed-aot-rt-{}", &cache_key[..16]));
    let final_path = final_dir.join("libzed_aot_rt.a");
    if is_nonempty_file(&final_path) {
        return Ok(RuntimeArchive {
            archive_path: final_path,
            cache_key,
            cached_hit: true,
        });
    }

    build_archive_into(
        ws_root,
        cache_root,
        &final_dir,
        &final_path,
        rustc_ver,
        &cargo_toml,
        &lib_rs,
    )?;
    Ok(RuntimeArchive {
        archive_path: final_path,
        cache_key,
        cached_hit: false,
    })
}

fn has_rt_sources(dir: &Path) -> bool {
    dir.join("crates/zed-rt/src").is_dir()
}

fn find_workspace_ancestor(start: &Path) -> Option<PathBuf> {
    start
        .ancestors()
        .find(|dir| has_rt_sources(dir) && dir.join("Cargo.lock").is_file())
        .map(Path::to_path_buf)
}

fn resolve_default_workspace_root(
    env_root: Option<OsString>,
    manifest_dir: &Path,
    exe_path: Option<PathBuf>,
    cwd: Option<PathBuf>,
) -> PathBuf {
    if let Some(val) = env_root
        && !val.is_empty()
    {
        let candidate = PathBuf::from(val);
        if has_rt_sources(&candidate) {
            return candidate;
        }
    }
    let compiled_ws = manifest_dir
        .parent()
        .and_then(Path::parent)
        .unwrap_or(manifest_dir);
    if has_rt_sources(compiled_ws) {
        return compiled_ws.to_path_buf();
    }
    for origin in [exe_path, cwd].into_iter().flatten() {
        if let Some(ws) = find_workspace_ancestor(&origin) {
            return ws;
        }
    }
    compiled_ws.to_path_buf()
}

fn default_workspace_root() -> PathBuf {
    resolve_default_workspace_root(
        std::env::var_os("ZED_WORKSPACE_ROOT"),
        Path::new(env!("CARGO_MANIFEST_DIR")),
        std::env::current_exe().ok(),
        std::env::current_dir().ok(),
    )
}

fn is_nonempty_file(path: &Path) -> bool {
    fs::metadata(path).is_ok_and(|m| m.is_file() && m.len() > 0)
}

pub(crate) fn compute_archive_key(
    ws_root: &Path,
    rustc_ver: &[u8],
    cargo_toml: &str,
    lib_rs: &str,
) -> Result<String, CodegenError> {
    let mut hasher = Hasher::new(Domain::Module);
    hasher.write_str("zed-aot-rt-v7");
    hasher.write_bytes(rustc_ver);
    hasher.write_str(cargo_toml);
    hasher.write_str(lib_rs);

    for (label, rel) in [
        ("zed-rt", "crates/zed-rt/src"),
        ("zed-num", "crates/zed-num/src"),
    ] {
        hash_rs_tree_recursive(&mut hasher, label, &ws_root.join(rel))?;
    }
    for rel in [
        "Cargo.lock",
        "crates/zed-rt/Cargo.toml",
        "crates/zed-num/Cargo.toml",
    ] {
        let bytes = fs::read(ws_root.join(rel)).map_err(io_err)?;
        hasher.write_str(rel);
        hasher.write_bytes(&bytes);
    }
    for name in ARCHIVE_RT_MODULES {
        let rel = format!("crates/zed-codegen/src/{name}.rs");
        let bytes = fs::read(ws_root.join(&rel)).map_err(io_err)?;
        hasher.write_str(&rel);
        hasher.write_bytes(&bytes);
    }
    Ok(hasher.finish().to_hex())
}

fn hash_rs_tree_recursive(
    hasher: &mut Hasher,
    root_label: &str,
    root: &Path,
) -> Result<(), CodegenError> {
    hash_rs_tree_io(hasher, root_label, root).map_err(io_err)
}

fn hash_rs_tree_io(hasher: &mut Hasher, root_label: &str, root: &Path) -> std::io::Result<()> {
    let mut stack = vec![root.to_path_buf()];
    let mut files: Vec<(String, PathBuf)> = Vec::new();
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(&dir)? {
            let entry = entry?;
            let path = entry.path();
            if entry.file_type()?.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "rs") {
                let rel = path
                    .strip_prefix(root)
                    .unwrap_or(&path)
                    .to_string_lossy()
                    .replace('\\', "/");
                files.push((rel, path));
            }
        }
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    hasher.write_str(root_label);
    for (rel, path) in files {
        let bytes = fs::read(&path)?;
        hasher.write_str(&rel);
        hasher.write_bytes(&bytes);
    }
    Ok(())
}

pub(crate) fn stage_archive_crate(
    ws_root: &Path,
    stage: &Path,
    cargo_toml: &str,
    lib_rs: &str,
) -> std::io::Result<()> {
    fs::create_dir_all(stage.join("src"))?;
    fs::write(stage.join("Cargo.toml"), cargo_toml)?;
    fs::write(stage.join("src/lib.rs"), lib_rs)?;
    fs::copy(ws_root.join("Cargo.lock"), stage.join("Cargo.lock"))?;
    let toolchain = ws_root.join("rust-toolchain.toml");
    if toolchain.is_file() {
        fs::copy(toolchain, stage.join("rust-toolchain.toml"))?;
    }
    Ok(())
}

pub(crate) fn install_built_archive(
    built: &Path,
    final_dir: &Path,
    tmp_dst: &Path,
    final_path: &Path,
) -> std::io::Result<()> {
    fs::create_dir_all(final_dir)?;
    fs::copy(built, tmp_dst)?;
    fs::rename(tmp_dst, final_path)?;
    Ok(())
}

pub(crate) fn archive_encoded_rustflags(rustc_ver: &[u8]) -> OsString {
    let mut flags = String::from("-C\x1fforce-unwind-tables=no");
    if String::from_utf8_lossy(rustc_ver).contains("nightly") {
        flags.push_str("\x1f-Z\x1flocation-detail=none");
    }
    OsString::from(flags)
}

fn build_archive_into(
    ws_root: &Path,
    cache_root: &Path,
    final_dir: &Path,
    final_path: &Path,
    rustc_ver: &[u8],
    cargo_toml: &str,
    lib_rs: &str,
) -> Result<(), CodegenError> {
    let pid = std::process::id();
    let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let stage = cache_root.join(format!("stage-{pid}-{seq}"));
    let _ = fs::remove_dir_all(&stage);
    stage_archive_crate(ws_root, &stage, cargo_toml, lib_rs).map_err(io_err)?;

    let target_dir = stage.join("target");
    let cargo_bin = resolve_toolchain_bin("CARGO", "cargo");
    let rustc_bin = resolve_toolchain_bin("RUSTC", "rustc");
    let encoded_flags = archive_encoded_rustflags(rustc_ver);
    let mut cmd = Command::new(&cargo_bin);
    cmd.args(["build", "--offline", "--release", "--lib"])
        .current_dir(&stage)
        .env("CARGO_TARGET_DIR", &target_dir)
        .env("RUSTC", &rustc_bin)
        .env("CARGO_ENCODED_RUSTFLAGS", &encoded_flags)
        .env("CARGO_INCREMENTAL", "0")
        .env_remove("CARGO_BUILD_TARGET")
        .env_remove("RUSTFLAGS")
        .env_remove("LLVM_PROFILE_FILE")
        .env_remove("RUSTC_WORKSPACE_WRAPPER");
    if crate::rt_archive_src::low_mem_archive_mode() {
        cmd.env("CARGO_BUILD_JOBS", "1");
    }
    let out = cmd.output().map_err(link_err)?;

    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let _ = fs::remove_dir_all(&stage);
        return Err(link_err(format!("runtime archive build failed:\n{stderr}")));
    }

    let built = target_dir.join("release/libzed_aot_rt.a");
    if let Err(err) = crate::rt_archive_prune::prune_archive_panic_backtrace_roots(&built) {
        let _ = fs::remove_dir_all(&stage);
        return Err(io_err(err));
    }
    let tmp_dst = final_dir.join(format!("libzed_aot_rt.a.tmp.{pid}.{seq}"));
    let res = install_built_archive(&built, final_dir, &tmp_dst, final_path).map_err(io_err);
    let _ = fs::remove_dir_all(&stage);
    if res.is_err() {
        let _ = fs::remove_file(&tmp_dst);
    }
    res
}

#[cfg(test)]
#[path = "rt_archive_tests.rs"]
mod tests;
