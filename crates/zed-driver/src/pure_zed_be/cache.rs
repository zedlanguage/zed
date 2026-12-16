//! Root discovery, BLAKE3 source fingerprinting, and verified per-user `0700` caching
//! for the standalone pure-Zed compiler binary (`stage1` / `stage2`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};

use zed_codegen::{LinkConfig, OptLevel, link_executable};
use zed_hash::Hasher;
use zed_rt::PortCaps;
use zed_syntax::SyntaxMode;

use crate::oracle::TempDirGuard;
use crate::pure_zed_be::private_dir::{
    CachedBinaryState, check_cached_binary_state, ensure_private_dir,
    install_verified_cached_binary_io, resolve_default_private_dir,
};
use crate::pure_zed_be::{
    ENV_PURE_BE_ROOT_ALIAS, ENV_PURE_ZED_ALLOW_CWD_ROOT, ENV_PURE_ZED_BACKEND_BIN,
    ENV_PURE_ZED_CACHE_DIR, ENV_PURE_ZED_ROOT, ENV_PURE_ZED_RT_SHIM, PureZedBeError,
    PureZedCompilerInfo, PureZedCompilerOrigin, PureZedConfig, be_io, link,
};
use crate::{
    BuildConfig, DiagFormat, DriverError, PackageConfig, compile_workspace_for_build,
    emit_aot_object_consuming,
};

const SELFHOST_PKGS: &[&str] = &["span", "intern", "hash", "ds", "syntax", "stage1_driver"];

/// Locates the repository root containing `zed/selfhost/stage1_driver/`,
/// `zed/backend/x64_full/`, and `zed/backend/arm64_full/`.
pub fn discover_pure_zed_root() -> Result<PathBuf, PureZedBeError> {
    let env_root = std::env::var_os(ENV_PURE_ZED_ROOT)
        .filter(|v| !v.is_empty())
        .or_else(|| std::env::var_os(ENV_PURE_BE_ROOT_ALIAS));
    discover_pure_zed_root_with_env(env_root.as_deref())
}

pub(crate) fn discover_pure_zed_root_with_env(
    env_override: Option<&OsStr>,
) -> Result<PathBuf, PureZedBeError> {
    let mut trusted_seeds = Vec::with_capacity(2);
    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
    {
        trusted_seeds.push(dir.to_path_buf());
    }
    trusted_seeds.push(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.."));
    let cwd = std::env::current_dir().ok();
    let allow_cwd = std::env::var_os(ENV_PURE_ZED_ALLOW_CWD_ROOT).is_some_and(|v| v == "1");
    discover_pure_zed_root_ordered(env_override, &trusted_seeds, cwd.as_deref(), allow_cwd)
}

#[cfg(test)]
pub(crate) fn discover_pure_zed_root_in_seeds(
    env_override: Option<&OsStr>,
    seeds: &[PathBuf],
) -> Result<PathBuf, PureZedBeError> {
    discover_pure_zed_root_ordered(env_override, seeds, None, false)
}

pub(crate) fn discover_pure_zed_root_ordered(
    env_override: Option<&OsStr>,
    trusted_seeds: &[PathBuf],
    cwd_fallback: Option<&Path>,
    prefer_cwd_opt_in: bool,
) -> Result<PathBuf, PureZedBeError> {
    if let Some(raw) = env_override
        && !raw.is_empty()
    {
        let cand = PathBuf::from(raw);
        if is_valid_pure_zed_root(&cand) {
            return fs::canonicalize(&cand).map_err(be_io);
        }
        return Err(PureZedBeError::CompilerNotFound(format!(
            "{ENV_PURE_ZED_ROOT} `{}` does not contain `zed/selfhost/stage1_driver/main.zed` and `zed/backend/x64_full/elf64.zed`",
            cand.display()
        )));
    }
    let seeds = trusted_seeds.iter().map(PathBuf::as_path);
    let ordered: Vec<&Path> = if prefer_cwd_opt_in {
        cwd_fallback.into_iter().chain(seeds).collect()
    } else {
        seeds.chain(cwd_fallback).collect()
    };
    if let Some(found) = ordered.into_iter().find_map(find_root_in_ancestors) {
        return Ok(found);
    }
    Err(PureZedBeError::CompilerNotFound(
        "could not locate `zed/selfhost/stage1_driver` root; set ZED_PURE_ZED_ROOT or ZED_PURE_ZED_BACKEND_BIN"
            .to_owned(),
    ))
}

fn find_root_in_ancestors(seed: &Path) -> Option<PathBuf> {
    let mut cur = fs::canonicalize(seed).unwrap_or_else(|_| seed.to_path_buf());
    loop {
        if is_valid_pure_zed_root(&cur) {
            return Some(cur);
        }
        if !cur.pop() {
            return None;
        }
    }
}

fn is_valid_pure_zed_root(root: &Path) -> bool {
    root.join("zed/selfhost/stage1_driver/main.zed").is_file()
        && root.join("zed/selfhost/stage1_driver/rt_shim.c").is_file()
        && root.join("zed/backend/x64_full/elf64.zed").is_file()
        && root.join("zed/backend/arm64_full/suite.zed").is_file()
}

/// Computes a deterministic 64-hex BLAKE3 digest over all pure-Zed compiler sources
/// (`zed/selfhost/{span,intern,hash,ds,syntax,stage1_driver}` + `rt_shim.c` +
/// `zed/backend/x64_full/*.zed`).
pub fn compute_pure_zed_compiler_fingerprint(root: &Path) -> Result<String, PureZedBeError> {
    let mut files = Vec::new();
    for pkg in SELFHOST_PKGS {
        collect_relevant_files(&root.join("zed/selfhost").join(pkg), &mut files)?;
    }
    collect_relevant_files(&root.join("zed/backend/x64_full"), &mut files)?;
    files.sort();
    let mut hasher = Hasher::with_domain("zed.pure_zed_be.compiler.v1");
    hasher.write_str(std::env::consts::OS);
    hasher.write_str(std::env::consts::ARCH);
    hasher.write_u64(files.len() as u64);
    for path in &files {
        let rel = path.strip_prefix(root).unwrap_or(path);
        hasher.write_str(&rel.to_string_lossy());
        let bytes = fs::read(path).map_err(be_io)?;
        hasher.write_bytes(&bytes);
    }
    Ok(hasher.finish().to_hex())
}

fn collect_relevant_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), PureZedBeError> {
    let canon_root = fs::canonicalize(dir).map_err(be_io)?;
    let mut visited = BTreeSet::from([canon_root.clone()]);
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        for entry in fs::read_dir(&cur).map_err(be_io)? {
            let entry = entry.map_err(be_io)?;
            let path = entry.path();
            if is_traversable_dir(&entry, &path, &canon_root, &mut visited).map_err(be_io)? {
                stack.push(path);
            } else if is_compiler_source_file(&path) && path.is_file() {
                ensure_contained_path(&path, &canon_root).map_err(be_io)?;
                out.push(path);
            }
        }
    }
    Ok(())
}

fn ensure_contained_path(path: &Path, canon_root: &Path) -> std::io::Result<PathBuf> {
    let canon = fs::canonicalize(path)?;
    if !canon.starts_with(canon_root) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            format!(
                "symlink escape outside `{}` at `{}`",
                canon_root.display(),
                path.display()
            ),
        ));
    }
    Ok(canon)
}

fn is_traversable_dir(
    entry: &fs::DirEntry,
    path: &Path,
    canon_root: &Path,
    visited: &mut BTreeSet<PathBuf>,
) -> std::io::Result<bool> {
    let ft = entry.file_type()?;
    if !(ft.is_dir() || (ft.is_symlink() && fs::metadata(path).is_ok_and(|m| m.is_dir()))) {
        return Ok(false);
    }
    let canon = ensure_contained_path(path, canon_root)?;
    if !visited.insert(canon) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!("directory symlink cycle detected at `{}`", path.display()),
        ));
    }
    Ok(true)
}

fn is_compiler_source_file(path: &Path) -> bool {
    let ext = path.extension().and_then(OsStr::to_str);
    let name = path.file_name().and_then(OsStr::to_str);
    ext == Some("zed") || matches!(name, Some("zed.manifest" | "rt_shim.c"))
}

pub(crate) fn discover_or_build_compiler(
    config: &PureZedConfig,
) -> Result<PureZedCompilerInfo, PureZedBeError> {
    if let Some(explicit) = config
        .compiler_bin_override
        .clone()
        .or_else(|| env_nonempty_path(ENV_PURE_ZED_BACKEND_BIN))
    {
        return resolve_explicit_override(explicit);
    }
    let root = discover_pure_zed_root()?;
    discover_or_build_compiler_at_root(&root, config)
}

pub(crate) fn discover_or_build_compiler_at_root(
    root: &Path,
    config: &PureZedConfig,
) -> Result<PureZedCompilerInfo, PureZedBeError> {
    let fp = compute_pure_zed_compiler_fingerprint(root)?;
    let short = &fp[..16];
    let cache_dir = resolve_and_ensure_cache_dir(config)?;
    let rt_shim_path = Some(root.join("zed/selfhost/stage1_driver/rt_shim.c"));
    let stage2_bin = cache_dir.join(format!("stage2-{short}"));
    let stage1_bin = cache_dir.join(format!("stage1-{short}"));

    let mk_info = |compiler_bin, origin| PureZedCompilerInfo {
        compiler_bin,
        origin,
        fingerprint: fp.clone(),
        rt_shim_path: rt_shim_path.clone(),
    };
    if require_verified_or_absent(&stage2_bin)? {
        if config.verify_stage3_fixpoint {
            super::fixpoint::verify_fixpoint_sidecar(&stage2_bin)?;
        }
        return Ok(mk_info(stage2_bin, PureZedCompilerOrigin::CachedStage2));
    }
    let stage1_cached = require_verified_or_absent(&stage1_bin)?;
    if !config.bootstrap_stage2 && stage1_cached {
        return Ok(mk_info(stage1_bin, PureZedCompilerOrigin::CachedStage1));
    }
    let ws_tmp = stage_combined_compiler_workspace(root)?;
    if !stage1_cached {
        build_and_install_stage1(&ws_tmp.dir, &cache_dir, &stage1_bin, config)?;
    }
    if !config.bootstrap_stage2 {
        return Ok(mk_info(stage1_bin, PureZedCompilerOrigin::BuiltStage1));
    }
    bootstrap_and_install_stage2(
        &stage1_bin,
        &ws_tmp.dir,
        &root.join("zed/selfhost/stage1_driver/rt_shim.c"),
        &cache_dir,
        &stage2_bin,
        config,
    )?;
    Ok(mk_info(
        stage2_bin,
        PureZedCompilerOrigin::BootstrappedStage2,
    ))
}

fn require_verified_or_absent(bin_path: &Path) -> Result<bool, PureZedBeError> {
    match check_cached_binary_state(bin_path) {
        CachedBinaryState::Absent => Ok(false),
        CachedBinaryState::Verified => Ok(true),
        CachedBinaryState::Invalid(reason) => Err(PureZedBeError::CompilerNotFound(format!(
            "cached compiler `{}` failed integrity/permission verification: {reason}",
            bin_path.display()
        ))),
    }
}

fn resolve_explicit_override(path: PathBuf) -> Result<PureZedCompilerInfo, PureZedBeError> {
    resolve_explicit_override_with(path, env_nonempty_path(ENV_PURE_ZED_RT_SHIM))
}

pub(crate) fn resolve_explicit_override_with(
    path: PathBuf,
    rt_shim_env: Option<PathBuf>,
) -> Result<PureZedCompilerInfo, PureZedBeError> {
    if !is_executable_file(&path) {
        return Err(PureZedBeError::CompilerNotFound(format!(
            "explicit pure-zed compiler override `{}` does not exist or is not executable",
            path.display()
        )));
    }
    let rt_shim_path = rt_shim_env.filter(|p| p.is_file()).or_else(|| {
        discover_pure_zed_root()
            .ok()
            .map(|r| r.join("zed/selfhost/stage1_driver/rt_shim.c"))
            .filter(|p| p.is_file())
    });
    Ok(PureZedCompilerInfo {
        compiler_bin: path,
        origin: PureZedCompilerOrigin::EnvOverride,
        fingerprint: "env-override".to_owned(),
        rt_shim_path,
    })
}

pub(crate) fn nonempty_path_from_os(v: Option<std::ffi::OsString>) -> Option<PathBuf> {
    v.filter(|s| !s.is_empty()).map(PathBuf::from)
}

fn env_nonempty_path(name: &str) -> Option<PathBuf> {
    nonempty_path_from_os(std::env::var_os(name))
}

#[cfg(test)]
pub(crate) fn resolve_cache_dir_with(
    config: &PureZedConfig,
    env_cache: Option<PathBuf>,
) -> PathBuf {
    config
        .cache_dir
        .clone()
        .or(env_cache)
        .or_else(|| resolve_default_private_dir(None, "pure-be", "zed-pure-be-cache").ok())
        .unwrap_or_else(|| std::env::temp_dir().join("zed-pure-be-cache"))
}

pub(crate) fn resolve_and_ensure_cache_dir(
    config: &PureZedConfig,
) -> Result<PathBuf, PureZedBeError> {
    if let Some(dir) = config
        .cache_dir
        .clone()
        .or_else(|| env_nonempty_path(ENV_PURE_ZED_CACHE_DIR))
    {
        ensure_private_dir(&dir).map_err(be_io)?;
        return Ok(dir);
    }
    resolve_default_private_dir(None, "pure-be", "zed-pure-be-cache").map_err(be_io)
}

pub(crate) fn stage_combined_compiler_workspace(
    root: &Path,
) -> Result<TempDirGuard, PureZedBeError> {
    let tmp = TempDirGuard::new("pure_zed_ws")?;
    stage_workspace_files(root, &tmp.dir).map_err(be_io)?;
    Ok(tmp)
}

fn stage_workspace_files(root: &Path, dst: &Path) -> std::io::Result<()> {
    let selfhost = root.join("zed/selfhost");
    fs::copy(
        selfhost.join("stage1_driver/zed.manifest"),
        dst.join("zed.manifest"),
    )?;
    for pkg in SELFHOST_PKGS {
        copy_tree_io(&selfhost.join(pkg), &dst.join(pkg))?;
    }
    let _ = fs::remove_file(dst.join("stage1_driver/zed.manifest"));
    let x64_dir = root.join("zed/backend/x64_full");
    for entry in fs::read_dir(&x64_dir)?.flatten() {
        let p = entry.path();
        if p.extension().and_then(OsStr::to_str) == Some("zed") {
            fs::copy(&p, dst.join(entry.file_name()))?;
        }
    }
    Ok(())
}

pub(crate) fn copy_tree_io(src: &Path, dst: &Path) -> std::io::Result<()> {
    let canon_root = fs::canonicalize(src)?;
    let mut visited = BTreeSet::from([canon_root.clone()]);
    let mut stack = vec![(src.to_path_buf(), dst.to_path_buf())];
    while let Some((cur_src, cur_dst)) = stack.pop() {
        fs::create_dir_all(&cur_dst)?;
        for entry in fs::read_dir(&cur_src)? {
            let entry = entry?;
            let p = entry.path();
            let target = cur_dst.join(entry.file_name());
            if is_traversable_dir(&entry, &p, &canon_root, &mut visited)? {
                stack.push((p, target));
            } else {
                ensure_contained_path(&p, &canon_root)?;
                fs::copy(&p, &target)?;
            }
        }
    }
    Ok(())
}

pub(crate) fn build_and_install_stage1(
    ws_root: &Path,
    cache_dir: &Path,
    final_bin: &Path,
    config: &PureZedConfig,
) -> Result<(), PureZedBeError> {
    let entry = ws_root.join("stage1_driver/main.zed");
    let pkg_cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let (mut cw, _) = compile_workspace_for_build(&entry, pkg_cfg)?;
    if cw.has_errors() {
        return Err(PureZedBeError::CompileFailed {
            error_count: cw.diagnostics.error_count(),
            rendered: cw.render_diagnostics(DiagFormat::Plain),
        });
    }
    let unit = cw.compiled.take().ok_or(DriverError::MissingEntry)?;
    drop(cw);
    let stage_tmp = TempDirGuard::in_base("stage1_build", cache_dir, 64)?;
    let tmp_exe = stage_tmp.dir.join("stage1");
    let temp_dir = std::env::temp_dir();
    let mut bcfg = BuildConfig::new(&tmp_exe);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    bcfg.opt_level = OptLevel::Speed;
    bcfg.stack_limit = 4096;
    bcfg.linker = config.linker;
    bcfg.port_caps = stage1_port_caps_scoped(
        &[Path::new("."), ws_root, cache_dir, &temp_dir],
        &[Path::new("."), cache_dir, &temp_dir],
    );
    let obj = emit_aot_object_consuming(unit, &bcfg)?;
    let mut lcfg = LinkConfig::new(&tmp_exe);
    lcfg.strip = true;
    lcfg.linker = config.linker;
    let linked = link_executable(&obj, &lcfg).map_err(link::link_err)?;
    link::audit_standalone_elf_file(&linked.path, None, true)?;
    install_verified_cached_binary_io(&linked.path, final_bin).map_err(be_io)
}

#[cfg(test)]
pub(crate) fn stage1_port_caps(roots: &[&str]) -> PortCaps {
    let paths: Vec<&Path> = roots.iter().map(Path::new).collect();
    stage1_port_caps_scoped(&paths, &paths)
}

pub(crate) fn stage1_port_caps_scoped(read_roots: &[&Path], write_roots: &[&Path]) -> PortCaps {
    let add = |mut caps: PortCaps, roots: &[&Path], write: bool| {
        for s in roots
            .iter()
            .filter_map(|r| r.to_str())
            .filter(|&s| s != "/")
        {
            let res = if write {
                caps.clone().allow_write(s)
            } else {
                caps.clone().allow_read(s)
            };
            if let Ok(c) = res {
                caps = c;
            }
        }
        caps
    };
    add(add(PortCaps::stdio(), read_roots, false), write_roots, true)
}

pub(crate) fn bootstrap_and_install_stage2(
    stage1_bin: &Path,
    ws_root: &Path,
    rt_shim: &Path,
    cache_dir: &Path,
    final_bin: &Path,
    config: &PureZedConfig,
) -> Result<(), PureZedBeError> {
    let stage_tmp = TempDirGuard::in_base("stage2_build", cache_dir, 64)?;
    let obj_tmp = TempDirGuard::new("stage2_obj")?;
    let entry_c = stage_tmp.dir.join("s2_cli_entry.c");
    fs::write(
        &entry_c,
        "#include <stdint.h>\nextern void s1_init_argv(int argc, char **argv);\nextern int64_t zed_main(int64_t m);\nint main(int argc, char **argv) { s1_init_argv(argc, argv); return (int)zed_main(0); }\n",
    )
    .map_err(be_io)?;
    let s2_obj = obj_tmp.dir.join("stage2.o");
    let tmp_exe = stage_tmp.dir.join("stage2");
    super::fixpoint::build_bootstrap_stage_exe(
        stage1_bin, ws_root, rt_shim, &entry_c, &s2_obj, &tmp_exe, config,
    )?;
    if config.verify_stage3_fixpoint {
        let s3_obj = obj_tmp.dir.join("stage3.o");
        let s3_exe = stage_tmp.dir.join("stage3");
        super::fixpoint::build_bootstrap_stage_exe(
            &tmp_exe, ws_root, rt_shim, &entry_c, &s3_obj, &s3_exe, config,
        )?;
        let att = super::fixpoint::attest_stage2_stage3_files(&tmp_exe, &s3_exe)?;
        super::fixpoint::write_fixpoint_attestation_sidecar(final_bin, &att)?;
    }
    install_verified_cached_binary_io(&tmp_exe, final_bin).map_err(be_io)
}

pub(crate) fn is_executable_file(path: &Path) -> bool {
    fs::metadata(path).is_ok_and(|meta| {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            meta.is_file() && (meta.permissions().mode() & 0o111) != 0
        }
        #[cfg(not(unix))]
        {
            meta.is_file()
        }
    })
}
