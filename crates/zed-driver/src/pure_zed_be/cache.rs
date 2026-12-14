//! Root discovery, BLAKE3 source fingerprinting, and atomic content-hashed caching
//! for the standalone pure-Zed compiler binary (`stage1` / `stage2`).

#![forbid(unsafe_code)]

use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_codegen::{LinkConfig, OptLevel, link_executable};
use zed_hash::Hasher;
use zed_rt::PortCaps;
use zed_syntax::SyntaxMode;

use crate::oracle::TempDirGuard;
use crate::pure_zed_be::{
    ENV_PURE_ZED_BACKEND_BIN, ENV_PURE_ZED_CACHE_DIR, ENV_PURE_ZED_ROOT, ENV_PURE_ZED_RT_SHIM,
    PureZedBeError, PureZedCompilerInfo, PureZedCompilerOrigin, PureZedConfig, be_io, link,
};
use crate::{BuildConfig, DiagFormat, PackageConfig, compile_workspace_file, emit_aot_object};

const SELFHOST_PKGS: &[&str] = &["span", "intern", "hash", "ds", "syntax", "stage1_driver"];

/// Locates the repository root containing `zed/selfhost/stage1_driver/`,
/// `zed/backend/x64_full/`, and `zed/backend/arm64_full/`.
pub fn discover_pure_zed_root() -> Result<PathBuf, PureZedBeError> {
    let env_root = std::env::var_os(ENV_PURE_ZED_ROOT);
    discover_pure_zed_root_with_env(env_root.as_deref())
}

pub(crate) fn discover_pure_zed_root_with_env(
    env_override: Option<&OsStr>,
) -> Result<PathBuf, PureZedBeError> {
    let mut seeds = Vec::new();
    if let Ok(cwd) = std::env::current_dir() {
        seeds.push(cwd);
    }
    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
    {
        seeds.push(dir.to_path_buf());
    }
    seeds.push(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.."));
    discover_pure_zed_root_in_seeds(env_override, &seeds)
}

pub(crate) fn discover_pure_zed_root_in_seeds(
    env_override: Option<&OsStr>,
    seeds: &[PathBuf],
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
    for seed in seeds {
        let mut cur = fs::canonicalize(seed).unwrap_or_else(|_| seed.clone());
        loop {
            if is_valid_pure_zed_root(&cur) {
                return Ok(cur);
            }
            if !cur.pop() {
                break;
            }
        }
    }
    Err(PureZedBeError::CompilerNotFound(
        "could not locate `zed/selfhost/stage1_driver` root; set ZED_PURE_ZED_ROOT or ZED_PURE_ZED_BACKEND_BIN"
            .to_owned(),
    ))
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
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        for entry in fs::read_dir(&cur).map_err(be_io)?.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if is_compiler_source_file(&path) {
                out.push(path);
            }
        }
    }
    Ok(())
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
    let cache_dir = resolve_cache_dir(config);
    fs::create_dir_all(&cache_dir).map_err(be_io)?;
    let rt_shim_path = Some(root.join("zed/selfhost/stage1_driver/rt_shim.c"));
    let stage2_bin = cache_dir.join(format!("stage2-{short}"));
    let stage1_bin = cache_dir.join(format!("stage1-{short}"));

    if is_executable_file(&stage2_bin) {
        return Ok(PureZedCompilerInfo {
            compiler_bin: stage2_bin,
            origin: PureZedCompilerOrigin::CachedStage2,
            fingerprint: fp,
            rt_shim_path,
        });
    }
    if !config.bootstrap_stage2 && is_executable_file(&stage1_bin) {
        return Ok(PureZedCompilerInfo {
            compiler_bin: stage1_bin,
            origin: PureZedCompilerOrigin::CachedStage1,
            fingerprint: fp,
            rt_shim_path,
        });
    }
    let ws_tmp = stage_combined_compiler_workspace(root)?;
    if !is_executable_file(&stage1_bin) {
        build_and_install_stage1(&ws_tmp.dir, &cache_dir, &stage1_bin, config)?;
    }
    if !config.bootstrap_stage2 {
        return Ok(PureZedCompilerInfo {
            compiler_bin: stage1_bin,
            origin: PureZedCompilerOrigin::BuiltStage1,
            fingerprint: fp,
            rt_shim_path,
        });
    }
    bootstrap_and_install_stage2(
        &stage1_bin,
        &ws_tmp.dir,
        &root.join("zed/selfhost/stage1_driver/rt_shim.c"),
        &cache_dir,
        &stage2_bin,
        config,
    )?;
    Ok(PureZedCompilerInfo {
        compiler_bin: stage2_bin,
        origin: PureZedCompilerOrigin::BootstrappedStage2,
        fingerprint: fp,
        rt_shim_path,
    })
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
    let v = v?;
    (!v.is_empty()).then(|| PathBuf::from(v))
}

fn env_nonempty_path(name: &str) -> Option<PathBuf> {
    nonempty_path_from_os(std::env::var_os(name))
}

fn resolve_cache_dir(config: &PureZedConfig) -> PathBuf {
    resolve_cache_dir_with(config, env_nonempty_path(ENV_PURE_ZED_CACHE_DIR))
}

pub(crate) fn resolve_cache_dir_with(
    config: &PureZedConfig,
    env_cache: Option<PathBuf>,
) -> PathBuf {
    if let Some(dir) = &config.cache_dir {
        return dir.clone();
    }
    if let Some(dir) = env_cache {
        return dir;
    }
    std::env::temp_dir().join("zed-pure-be-cache")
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
    let mut stack = vec![(src.to_path_buf(), dst.to_path_buf())];
    while let Some((cur_src, cur_dst)) = stack.pop() {
        fs::create_dir_all(&cur_dst)?;
        for entry in fs::read_dir(&cur_src)?.flatten() {
            let p = entry.path();
            let target = cur_dst.join(entry.file_name());
            if p.is_dir() {
                stack.push((p, target));
            } else {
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
    let cw = compile_workspace_file(
        &entry,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    if cw.has_errors() {
        return Err(PureZedBeError::CompileFailed {
            error_count: cw.diagnostics.error_count(),
            rendered: cw.render_diagnostics(DiagFormat::Plain),
        });
    }
    let unit = cw.require_compiled()?;
    let stage_tmp = TempDirGuard::in_base("stage1_build", cache_dir, 64)?;
    let tmp_exe = stage_tmp.dir.join("stage1");
    let mut bcfg = BuildConfig::new(&tmp_exe);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    bcfg.opt_level = OptLevel::Speed;
    bcfg.stack_limit = 4096;
    bcfg.linker = config.linker;
    bcfg.port_caps = stage1_port_caps(&["/", "."]);
    let obj = emit_aot_object(unit, &bcfg)?;
    let mut lcfg = LinkConfig::new(&tmp_exe);
    lcfg.strip = true;
    lcfg.linker = config.linker;
    let linked = link_executable(&obj, &lcfg).map_err(link::link_err)?;
    link::audit_standalone_elf_file(&linked.path, None, true)?;
    fs::rename(&linked.path, final_bin).map_err(be_io)?;
    Ok(())
}

pub(crate) fn stage1_port_caps(roots: &[&str]) -> PortCaps {
    let mut caps = PortCaps::stdio();
    for root in roots {
        if let Ok(next) = caps.clone().allow_read(root) {
            caps = next;
        }
        if let Ok(next) = caps.clone().allow_write(root) {
            caps = next;
        }
    }
    caps
}

fn build_bootstrap_stage_exe(
    compiler_bin: &Path,
    ws_root: &Path,
    rt_shim: &Path,
    entry_c: &Path,
    obj_path: &Path,
    out_exe: &Path,
    config: &PureZedConfig,
) -> Result<(), PureZedBeError> {
    let entry = ws_root.join("stage1_driver/main.zed");
    link::invoke_hermetic_emit_obj(compiler_bin, ws_root, &entry, obj_path)?;
    let mut cmd = Command::new("cc");
    cmd.args([
        "-O2",
        "-std=c99",
        "-no-pie",
        "-fno-strict-aliasing",
        "-Wl,--build-id=none",
    ]);
    if config.linker == zed_codegen::LinkerKind::Lld {
        cmd.arg("-fuse-ld=lld");
    }
    cmd.arg(entry_c)
        .arg(rt_shim)
        .arg(obj_path)
        .arg("-o")
        .arg(out_exe);
    link::run_tool_checked(&mut cmd)?;
    link::strip_elf_binary(out_exe)?;
    link::audit_standalone_elf_file(out_exe, None, true)?;
    Ok(())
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
    let entry_c = stage_tmp.dir.join("s2_cli_entry.c");
    fs::write(
        &entry_c,
        "#include <stdint.h>\nextern void s1_init_argv(int argc, char **argv);\nextern int64_t zed_main(int64_t m);\nint main(int argc, char **argv) { s1_init_argv(argc, argv); return (int)zed_main(0); }\n",
    )
    .map_err(be_io)?;
    let s2_obj = stage_tmp.dir.join("stage2.o");
    let tmp_exe = stage_tmp.dir.join("stage2");
    build_bootstrap_stage_exe(
        stage1_bin, ws_root, rt_shim, &entry_c, &s2_obj, &tmp_exe, config,
    )?;
    if config.verify_stage3_fixpoint {
        let s3_obj = stage_tmp.dir.join("stage3.o");
        let s3_exe = stage_tmp.dir.join("stage3");
        build_bootstrap_stage_exe(
            &tmp_exe, ws_root, rt_shim, &entry_c, &s3_obj, &s3_exe, config,
        )?;
        let att = super::fixpoint::attest_stage2_stage3_files(&tmp_exe, &s3_exe)?;
        super::fixpoint::write_fixpoint_attestation_sidecar(final_bin, &att)?;
    }
    fs::rename(&tmp_exe, final_bin).map_err(be_io)?;
    Ok(())
}

pub(crate) fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.is_file() && (meta.permissions().mode() & 0o111) != 0
    }
    #[cfg(not(unix))]
    {
        meta.is_file()
    }
}
