//! Shared live `stage1 -> stage2 == stage3` native self-compilation, Wheeler Diverse
//! Double-Compiling (DDC), and live x86-64 hardware execution helpers for `R8-02` and `R9-00`.
//!
//! All stages execute real native x86-64 binaries compiled from `zed/selfhost/stage1_driver/`,
//! `zed/backend/x64_full/`, and `zed/selfhost/{span,intern,hash,ds,syntax}/` (plus strict C99
//! `rt_shim.c`), executing real native object-file emission and linking at every stage.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use zed_codegen::ffi_call::{extract_elf_dt_needed, extract_elf_rpaths};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, LinkConfig, LinkerKind, OptLevel, check_standalone_elf,
    link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MiddleEndLevel, PackageConfig, RunConfig,
    compile_source_with_mode, compile_workspace_file, emit_aot_object, inspect_elf64, run_jit,
};
use zed_hash::Hasher;
use zed_rt::PortCaps;

pub type Res<T> = Result<T, Box<dyn Error>>;

const ALLOWED_DT_NEEDED: &[&str] = &[
    "libc.so.6",
    "libm.so.6",
    "libgcc_s.so.1",
    "ld-linux-x86-64.so.2",
    "libpthread.so.0",
    "libdl.so.2",
    "librt.so.1",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// RAII temporary directory guard canonicalized on creation and removed on drop.
pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(tag: &str) -> Res<Self> {
        let dir = std::env::temp_dir().join(format!(
            "zed_real_boot_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Host Rust `zedc` compilation configuration used to produce genuinely diverse `stage1` binaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage1Config {
    /// Path A: full middle-end (`Release`), Cranelift `OptLevel::Speed`, proof opts on, LLVM `lld`.
    ReleaseLld,
    /// Path B (Wheeler DDC): middle-end `Off`, Cranelift `OptLevel::Fast`, proof opts off, system `ld`.
    DiverseOffSysLd,
}

impl Stage1Config {
    pub const fn tag(self) -> &'static str {
        match self {
            Self::ReleaseLld => "release_speed_lld",
            Self::DiverseOffSysLd => "off_fast_sysld",
        }
    }

    const fn middle_end(self) -> MiddleEndLevel {
        match self {
            Self::ReleaseLld => MiddleEndLevel::Release,
            Self::DiverseOffSysLd => MiddleEndLevel::Off,
        }
    }

    const fn opt_level(self) -> OptLevel {
        match self {
            Self::ReleaseLld => OptLevel::Speed,
            Self::DiverseOffSysLd => OptLevel::Fast,
        }
    }

    const fn enable_proof_opts(self) -> bool {
        match self {
            Self::ReleaseLld => true,
            Self::DiverseOffSysLd => false,
        }
    }

    const fn linker(self) -> LinkerKind {
        match self {
            Self::ReleaseLld => LinkerKind::Lld,
            Self::DiverseOffSysLd => LinkerKind::SystemDriver,
        }
    }
}

/// Metadata and cryptographic digests for a compiled native `stage1` compiler binary.
#[derive(Clone, Debug)]
pub struct Stage1Binary {
    pub path: PathBuf,
    pub size_bytes: usize,
    pub sha256: String,
    pub blake3: String,
}

/// Metadata and cryptographic digests for one live self-compiled `stage2` / `stage3` artifact pair.
#[derive(Clone, Debug)]
pub struct LiveStageArtifact {
    pub obj_path: PathBuf,
    pub exe_path: PathBuf,
    pub obj_len: usize,
    pub exe_len: usize,
    pub obj_sha256: String,
    pub exe_sha256: String,
    pub obj_blake3: String,
    pub exe_blake3: String,
    pub defined_fns: usize,
    pub elapsed_secs: f64,
}

pub fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn stage1_driver_dir() -> PathBuf {
    repo_root().join("zed/selfhost/stage1_driver")
}

/// Discovers an external `libzed` package root (`ZED_LIBZED_DIR` or ancestor sibling `libzed/`).
pub fn discover_external_libzed_root() -> Option<PathBuf> {
    if let Some(raw) = std::env::var_os("ZED_LIBZED_DIR")
        && !raw.is_empty()
    {
        let cand = PathBuf::from(raw);
        if cand.join("zed.manifest").is_file() {
            return Some(fs::canonicalize(&cand).unwrap_or(cand));
        }
    }
    let mut cur = fs::canonicalize(repo_root()).unwrap_or_else(|_| repo_root());
    loop {
        let sib = cur.join("libzed");
        if sib.join("zed.manifest").is_file() {
            return Some(fs::canonicalize(&sib).unwrap_or(sib));
        }
        if !cur.pop() {
            return None;
        }
    }
}

pub fn blake3_hex(domain: &str, data: &[u8]) -> String {
    let mut h = Hasher::with_domain(domain);
    h.write_bytes(data);
    h.finish().to_hex()
}

pub fn sha256_hex(path: &Path) -> Res<String> {
    let out = Command::new("/usr/bin/sha256sum").arg(path).output()?;
    if !out.status.success() {
        return Err(format!("sha256sum failed for {}", path.display()).into());
    }
    let s = String::from_utf8(out.stdout)?;
    let hex = s.split_whitespace().next().ok_or("empty sha256sum")?;
    if hex.len() != 64 {
        return Err(format!("unexpected sha256 length {}", hex.len()).into());
    }
    Ok(hex.to_owned())
}

pub fn bytes_contain(haystack: &[u8], needle: &[u8]) -> bool {
    !needle.is_empty() && haystack.windows(needle.len()).any(|w| w == needle)
}

pub fn assert_no_host_path_leaks(tag: &str, data: &[u8], needles: &[&[u8]]) {
    for &needle in needles {
        assert!(
            !bytes_contain(data, needle),
            "[{tag}] host path fragment `{}` leaked into binary/output",
            String::from_utf8_lossy(needle)
        );
    }
}

pub fn copy_tree(src: &Path, dst: &Path) -> Res<()> {
    fs::create_dir_all(dst)?;
    let mut entries: Vec<PathBuf> = fs::read_dir(src)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    for path in entries {
        let target = dst.join(path.file_name().ok_or("missing file name")?);
        if path.is_dir() {
            copy_tree(&path, &target)?;
        } else {
            fs::copy(&path, &target)?;
        }
    }
    Ok(())
}

fn sorted_zed_files(dir: &Path) -> Res<Vec<PathBuf>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            out.push(p);
        }
    }
    out.sort();
    Ok(out)
}

fn collect_tree_files(dir: &Path, out: &mut Vec<PathBuf>) -> Res<()> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_tree_files(&p, out)?;
        } else {
            out.push(p);
        }
    }
    Ok(())
}

/// Stages the full 52-module / 1,344-function pure-Zed self-hosting compiler closure
/// (`span`, `intern`, `hash`, `ds`, `syntax`, `stage1_driver`, and `zed/backend/x64_full/`)
/// into a fresh temporary workspace directory named with `tag`.
pub fn stage_combined_workspace(tag: &str) -> Res<TempDirGuard> {
    let tmp = TempDirGuard::new(tag)?;
    let root = repo_root();
    let selfhost = root.join("zed/selfhost");
    fs::copy(
        selfhost.join("stage1_driver/zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        copy_tree(&selfhost.join(pkg), &tmp.path().join(pkg))?;
    }
    let _ = fs::remove_file(tmp.path().join("stage1_driver/zed.manifest"));
    for file in sorted_zed_files(&root.join("zed/backend/x64_full"))? {
        fs::copy(
            &file,
            tmp.path().join(file.file_name().ok_or("missing name")?),
        )?;
    }
    Ok(tmp)
}

/// Stages finalized `zed/selfhost/` library crates (`span`, `intern`, `hash`, `ds`, `num`,
/// `diag`, `domains`, `resolve`) into a temporary workspace for live `stage2` compilation.
pub fn stage_selfhost_crates_workspace(tag: &str) -> Res<TempDirGuard> {
    let tmp = TempDirGuard::new(tag)?;
    let selfhost = repo_root().join("zed/selfhost");
    fs::copy(
        selfhost.join("stage1_driver/zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for pkg in [
        "span", "intern", "hash", "ds", "num", "diag", "domains", "resolve",
    ] {
        copy_tree(&selfhost.join(pkg), &tmp.path().join(pkg))?;
    }
    Ok(tmp)
}

/// Computes a deterministic 256-bit BLAKE3 digest over all pure-Zed `stage1` sources + config.
pub fn compute_stage1_source_digest(cfg: Stage1Config) -> Res<String> {
    let root = repo_root();
    let mut files = Vec::new();
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        collect_tree_files(&root.join("zed/selfhost").join(pkg), &mut files)?;
    }
    collect_tree_files(&root.join("zed/backend/x64_full"), &mut files)?;
    files.sort();
    let mut h = Hasher::with_domain("real_stage1_src_v1");
    h.write_str(cfg.tag());
    for f in &files {
        let rel = f.strip_prefix(&root)?.to_string_lossy();
        h.write_str(&rel);
        h.write_bytes(&fs::read(f)?);
    }
    Ok(h.finish().to_hex())
}

/// Audits a compiled native compiler ELF (`stage1`, `stage2`, or `stage3`): zero compiler
/// symbols, zero DWARF debug bytes, zero host RPATHs, and only standard C/loader `DT_NEEDED`.
pub fn audit_compiler_elf(tag: &str, elf_bytes: &[u8]) -> Res<()> {
    let summary = check_standalone_elf(elf_bytes, COMPILER_SYMBOL_DENYLIST, None)?;
    assert_eq!(summary.debug_bytes, 0, "[{tag}] non-zero DWARF debug bytes");
    let rpaths = extract_elf_rpaths(elf_bytes)?;
    assert!(rpaths.is_empty(), "[{tag}] host RPATHs leaked: {rpaths:?}");
    let bad_libs: Vec<String> = extract_elf_dt_needed(elf_bytes)?
        .into_iter()
        .filter(|lib| !ALLOWED_DT_NEEDED.contains(&lib.as_str()))
        .collect();
    assert!(
        bad_libs.is_empty(),
        "[{tag}] unexpected DT_NEEDED libraries: {bad_libs:?}"
    );
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|e| e.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(&bad.to_ascii_lowercase()),
                "[{tag}] disallowed compiler symbol `{sym}` matched `{bad}`"
            );
        }
    }
    Ok(())
}

fn verify_stage_version_hermetic(tag: &str, exe: &Path) -> Res<()> {
    let out = Command::new(exe)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .arg("version")
        .output()?;
    assert!(
        out.status.success(),
        "[{tag}] hermetic `version` failed ({:?}): {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let txt = String::from_utf8(out.stdout)?;
    assert!(
        txt.contains("zed-stage1 "),
        "[{tag}] unexpected version banner: {txt:?}"
    );
    Ok(())
}

/// Builds a fresh native `stage1` ELF directly into `exe_path` using host Rust `zedc` under `cfg`.
pub fn build_native_stage1_exe(ws_root: &Path, exe_path: &Path, cfg: Stage1Config) -> Res<usize> {
    let entry = ws_root.join("stage1_driver/main.zed");
    let pkg_cfg = PackageConfig {
        syntax_mode: DotAssign,
        middle_end: cfg.middle_end(),
        ..PackageConfig::default()
    };
    let cw = compile_workspace_file(&entry, pkg_cfg)?;
    assert!(
        !cw.has_errors() && cw.diagnostics.warning_count() == 0,
        "stage1 ({}) main.zed compile failed:\n{}",
        cfg.tag(),
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let unit = cw.require_compiled()?;
    assert!(unit.metrics().max_check_executions <= 1);
    let mut bcfg = BuildConfig::new(exe_path);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    bcfg.opt_level = cfg.opt_level();
    bcfg.enable_proof_opts = cfg.enable_proof_opts();
    bcfg.linker = cfg.linker();
    bcfg.stack_limit = 4096;
    bcfg.port_caps = PortCaps::stdio()
        .allow_read("/")?
        .allow_read(".")?
        .allow_write("/")?
        .allow_write(".")?;
    let obj = emit_aot_object(unit, &bcfg)?;
    let mut lcfg = LinkConfig::new(exe_path);
    lcfg.strip = true;
    lcfg.linker = cfg.linker();
    let linked = link_executable(&obj, &lcfg)?;
    let elf_bytes = fs::read(&linked.path)?;
    audit_compiler_elf(cfg.tag(), &elf_bytes)?;
    verify_stage_version_hermetic(cfg.tag(), &linked.path)?;
    Ok(elf_bytes.len())
}

/// Returns a content-hashed native `stage1` compiler binary compiled by host Rust `zedc` under `cfg`.
///
/// The cache key hashes every source file in the 52-module self-hosting closure plus `cfg`, so any
/// source edit automatically triggers a fresh host Rust build while avoiding redundant 70-second
/// host rebuilds across separate test binaries.
pub fn ensure_native_stage1_exe(cfg: Stage1Config) -> Res<Stage1Binary> {
    let src_digest = compute_stage1_source_digest(cfg)?;
    let cache_dir = std::env::temp_dir().join("zed_real_stage1_cache_v1");
    fs::create_dir_all(&cache_dir)?;
    let cache_path = cache_dir.join(format!("stage1_{}_{}", cfg.tag(), &src_digest[..24]));
    let hit = cache_path.is_file()
        && fs::read(&cache_path)
            .ok()
            .filter(|b| b.len() > 100_000)
            .is_some_and(|b| {
                audit_compiler_elf(cfg.tag(), &b).is_ok()
                    && verify_stage_version_hermetic(cfg.tag(), &cache_path).is_ok()
            });
    if !hit {
        let t0 = Instant::now();
        let ws = stage_combined_workspace(&format!("build_s1_{}", cfg.tag()))?;
        let tmp_exe = cache_dir.join(format!(
            "stage1_{}_{}.tmp.{}.{}",
            cfg.tag(),
            &src_digest[..12],
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let sz = build_native_stage1_exe(ws.path(), &tmp_exe, cfg)?;
        fs::rename(&tmp_exe, &cache_path)?;
        eprintln!(
            "[real_stage1] built host stage1 ({}) in {:.2}s: {sz} B",
            cfg.tag(),
            t0.elapsed().as_secs_f64()
        );
    }
    let elf = fs::read(&cache_path)?;
    let sha256 = sha256_hex(&cache_path)?;
    let blake3 = blake3_hex("stage_elf", &elf);
    Ok(Stage1Binary {
        path: cache_path,
        size_bytes: elf.len(),
        sha256,
        blake3,
    })
}

/// Runs `<exe> emit-obj <entry> <out_obj>` hermetically with `env_clear()`, `PATH=/nonexistent`,
/// and `SOURCE_DATE_EPOCH=0`.
pub fn run_hermetic_emit(
    tag: &str,
    exe: &Path,
    cwd: &Path,
    entry: &Path,
    out_obj: &Path,
) -> Res<()> {
    let r = Command::new(exe)
        .current_dir(cwd)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .arg("emit-obj")
        .arg(entry)
        .arg(out_obj)
        .output()?;
    assert!(
        r.status.success(),
        "[{tag}] hermetic emit-obj failed ({:?}):\n{}\n{}",
        r.status,
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );
    Ok(())
}

/// Links a self-compiled `stage2`/`stage3` `.o` object with `rt_shim.c` and the minimal C CLI
/// argv shim into a standalone native Linux x86-64 executable (zero Rust / zero Cranelift).
pub fn link_stage_cli_exe(
    work: &Path,
    tag: &str,
    obj_path: &Path,
    out_exe: &Path,
    strip: bool,
) -> Res<()> {
    let entry_c = work.join("s1_cli_entry.c");
    if !entry_c.exists() {
        fs::write(
            &entry_c,
            "#include <stdint.h>\nextern void s1_init_argv(int argc, char **argv);\nextern int64_t zed_main(int64_t m);\nint main(int argc, char **argv) { s1_init_argv(argc, argv); return (int)zed_main(0); }\n",
        )?;
    }
    let mut cmd = Command::new("/usr/bin/cc");
    cmd.args([
        "-O2",
        "-g0",
        "-no-pie",
        "-fno-strict-aliasing",
        "-Wl,--build-id=none",
    ]);
    if strip {
        cmd.arg("-s");
    }
    let cc = cmd
        .arg(&entry_c)
        .arg(stage1_driver_dir().join("rt_shim.c"))
        .arg(obj_path)
        .args(["-o"])
        .arg(out_exe)
        .output()?;
    assert!(
        cc.status.success(),
        "[{tag}] cc link failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    Ok(())
}

/// Invokes `parent_exe` hermetically to self-compile the 52-module `stage1_driver` closure in
/// `ws_root` into `<out_dir>/<name>.o` and native executable `<out_dir>/<name>`.
pub fn self_compile_stage(
    tag: &str,
    parent_exe: &Path,
    ws_root: &Path,
    out_dir: &Path,
    name: &str,
) -> Res<LiveStageArtifact> {
    let pre_parent = blake3_hex("stage_elf", &fs::read(parent_exe)?);
    let t0 = Instant::now();
    let obj_path = out_dir.join(format!("{name}.o"));
    run_hermetic_emit(
        tag,
        parent_exe,
        ws_root,
        &ws_root.join("stage1_driver/main.zed"),
        &obj_path,
    )?;
    let elapsed_secs = t0.elapsed().as_secs_f64();
    let post_parent = blake3_hex("stage_elf", &fs::read(parent_exe)?);
    assert_eq!(pre_parent, post_parent, "[{tag}] parent mutated on disk");

    let obj_bytes = fs::read(&obj_path)?;
    let info = inspect_elf64(&obj_bytes)?;
    assert!(
        info.defined.iter().any(|s| s.name == "zed_main"),
        "[{tag}] missing `zed_main` in self-compiled object"
    );
    assert!(
        info.defined.len() >= 1300,
        "[{tag}] expected >= 1300 defined compiler functions, got {}",
        info.defined.len()
    );
    let exe_path = out_dir.join(name);
    link_stage_cli_exe(out_dir, name, &obj_path, &exe_path, true)?;
    let exe_bytes = fs::read(&exe_path)?;
    audit_compiler_elf(name, &exe_bytes)?;
    verify_stage_version_hermetic(name, &exe_path)?;

    let obj_sha256 = sha256_hex(&obj_path)?;
    let exe_sha256 = sha256_hex(&exe_path)?;
    let obj_blake3 = blake3_hex("stage_obj", &obj_bytes);
    let exe_blake3 = blake3_hex("stage_elf", &exe_bytes);
    Ok(LiveStageArtifact {
        obj_path,
        exe_path,
        obj_len: obj_bytes.len(),
        exe_len: exe_bytes.len(),
        obj_sha256,
        exe_sha256,
        obj_blake3,
        exe_blake3,
        defined_fns: info.defined.len(),
        elapsed_secs,
    })
}

/// Links a user `.o` emitted by `stage2`/`stage3` with a tiny C `zed_main` wrapper (plus
/// `rt_shim.c` when `include_rt_shim` is true), executes it on live x86-64 hardware, and returns
/// the printed `i64` result.
pub fn link_and_run_user_hw(
    work: &Path,
    tag: &str,
    obj_path: &Path,
    include_rt_shim: bool,
) -> Res<(i64, usize)> {
    let c_path = work.join(format!("{tag}_hw.c"));
    fs::write(
        &c_path,
        "#include <stdint.h>\n#include <stdio.h>\nextern int64_t zed_main(void);\nint main(void) { printf(\"%lld\\n\", (long long)zed_main()); return 0; }\n",
    )?;
    let exe = work.join(format!("{tag}_hw_bin"));
    let mut cmd = Command::new("/usr/bin/cc");
    cmd.args([
        "-O2",
        "-s",
        "-no-pie",
        "-fno-strict-aliasing",
        "-Wl,--build-id=none",
    ])
    .arg(&c_path);
    if include_rt_shim {
        cmd.arg(stage1_driver_dir().join("rt_shim.c"));
    }
    let cc = cmd.arg(obj_path).args(["-o"]).arg(&exe).output()?;
    assert!(
        cc.status.success(),
        "[{tag}] cc link failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let exe_len = fs::metadata(&exe)?.len() as usize;
    let hw = Command::new(&exe)
        .env_clear()
        .env("PATH", "/nonexistent")
        .output()?;
    assert!(
        hw.status.success(),
        "[{tag}] live hardware execution failed: {:?}",
        hw
    );
    let val = String::from_utf8(hw.stdout)?.trim().parse::<i64>()?;
    Ok((val, exe_len))
}

fn run_jit_i64(tag: &str, unit: &zed_driver::CompiledUnit) -> Res<i64> {
    let out = run_jit(unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] host zedc JIT leaked heap");
    Ok(out
        .canonical
        .strip_prefix("int:")
        .ok_or_else(|| format!("[{tag}] expected int result, got `{}`", out.canonical))?
        .parse::<i64>()?)
}

pub fn eval_host_zedc_i64(tag: &str, src: &str) -> Res<i64> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] host zedc compile failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    run_jit_i64(tag, &unit)
}

pub fn eval_host_zedc_workspace_i64(tag: &str, entry_file: &Path) -> Res<i64> {
    let pkg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let cw = compile_workspace_file(entry_file, pkg)?;
    assert!(
        !cw.has_errors(),
        "[{tag}] host zedc workspace compile failed:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    run_jit_i64(tag, cw.require_compiled()?)
}
