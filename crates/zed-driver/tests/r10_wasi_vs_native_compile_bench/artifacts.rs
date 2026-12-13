//! Native stripped `< 1 MB` AOT ELF and WASI Preview 1 artifact builders,
//! `wasm-validate` / `wasmtime compile` drivers, and child-process RSS probes.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::wasm::{WasmHost, compile_wasm};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, PortCaps,
    SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
};

pub type BenchRes<T = ()> = Result<T, Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// RAII temporary directory removed automatically on drop.
pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(tag: &str) -> BenchRes<Self> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_wasi_bench_{tag}_{}_{seq}",
            std::process::id()
        ));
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

/// Builds a checked `CompiledUnit`, stripped `< 1 MB` native AOT ELF, and audits
/// ELF hygiene (`< 1 MB`, `0` compiler symbols across defined/undefined, `0` RPATHs).
pub fn compile_and_build_native_elf(
    label: &str,
    src: &str,
    out_path: &Path,
) -> BenchRes<(CompiledUnit, Vec<u8>)> {
    let unit =
        compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(format!(
            "{label} compile diagnostics:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let mut cfg = BuildConfig::new(out_path);
    cfg.opt_level = OptLevel::Speed;
    cfg.enable_proof_opts = true;
    cfg.strip = true;
    cfg.emit_dwarf = false;
    cfg.port_caps = PortCaps {
        stdout: true,
        stderr: true,
        ..PortCaps::default()
    };
    let _ = build_aot(&unit, &cfg)?;
    let elf = fs::read(out_path)?;
    check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    if !extract_elf_rpaths(&elf)?.is_empty() {
        return Err(format!("{label}: native ELF contains forbidden DT_RPATH/DT_RUNPATH").into());
    }
    let info = inspect_elf64(&elf)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        if COMPILER_SYMBOL_DENYLIST.iter().any(|bad| sym.contains(bad)) {
            return Err(format!("{label}: native ELF leaked compiler symbol `{sym}`").into());
        }
    }
    Ok((unit, elf))
}

/// Emits a WASI Preview 1 `.wasm` binary from `unit`, writes it to `out_path`,
/// and validates it strictly with `wasm-validate`.
pub fn build_and_validate_wasi_wasm(
    label: &str,
    unit: &CompiledUnit,
    out_path: &Path,
) -> BenchRes<Vec<u8>> {
    let zir = &unit.elaborated().ok_or("missing elaborated ZIR")?.module;
    let wasm = compile_wasm(zir, &unit.interner, unit.atoms, WasmHost::Wasi)?;
    fs::write(out_path, &wasm)?;
    let val = Command::new("wasm-validate").arg(out_path).output()?;
    if !val.status.success() {
        return Err(format!(
            "{label}: wasm-validate failed: {}",
            String::from_utf8_lossy(&val.stderr)
        )
        .into());
    }
    Ok(wasm)
}

/// Precompiles `wasm_path` into a `wasmtime` AOT `.cwasm` artifact for warm-WASI comparison.
pub fn precompile_wasi_cwasm(wasm_path: &Path, cwasm_path: &Path) -> BenchRes<usize> {
    let out = Command::new("wasmtime")
        .args(["compile", "-o"])
        .arg(cwasm_path)
        .arg(wasm_path)
        .output()?;
    if !out.status.success() {
        return Err(format!(
            "wasmtime compile failed: {}",
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(fs::metadata(cwasm_path)?.len() as usize)
}

/// Executes a command once outside PMU measurement to capture stdout, wall-clock ms,
/// and child peak RSS (KiB) via `/usr/bin/time -f %M`.
pub fn probe_cmd_wall_rss(program: &Path, args: &[String]) -> BenchRes<(String, f64, u64)> {
    let t0 = Instant::now();
    let direct = Command::new(program).args(args).output()?;
    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    if !direct.status.success() {
        return Err(format!(
            "{} failed: {}",
            program.display(),
            String::from_utf8_lossy(&direct.stderr)
        )
        .into());
    }
    let stdout = String::from_utf8(direct.stdout)?.trim().to_owned();
    let rss_kib = probe_child_peak_rss_kib(program, args)?;
    Ok((stdout, wall_ms, rss_kib))
}

fn probe_child_peak_rss_kib(program: &Path, args: &[String]) -> BenchRes<u64> {
    let time_bin = Path::new("/usr/bin/time");
    if !time_bin.is_file() {
        return Ok(read_self_vm_hwm_kib());
    }
    let out = Command::new(time_bin)
        .args(["-f", "%M"])
        .arg(program)
        .args(args)
        .output()?;
    if !out.status.success() {
        return Err(format!(
            "/usr/bin/time probe failed: {}",
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    let stderr_str = String::from_utf8_lossy(&out.stderr);
    let rss = stderr_str
        .lines()
        .rev()
        .find_map(|line| line.trim().parse::<u64>().ok())
        .unwrap_or(0);
    Ok(rss)
}

/// Reads the current process high-water mark RSS (`VmHWM`) in KiB from Linux `/proc/self/status`.
pub fn read_self_vm_hwm_kib() -> u64 {
    let Ok(text) = fs::read_to_string("/proc/self/status") else {
        return 0;
    };
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            return rest
                .split_whitespace()
                .next()
                .and_then(|tok| tok.parse::<u64>().ok())
                .unwrap_or(0);
        }
    }
    0
}
