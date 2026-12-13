//! Step 10E: WASI Compiler (`zedc_selfhost_bench.wasm`) Parity & Benchmark Harness.
//!
//! Compiles a multi-module pure-Zed selfhost compiler subset (lexer, parser/checker,
//! and emitter) to BOTH standalone stripped native AOT ELF (`< 1 MB`, `0` compiler
//! symbols, `0` RPATHs, `live_objects() == 0`) and `wasm32-wasip1` WASI binary
//! (`zedc_selfhost_bench.wasm`), asserts bit-identical outputs on real `zed/selfhost/`
//! sources plus fail-closed negative controls, and prints a `1x -> 8x` wall-time and
//! `zed-benchkit` hardware PMU (`RetiredInstructions`) comparison table.

#![forbid(unsafe_code)]

#[path = "r10_wasi_compiler_parity/workload.rs"]
mod workload;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use workload::{
    DRIVER_CLI_MAIN, DRIVER_PURE_MAIN, TestRes, link_multi_module_workload, load_selfhost_inputs,
};
use zed_benchkit::{
    BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::wasm::{WasmHost, compile_wasm};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PortCaps, SyntaxMode, build_aot, compile_source_with_mode, find_target_spec, inspect_elf64,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> TestRes<Self> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r10_wasi_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct BenchRow {
    label: &'static str,
    out_1x: String,
    out_8x: String,
    wall_1x_ns: u128,
    wall_8x_ns: u128,
    pmu: ScalingReport,
    size_bytes: usize,
}

fn build_native_elf_and_audit(
    label: &str,
    src: &str,
    out_path: &Path,
) -> TestRes<(CompiledUnit, Vec<u8>)> {
    let unit =
        compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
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
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "{label}: RPATH");
    let info = inspect_elf64(&elf)?;
    let syms = info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str));
    for sym in syms {
        assert!(
            !COMPILER_SYMBOL_DENYLIST.iter().any(|b| sym.contains(b)),
            "{label}: leaked `{sym}`"
        );
    }
    Ok((unit, elf))
}

fn build_wasi_and_validate(unit: &CompiledUnit, out_wasm: &Path) -> TestRes<Vec<u8>> {
    let zir = &unit.elaborated().ok_or("missing elaborated ZIR")?.module;
    let wasm = compile_wasm(zir, &unit.interner, unit.atoms, WasmHost::Wasi)?;
    fs::write(out_wasm, &wasm)?;
    let val = Command::new("wasm-validate").arg(out_wasm).output()?;
    assert!(
        val.status.success(),
        "{}",
        String::from_utf8_lossy(&val.stderr)
    );
    Ok(wasm)
}

fn run_cmd_stdout(program: &Path, args: &[String]) -> TestRes<String> {
    let out = Command::new(program).args(args).output()?;
    if !out.status.success() {
        return Err(format!(
            "{} failed: {}",
            program.display(),
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}

fn prefix_args(prefix: &[&str], tail: &[String]) -> Vec<String> {
    prefix
        .iter()
        .map(|s| (*s).to_owned())
        .chain(tail.iter().cloned())
        .collect()
}

fn measure_target(
    label: &'static str,
    pmu_name: &str,
    prog: &Path,
    a1: &[String],
    a8: &[String],
    size_bytes: usize,
) -> TestRes<BenchRow> {
    let steady = |args: &[String]| -> TestRes<(String, u128)> {
        let mut last = run_cmd_stdout(prog, args)?;
        let mut times = [0u128; 3];
        for slot in &mut times {
            let t0 = Instant::now();
            last = run_cmd_stdout(prog, black_box(args))?;
            *slot = t0.elapsed().as_nanos();
        }
        times.sort_unstable();
        Ok((last, times[1]))
    };
    let (out_1x, wall_1x_ns) = steady(a1)?;
    let (out_8x, wall_8x_ns) = steady(a8)?;
    let pmu = check_scaling(
        pmu_name,
        2,
        3,
        |n| if n == 2 { a1 } else { a8 },
        |a| black_box(run_cmd_stdout(prog, black_box(a)).map_or(0, |s| s.len())),
    )?;
    pmu.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    pmu.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(BenchRow {
        label,
        out_1x,
        out_8x,
        wall_1x_ns,
        wall_8x_ns,
        pmu,
        size_bytes,
    })
}

fn assert_negative_controls(
    tmp: &Path,
    native_elf: &Path,
    wasm_path: &Path,
    wasm: &[u8],
    sources: &[String],
    baseline_1x: &str,
) -> TestRes {
    let wt = Path::new("wasmtime");
    let mut bad_wasm = wasm.to_vec();
    bad_wasm[0] ^= 0xFF;
    let bad_path = tmp.join("corrupt.wasm");
    fs::write(&bad_path, &bad_wasm)?;
    assert!(
        !Command::new("wasm-validate")
            .arg(&bad_path)
            .output()?
            .status
            .success()
    );
    assert!(
        !Command::new(wt)
            .args(["run"])
            .arg(&bad_path)
            .output()?
            .status
            .success()
    );

    let mut perturbed = sources.to_vec();
    perturbed[0].push_str(" x");
    let ws = wasm_path.display().to_string();
    let p_nat = run_cmd_stdout(native_elf, &prefix_args(&["2"], &perturbed))?;
    let p_wasi = run_cmd_stdout(wt, &prefix_args(&["run", &ws, "2"], &perturbed))?;
    assert_eq!(p_nat, p_wasi, "perturbed native != perturbed wasi");
    assert_ne!(p_nat, baseline_1x, "perturbed input must change digest");
    Ok(())
}

#[test]
fn t01_multi_module_selfhost_4way_and_wasi_parity_plus_target_alias() -> TestRes {
    assert_eq!(
        find_target_spec("wasm32-wasip1").map(|t| t.id),
        Some("wasm")
    );
    assert_eq!(find_target_spec("wasm32-wasi").map(|t| t.id), Some("wasm"));

    let tmp = TempDirGuard::new("pure")?;
    let linked = link_multi_module_workload(tmp.path(), DRIVER_PURE_MAIN)?;
    let rep = verify_differential_with_mode(
        "r10_selfhost_4way",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let want = rep.aot_canonical.strip_prefix("int:").ok_or("non-int")?;

    let (unit, elf) =
        build_native_elf_and_audit("r10_pure_elf", &linked, &tmp.path().join("pure_elf"))?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let jit_int = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("non-int")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "JIT leaked live objects");
    assert_eq!(jit_int.to_string(), want);

    let wasm_path = tmp.path().join("pure_selfhost.wasm");
    let wasm = build_wasi_and_validate(&unit, &wasm_path)?;
    let wasi_out = run_cmd_stdout(
        Path::new("wasmtime"),
        &["run".to_owned(), wasm_path.display().to_string()],
    )?;
    assert_eq!(wasi_out, want, "WASI output diverged from 4-way oracle");
    eprintln!(
        "t01 PASS: 4-way == WASI == {want} | elf={}B wasm={}B live_objects=0",
        elf.len(),
        wasm.len()
    );
    Ok(())
}

#[test]
fn t02_wasi_vs_native_selfhost_scaling_pmu_and_negative_controls() -> TestRes {
    let tmp = TempDirGuard::new("bench")?;
    let (sources, total_bytes) = load_selfhost_inputs()?;
    let linked_cli = link_multi_module_workload(tmp.path(), DRIVER_CLI_MAIN)?;

    let native_elf = tmp.path().join("zedc_selfhost_bench_native");
    let (unit, elf) = build_native_elf_and_audit("zedc_selfhost_bench", &linked_cli, &native_elf)?;
    let wasm_path = tmp.path().join("zedc_selfhost_bench.wasm");
    let wasm = build_wasi_and_validate(&unit, &wasm_path)?;
    let cwasm_path = tmp.path().join("zedc_selfhost_bench.cwasm");
    let comp = Command::new("wasmtime")
        .args(["compile", "-o"])
        .arg(&cwasm_path)
        .arg(&wasm_path)
        .output()?;
    assert!(
        comp.status.success(),
        "{}",
        String::from_utf8_lossy(&comp.stderr)
    );
    let cwasm_len = fs::metadata(&cwasm_path)?.len() as usize;

    let (a1, a8) = (
        prefix_args(&["2"], &sources),
        prefix_args(&["16"], &sources),
    );
    let (ws, cs) = (
        wasm_path.display().to_string(),
        cwasm_path.display().to_string(),
    );
    let wt = Path::new("wasmtime");
    let rows = [
        measure_target(
            "Native AOT ELF (<1MB)",
            "selfhost_native_elf",
            &native_elf,
            &a1,
            &a8,
            elf.len(),
        )?,
        measure_target(
            "WASI (wasmtime JIT)",
            "selfhost_wasi_cold",
            wt,
            &prefix_args(&["run", &ws], &a1),
            &prefix_args(&["run", &ws], &a8),
            wasm.len(),
        )?,
        measure_target(
            "WASI (wasmtime AOT .cwasm)",
            "selfhost_wasi_cwasm",
            wt,
            &prefix_args(&["run", "--allow-precompiled", &cs], &a1),
            &prefix_args(&["run", "--allow-precompiled", &cs], &a8),
            cwasm_len,
        )?,
    ];
    for r in &rows[1..] {
        assert_eq!(rows[0].out_1x, r.out_1x, "1x native != {}", r.label);
        assert_eq!(rows[0].out_8x, r.out_8x, "8x native != {}", r.label);
    }
    assert_ne!(rows[0].out_1x, rows[0].out_8x, "1x and 8x must differ");
    assert_negative_controls(
        tmp.path(),
        &native_elf,
        &wasm_path,
        &wasm,
        &sources,
        &rows[0].out_1x,
    )?;

    let nat_8x = rows[0].wall_8x_ns as f64;
    eprintln!(
        "\n### Step 10E WASI vs. Native Multi-Module Selfhost Benchmark ({} modules, {total_bytes} B/pass)",
        sources.len()
    );
    eprintln!(
        "| Target | 1x wall_ns | 8x wall_ns | wasi/native | 1x Work ({:?}) | 8x Work | 8x/1x | Size (B) |",
        rows[0].pmu.metric
    );
    eprintln!("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |");
    for r in &rows {
        let ratio = (r.wall_8x_ns as f64) / nat_8x;
        eprintln!(
            "| {} | {} | {} | {ratio:.2}x | {} | {} | {:.2}x | {} |",
            r.label,
            r.wall_1x_ns,
            r.wall_8x_ns,
            r.pmu.work_small,
            r.pmu.work_large,
            r.pmu.work_ratio,
            r.size_bytes
        );
    }
    eprintln!("Output (8x, bit-identical): {}\n", rows[0].out_8x);
    Ok(())
}
