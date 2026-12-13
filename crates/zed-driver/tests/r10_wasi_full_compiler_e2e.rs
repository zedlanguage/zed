//! End-to-end verification for Rust-retirement Blockers #1 and #3:
//! 1. Pure-Zed `rt_archive` planning in a temporary workspace containing ONLY `zed/` (zero `crates/`).
//! 2. Real full-compiler `zed/selfhost/stage1_driver/wasi_main.zed` -> `zedc-wasm32-wasi.wasm`,
//!    `wasm-validate`, live `wasmtime --dir=...` execution, native parity, negative controls,
//!    and live wall-clock + hardware-PMU (`RetiredInstructions`) WASI-vs-Native comparison.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test harness helpers")]
#[path = "common/real_stage1.rs"]
mod real_stage1;

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::Instant;

use real_stage1::{
    Stage1Config, TempDirGuard, build_native_stage1_exe, copy_tree, repo_root,
    stage_combined_workspace,
};
use zed_benchkit::{WorkMetric, black_box, measure_with_threads};
use zed_codegen::wasm::{WasmHost, compile_wasm};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{DiagFormat, PackageConfig, RunConfig, compile_workspace_file, run_jit};

type TestRes<T = ()> = Result<T, Box<dyn Error>>;

struct BuiltCompilers {
    _out_guard: TempDirGuard,
    wasm_path: PathBuf,
    cwasm_path: PathBuf,
    native_path: PathBuf,
    wasm_size: usize,
    cwasm_size: usize,
    native_size: usize,
}

static COMPILERS: OnceLock<BuiltCompilers> = OnceLock::new();

fn run_cmd(prog: &Path, args: &[String]) -> TestRes<(i32, String, String)> {
    let out = Command::new(prog).args(args).output()?;
    let code = out.status.code().unwrap_or(-1);
    let stdout = String::from_utf8(out.stdout)?;
    let stderr = String::from_utf8(out.stderr)?;
    Ok((code, stdout, stderr))
}

fn compile_full_wasi_compiler(ws_root: &Path, wasm_out: &Path) -> TestRes<usize> {
    let entry = ws_root.join("stage1_driver/wasi_main.zed");
    let cw = compile_workspace_file(
        &entry,
        PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !cw.has_errors() && cw.diagnostics.warning_count() == 0,
        "wasi_main.zed compile failed:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let unit = cw.require_compiled()?;
    let zir = &unit.elaborated().ok_or("missing elaborated ZIR")?.module;
    let bytes = compile_wasm(zir, &unit.interner, unit.atoms, WasmHost::Wasi)?;
    fs::write(wasm_out, &bytes)?;
    let (code, _, err) = run_cmd(
        Path::new("wasm-validate"),
        &[wasm_out.display().to_string()],
    )?;
    assert_eq!(code, 0, "wasm-validate failed: {err}");
    Ok(bytes.len())
}

fn shared_compilers() -> TestRes<&'static BuiltCompilers> {
    if let Some(c) = COMPILERS.get() {
        return Ok(c);
    }
    let ws = stage_combined_workspace("wasi_full_shared")?;
    let out_dir = TempDirGuard::new("wasi_full_shared_out")?;
    let wasm_path = out_dir.path().join("zedc-wasm32-wasi.wasm");
    let cwasm_path = out_dir.path().join("zedc-wasm32-wasi.cwasm");
    let native_path = out_dir.path().join("stage1_native");
    let wasm_size = compile_full_wasi_compiler(ws.path(), &wasm_path)?;
    let native_cfg = if Command::new("ld.lld")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        Stage1Config::ReleaseLld
    } else {
        Stage1Config::DiverseOffSysLd
    };
    let native_size = build_native_stage1_exe(ws.path(), &native_path, native_cfg)?;
    let (cc, _, cerr) = run_cmd(
        Path::new("wasmtime"),
        &[
            "compile".into(),
            wasm_path.display().to_string(),
            "-o".into(),
            cwasm_path.display().to_string(),
        ],
    )?;
    assert_eq!(cc, 0, "wasmtime compile failed: {cerr}");
    let cwasm_size = fs::metadata(&cwasm_path)?.len() as usize;
    let _ = COMPILERS.set(BuiltCompilers {
        _out_guard: out_dir,
        wasm_path,
        cwasm_path,
        native_path,
        wasm_size,
        cwasm_size,
        native_size,
    });
    COMPILERS
        .get()
        .ok_or_else(|| "compilers OnceLock init failed".into())
}

#[test]
fn t01_pure_zed_rt_archive_zero_crates_workspace() -> TestRes {
    let tmp = TempDirGuard::new("zero_crates_rt_archive")?;
    let root = repo_root();
    let zed_only = tmp.path().join("zed");
    for pkg in ["span", "intern", "hash", "ds", "codegen"] {
        copy_tree(&root.join("zed/selfhost").join(pkg), &zed_only.join(pkg))?;
    }
    assert!(
        !tmp.path().join("crates").exists(),
        "test workspace must NOT contain any crates/ directory"
    );
    fs::write(
        zed_only.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let probe = zed_only.join("probe_zero_crates.zed");
    fs::write(
        &probe,
        r#"import codegen.rt_archive.{
  ArchiveSourceFile,
  plan_pure_zed_runtime_archive,
  runtime_archive_config_default,
};
import codegen.rt_archive_src.{render_pure_zed_rt_manifest};

main() -> Utf8String {
  cfg = runtime_archive_config_default();
  rt = [ArchiveSourceFile(rel_path: "word.zed", bytes: [1, 2, 3])];
  lnk = [ArchiveSourceFile(rel_path: "elf64.zed", bytes: [4, 5, 6])];
  a1 = plan_pure_zed_runtime_archive(cfg, "/ws_zed_only", [48, 49], rt, lnk);
  a2 = plan_pure_zed_runtime_archive(cfg, "/ws_zed_only", [48, 49], rt, lnk);
  a3 = plan_pure_zed_runtime_archive(
    cfg,
    "/ws_zed_only",
    [48, 49],
    [ArchiveSourceFile(rel_path: "word.zed", bytes: [1, 2, 9])],
    lnk,
  );
  man = render_pure_zed_rt_manifest("/ws_zed_only");
  same = if a1.cache_key == a2.cache_key then "same" else "diff";
  changed = if a1.cache_key != a3.cache_key then "changed" else "stuck";
  same ++ "|" ++ changed ++ "|" ++ a1.archive_path ++ "|" ++ man
}
"#,
    )?;
    let cw = compile_workspace_file(
        &probe,
        PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !cw.has_errors(),
        "zero-crates rt_archive probe failed:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_jit(cw.require_compiled()?, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "unexpected live_objects leak");
    let text = out.surface;
    assert!(text.contains("same|changed|/ws_zed_only/build/zed-aot-rt/zed-aot-rt-"));
    assert!(
        text.contains("/ws_zed_only/zed/selfhost/rt"),
        "missing rt_dir: {text}"
    );
    assert!(
        text.contains("/ws_zed_only/zed/backend/link"),
        "missing link_dir: {text}"
    );
    assert!(
        !text.contains("/crates/"),
        "manifest leaked /crates/: {text}"
    );
    assert!(
        !text.contains("/build/cargo/"),
        "path leaked /build/cargo/: {text}"
    );
    Ok(())
}

#[test]
fn t02_wasi_full_compiler_build_validate_and_parity_e2e() -> TestRes {
    let comp = shared_compilers()?;
    assert!(
        comp.wasm_size > 100_000,
        "expected real full-compiler WASI binary"
    );
    assert!(comp.native_size > 100_000);

    let out_dir = TempDirGuard::new("wasi_full_e2e_cases")?;
    let valid_zed = out_dir.path().join("sample_ok.zed");
    fs::write(
        &valid_zed,
        "add_one(x: int) -> int = x + 1;\n\nmain() -> int = add_one(41);\n",
    )?;
    let bad_zed = out_dir.path().join("sample_bad.zed");
    fs::write(&bad_zed, "main() -> int = @@@;\n")?;

    let dir_flag = format!("--dir={}", out_dir.path().display());
    let canon_repo = fs::canonicalize(repo_root())?;
    let repo_dir_flag = format!("--dir={}", canon_repo.display());
    let wpath = comp.wasm_path.display().to_string();

    // 1. version
    let (vc, vout, verr) = run_cmd(
        Path::new("wasmtime"),
        &["run".into(), wpath.clone(), "version".into()],
    )?;
    assert_eq!(vc, 0, "version stderr={verr}");
    assert!(
        vout.contains("zed-wasi 0.1.0"),
        "unexpected version: {vout:?}"
    );

    // 2. check parity on valid_zed: WASI == Native
    let (wc, wout, werr) = run_cmd(
        Path::new("wasmtime"),
        &[
            "run".into(),
            dir_flag.clone(),
            wpath.clone(),
            "check".into(),
            "sample_ok.zed".into(),
        ],
    )?;
    assert_eq!(wc, 0, "wasi check failed: {werr}");
    let (nc, nout, nerr) = run_cmd(
        &comp.native_path,
        &["check".into(), valid_zed.display().to_string()],
    )?;
    assert_eq!(nc, 0, "native check failed: {nerr}");
    assert_eq!(wout, nout, "WASI vs Native check summary diverged");
    assert!(wout.starts_with("ok: functions=2 "));

    // 3. fmt parity on real zed/selfhost/stage1_driver/fmt.zed: WASI == Native
    let rel_fmt = "zed/selfhost/stage1_driver/fmt.zed";
    let (wfc, wfout, wferr) = run_cmd(
        Path::new("wasmtime"),
        &[
            "run".into(),
            repo_dir_flag,
            wpath.clone(),
            "fmt".into(),
            rel_fmt.into(),
        ],
    )?;
    assert_eq!(wfc, 0, "wasi fmt failed: {wferr}");
    let (nfc, nfout, nferr) = run_cmd(
        &comp.native_path,
        &["fmt".into(), canon_repo.join(rel_fmt).display().to_string()],
    )?;
    assert_eq!(nfc, 0, "native fmt failed: {nferr}");
    assert_eq!(wfout, nfout, "WASI vs Native fmt output diverged");

    assert_wasi_emit_parity(comp, out_dir.path(), &valid_zed, &dir_flag, &wpath)?;
    assert_wasi_negative_controls(&dir_flag, &wpath)
}

fn assert_wasi_emit_parity(
    comp: &BuiltCompilers,
    out_dir: &Path,
    valid_zed: &Path,
    dir_flag: &str,
    wpath: &str,
) -> TestRes {
    let (wec, weout, weerr) = run_cmd(
        Path::new("wasmtime"),
        &[
            "run".into(),
            dir_flag.into(),
            wpath.into(),
            "emit-summary".into(),
            "sample_ok.zed".into(),
        ],
    )?;
    assert_eq!(wec, 0, "wasi emit-summary failed: {weerr}");
    let obj_out = out_dir.join("sample_ok.o");
    let (nec, neout, neerr) = run_cmd(
        &comp.native_path,
        &[
            "emit-obj".into(),
            valid_zed.display().to_string(),
            obj_out.display().to_string(),
        ],
    )?;
    assert_eq!(nec, 0, "native emit-obj failed: {neerr}");
    let native_obj_len = fs::metadata(&obj_out)?.len();
    assert!(
        weout.contains(&format!("compiled {native_obj_len} ELF64 bytes")),
        "WASI ELF64 byte count mismatch: wasi={weout:?}, native={neout:?} ({native_obj_len} B)"
    );
    Ok(())
}

fn assert_wasi_negative_controls(dir_flag: &str, wpath: &str) -> TestRes {
    let (bc, bout, berr) = run_cmd(
        Path::new("wasmtime"),
        &[
            "run".into(),
            dir_flag.into(),
            wpath.into(),
            "check".into(),
            "sample_bad.zed".into(),
        ],
    )?;
    assert_ne!(bc, 0, "invalid .zed MUST fail non-zero under WASI");
    assert!(bout.is_empty() && !berr.is_empty());

    let (mc, _, merr) = run_cmd(
        Path::new("wasmtime"),
        &[
            "run".into(),
            dir_flag.into(),
            wpath.into(),
            "check".into(),
            "does_not_exist.zed".into(),
        ],
    )?;
    assert_ne!(mc, 0);
    assert!(merr.contains("file not found:"), "stderr={merr:?}");

    let (uc, _, uerr) = run_cmd(
        Path::new("wasmtime"),
        &["run".into(), wpath.into(), "bogus-cmd".into()],
    )?;
    assert_eq!(uc, 2);
    assert!(uerr.contains("usage:"), "stderr={uerr:?}");
    Ok(())
}

fn measure_batch(
    prog: &Path,
    base_args: &[String],
    files: &[String],
) -> TestRes<(u128, u64, WorkMetric, usize)> {
    let run_once = || -> TestRes<usize> {
        let mut total_out = 0usize;
        for f in files {
            let mut args = base_args.to_vec();
            args.push(f.clone());
            let (code, out, err) = run_cmd(prog, &args)?;
            assert_eq!(code, 0, "bench cmd failed on {f}: {err}");
            total_out += out.len();
        }
        Ok(total_out)
    };
    let expected_bytes = run_once()?;
    let mut walls = [0u128; 3];
    for slot in &mut walls {
        let t0 = Instant::now();
        let n = run_once()?;
        assert_eq!(n, expected_bytes);
        *slot = t0.elapsed().as_nanos();
    }
    walls.sort_unstable();
    let (pmu_bytes, sample) = measure_with_threads(|| black_box(run_once().unwrap_or(0)))?;
    assert_eq!(pmu_bytes, expected_bytes);
    Ok((walls[1], sample.work, sample.metric, expected_bytes))
}

#[test]
fn t03_wasi_full_compiler_vs_native_pmu_benchmark() -> TestRes {
    let comp = shared_compilers()?;
    let rel_files: Vec<String> = [
        "zed/selfhost/stage1_driver/fmt.zed",
        "zed/selfhost/stage1_driver/classify.zed",
        "zed/selfhost/stage1_driver/closure_plan.zed",
        "zed/selfhost/span/types.zed",
        "zed/selfhost/codegen/rt_archive.zed",
        "zed/selfhost/codegen/rt_archive_src.zed",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let canon_repo = fs::canonicalize(repo_root())?;
    let repo_dir_flag = format!("--dir={}", canon_repo.display());
    let abs_files: Vec<String> = rel_files
        .iter()
        .map(|r| canon_repo.join(r).display().to_string())
        .collect();
    let total_src_bytes: usize = abs_files
        .iter()
        .map(|p| fs::metadata(p).map_or(0, |m| m.len() as usize))
        .sum();

    let (nat_ns, nat_work, nat_metric, nat_out) =
        measure_batch(&comp.native_path, &["fmt".into()], &abs_files)?;
    let (jit_ns, jit_work, jit_metric, jit_out) = measure_batch(
        Path::new("wasmtime"),
        &[
            "run".into(),
            repo_dir_flag.clone(),
            comp.wasm_path.display().to_string(),
            "fmt".into(),
        ],
        &rel_files,
    )?;
    let (aot_ns, aot_work, aot_metric, aot_out) = measure_batch(
        Path::new("wasmtime"),
        &[
            "run".into(),
            "--allow-precompiled".into(),
            repo_dir_flag,
            comp.cwasm_path.display().to_string(),
            "fmt".into(),
        ],
        &rel_files,
    )?;
    assert_eq!(nat_out, jit_out, "Native vs WASI-JIT output byte mismatch");
    assert_eq!(nat_out, aot_out, "Native vs WASI-AOT output byte mismatch");

    let wall_ratio = |ns: u128| ns as f64 / nat_ns.max(1) as f64;
    let work_ratio = |w: u64| w as f64 / nat_work.max(1) as f64;
    println!(
        "\n### Full Pure-Zed Compiler WASI vs. Native Benchmark (6 real modules, {total_src_bytes} B total, fmt pipeline)"
    );
    println!(
        "| Engine | Artifact Size (B) | Wall (ms) | Wall vs Native | Work ({nat_metric:?}) | Work vs Native | Output Bytes |"
    );
    println!("| --- | ---: | ---: | ---: | ---: | ---: | ---: |");
    println!(
        "| Native AOT `stage1` ELF | {} | {:.2} | 1.00x | {nat_work} | 1.00x | {nat_out} |",
        comp.native_size,
        nat_ns as f64 / 1e6
    );
    println!(
        "| WASI `zedc.wasm` (wasmtime JIT) | {} | {:.2} | {:.2}x | {jit_work} ({jit_metric:?}) | {:.2}x | {jit_out} |",
        comp.wasm_size,
        jit_ns as f64 / 1e6,
        wall_ratio(jit_ns),
        work_ratio(jit_work)
    );
    println!(
        "| WASI `zedc.cwasm` (wasmtime AOT) | {} | {:.2} | {:.2}x | {aot_work} ({aot_metric:?}) | {:.2}x | {aot_out} |\n",
        comp.cwasm_size,
        aot_ns as f64 / 1e6,
        wall_ratio(aot_ns),
        work_ratio(aot_work)
    );
    Ok(())
}
