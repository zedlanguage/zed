//! Hardware-PMU scaling runners (`Host zedc` and `Native AOT ELF vs. WASI`) and
//! Markdown decision-table renderer for `r10_wasi_vs_native_compile_bench`.

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use zed_benchkit::{
    BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, WorkExpectation,
    WorkMetric, black_box, check_scaling, measure_with_threads,
};
use zed_codegen::wasm::{WasmHost, compile_wasm};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};

use super::artifacts::{
    BenchRes, build_and_validate_wasi_wasm, compile_and_build_native_elf, precompile_wasi_cwasm,
    probe_cmd_wall_rss, read_self_vm_hwm_kib,
};
use super::kernel::{RealWorkload, cli_kernel_source};

pub struct EngineRow {
    pub engine: String,
    pub work_1x: u64,
    pub work_8x: u64,
    pub scale_ratio: f64,
    pub wall_ms_8x: f64,
    pub rss_kib_8x: u64,
    pub binary_bytes: usize,
    pub ratio_vs_native_pct: f64,
}

fn no_prelude_cfg() -> CompileConfig {
    CompileConfig {
        use_prelude: false,
        ..CompileConfig::default()
    }
}

pub fn run_command_expect_ok(program: &Path, args: &[String]) -> BenchRes<String> {
    let out = Command::new(program).args(args).output()?;
    if !out.status.success() {
        return Err(format!(
            "{} failed ({:?}): {}",
            program.display(),
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}

pub fn require_hardware_pmu_if_env(rep: &ScalingReport) {
    let req = std::env::var_os("ZED_BENCH_REQUIRE_PMU")
        .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
    if req {
        assert_eq!(
            rep.metric,
            WorkMetric::RetiredInstructions,
            "{}: expected RetiredInstructions under ZED_BENCH_REQUIRE_PMU=1",
            rep.name
        );
    }
}

fn assert_linear_report(rep: &ScalingReport, min_work: f64) -> BenchRes {
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    const {
        assert!(PREFERRED_RATIO < HARD_LIMIT_RATIO);
    }
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{}: work_ratio {:.3}x exceeded preferred {:.1}x (metric={:?})",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO,
        rep.metric
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes_ratio {:.3}x exceeded preferred {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn build_multi_module_batch_src(num_fns: usize) -> String {
    let mut src = String::with_capacity(num_fns * 96);
    for i in 0..num_fns {
        let _ = writeln!(
            src,
            "mod_pass_{i}(x: int) -> int = bitAnd(bitXor(x + {i}, 2166136261) * 16777619, 4294967295);"
        );
    }
    let _ = writeln!(src, "main() -> int = mod_pass_{}(42);", num_fns - 1);
    src
}

fn prefix_args(prefix: &[&str], tail: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(prefix.len() + tail.len());
    out.extend(prefix.iter().map(|s| (*s).to_owned()));
    out.extend(tail.iter().cloned());
    out
}

fn probe_real_selfhost_pmu(workload: &RealWorkload) -> BenchRes {
    let (checked_count, sample) = measure_with_threads(|| {
        let mut count = 0usize;
        for (i, src) in workload.sources.iter().enumerate() {
            let name = format!("selfhost_{i}.zed");
            if let Ok(u) = compile_source_with_mode(
                &name,
                black_box(src),
                no_prelude_cfg(),
                SyntaxMode::DotAssign,
            ) && u.elaborated().is_some()
            {
                count += 1;
            }
        }
        black_box(count)
    })?;
    assert!(
        sample.work > 0,
        "real selfhost PMU probe recorded zero work (checked={checked_count})"
    );
    Ok(())
}

fn scale_host_compile_pipeline(
    name: &str,
    small_src: &str,
    large_src: &str,
    emit_wasi: bool,
) -> BenchRes<ScalingReport> {
    let rep = check_scaling(
        name,
        16,
        2,
        |n| if n == 16 { small_src } else { large_src },
        |src| {
            let Ok(u) = compile_source_with_mode(
                "host_batch.zed",
                black_box(src),
                no_prelude_cfg(),
                SyntaxMode::DotAssign,
            ) else {
                return 0usize;
            };
            if emit_wasi {
                let Some(elab) = u.elaborated() else { return 0 };
                let w = compile_wasm(&elab.module, &u.interner, u.atoms, WasmHost::Wasi);
                black_box(w.map_or(0, |b| b.len()))
            } else {
                let Some(res) = u.residual() else { return 0 };
                let jit = JitModule::compile(
                    &res.residual_module,
                    &res.residual_rc_plan,
                    JitConfig {
                        atoms: u.atoms,
                        opt_level: OptLevel::Speed,
                        ..JitConfig::default()
                    },
                );
                black_box(jit.map_or(0, |_| res.residual_module.funcs.len()))
            }
        },
    )?;
    require_hardware_pmu_if_env(&rep);
    assert_linear_report(&rep, 4.0)?;
    Ok(rep)
}

pub fn measure_host_zedc_pipelines(
    workload: &RealWorkload,
    tmp_dir: &Path,
) -> BenchRes<(EngineRow, EngineRow)> {
    let small_src = build_multi_module_batch_src(16);
    let large_src = build_multi_module_batch_src(128);
    let jit_rep = scale_host_compile_pipeline("host_zedc_jit", &small_src, &large_src, false)?;
    let wasi_rep = scale_host_compile_pipeline("host_zedc_wasi", &small_src, &large_src, true)?;
    probe_real_selfhost_pmu(workload)?;

    let t0 = Instant::now();
    let (_, host_elf) =
        compile_and_build_native_elf("host_aot", &large_src, &tmp_dir.join("host_batch_aot"))?;
    let host_wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let t_wasi = Instant::now();
    let wasi_unit = compile_source_with_mode(
        "host_wasi_size.zed",
        &large_src,
        no_prelude_cfg(),
        SyntaxMode::DotAssign,
    )?;
    let wasi_bytes = build_and_validate_wasi_wasm(
        "host_wasi_size",
        &wasi_unit,
        &tmp_dir.join("host_batch.wasm"),
    )?;
    let wasi_wall_ms = t_wasi.elapsed().as_secs_f64() * 1000.0;
    let host_rss = read_self_vm_hwm_kib();

    let jit_row = EngineRow {
        engine: "Host zedc (Compile + JIT/AOT)".to_owned(),
        work_1x: jit_rep.work_small,
        work_8x: jit_rep.work_large,
        scale_ratio: jit_rep.work_ratio,
        wall_ms_8x: host_wall_ms,
        rss_kib_8x: host_rss,
        binary_bytes: host_elf.len(),
        ratio_vs_native_pct: 100.0,
    };
    let wasi_row = EngineRow {
        engine: "Host zedc (Compile + WASI Emit)".to_owned(),
        work_1x: wasi_rep.work_small,
        work_8x: wasi_rep.work_large,
        scale_ratio: wasi_rep.work_ratio,
        wall_ms_8x: wasi_wall_ms,
        rss_kib_8x: host_rss,
        binary_bytes: wasi_bytes.len(),
        ratio_vs_native_pct: (wasi_rep.work_large as f64 / jit_rep.work_large as f64) * 100.0,
    };
    Ok((jit_row, wasi_row))
}

fn scale_child_engine(
    name: &str,
    program: &Path,
    args_1x: &[String],
    args_8x: &[String],
    min_work: f64,
) -> BenchRes<ScalingReport> {
    let mut failed: Option<String> = None;
    let rep = check_scaling(
        name,
        2,
        3,
        |n| if n == 2 { args_1x } else { args_8x },
        |args| match run_command_expect_ok(program, black_box(args)) {
            Ok(out) => black_box(out.len()),
            Err(err) => {
                failed = Some(err.to_string());
                0
            }
        },
    )?;
    if let Some(err) = failed {
        return Err(err.into());
    }
    require_hardware_pmu_if_env(&rep);
    assert_linear_report(&rep, min_work)?;
    Ok(rep)
}

fn row_from_child(
    label: &str,
    rep: &ScalingReport,
    wall_ms_8x: f64,
    rss_kib_8x: u64,
    binary_bytes: usize,
    baseline_work_8x: u64,
) -> EngineRow {
    EngineRow {
        engine: label.to_owned(),
        work_1x: rep.work_small,
        work_8x: rep.work_large,
        scale_ratio: rep.work_ratio,
        wall_ms_8x,
        rss_kib_8x,
        binary_bytes,
        ratio_vs_native_pct: (rep.work_large as f64 / baseline_work_8x as f64) * 100.0,
    }
}

pub fn measure_kernel_native_vs_wasi(
    workload: &RealWorkload,
    tmp_dir: &Path,
) -> BenchRes<(EngineRow, EngineRow, EngineRow)> {
    let cli_src = cli_kernel_source();
    let native_exe = tmp_dir.join("zed_kernel_native");
    let (unit, native_elf) = compile_and_build_native_elf("cli_kernel", &cli_src, &native_exe)?;
    let wasm_path = tmp_dir.join("zed_kernel.wasm");
    let wasm_bytes = build_and_validate_wasi_wasm("cli_kernel", &unit, &wasm_path)?;
    let cwasm_path = tmp_dir.join("zed_kernel.cwasm");
    let cwasm_size = precompile_wasi_cwasm(&wasm_path, &cwasm_path)?;

    let native_1x = prefix_args(&["2"], &workload.sources);
    let native_8x = prefix_args(&["16"], &workload.sources);
    let wasm_s = wasm_path.display().to_string();
    let cwasm_s = cwasm_path.display().to_string();
    let cold_1x = prefix_args(&["run", &wasm_s], &native_1x);
    let cold_8x = prefix_args(&["run", &wasm_s], &native_8x);
    let aot_1x = prefix_args(&["run", "--allow-precompiled", &cwasm_s], &native_1x);
    let aot_8x = prefix_args(&["run", "--allow-precompiled", &cwasm_s], &native_8x);
    let wt = Path::new("wasmtime");

    let (nat_1x_out, _, _) = probe_cmd_wall_rss(&native_exe, &native_1x)?;
    let (nat_8x_out, nat_wall, nat_rss) = probe_cmd_wall_rss(&native_exe, &native_8x)?;
    let (cold_1x_out, _, _) = probe_cmd_wall_rss(wt, &cold_1x)?;
    let (cold_8x_out, cold_wall, cold_rss) = probe_cmd_wall_rss(wt, &cold_8x)?;
    let (aot_1x_out, _, _) = probe_cmd_wall_rss(wt, &aot_1x)?;
    let (aot_8x_out, aot_wall, aot_rss) = probe_cmd_wall_rss(wt, &aot_8x)?;
    assert_eq!(nat_1x_out, cold_1x_out, "1x native != wasi(cold)");
    assert_eq!(nat_1x_out, aot_1x_out, "1x native != wasi(precompiled)");
    assert_eq!(nat_8x_out, cold_8x_out, "8x native != wasi(cold)");
    assert_eq!(nat_8x_out, aot_8x_out, "8x native != wasi(precompiled)");
    assert_ne!(nat_1x_out, nat_8x_out, "1x and 8x digests must differ");

    let nat_rep = scale_child_engine(
        "kernel_native_elf",
        &native_exe,
        &native_1x,
        &native_8x,
        5.0,
    )?;
    let cold_rep = scale_child_engine("kernel_wasi_cold", wt, &cold_1x, &cold_8x, 4.0)?;
    let aot_rep = scale_child_engine("kernel_wasi_cwasm", wt, &aot_1x, &aot_8x, 5.0)?;
    let base = nat_rep.work_large;
    Ok((
        row_from_child(
            "Pure-Zed Kernel — Native AOT ELF (<1MB)",
            &nat_rep,
            nat_wall,
            nat_rss,
            native_elf.len(),
            base,
        ),
        row_from_child(
            "Pure-Zed Kernel — WASI (wasmtime cold)",
            &cold_rep,
            cold_wall,
            cold_rss,
            wasm_bytes.len(),
            base,
        ),
        row_from_child(
            "Pure-Zed Kernel — WASI (wasmtime precompiled)",
            &aot_rep,
            aot_wall,
            aot_rss,
            cwasm_size,
            base,
        ),
    ))
}

pub fn print_decision_table(workload: &RealWorkload, rows: &[EngineRow]) {
    eprintln!("\n### WASI vs. Native Hardware-PMU Compile-Speed Decision Table");
    eprintln!(
        "- Workload: `{}` (selfhost={}, zed/tests={}, total={} bytes/pass)",
        workload.label, workload.selfhost_count, workload.zed_tests_count, workload.total_bytes
    );
    eprintln!(
        "| Execution Engine | 1x RetiredInstr | 8x RetiredInstr | 8x/1x Scale | Wall ms (8x) | Peak RSS (KiB) | Artifact Size (B) | Ratio vs. Native (%) | Within 5–15% Threshold? |"
    );
    eprintln!("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |");
    for r in rows {
        let overhead = r.ratio_vs_native_pct - 100.0;
        let verdict = if (r.ratio_vs_native_pct - 100.0).abs() < 0.05 {
            "Baseline (Native)".to_owned()
        } else if overhead <= 15.0 {
            format!("YES ({overhead:+.1}%)")
        } else {
            format!("NO ({overhead:+.1}% > 15% -> ship 6 native + WASI)")
        };
        eprintln!(
            "| {} | {} | {} | {:.2}x | {:.2} | {} | {} | {:.1}% | {} |",
            r.engine,
            r.work_1x,
            r.work_8x,
            r.scale_ratio,
            r.wall_ms_8x,
            r.rss_kib_8x,
            r.binary_bytes,
            r.ratio_vs_native_pct,
            verdict
        );
    }
    eprintln!();
}
