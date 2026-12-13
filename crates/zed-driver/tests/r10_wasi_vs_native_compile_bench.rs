//! Hardware-PMU WASI vs. Native compile-speed benchmark harness, 4-way + WASI
//! differential parity, `1x -> 8x` dual-metric scaling, and fail-closed negative
//! controls (`ZED_BENCH_REQUIRE_PMU=1`).

#![forbid(unsafe_code)]

#[path = "r10_wasi_vs_native_compile_bench/artifacts.rs"]
mod artifacts;
#[path = "r10_wasi_vs_native_compile_bench/kernel.rs"]
mod kernel;
#[path = "r10_wasi_vs_native_compile_bench/runner.rs"]
mod runner;

use std::fs;
use std::path::Path;
use std::process::Command;

use artifacts::{
    BenchRes, TempDirGuard, build_and_validate_wasi_wasm, compile_and_build_native_elf,
};
use kernel::{discover_real_workloads, parity_kernel_source};
use runner::{
    measure_host_zedc_pipelines, measure_kernel_native_vs_wasi, print_decision_table,
    require_hardware_pmu_if_env, run_command_expect_ok,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, WorkMetric,
    black_box, check_scaling, enforce_pmu_policy, keep,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const O1_CAP: f64 = 1.5;
const OLOGN_CAP: f64 = 2.0;

fn verify_jit_zero_leaks(unit: &zed_driver::CompiledUnit, want_int: &str) -> BenchRes {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main sym")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let jit_val = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let jit_int = jit_val
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("JIT main did not return int")?;
    ctx.heap.release(jit_val)?;
    assert_eq!(ctx.heap.live_objects(), 0, "JIT heap leak detected");
    assert_eq!(jit_int.to_string(), want_int);
    Ok(())
}

fn verify_wasi_tamper_controls(tmp: &Path, src: &str, wasm: &[u8], want_int: &str) -> BenchRes {
    let bad_wasm = tmp.join("corrupt.wasm");
    let mut mutated = wasm.to_vec();
    mutated[0] ^= 0xFF;
    fs::write(&bad_wasm, &mutated)?;
    let bad_val = Command::new("wasm-validate").arg(&bad_wasm).output()?;
    assert!(
        !bad_val.status.success(),
        "wasm-validate must reject corrupted Wasm magic"
    );

    let tampered_src = src.replace("add_mix(7, 8)", "add_mix(7, 9)");
    let tampered_unit = compile_source_with_mode(
        "r10_tampered",
        &tampered_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let tampered_wasm = tmp.join("tampered.wasm");
    let _ = build_and_validate_wasi_wasm("r10_tampered", &tampered_unit, &tampered_wasm)?;
    let tampered_out = run_command_expect_ok(
        Path::new("wasmtime"),
        &["run".to_owned(), tampered_wasm.display().to_string()],
    )?;
    assert_ne!(
        tampered_out, want_int,
        "1-char source mutation must change WASI digest"
    );
    Ok(())
}

#[test]
fn t01_four_way_and_wasi_parity_plus_tamper_controls() -> BenchRes {
    let src = parity_kernel_source();
    let rep = verify_differential_with_mode(
        "r10_wasi_kernel_parity",
        &src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let want_int = rep
        .aot_canonical
        .strip_prefix("int:")
        .ok_or("expected int canonical output")?;

    let tmp = TempDirGuard::new("parity")?;
    let (unit, elf) =
        compile_and_build_native_elf("r10_parity", &src, &tmp.path().join("kernel_parity_elf"))?;
    assert!((elf.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    verify_jit_zero_leaks(&unit, want_int)?;

    let wasm_path = tmp.path().join("kernel_parity.wasm");
    let wasm = build_and_validate_wasi_wasm("r10_parity", &unit, &wasm_path)?;
    let wasi_out = run_command_expect_ok(
        Path::new("wasmtime"),
        &["run".to_owned(), wasm_path.display().to_string()],
    )?;
    assert_eq!(wasi_out, want_int, "native != wasi parity mismatch");
    verify_wasi_tamper_controls(tmp.path(), &src, &wasm, want_int)?;
    eprintln!(
        "t01 parity PASS: kernel=pre_pe=post_pe=aot=wasi={want_int} elf={}B wasm={}B live_objects=0",
        elf.len(),
        wasm.len()
    );
    Ok(())
}

#[test]
fn t02_wasi_vs_native_compile_speed_pmu_benchmark_and_decision_table() -> BenchRes {
    let workload = discover_real_workloads()?;
    let tmp = TempDirGuard::new("bench")?;
    let (host_jit, host_wasi) = measure_host_zedc_pipelines(&workload, tmp.path())?;
    let (kern_nat, kern_wasi_cold, kern_wasi_aot) =
        measure_kernel_native_vs_wasi(&workload, tmp.path())?;
    let rows = [host_jit, host_wasi, kern_nat, kern_wasi_cold, kern_wasi_aot];
    print_decision_table(&workload, &rows);
    Ok(())
}

fn validate_artifact_magic_o1(buf: &[u8]) -> u8 {
    let magic_ok = buf.starts_with(b"\x7fELF") || buf.starts_with(b"\0asm");
    let tail = buf.get(4..8).map_or(0u8, |s| s[0] ^ s[3]);
    u8::from(magic_ok).wrapping_add(tail)
}

fn run_sublinear_probes() -> BenchRes<ScalingReport> {
    let o1_rep = check_scaling(
        "artifact_magic_probe_o1",
        4_096,
        9,
        |n| {
            let mut v = vec![0u8; n];
            v[..4].copy_from_slice(b"\0asm");
            v[4] = 1;
            v
        },
        |buf| {
            let mut acc = 0u8;
            for _ in 0..2_000 {
                acc = acc.wrapping_add(validate_artifact_magic_o1(black_box(buf.as_slice())));
            }
            black_box(acc)
        },
    )?;
    require_hardware_pmu_if_env(&o1_rep);
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    let ologn_rep = check_scaling(
        "artifact_digest_table_bsearch_ologn",
        1_024,
        9,
        |n| {
            (0..n as u64)
                .map(|i| i.wrapping_mul(17) + 3)
                .collect::<Vec<_>>()
        },
        |table| {
            let mut hits = 0usize;
            let len = table.len() as u64;
            for k in 0..512u64 {
                let target = ((k.wrapping_mul(97)) % len).wrapping_mul(17) + 3;
                if table.binary_search(&black_box(target)).is_ok() {
                    hits += 1;
                }
            }
            keep(table);
            black_box(hits)
        },
    )?;
    require_hardware_pmu_if_env(&ologn_rep);
    ologn_rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: OLOGN_CAP,
    })?;
    ologn_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(o1_rep)
}

#[test]
fn t03_o1_ologn_and_fail_closed_negative_controls() -> BenchRes {
    let o1_rep = run_sublinear_probes()?;

    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut sum = 0usize;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add(black_box(i.wrapping_mul(j)));
                }
            }
            black_box(sum)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(|x| black_box(x + 1)).collect();
            keep(&v);
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        o1_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    let lin_rep = check_scaling(
        "neg_ctrl_linear_not_sublinear",
        2_048,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                acc = acc.wrapping_add(black_box(i ^ 0x55AA));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    assert!(matches!(
        o1_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));
    assert!(matches!(
        enforce_pmu_policy("neg_ctrl_pmu", WorkMetric::WallNanos, true),
        Err(BenchError::PmuUnavailable { .. })
    ));
    Ok(())
}
