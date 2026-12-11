//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks (`RetiredInstructions` and
//! `CountingAllocator`) and fail-closed negative controls for `zed_driver::pure_zed_be`
//! and `zed_driver::agent_targets` (`R9-02c/pure-zed-be`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, keep,
};
use zed_driver::pure_zed_be::{
    check_pure_zed_entry_frontend, discover_or_build_pure_zed_compiler, emit_pure_zed_object,
};
use zed_driver::{
    PureZedConfig, ToolchainReadiness, find_backend_spec, find_target_spec,
    validate_target_with_toolchain,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_pz_scale_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Synthesizes a valid `DotAssign` `.zed` module with `n` distinct functions strictly
/// outside measured closures.
fn synth_n_fn_source(n: usize) -> String {
    let mut out = String::with_capacity(n * 224 + 64);
    for i in 0..n {
        let _ = writeln!(
            out,
            "fn_{i}(x: int, y: int) -> int {{\n  base = if x > y then x * 3 + {i} else y * 2 + 1;\n  acc = loop {{\n    initial k = 0;\n    initial s = base;\n    while k < 4;\n    s' = s + k + 1;\n    k' = k + 1;\n    s\n  }};\n  acc + x - y\n}}\n"
        );
    }
    let last = n.saturating_sub(1);
    let _ = writeln!(out, "main() -> int = fn_{last}(7, 3);");
    out
}

struct PureZedFileFixture {
    _dir: TempDirGuard,
    entry: PathBuf,
    cfg: PureZedConfig,
}

impl PureZedFileFixture {
    fn new(n_fns: usize, compiler_bin: PathBuf) -> Self {
        let dir = TempDirGuard::new("prog").ok();
        assert!(dir.is_some(), "failed to allocate fixture dir");
        let Some(dir) = dir else {
            unreachable!();
        };
        let entry = dir.0.join("bench_prog.zed");
        let wrote = fs::write(&entry, synth_n_fn_source(n_fns));
        assert!(wrote.is_ok(), "failed to write fixture source");
        Self {
            _dir: dir,
            entry,
            cfg: PureZedConfig {
                compiler_bin_override: Some(compiler_bin),
                ..PureZedConfig::default()
            },
        }
    }
}

fn assert_report(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_pure_zed_backend_cli_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
    Ok(())
}

#[test]
fn pure_zed_be_pmu_scaling_and_negative_controls() -> TestRes {
    // Pre-warm/reuse persistent content-hashed pure-Zed compiler strictly OUTSIDE measured closures!
    let compiler = discover_or_build_pure_zed_compiler(&PureZedConfig::default())?;
    let compiler_bin = compiler.compiler_bin;

    // 1. End-to-end `pure_zed_be::emit_pure_zed_object` scaling (`12 -> 96` functions, 8x):
    //    Step 1 frontend check + hermetic `emit-obj` subprocess (inherited PMU instructions) +
    //    ELF64 object validation (`<= 9.0x` RetiredInstructions & heap bytes).
    let bin_for_emit = compiler_bin.clone();
    let r_emit = check_scaling(
        "pure_zed_be_emit_object_12_to_96_fns",
        12,
        3,
        |n| PureZedFileFixture::new(n, bin_for_emit.clone()),
        |fx| {
            let obj = emit_pure_zed_object(black_box(&fx.entry), black_box(&fx.cfg));
            assert!(obj.is_ok(), "emit_pure_zed_object failed: {obj:?}");
            if let Ok(o) = obj {
                keep(&o.bytes);
                black_box(o.bytes.len() as u64 ^ o.text_bytes ^ o.defined_symbols.len() as u64)
            } else {
                0
            }
        },
    )?;
    r_emit.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_emit,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 2. Step 1 `check_pure_zed_entry_frontend` scaling (`12 -> 96` functions, 8x).
    let r_fe = check_scaling(
        "pure_zed_be_frontend_check_12_to_96_fns",
        12,
        3,
        |n| PureZedFileFixture::new(n, compiler_bin.clone()),
        |fx| {
            let sum = check_pure_zed_entry_frontend(black_box(&fx.entry), black_box(&fx.cfg));
            assert!(sum.is_ok(), "frontend check failed: {sum:?}");
            if let Ok(s) = sum {
                black_box(s.unit_count as u64)
            } else {
                0
            }
        },
    )?;
    r_fe.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_fe,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 3. `O(1)` zero-allocation target/backend lookup & validation (`64 -> 512`, `0 -> 0 B`, `<= 1.5x`).
    let tc = ToolchainReadiness {
        host_arch: "x86_64",
        host_os: "linux",
        active_linker: "ld.lld",
        lld: true,
        mold: false,
        cc: true,
        wasm_ld: true,
        mlir_opt: true,
        verilator: false,
    };
    let targets = ["cpu", "#c_library", "c-library", "cpu", "wasm", "gpu"];
    let backends = [
        "pure-zed",
        "pure-zed",
        "cranelift",
        "mlir-llvm",
        "wami",
        "mlir-llvm",
    ];
    let r_o1 = check_scaling(
        "agent_targets_o1_lookup_and_validate_64_to_512",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for rep in 0..4096usize {
                let idx = (black_box(n).wrapping_add(rep)) % targets.len();
                let t = find_target_spec(black_box(targets[idx]));
                let b = find_backend_spec(black_box(backends[idx]));
                let v = validate_target_with_toolchain(
                    black_box(targets[idx]),
                    Some(black_box(backends[idx])),
                    &tc,
                );
                acc = acc
                    .wrapping_add(t.map_or(0, |s| s.id.len() as u64))
                    .wrapping_add(b.map_or(0, |s| s.id.len() as u64))
                    .wrapping_add(u64::from(v.is_ok()));
            }
            black_box(acc)
        },
    )?;
    assert_report(&r_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 4. Fail-closed negative controls proving every scaling check can fail.
    let quad_err = check_scaling(
        "pure_zed_be_neg_ctrl_quadratic",
        96,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(
                ratio >= HARD_LIMIT_RATIO,
                "expected >= {HARD_LIMIT_RATIO}x, got {ratio:.2}x"
            );
            eprintln!(
                "[r9_pure_zed_backend_cli_scaling] neg_ctrl WorkLimitExceeded caught: {ratio:.2}x"
            );
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    assert!(matches!(
        r_emit.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        r_emit.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
