//! Hardware-PMU `1x -> 8x` scaling benchmarks for multi-unit `zed.manifest`
//! workspace compilation and pre-compiled `CompiledUnit` differential verification
//! (`verify_unit_differential` / `entry_arity`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r9_diff_interp_multi_unit_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, assert_bytes_ratio, black_box, check_scaling, check_scaling_allocating,
};
use zed_driver::{
    CompiledUnit, MiddleEndLevel, OracleConfig, PackageConfig, SyntaxMode, compile_workspace_file,
    entry_arity, verify_unit_differential,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempWorkspace {
    dir: PathBuf,
    entry: PathBuf,
}

impl TempWorkspace {
    fn create(tag: &str, mod_count: usize) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-diff-interp-scale-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        fs::write(
            dir.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;

        let mut imports = String::new();
        let mut expr = String::from("0");
        for i in 0..mod_count {
            let mod_name = format!("m_{i:03}");
            let fn_name = format!("f_{i:03}");
            let body = format!("{fn_name}(x: int) -> int = (x + {}) * 2 - {};\n", i + 1, i);
            fs::write(dir.join(format!("{mod_name}.zed")), body)?;
            imports.push_str(&format!("import {mod_name}.{{{fn_name}}};\n"));
            expr.push_str(&format!(" + {fn_name}({i})"));
        }
        let entry = dir.join("main.zed");
        fs::write(&entry, format!("{imports}main() -> int = {expr};\n"))?;
        Ok(Self { dir, entry })
    }

    fn entry_path(&self) -> &Path {
        &self.entry
    }
}

impl Drop for TempWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn assert_linear(rep: &ScalingReport) {
    println!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "{}: work_ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= HARD_LIMIT_RATIO,
            "{}: bytes_ratio {br:.2}x exceeded {HARD_LIMIT_RATIO:.2}x",
            rep.name
        );
    }
}

#[test]
fn r9_diff_interp_multi_unit_pmu_scaling_and_negative_controls() -> BenchRes {
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        middle_end: MiddleEndLevel::Off,
        ..PackageConfig::default()
    };

    // 1. Sanity-verify 4-way differential parity on both 1x (8 modules) and 8x (64 modules)
    //    multi-unit `zed.manifest` workspaces.
    let ws_small = TempWorkspace::create("parity_small", 8)?;
    let mut compiled_small = compile_workspace_file(ws_small.entry_path(), cfg)?;
    assert!(
        !compiled_small.has_errors(),
        "{:?}",
        compiled_small.diagnostics
    );
    let u_small = compiled_small
        .compiled
        .as_mut()
        .ok_or("missing small unit")?;
    let rep_small = verify_unit_differential(
        "scale_small_4way",
        u_small,
        &OracleConfig {
            middle_end: MiddleEndLevel::Off,
            ..OracleConfig::default()
        },
    )?;
    assert_eq!(rep_small.kernel_canonical, rep_small.aot_canonical);
    assert!(rep_small.aot_size_bytes < 1_000_000);

    let ws_large = TempWorkspace::create("parity_large", 64)?;
    let mut compiled_large = compile_workspace_file(ws_large.entry_path(), cfg)?;
    assert!(
        !compiled_large.has_errors(),
        "{:?}",
        compiled_large.diagnostics
    );
    let u_large = compiled_large
        .compiled
        .as_mut()
        .ok_or("missing large unit")?;
    let rep_large = verify_unit_differential(
        "scale_large_4way",
        u_large,
        &OracleConfig {
            middle_end: MiddleEndLevel::Off,
            ..OracleConfig::default()
        },
    )?;
    assert_eq!(rep_large.kernel_canonical, rep_large.aot_canonical);
    assert!(rep_large.aot_size_bytes < 1_000_000);

    // 2. Measure multi-unit workspace compilation + entry arity dispatch at 1x (8) -> 8x (64)
    //    with all filesystem setup outside the measured closure (`MustAllocate`).
    let ws_compile_rep = check_scaling_allocating(
        "r9_multi_unit_workspace_compile_8_to_64",
        8,
        3,
        |n| TempWorkspace::create("ws", n).expect("create temp workspace"),
        |ws_dir| {
            let ws = compile_workspace_file(ws_dir.entry_path(), cfg).expect("compile ws");
            assert!(!ws.has_errors());
            let arity = ws.compiled.as_ref().and_then(|u| entry_arity(u, true));
            black_box(arity)
        },
    )?;
    assert_linear(&ws_compile_rep);

    // 3. Measure zero-allocation O(n) repeated `entry_arity` queries on pre-compiled unit
    //    (512 -> 4096 calls, `ExpectZero`: 0 -> 0 B).
    let unit_ref: &CompiledUnit = compiled_large
        .compiled
        .as_ref()
        .ok_or("missing compiled unit")?;
    let arity_query_rep = check_scaling(
        "r9_entry_arity_query_zero_alloc_512_to_4096",
        512,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for _ in 0..n {
                acc = acc.wrapping_add(entry_arity(unit_ref, true).unwrap_or(99));
            }
            black_box(acc)
        },
    )?;
    assert_bytes_ratio(&arity_query_rep, BytesExpectation::ExpectZero)?;
    assert_linear(&arity_query_rep);
    assert_eq!(arity_query_rep.bytes_small, 0);
    assert_eq!(arity_query_rep.bytes_large, 0);

    // 4. Negative controls: prove quadratic work and unexpected allocation fail closed.
    let quad = check_scaling(
        "r9_diff_interp_quadratic_negative_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            println!("[scaling] quadratic negative control rejected at {ratio:.2}x");
            assert!(ratio > HARD_LIMIT_RATIO);
        }
        other => {
            return Err(format!(
                "expected WorkLimitExceeded on quadratic negative control, got {other:?}"
            )
            .into());
        }
    }

    let alloc_rep = check_scaling(
        "r9_diff_interp_expect_zero_negative_control",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let unexpected = assert_bytes_ratio(&alloc_rep, BytesExpectation::ExpectZero);
    assert!(
        matches!(unexpected, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation negative control, got {unexpected:?}"
    );
    Ok(())
}
