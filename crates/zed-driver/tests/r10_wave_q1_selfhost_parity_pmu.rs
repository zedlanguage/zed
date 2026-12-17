//! Wave Q1 Selfhost Mirror Parity, 4-Way `< 1 MB` Stripped AOT ELF & Hardware-PMU
//! `1x -> 8x` Scaling Suite (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    build_aot, compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    run_jit, verify_differential_with_mode,
};
use zed_rt::Word;
use zed_rt::dbsp::quant::{DbspQuantKind, DbspWitnessCounter};
use zed_rt::par_fold_quant::{par_bool_words, par_quant_slice, unbounded_frontier_quant};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SELFHOST_PARITY_REL: &str = "zed/selfhost/check/tests_q1/wave_q1_selfhost_parity.zed";

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap_or_else(|_| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.."))
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_q1_selfhost_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn link_selfhost_entry(extra_main: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root();
    let ws = load_workspace_from_file(&root.join(SELFHOST_PARITY_REL), &PackageConfig::default())?;
    let linked = link_workspace_to_source(&ws);
    Ok(format!("{linked}\n{extra_main}\n"))
}

fn assert_scaling_report(rep: &ScalingReport, expect_bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[r10_q1_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
        rep.assert_bytes(expect_bytes).is_ok(),
        "{}: bytes expectation {expect_bytes:?} failed: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    if matches!(expect_bytes, BytesExpectation::MustAllocate)
        && let Some(br) = rep.bytes_ratio
    {
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

#[test]
fn test_01_rust_vs_zed_selfhost_dbsp_and_par_fold_parity() -> TestRes {
    let mut counter = DbspWitnessCounter::new(|k: &i64| (k & 1) == 0);
    let r_empty = i64::from(
        !counter.query(DbspQuantKind::Any)
            && counter.query(DbspQuantKind::All)
            && counter.query(DbspQuantKind::None),
    );
    let r_all_even = i64::from(counter.step_delta(&[(2, 1), (6, 1), (8, 2)], DbspQuantKind::All));
    let r_still_any = i64::from(counter.step_delta(&[(3, 1), (6, -1)], DbspQuantKind::Any));
    let r_now_none = i64::from(counter.step_delta(&[(2, -1), (8, -2)], DbspQuantKind::None));

    let words = [
        Word::bool(true),
        Word::bool(true),
        Word::bool(false),
        Word::bool(true),
    ];
    let r_and = i64::from(par_bool_words(None, true, &words) == Some(false));
    let r_or = i64::from(par_bool_words(None, false, &words) == Some(true));
    let r_slice = i64::from(
        par_quant_slice(None, &[2_i64, 4, 6, 8, 12], true, false, |v| (v & 1) == 0)
            && par_quant_slice(None, &[2_i64, 4, 6, 8, 12], false, true, |v| *v > 10),
    );
    let r_frontier = i64::from(
        unbounded_frontier_quant(0, false, 100, |v| v > 10) == Some(true)
            && unbounded_frontier_quant(0, false, 5, |v| v > 10).is_none(),
    );
    let rust_bits = r_empty
        + (r_all_even << 1)
        + (r_still_any << 2)
        + (r_now_none << 3)
        + (r_and << 4)
        + (r_or << 5)
        + (r_slice << 6)
        + (r_frontier << 7);
    assert_eq!(rust_bits, 255, "Rust oracle sanity check failed");

    let linked = link_selfhost_entry("main() -> int = wave_q1_selfhost_smoke();")?;
    let unit = compile_source_with_mode(
        "r10_q1_rust_vs_zed",
        &linked,
        CompileConfig::default(),
        DotAssign,
    )?;
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.canonical, "int:31", "Zed selfhost smoke mismatch");
    assert_eq!(out.live_objects, 0, "Zed selfhost JIT leaked live objects");
    Ok(())
}

#[test]
fn test_02_four_way_stripped_aot_elf_under_1mb_and_zero_leaks() -> TestRes {
    let linked = link_selfhost_entry("main() -> int = wave_q1_selfhost_smoke();")?;
    let rep = verify_differential_with_mode(
        "r10_q1_selfhost_4way",
        &linked,
        &OracleConfig::default(),
        DotAssign,
    )?;
    let expected = "int:31";
    assert_eq!(rep.kernel_canonical, expected, "kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "pre-PE JIT mismatch");
    assert_eq!(rep.jit_post_pe_canonical, expected, "post-PE JIT mismatch");
    assert_eq!(rep.aot_canonical, expected, "AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let guard = TempDirGuard::new("elf_audit")?;
    let elf_path = guard.0.join("wave_q1_selfhost_smoke");
    let unit = compile_source_with_mode(
        "r10_q1_selfhost_elf",
        &linked,
        CompileConfig::default(),
        DotAssign,
    )?;
    let mut build_cfg = BuildConfig::new(elf_path.clone());
    build_cfg.strip = true;
    let _ = build_aot(&unit, &build_cfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "stripped ELF retained debug sections");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "stripped ELF contained RPATH/RUNPATH"
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "live_objects() != 0");
    eprintln!(
        "[4way] r10_q1_selfhost_4way: canonical={} stripped_elf={} bytes debug={} rpaths=0 live_objects=0",
        rep.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn test_03_hardware_pmu_scaling_1x_to_8x() -> TestRes {
    let rep_delta = check_scaling_allocating(
        "dbsp_witness_apply_delta_on",
        4_096,
        5,
        |n| {
            (0..n as i64)
                .map(|i| (i, if (i & 3) == 0 { 2 } else { 1 }))
                .collect::<Vec<(i64, i64)>>()
        },
        |delta| {
            let mut c = DbspWitnessCounter::new(|k: &i64| (k & 1) == 0);
            c.apply_delta(delta);
            black_box((c.present_count(), c.witness_count()))
        },
    )?;
    assert_scaling_report(&rep_delta, BytesExpectation::MustAllocate, PREFERRED_RATIO);

    let rep_query = check_scaling(
        "dbsp_witness_query_o1",
        4_096,
        7,
        |n| {
            let mut c = DbspWitnessCounter::with_capacity(n, |k: &i64| (k & 1) == 0);
            for i in 0..n as i64 {
                c.apply_entry(i, 1);
            }
            c
        },
        |c| {
            let mut acc = 0_u64;
            for _ in 0..2_048 {
                acc = acc
                    .wrapping_add(u64::from(c.query(DbspQuantKind::Any)))
                    .wrapping_add(u64::from(c.query(DbspQuantKind::All)))
                    .wrapping_add(u64::from(c.query(DbspQuantKind::None)));
            }
            black_box(acc)
        },
    )?;
    assert_scaling_report(&rep_query, BytesExpectation::ExpectZero, 1.5);

    let rep_words = check_scaling(
        "par_bool_words_scan_on",
        4_096,
        7,
        |n| vec![Word::bool(true); n],
        |words| black_box(par_bool_words(None, true, words)),
    )?;
    assert_scaling_report(&rep_words, BytesExpectation::ExpectZero, PREFERRED_RATIO);
    Ok(())
}

#[test]
fn test_04_fail_closed_pmu_negative_controls() -> TestRes {
    let quad_res = check_scaling(
        "neg_ctrl_quadratic",
        128,
        5,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    match quad_res {
        Err(_) => {}
        Ok(rep) => {
            assert!(
                rep.work_ratio > HARD_LIMIT_RATIO,
                "negative control failed: quadratic work_ratio {:.2}x <= {:.1}x",
                rep.work_ratio,
                HARD_LIMIT_RATIO
            );
        }
    }

    let alloc_rep = check_scaling_allocating(
        "neg_ctrl_expect_zero_fails_on_alloc",
        1_024,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "negative control failed: allocating closure passed ExpectZero"
    );

    let zero_rep = check_scaling(
        "neg_ctrl_must_alloc_fails_on_zero",
        2_048,
        5,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s)
        },
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "negative control failed: zero-alloc closure passed MustAllocate"
    );
    Ok(())
}
