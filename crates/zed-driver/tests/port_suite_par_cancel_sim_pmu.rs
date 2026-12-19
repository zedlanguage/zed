//! Pure-Zed test port parity, 1-core == N-core determinism, stripped `< 1 MB` ELF audit, and
//! Core-0 Hardware-PMU `1x -> 8x` scaling harness for `zed/tests/port_rust_suites/par_cancel_sim/**`:
//! - `par_fork_fold_bool_test.zed` (`ParFork`, `ParFold`, parallel scans, `ParBool`)
//! - `cancel_group_test.zed` (`CancelGroup`, `CancelToken`, priority dispatch, `on_interrupt`, race)
//! - `event_loop_bichannel_test.zed` (`EventLoop`, `BiChannel`, `RetainedPort` lifecycle)
//! - `sim_wal_fault_test.zed` (`zedc sim` torn-write WAL fault-injection & `ddmin_shrink`)
//! - `par_cancel_sim_pmu_bench.zed` (`O(1)` + `O(n)` zero-alloc + `O(n)` allocating PMU kernels)

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    build_aot, compile_source_with_mode, discover_zed_files, inspect_elf64,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, HeartbeatConfig, HeartbeatScheduler, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL_DIR: &str = "zed/tests/port_rust_suites/par_cancel_sim";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_port_par_cancel_sim_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn compile_jit_source(label: &str, src: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let unit =
        compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "{label}: compile errors");
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit))
}

fn audit_source_4way_and_stripped_elf(label: &str, src: &str, want: Option<&str>) -> TestRes {
    let report =
        verify_differential_with_mode(label, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(
        report.kernel_canonical, report.jit_pre_pe_canonical,
        "{label}: kernel != pre-PE JIT"
    );
    assert_eq!(
        report.jit_pre_pe_canonical, report.jit_post_pe_canonical,
        "{label}: pre-PE JIT != post-PE JIT"
    );
    assert_eq!(
        report.jit_post_pe_canonical, report.aot_canonical,
        "{label}: post-PE JIT != AOT ELF"
    );
    if let Some(expected) = want {
        assert_eq!(report.aot_canonical, expected, "{label}: output mismatch");
    }

    let (unit, jit) = compile_jit_source(label, src)?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "{label}: heap leak after main()"
    );
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "{label}: unique poison trips after main()"
    );

    let elf_path = temp_elf_path(label);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(
        (bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "{label}: stripped ELF {} B >= 1 MB",
        bytes.len()
    );
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "{label}: nonzero DWARF debug bytes");
    assert_eq!(
        extract_elf_rpaths(&bytes),
        Ok(Vec::new()),
        "{label}: unexpected ELF RPATH/RUNPATH"
    );
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    eprintln!(
        "[par_cancel_sim_4way] {label}: 4-way={}, stripped_elf={} B (< 1 MB), live=0, poison=0",
        report.aot_canonical,
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[par_cancel_sim_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

#[test]
fn par_cancel_sim_suite_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = repo_root();
    let suite_dir = root.join(SUITE_REL_DIR);
    let files = discover_zed_files(&suite_dir)?;
    assert_eq!(
        files.len(),
        5,
        "expected 5 .zed files under {SUITE_REL_DIR}"
    );

    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        assert!(!text.is_empty(), "empty file {}", rel.display());
        let lines: Vec<&str> = text.lines().collect();
        assert!(
            lines.len() <= 500,
            "{} has {} lines (> 500)",
            rel.display(),
            lines.len()
        );
        for (idx, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "OVER_110 at {}:{}",
                rel.display(),
                idx + 1
            );
            assert!(
                !line.contains(".filter("),
                "STALE_FILTER at {}:{}",
                rel.display(),
                idx + 1
            );
            assert!(
                !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
                "legacy brand token at {}:{}",
                rel.display(),
                idx + 1
            );
            assert!(
                !line.contains(concat!("/", "home", "/")),
                "hardcoded user path at {}:{}",
                rel.display(),
                idx + 1
            );
        }
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        assert_eq!(
            canon.formatted,
            text,
            "CanonFmt(DotAssign) drift in {}",
            rel.display()
        );
    }
    Ok(())
}

#[test]
fn par_cancel_sim_four_way_parity_and_stripped_elf_audit() -> TestRes {
    let dir = repo_root().join(SUITE_REL_DIR);
    let cases: &[(&str, &str, Option<&str>)] = &[
        (
            "par_fork_fold_bool",
            "par_fork_fold_bool_test.zed",
            Some("int:6"),
        ),
        ("cancel_group", "cancel_group_test.zed", Some("int:5")),
        (
            "event_loop_bichannel",
            "event_loop_bichannel_test.zed",
            Some("int:3"),
        ),
        ("sim_wal_fault", "sim_wal_fault_test.zed", Some("int:3")),
        (
            "par_cancel_sim_pmu_bench",
            "par_cancel_sim_pmu_bench.zed",
            None,
        ),
    ];
    for &(label, file, want) in cases {
        let src = fs::read_to_string(dir.join(file))?;
        audit_source_4way_and_stripped_elf(label, &src, want)?;
    }
    Ok(())
}

#[test]
fn par_cancel_sim_one_core_vs_ncore_worker_parity() -> TestRes {
    let src = fs::read_to_string(
        repo_root()
            .join(SUITE_REL_DIR)
            .join("par_fork_fold_bool_test.zed"),
    )?;
    let (unit, jit) = compile_jit_source("par_fork_fold_bool_workers", &src)?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;

    let mut baseline: Option<u64> = None;
    for workers in [1usize, 2, 4] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))
            .map_err(|e| format!("HeartbeatScheduler({workers}) failed: {e}"))?;
        let mut observed = 0u64;
        sched.scope(|_wctx| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let res = jit.call_by_name_owned(main_sym, &mut ctx, &[]);
            assert!(res.is_ok(), "workers={workers} JIT call failed: {res:?}");
            if let Ok(out) = res {
                observed = out.payload_bits();
                assert!(ctx.heap.release(out).is_ok());
            }
            assert_eq!(ctx.heap.live_objects(), 0, "workers={workers}: heap leak");
            assert_eq!(
                ctx.heap.unique_poison_trips(),
                0,
                "workers={workers}: unique poison trips"
            );
        });
        sched.shutdown();
        match baseline {
            None => baseline = Some(observed),
            Some(want) => assert_eq!(observed, want, "1-core != {workers}-core output drift"),
        }
    }
    Ok(())
}

#[test]
fn pmu_scaling_par_cancel_sim_o1_zero_and_linear_alloc() -> TestRes {
    let src = fs::read_to_string(
        repo_root()
            .join(SUITE_REL_DIR)
            .join("par_cancel_sim_pmu_bench.zed"),
    )?;
    let (unit, jit) = compile_jit_source("par_cancel_sim_pmu_bench", &src)?;

    let o1_sym = unit
        .interner
        .get("bench_o1_cancel_probe")
        .ok_or("missing bench_o1_cancel_probe")?;
    let mut ctx_o1 = RtContext::new(DEFAULT_STACK_LIMIT);
    let o1_rep = check_scaling(
        "par_cancel_sim_o1_cancel_probe",
        1024,
        5,
        |n| n,
        |&n| {
            let res = jit.call_by_name_owned(o1_sym, &mut ctx_o1, &[&OwnedWord::int(n as i64)]);
            assert!(res.is_ok(), "bench_o1_cancel_probe failed: {res:?}");
            if let Ok(out) = res {
                let acc = out.payload_bits();
                assert!(ctx_o1.heap.release(out).is_ok());
                keep(&acc);
            }
        },
    )?;
    assert_eq!(ctx_o1.heap.live_objects(), 0);
    assert_eq!(ctx_o1.heap.unique_poison_trips(), 0);
    assert_scaling(&o1_rep, BytesExpectation::ExpectZero, 1.5, 1.0);

    let zero_sym = unit
        .interner
        .get("bench_zero_par_fold_bool")
        .ok_or("missing bench_zero_par_fold_bool")?;
    let mut ctx_zero = RtContext::new(DEFAULT_STACK_LIMIT);
    let zero_rep = check_scaling(
        "par_cancel_sim_zero_par_fold_bool",
        1024,
        5,
        |n| n,
        |&n| {
            let res = jit.call_by_name_owned(zero_sym, &mut ctx_zero, &[&OwnedWord::int(n as i64)]);
            assert!(res.is_ok(), "bench_zero_par_fold_bool failed: {res:?}");
            if let Ok(out) = res {
                let acc = out.payload_bits();
                assert!(ctx_zero.heap.release(out).is_ok());
                keep(&acc);
            }
        },
    )?;
    assert_eq!(ctx_zero.heap.live_objects(), 0);
    assert_eq!(ctx_zero.heap.unique_poison_trips(), 0);
    assert_scaling(
        &zero_rep,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    );

    let alloc_sym = unit
        .interner
        .get("bench_alloc_event_loop_wal")
        .ok_or("missing bench_alloc_event_loop_wal")?;
    let alloc_rep = zed_benchkit::check_scaling_fresh(
        "par_cancel_sim_alloc_event_loop_wal",
        256,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx_alloc, arg)| {
            let res = jit.call_by_name_owned(alloc_sym, &mut ctx_alloc, &[&arg]);
            assert!(res.is_ok(), "bench_alloc_event_loop_wal failed: {res:?}");
            if let Ok(out) = res {
                let acc = out.payload_bits();
                assert!(ctx_alloc.heap.release(out).is_ok());
                assert_eq!(ctx_alloc.heap.live_objects(), 0);
                assert_eq!(ctx_alloc.heap.unique_poison_trips(), 0);
                keep(&acc);
            }
        },
    )?;
    assert_scaling(
        &alloc_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        9.5,
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_res = check_scaling(
        "par_cancel_sim_neg_ctrl_quadratic_work",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            keep(&acc);
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for O(n^2) negative control, got {quad_res:?}"
    );

    let alloc_rep = check_scaling_allocating(
        "par_cancel_sim_neg_ctrl_unexpected_alloc",
        128,
        1024,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            keep(&v.len());
        },
    )?;
    let bytes_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(bytes_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation under ExpectZero, got {bytes_err:?}"
    );

    let zero_rep = check_scaling(
        "par_cancel_sim_neg_ctrl_unexpected_zero_bytes",
        128,
        1024,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i));
            }
            keep(&s);
        },
    )?;
    let zero_err = zero_rep.assert_bytes(BytesExpectation::MustAllocate);
    assert!(
        matches!(zero_err, Err(BenchError::UnexpectedZeroBytes { .. })),
        "expected UnexpectedZeroBytes under MustAllocate, got {zero_err:?}"
    );
    Ok(())
}
