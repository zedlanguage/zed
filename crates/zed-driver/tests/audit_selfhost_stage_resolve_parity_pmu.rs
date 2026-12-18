//! Pre-retirement pure-Zed closure audit for `zed/selfhost/stage/**` and
//! `zed/selfhost/resolve/**`:
//! - Full-tree hygiene (`<= 500` LOC, `<= 110` cols, 0 `.filter(`, 0 `CanonFmt(DotAssign)` drift).
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs, `live_objects() == 0` under
//!   `ZED_RT_ASSERT_UNIQUE=1`) on real `selfhost.resolve` and `selfhost.stage` workloads.
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) for:
//!   1. `MustAllocate` linear `O(n)` `selfhost.resolve` `str_join` (`PrimOp::StrJoin` via `.concat`).
//!   2. `ExpectZero` (`0 -> 0 B` heap) `selfhost.stage` `core_const.const_val_mem_bytes`.
//!   3. Fail-closed negative controls (`WorkLimitExceeded` on `O(n^2)` and `UnexpectedAllocation`).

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
    BuildConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode,
    build_aot, compile_workspace_file, discover_zed_files, inspect_elf64, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_stage_resolve_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_workspace_4way_and_stripped_elf(label: &str, rel_path: &str, want: &str) -> TestRes {
    let full = repo_root().join(rel_path);
    let ws = compile_workspace_file(&full, PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "{label}: compile errors: {:?}",
        ws.diagnostics
    );
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;

    let report = verify_unit_differential(label, &mut unit, &OracleConfig::default())?;
    assert_eq!(report.kernel_canonical, want, "{label}: kernel mismatch");
    assert_eq!(
        report.jit_pre_pe_canonical, want,
        "{label}: pre-PE JIT mismatch"
    );
    assert_eq!(
        report.jit_post_pe_canonical, want,
        "{label}: post-PE JIT mismatch"
    );
    assert_eq!(report.aot_canonical, want, "{label}: AOT mismatch");

    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "{label}: heap leak after main()"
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
        "[stage_resolve_4way] {label}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[stage_resolve_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

fn compile_jit_file(rel_path: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let full = repo_root().join(rel_path);
    let ws = compile_workspace_file(&full, PackageConfig::default())?;
    assert!(!ws.has_errors(), "{rel_path}: {:?}", ws.diagnostics);
    let unit = ws.compiled.ok_or("missing compiled unit")?;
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

#[test]
fn stage_resolve_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = repo_root();
    let mut files = discover_zed_files(&root.join("zed/selfhost/stage"))?;
    files.extend(discover_zed_files(&root.join("zed/selfhost/resolve"))?);
    assert!(
        files.len() >= 331,
        "expected >= 331 .zed files in stage+resolve, found {}",
        files.len()
    );

    let mut over_500 = 0usize;
    let mut over_110 = 0usize;
    let mut stale_filter = 0usize;
    let mut fmt_drift = 0usize;

    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        let lines: Vec<&str> = text.lines().collect();
        if lines.len() > 500 {
            over_500 += 1;
            eprintln!("OVER_500: {} ({} lines)", rel.display(), lines.len());
        }
        for (idx, line) in lines.iter().enumerate() {
            if line.chars().count() > 110 {
                over_110 += 1;
                eprintln!("OVER_110: {}:{}", rel.display(), idx + 1);
            }
            if line.contains(".filter(") {
                stale_filter += 1;
                eprintln!("STALE_FILTER: {}:{}", rel.display(), idx + 1);
            }
            assert!(
                !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
                "legacy brand token in {}:{}",
                rel.display(),
                idx + 1
            );
            assert!(
                !line.contains(concat!("/", "home", "/")),
                "hardcoded user dir path in {}:{}",
                rel.display(),
                idx + 1
            );
        }
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        if canon.formatted != text {
            fmt_drift += 1;
            eprintln!("FMT_DRIFT: {}", rel.display());
        }
    }

    assert_eq!(over_500, 0, "files exceeding 500 LOC");
    assert_eq!(over_110, 0, "lines exceeding 110 columns");
    assert_eq!(stale_filter, 0, "stale .filter( calls");
    assert_eq!(fmt_drift, 0, "CanonFmt(DotAssign) format drift");
    eprintln!(
        "[stage_resolve_hygiene] {} files verified: OVER_500=0, OVER_110=0, STALE_FILTER=0, FMT_DRIFT=0",
        files.len()
    );
    Ok(())
}

#[test]
fn stage_resolve_four_way_parity_and_stripped_elf_audit() -> TestRes {
    audit_workspace_4way_and_stripped_elf(
        "selfhost_resolve_audit",
        "zed/selfhost/resolve/tests/audit_resolve_parity_pmu.zed",
        "int:111111",
    )?;
    audit_workspace_4way_and_stripped_elf(
        "selfhost_stage_audit",
        "zed/selfhost/stage/tests/audit_stage_parity_pmu.zed",
        "int:222222",
    )?;
    Ok(())
}

#[test]
fn pmu_scaling_resolve_str_join_linear() -> TestRes {
    let (unit, jit) = compile_jit_file("zed/selfhost/resolve/tests/audit_resolve_parity_pmu.zed")?;
    let make_sym = unit
        .interner
        .get("bench_make_parts")
        .ok_or("missing bench_make_parts")?;
    let join_sym = unit
        .interner
        .get("bench_str_join_only")
        .ok_or("missing bench_str_join_only")?;

    let mut ctx_small = RtContext::new(DEFAULT_STACK_LIMIT);
    let parts_small: OwnedWord =
        jit.call_by_name_owned(make_sym, &mut ctx_small, &[&OwnedWord::int(512)])?;
    let mut ctx_large = RtContext::new(DEFAULT_STACK_LIMIT);
    let parts_large: OwnedWord =
        jit.call_by_name_owned(make_sym, &mut ctx_large, &[&OwnedWord::int(4096)])?;

    let rep = check_scaling_allocating(
        "sr_resolve_str_join_linear",
        512,
        4096,
        |n| n,
        |&n| {
            let (ctx, parts) = if n == 512 {
                (&mut ctx_small, &parts_small)
            } else {
                (&mut ctx_large, &parts_large)
            };
            let res = jit.call_by_name_owned(join_sym, ctx, &[parts]);
            assert!(res.is_ok(), "bench_str_join_only failed: {res:?}");
            if let Ok(out) = res {
                let len = out.payload_bits();
                assert!(ctx.heap.release(out).is_ok());
                keep(&len);
            }
        },
    )?;

    assert!(ctx_small.heap.release(parts_small).is_ok());
    assert!(ctx_large.heap.release(parts_large).is_ok());
    assert_eq!(ctx_small.heap.live_objects(), 0);
    assert_eq!(ctx_large.heap.live_objects(), 0);
    assert_scaling(&rep, BytesExpectation::MustAllocate, PREFERRED_RATIO, 9.5);
    Ok(())
}

#[test]
fn pmu_scaling_stage_core_const_zero_alloc() -> TestRes {
    let (unit, jit) = compile_jit_file("zed/selfhost/stage/tests/audit_stage_parity_pmu.zed")?;
    let bench_sym = unit
        .interner
        .get("bench_core_const_zero_alloc")
        .ok_or("missing bench_core_const_zero_alloc")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    let rep = check_scaling(
        "sr_stage_core_const_zero_alloc",
        512,
        4096,
        |n| n,
        |&n| {
            let res = jit.call_by_name_owned(bench_sym, &mut ctx, &[&OwnedWord::int(n as i64)]);
            assert!(res.is_ok(), "bench_core_const_zero_alloc failed: {res:?}");
            if let Ok(out) = res {
                let acc = out.payload_bits();
                assert!(ctx.heap.release(out).is_ok());
                keep(&acc);
            }
        },
    )?;

    assert_eq!(ctx.heap.live_objects(), 0);
    assert_scaling(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_res = check_scaling(
        "sr_neg_ctrl_quadratic_work",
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
        "sr_neg_ctrl_unexpected_alloc",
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
    Ok(())
}
