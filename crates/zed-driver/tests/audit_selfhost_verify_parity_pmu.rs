//! Pre-retirement pure-Zed closure audit for `zed/selfhost/verify/**`:
//! 1. Full hygiene & `CanonFmt(DotAssign)` 0-drift check across all owned `zed/selfhost/verify/**`
//!    files (excluding the 2 separately-owned `interproc_sroa_*.zed` files).
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `debug_bytes == 0`, `0` compiler symbols, `0` RPATHs, `live_objects() == 0`) over
//!    real `TerminationCert`, `sort_uf`, and upgraded `O(n)` string-builder workloads.
//! 3. Core-0 Hardware-PMU `1x -> 8x` scaling (`MustAllocate` linear + `ExpectZero` 0-byte heap)
//!    and fail-closed negative controls (`UnexpectedAllocation` + `WorkLimitExceeded`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, build_aot,
    compile_workspace_file, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, format_source_canonical_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const EXCLUDED_SROA_FILES: &[&str] = &[
    "zed/selfhost/verify/interproc_sroa_check.zed",
    "zed/selfhost/verify/interproc_sroa_replay.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_verify_closure_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            collect_zed_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("zed") {
            out.push(path);
        }
    }
    Ok(())
}

fn audit_workspace_four_way_and_aot(rel_entry: &str, tag: &str, expected: i64) -> TestRes {
    let entry = repo_root().join(rel_entry);
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics found"
    );

    let rep = verify_unit_differential(tag, &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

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
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(
        out.as_ref(&ctx.heap)?.as_word().as_int(),
        Some(expected),
        "[{tag}] JIT result mismatch"
    );
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let elf_path = temp_elf_path(tag);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    eprintln!(
        "[verify_4way] {tag}: 4-way=int:{expected}, stripped_elf={} B (< 1 MB), live_objects=0",
        elf_bytes.len()
    );
    Ok(())
}

struct IntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl IntFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

struct BufFixture {
    ctx: RefCell<RtContext>,
    buf: Option<OwnedWord>,
    expected_len: i64,
}

impl Drop for BufFixture {
    fn drop(&mut self) {
        if let Some(w) = self.buf.take() {
            let mut ctx = self.ctx.borrow_mut();
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0, "BufFixture drop leaked heap");
        }
    }
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[verify_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep.work_ratio <= 10.5,
        "work ratio {:.2}x exceeded 10.5x hard cap for `{}`",
        rep.work_ratio,
        rep.name
    );
    Ok(())
}

/// 1. Full hygiene (`OVER_500 = 0`, `OVER_110 = 0`, `STALE_FILTER = 0`) and `CanonFmt(DotAssign)`
///    0-drift check across all owned `zed/selfhost/verify/**` files.
#[test]
fn selfhost_verify_hygiene_and_canon_fmt() -> TestRes {
    let root = repo_root();
    let mut files = Vec::new();
    collect_zed_files(&root.join("zed/selfhost/verify"), &mut files)?;
    files.sort();
    let mut checked = 0usize;
    for path in files {
        let rel = path
            .strip_prefix(&root)?
            .to_string_lossy()
            .replace('\\', "/");
        if EXCLUDED_SROA_FILES.contains(&rel.as_str()) {
            continue;
        }
        let text = fs::read_to_string(&path)?;
        let line_count = text.lines().count();
        assert!(line_count <= 500, "{rel}: {line_count} lines (> 500)");
        for (idx, line) in text.lines().enumerate() {
            let cols = line.chars().count();
            assert!(cols <= 110, "{rel}:{}: {cols} cols (> 110)", idx + 1);
            assert!(
                !line.contains(".filter("),
                "{rel}:{}: stale .filter(",
                idx + 1
            );
        }
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)
            .map_err(|e| format!("{rel}: CanonFmt failed: {e:?}"))?;
        assert_eq!(canon.formatted, text, "{rel}: not CanonFmt 0-drift");
        checked += 1;
    }
    assert!(
        checked >= 445,
        "expected >= 445 owned verify files, got {checked}"
    );
    eprintln!("[verify_hygiene] checked={checked}, over_500=0, over_110=0, fmt_drift=0");
    Ok(())
}

/// 2. 4-way differential parity + stripped AOT ELF `< 1 MB` + `0` compiler/debug/RPATH symbols +
///    `live_objects == 0` on `zed/selfhost/verify/audit_verify_closure_pmu.zed`.
#[test]
fn selfhost_verify_four_way_parity_and_aot_elf_audit() -> TestRes {
    audit_workspace_four_way_and_aot(
        "zed/selfhost/verify/audit_verify_closure_pmu.zed",
        "selfhost_verify_closure",
        1235,
    )
}

/// 3. Core-0 Hardware-PMU `1x -> 8x` linear scaling proving upgraded `O(n)` `encode_lower_hex`
///    scales linearly with `BytesExpectation::MustAllocate` and `live_objects == 0`.
#[test]
fn pmu_scaling_encode_lower_hex_linear() -> TestRes {
    let entry = repo_root().join("zed/selfhost/verify/audit_verify_closure_pmu.zed");
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let make_sym = unit
        .interner
        .get("make_byte_buf")
        .ok_or("missing make_byte_buf")?;
    let bench_fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("bench_encode_lower_hex_linear"))
        .map(|(id, _)| id)
        .ok_or("missing bench_encode_lower_hex_linear")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;

    let rep = check_scaling(
        "verify_encode_lower_hex_linear",
        512,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_arg = OwnedWord::int(n as i64);
            let buf = jit
                .call_by_name_owned(make_sym, &mut ctx, &[&n_arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            BufFixture {
                ctx: RefCell::new(ctx),
                buf: Some(buf),
                expected_len: (2 * n) as i64,
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let base_live = ctx.heap.live_objects();
            let arg = fx.buf.as_ref().expect("buf initialized");
            let out = jit
                .call_func_owned(bench_fid, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let val = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert_eq!(val, fx.expected_len);
            assert_eq!(ctx.heap.live_objects(), base_live);
            black_box(val)
        },
    )?;
    assert_pmu_linear(&rep, BytesExpectation::MustAllocate)
}

/// 4. Core-0 Hardware-PMU `1x -> 8x` scaling proving `lower_nibble` loop allocates `0 B`
///    (`BytesExpectation::ExpectZero`) and scales linearly with `live_objects == 0`.
#[test]
fn pmu_scaling_lower_nibble_zero_alloc() -> TestRes {
    let entry = repo_root().join("zed/selfhost/verify/audit_verify_closure_pmu.zed");
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("bench_lower_nibble_zero_alloc"))
        .map(|(id, _)| id)
        .ok_or("missing bench_lower_nibble_zero_alloc")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;

    let rep = check_scaling(
        "verify_lower_nibble_zero_alloc",
        4096,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let base_live = ctx.heap.live_objects();
            let out = jit
                .call_func_owned(fid, &mut ctx, &[&fx.arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let val = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert!(val > 0);
            assert_eq!(ctx.heap.live_objects(), base_live);
            black_box(val)
        },
    )?;
    assert_pmu_linear(&rep, BytesExpectation::ExpectZero)
}

/// 5. Fail-closed negative controls proving `UnexpectedAllocation` and `WorkLimitExceeded` catch
///    regressions.
#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let alloc_rep = check_scaling(
        "verify_neg_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let quad_res = check_scaling(
        "verify_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
