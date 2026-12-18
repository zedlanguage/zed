//! Hygiene (`OVER_500 = 0`, `OVER_110 = 0`, `STALE_FILTER = 0`, `CanonFmt(DotAssign)`),
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler/debug/RPATH symbols, `live_objects() == 0`), and Core-0 Hardware-PMU `1x -> 8x`
//! scaling + fail-closed negative-control audit for all 12 foundational `zed/selfhost/` directories.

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

const OWNED_DIRS: &[&str] = &[
    "types",
    "domains",
    "diag",
    "num",
    "ds",
    "intern",
    "hash",
    "cli",
    "tests",
    "libzed_rebind",
    "span",
    "tooling",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_foundations_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .filter_map(|e| e.ok().map(|ent| ent.path()))
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_zed_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(path);
        }
    }
    Ok(())
}

/// Strips string literals and `//` line comments from a line before checking for stale `.filter(`.
fn line_has_code_filter_call(line: &str) -> bool {
    let bytes = line.as_bytes();
    let mut code = Vec::with_capacity(bytes.len());
    let mut i = 0;
    let mut in_str = false;
    while i < bytes.len() {
        if in_str {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = false;
            }
            i += 1;
        } else if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            break;
        } else if bytes[i] == b'"' {
            in_str = true;
            i += 1;
        } else {
            code.push(bytes[i]);
            i += 1;
        }
    }
    let stripped = String::from_utf8_lossy(&code);
    stripped.contains(".filter(")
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
        "[foundations_4way] {tag}: 4-way=int:{expected}, stripped_elf={} B (< 1 MB), live_objects=0",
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

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[foundations_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

/// 1. Hygiene & canonical formatting gate across all 12 owned foundational `zed/selfhost/`
///    directories: `OVER_500 = 0`, `OVER_110 = 0`, `STALE_FILTER = 0`, and `CanonFmt(DotAssign)`.
#[test]
fn foundations_hygiene_over_500_110_filter_and_canon_fmt() -> TestRes {
    let root = repo_root().join("zed/selfhost");
    let mut files = Vec::new();
    for dir in OWNED_DIRS {
        collect_zed_files(&root.join(dir), &mut files)?;
    }
    assert!(
        files.len() >= 450,
        "expected >= 450 owned .zed files, found {}",
        files.len()
    );
    let mut over_500 = 0usize;
    let mut over_110 = 0usize;
    let mut stale_filter = 0usize;
    let mut fmt_drift = 0usize;
    for path in &files {
        let text = fs::read_to_string(path)?;
        let line_count = text.lines().count();
        if line_count > 500 {
            over_500 += 1;
            eprintln!("OVER_500: {} ({line_count} LOC)", path.display());
        }
        for (idx, line) in text.lines().enumerate() {
            if line.chars().count() > 110 {
                over_110 += 1;
                eprintln!("OVER_110: {}:{}", path.display(), idx + 1);
            }
            if line_has_code_filter_call(line) {
                stale_filter += 1;
                eprintln!("STALE_FILTER: {}:{}", path.display(), idx + 1);
            }
        }
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        if canon.formatted != text {
            fmt_drift += 1;
            eprintln!("FMT_DRIFT: {}", path.display());
        }
    }
    eprintln!(
        "[foundations_hygiene] files={}, OVER_500={}, OVER_110={}, STALE_FILTER={}, FMT_DRIFT={}",
        files.len(),
        over_500,
        over_110,
        stale_filter,
        fmt_drift,
    );
    assert_eq!(over_500, 0, "found files > 500 LOC");
    assert_eq!(over_110, 0, "found lines > 110 cols");
    assert_eq!(stale_filter, 0, "found stale .filter( calls in code");
    assert_eq!(fmt_drift, 0, "found CanonFmt(DotAssign) drift");
    Ok(())
}

/// 2. 4-way differential parity + stripped AOT ELF `< 1 MB` + `0` compiler/debug/RPATH symbols +
///    `live_objects == 0` across `selfhost.types`, `selfhost.domains`, `selfhost.hash`,
///    `selfhost.intern`, `selfhost.ds`, and `selfhost.diag`.
#[test]
fn foundations_four_way_parity_and_aot_elf_audit() -> TestRes {
    audit_workspace_four_way_and_aot(
        "zed/selfhost/tests/audit_foundations_parity.zed",
        "foundations_parity",
        111,
    )?;
    audit_workspace_four_way_and_aot(
        "zed/selfhost/tests/audit_foundations_types_parity.zed",
        "foundations_types",
        1,
    )?;
    audit_workspace_four_way_and_aot(
        "zed/selfhost/tests/audit_foundations_pmu.zed",
        "foundations_pmu_smoke",
        1,
    )?;
    Ok(())
}

/// 3. Core-0 Hardware-PMU `1x -> 8x` linear scaling (`BytesExpectation::MustAllocate`) over
///    `selfhost.intern` + `selfhost.hash` (`bench_intern_hash_linear`), with zero setup noise
///    inside the measured closure and `live_objects == 0`.
#[test]
fn pmu_scaling_intern_hash_linear_must_allocate() -> TestRes {
    let entry = repo_root().join("zed/selfhost/tests/audit_foundations_pmu.zed");
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("bench_intern_hash_linear"))
        .map(|(id, _)| id)
        .ok_or("missing bench_intern_hash_linear")?;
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
        "foundations_intern_hash_linear",
        64,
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
    assert_pmu_linear(&rep, BytesExpectation::MustAllocate)
}

/// 4. Core-0 Hardware-PMU `1x -> 8x` zero-allocation scaling (`BytesExpectation::ExpectZero`,
///    `0 -> 0 B` heap) over `selfhost.domains` + `selfhost.num` (`bench_domains_num_zero_alloc`),
///    with zero setup noise inside the measured closure and `live_objects == 0`.
#[test]
fn pmu_scaling_domains_num_zero_alloc() -> TestRes {
    let entry = repo_root().join("zed/selfhost/tests/audit_foundations_pmu.zed");
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("bench_domains_num_zero_alloc"))
        .map(|(id, _)| id)
        .ok_or("missing bench_domains_num_zero_alloc")?;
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
        "foundations_domains_num_zero_alloc",
        1024,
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
        "foundations_neg_unexpected_alloc",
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
        "foundations_neg_quadratic_work",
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
