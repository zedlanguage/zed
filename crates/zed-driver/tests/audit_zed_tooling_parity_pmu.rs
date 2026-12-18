//! Hygiene check, 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `debug_bytes == 0`, `0` compiler symbols, `0` RPATHs,
//! `live_objects() == 0`), and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed
//! negative controls for `zed/tooling/**`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode, build_aot,
    compile_workspace_file, format_source_with_mode, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_tooling_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            collect_zed_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(path);
        }
    }
    Ok(())
}

fn check_prod_fn_len(rel: &str, lines: &[&str]) -> TestRes {
    let is_test_file = rel.ends_with("_test.zed") || rel.contains("/tests/");
    if is_test_file {
        return Ok(());
    }
    let mut in_fn: Option<(&str, usize)> = None;
    let mut depth: i32 = 0;
    for (idx, line) in lines.iter().enumerate() {
        let lineno = idx + 1;
        let trimmed = line.trim();
        if in_fn.is_none() {
            let candidate = trimmed
                .strip_prefix("local ")
                .or_else(|| trimmed.strip_prefix("pub "))
                .unwrap_or(trimmed);
            if let Some(open_paren) = candidate.find('(') {
                let name = &candidate[..open_paren];
                let valid_ident = !name.is_empty()
                    && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    && !matches!(name, "if" | "while" | "match" | "loop" | "import" | "type");
                if valid_ident && trimmed.contains("->") && trimmed.contains('{') {
                    let delta = line.matches('{').count() as i32 - line.matches('}').count() as i32;
                    if delta > 0 {
                        in_fn = Some((name, lineno));
                        depth = delta;
                    }
                }
            }
        } else if let Some((name, start)) = in_fn {
            depth += line.matches('{').count() as i32 - line.matches('}').count() as i32;
            if depth <= 0 {
                let flen = lineno - start + 1;
                if flen > 80 && !name.starts_with("test_") {
                    return Err(format!("{rel}:{start}: fn `{name}` is {flen} LOC (> 80)").into());
                }
                in_fn = None;
            }
        }
    }
    Ok(())
}

#[test]
fn hygiene_check_all_zed_tooling_files() -> TestRes {
    let root = repo_root();
    let tooling_dir = root.join("zed/tooling");
    let mut files = Vec::new();
    collect_zed_files(&tooling_dir, &mut files)?;
    files.sort();
    assert!(
        files.len() >= 87,
        "expected >= 87 .zed files in zed/tooling, found {}",
        files.len()
    );

    for path in &files {
        let rel = path
            .strip_prefix(&root)?
            .to_str()
            .ok_or("non-utf8 path")?
            .to_owned();
        let src = fs::read_to_string(path)?;
        assert!(!src.is_empty(), "ZERO_BYTE violation: {rel}");
        let lines: Vec<&str> = src.lines().collect();
        assert!(
            lines.len() <= 500,
            "OVER_500 violation: {rel} has {} lines",
            lines.len()
        );
        for (i, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "OVER_110 violation: {rel}:{} has {} cols",
                i + 1,
                line.chars().count()
            );
            assert!(
                !line.contains(".filter("),
                "STALE_FILTER violation: {rel}:{}",
                i + 1
            );
        }
        check_prod_fn_len(&rel, &lines)?;

        let fmt = format_source_with_mode(&rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(
            fmt.formatted, src,
            "CanonFmt(DotAssign) drift detected in {rel}"
        );
    }
    eprintln!(
        "[audit_zed_tooling] hygiene check PASS: {} .zed files, OVER_500=0, OVER_110=0, PROD_FN_OVER_80=0, STALE_FILTER=0, CanonFmt(DotAssign)=0 drift",
        files.len()
    );
    Ok(())
}

fn audit_four_way_and_stripped_elf(rel_entry: &str, tag: &str, expected: i64) -> TestRes {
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
        "[audit_zed_tooling_4way] {tag}: 4-way=int:{expected}, stripped_elf={} B (< 1 MB), debug_bytes=0, rpaths=0, live_objects=0",
        elf_bytes.len()
    );
    Ok(())
}

#[test]
fn four_way_parity_zed_cert_verify_and_agent_review_under_1mb_elf() -> TestRes {
    audit_four_way_and_stripped_elf(
        "zed/tooling/zed_cert_verify/audit_parity_entry.zed",
        "zed_cert_verify",
        32,
    )?;
    audit_four_way_and_stripped_elf(
        "zed/tooling/agent_review/audit_parity_entry.zed",
        "agent_review",
        118,
    )?;
    Ok(())
}

struct JitIntBench {
    jit: JitModule,
    sym: zed_intern::SymId,
}

fn compile_jit_entry(rel_entry: &str, fn_name: &str) -> Result<JitIntBench, Box<dyn Error>> {
    let entry = repo_root().join(rel_entry);
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    assert!(!unit.has_errors(), "compile errors in {rel_entry}");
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
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing function `{fn_name}` in {rel_entry}"))?;
    Ok(JitIntBench { jit, sym })
}

struct RtIntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl RtIntFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

fn eval_jit_int(bench: &JitIntBench, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    let Ok(out) = bench.jit.call_by_name_owned(bench.sym, ctx, args) else {
        return -1;
    };
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int())
        .unwrap_or(-1);
    let _ = ctx.heap.release(out);
    val
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[audit_zed_tooling_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio < 10.5,
        "work ratio {:.2}x >= 10.5x hard cap for `{}`",
        rep.work_ratio,
        rep.name
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[audit_zed_tooling_pmu] note: {} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.name, rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br < 10.5,
            "bytes ratio {br:.2}x >= 10.5x hard cap for `{}`",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn pmu_zed_cert_verify_cryptosafe_linear_must_allocate() -> TestRes {
    let bench = compile_jit_entry(
        "zed/tooling/zed_cert_verify/audit_parity_entry.zed",
        "bench_cert_cryptosafe_linear",
    )?;
    let rep = check_scaling(
        "tooling_cert_cryptosafe_1k_to_8k",
        1_000,
        5,
        RtIntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let v = eval_jit_int(&bench, &mut ctx, &[&fx.arg]);
            debug_assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    assert_pmu_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn pmu_agent_review_codec_json_linear_must_allocate() -> TestRes {
    let bench = compile_jit_entry(
        "zed/tooling/agent_review/audit_parity_entry.zed",
        "bench_agent_codec_json_linear",
    )?;
    let rep = check_scaling(
        "tooling_agent_codec_json_500_to_4k",
        500,
        5,
        RtIntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let v = eval_jit_int(&bench, &mut ctx, &[&fx.arg]);
            debug_assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    assert_pmu_linear(&rep, BytesExpectation::MustAllocate)
}

struct RtStrIntFixture {
    ctx: RefCell<RtContext>,
    payload: Option<OwnedWord>,
    reps: OwnedWord,
}

impl RtStrIntFixture {
    fn new(n: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let payload = ctx
            .heap
            .alloc_rope_str_owned("zed_tooling_agent_review_audit_payload")
            .ok();
        Self {
            ctx: RefCell::new(ctx),
            payload,
            reps: OwnedWord::int(n as i64),
        }
    }
}

impl Drop for RtStrIntFixture {
    fn drop(&mut self) {
        if let Some(p) = self.payload.take() {
            let mut ctx = self.ctx.borrow_mut();
            let _ = ctx.heap.release(p);
            assert_eq!(ctx.heap.live_objects(), 0, "RtStrIntFixture drop leaked");
        }
    }
}

#[test]
fn pmu_agent_review_poly_hash_zero_alloc() -> TestRes {
    let bench = compile_jit_entry(
        "zed/tooling/agent_review/audit_parity_entry.zed",
        "bench_agent_poly_hash_zero",
    )?;
    let rep = check_scaling(
        "tooling_agent_poly_hash_1k_to_8k",
        1_000,
        5,
        RtStrIntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let Some(payload) = fx.payload.as_ref() else {
                return black_box(-1);
            };
            let v = eval_jit_int(&bench, &mut ctx, &[payload, &fx.reps]);
            debug_assert_eq!(ctx.heap.live_objects(), 1);
            black_box(v)
        },
    )?;
    assert_pmu_linear(&rep, BytesExpectation::ExpectZero)
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "tooling_neg_ctrl_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |data| {
            let mut acc = 0_u64;
            for &a in data {
                for &b in data {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    let rep = check_scaling(
        "tooling_neg_ctrl_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let alloc_err = rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}
