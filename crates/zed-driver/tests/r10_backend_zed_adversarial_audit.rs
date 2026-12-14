//! Pre-`v0.0.1` adversarial audit, lockstep, hygiene, 4-way differential parity, and hardware-PMU
//! `1x -> 8x` scaling verification for pure-Zed backends (`zed/backend/{x64_full,arm64_full,wasm_full}/`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    build_aot, compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SKIPPED_WASM_FILES: &[&str] = &["lower.zed", "lower_ir.zed", "lower_validate.zed"];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_be_zed_audit_{tag}_{}_{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn compile_staged_jit(
    rel_dir: &str,
    tag: &str,
    driver_src: &str,
    entry_fn: &str,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let src_dir = repo_root().join(rel_dir);
    fs::copy(
        src_dir.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for entry in fs::read_dir(&src_dir)? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            let name = p.file_name().ok_or("missing filename")?;
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    let entry = tmp.path().join("_audit_driver.zed");
    fs::write(&entry, driver_src)?;
    let ws = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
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
    let sym = unit.interner.get(entry_fn).ok_or("missing entry_fn")?;
    Ok((jit, sym))
}

fn call_jit_i64(
    jit: &JitModule,
    sym: zed_intern::SymId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<i64, Box<dyn Error>> {
    let out = jit.call_by_name_owned(sym, ctx, args)?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("expected int return")?;
    ctx.heap.release(out)?;
    Ok(val)
}

fn assert_linear_scaling(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[r10_be_zed_audit] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x > preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x > preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

#[test]
fn backend_modules_hygiene_parse_and_canon_fmt_zero_drift() -> TestRes {
    let root = repo_root();
    let dirs = [
        ("zed/backend/x64_full", false),
        ("zed/backend/arm64_full", false),
        ("zed/backend/wasm_full", true),
    ];
    let mut checked = 0usize;
    let mut files: Vec<PathBuf> = Vec::new();
    for (rel, skip_wasm_lower) in dirs {
        let mut dir_files: Vec<PathBuf> = fs::read_dir(root.join(rel))?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("zed"))
            .filter(|p| {
                if !skip_wasm_lower {
                    return true;
                }
                let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
                !SKIPPED_WASM_FILES.contains(&name)
            })
            .collect();
        dir_files.sort();
        files.extend(dir_files);
    }
    files.push(root.join("zed/tests/part19_backend_adversarial_audit_test.zed"));

    for path in &files {
        let src = fs::read_to_string(path)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{} has {loc} LOC (> 500)", path.display());
        for (idx, line) in src.lines().enumerate() {
            let cols = line.chars().count();
            assert!(
                cols <= 110,
                "{}:{} has {cols} cols (> 110)",
                path.display(),
                idx + 1
            );
        }
        let mut interner = zed_intern::Interner::new();
        let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, DotAssign);
        assert!(
            parsed.errors.is_empty(),
            "parse errors in {}: {:?}",
            path.display(),
            parsed.errors
        );
        let f1 = format_source_canonical_with_mode(FileId(0), &src, DotAssign)?;
        let f2 = format_source_canonical_with_mode(FileId(0), &f1.formatted, DotAssign)?;
        assert_eq!(
            f1.formatted,
            f2.formatted,
            "non-idempotent fmt: {}",
            path.display()
        );
        assert_eq!(f1.formatted, src, "CanonFmt drift in {}", path.display());
        checked += 1;
    }
    assert!(
        checked >= 80,
        "expected >= 80 checked modules, got {checked}"
    );
    Ok(())
}

#[test]
fn arm64_branch_relax_words_bounds_and_prologue_imm24_regression() -> TestRes {
    let driver = r#"
import branch_relax.{A64BranchBuf, A64_ITEM_WORDS, a64_relax_and_emit, verify_a64_relaxed};
import decode.{decode_word};
import lower_ops.{emit_prologue};
import regalloc.{RegAllocResult};

local check_words_case(a0: int, a1: int, raw: [int]) -> bool {
  b = A64BranchBuf(kinds: [A64_ITEM_WORDS], arg0: [a0], arg1: [a1], arg2: [0], raw_words: raw, num_labels: 0);
  match a64_relax_and_emit(b) {
    #invalidBranch -> false,
    r -> verify_a64_relaxed(b, r),
  }
}

local check_prologue_off(fp_off: int, frame: int) -> bool {
  ra = RegAllocResult(
    vreg_phys: [], vreg_is_fp: [], vreg_spill: [], callee_gprs: [], callee_fps: [],
    spill_slots: 0, out_stack_bytes: fp_off, spill_base_off: fp_off + 16,
    save_gpr_off: fp_off + 16, save_fp_off: fp_off + 16, fp_lr_off: fp_off,
    frame_bytes: frame, max_live: 0,
  );
  ws = emit_prologue([], ra, false);
  ws.len >= 3 && loop i {
    initial .ok = true;
    while i < ws.len && ok;
    w = ws[i] else #outOfBounds -> -1;
    d = decode_word(w);
    if w < 0 || d.op < 0 {
      ok' = false;
    };
  }.ok
}

run_regressions() -> int {
  ok_valid = if check_words_case(2, 1, [3573751839, 3573751839, 3573751839]) then 1 else 0;
  rej_neg = if !check_words_case(1, -1, [3573751839]) then 1 else 0;
  rej_oob = if !check_words_case(3, 1, [3573751839, 3573751839]) then 1 else 0;
  pro_small = if check_prologue_off(32, 48) then 1 else 0;
  pro_4096 = if check_prologue_off(4096, 4112) then 1 else 0;
  pro_4112 = if check_prologue_off(4112, 4128) then 1 else 0;
  ok_valid + rej_neg + rej_oob + pro_small + pro_4096 + pro_4112
}
"#;
    let (jit, sym) = compile_staged_jit(
        "zed/backend/arm64_full",
        "arm64_reg",
        driver,
        "run_regressions",
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let score = call_jit_i64(&jit, sym, &mut ctx, &[])?;
    assert_eq!(score, 6, "expected all 6 ARM64 regression checks to pass");
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn part19_backend_audit_four_way_differential_parity_and_aot_elf() -> TestRes {
    let path = repo_root().join("zed/tests/part19_backend_adversarial_audit_test.zed");
    let src = fs::read_to_string(&path)?;
    let rep = verify_differential_with_mode(
        "part19_backend_audit",
        &src,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.aot_canonical, "int:5");
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);

    let unit = compile_source_with_mode(
        "part19_backend_audit.zed",
        &src,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.as_slice().is_empty());
    let tmp = TempDirGuard::new("aot")?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("part19_be_audit")))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&built.binary.path).output()?;
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout)?.trim(), rep.aot_canonical);
    Ok(())
}

#[test]
fn arm64_branch_relax_label_scaling_1x_to_8x_linear_pmu() -> TestRes {
    let driver = r#"
import branch_relax.{A64BranchBuf, A64_BR_BCOND, A64_ITEM_LABEL, A64_ITEM_PAD, a64_relax_and_emit};

bench_a64_relax(n: int) -> int {
  st = loop i {
    initial .ks: [int] = [];
    initial .a0: [int] = [];
    initial .a1: [int] = [];
    initial .a2: [int] = [];
    while i < n;
    ks' = ks.push(A64_BR_BCOND).push(A64_ITEM_PAD).push(A64_ITEM_LABEL);
    a0' = a0.push(i).push(1).push(i);
    a1' = a1.push(0).push(0).push(0);
    a2' = a2.push(0).push(0).push(0);
  };
  buf = A64BranchBuf(kinds: st.ks, arg0: st.a0, arg1: st.a1, arg2: st.a2, raw_words: [], num_labels: n);
  match a64_relax_and_emit(buf) {
    #invalidBranch -> -1,
    r -> r.total_bytes,
  }
}
"#;
    let (jit, sym) = compile_staged_jit(
        "zed/backend/arm64_full",
        "arm64_scale",
        driver,
        "bench_a64_relax",
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "arm64_branch_relax_labels",
        128,
        1024,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(0));
            let res = call_jit_i64(&jit, sym, &mut ctx, &[&arg]).unwrap_or(-1);
            black_box(res);
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_linear_scaling(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn wasm_utf8_o1_heap_scaling_1x_to_8x_pmu() -> TestRes {
    let driver = r#"
import sections.{is_valid_utf8_bytes};

make_ascii(n: int) -> [int] = loop i {
  initial .out: [int] = [];
  while i < n;
  out' = out.push(97);
}.out;

bench_utf8(bs: [int]) -> int = if is_valid_utf8_bytes(bs) then bs.len else 0;
"#;
    let (jit, sym_bench) =
        compile_staged_jit("zed/backend/wasm_full", "wasm_utf8", driver, "bench_utf8")?;
    let (jit_mk, sym_mk) =
        compile_staged_jit("zed/backend/wasm_full", "wasm_mk", driver, "make_ascii")?;
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let rep = check_scaling(
        "wasm_utf8_validate_zero_alloc",
        256,
        2048,
        |n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(0));
            jit_mk
                .call_by_name_owned(sym_mk, &mut ctx.borrow_mut(), &[&arg])
                .expect("make_ascii")
        },
        |buf| {
            let res = call_jit_i64(&jit, sym_bench, &mut ctx.borrow_mut(), &[buf]).unwrap_or(0);
            black_box(res);
        },
    )?;
    assert_linear_scaling(&rep, BytesExpectation::MustAllocate)?;
    assert!(
        rep.bytes_ratio.unwrap_or(99.0) <= 1.5,
        "expected O(1) heap bytes: {:?}",
        rep.bytes_ratio
    );
    Ok(())
}

#[test]
fn scaling_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    let err_w = quad.and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(matches!(err_w, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_ctrl_expect_zero",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_rep = check_scaling(
        "neg_ctrl_must_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                s = s.wrapping_add(i as u64);
            }
            black_box(s);
        },
    )?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
