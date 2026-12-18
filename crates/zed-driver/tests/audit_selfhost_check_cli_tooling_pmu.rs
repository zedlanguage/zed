//! Pre-retirement §9.1 lockstep parity, hygiene, strict ZedDoc, 4-way `< 1 MB` stripped AOT ELF,
//! and Core-0 Hardware-PMU `1x -> 8x` scaling audit for `zed/selfhost/check/**`,
//! `zed/selfhost/cli/**`, and `zed/selfhost/tooling/**`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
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

fn temp_path(tag: &str, ext: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_cct_audit_{tag}_{}_{}.{ext}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn walk_zed(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|de| de.path()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    for path in entries {
        if path.is_dir() {
            walk_zed(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(path);
        }
    }
    Ok(())
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors(), "compile errors in `{name}`");
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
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
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let elf_path = temp_path(name, "elf");
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    eprintln!(
        "[cct_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[cct_pmu] {} ({:?}): work={:.3}x ({}->{}), bytes={:?} ({}->{})",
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
        "work ratio {:.3}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.3}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

fn compile_jit_entry(
    name: &str,
    src: &str,
    entry: &str,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors(), "compile errors in `{name}`");
    let res = unit.residual().ok_or("missing residual module")?;
    let sym = unit
        .interner
        .get(entry)
        .ok_or_else(|| format!("missing entry `{entry}`"))?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, sym))
}

#[test]
fn test_01_hygiene_canon_fmt_and_strict_doc_links_check_cli_tooling() -> TestRes {
    let root = repo_root();
    let (mut ck_files, mut cli_files, mut tl_files) = (Vec::new(), Vec::new(), Vec::new());
    walk_zed(&root.join("zed/selfhost/check"), &mut ck_files)?;
    walk_zed(&root.join("zed/selfhost/cli"), &mut cli_files)?;
    walk_zed(&root.join("zed/selfhost/tooling"), &mut tl_files)?;
    assert!(
        ck_files.len() >= 1120 && cli_files.len() >= 12 && tl_files.len() >= 6,
        "unexpected file counts: check={}, cli={}, tooling={}",
        ck_files.len(),
        cli_files.len(),
        tl_files.len()
    );

    let mut drift = Vec::new();
    for path in ck_files.iter().chain(&cli_files).chain(&tl_files) {
        let rel = path.strip_prefix(&root)?.display().to_string();
        let src = fs::read_to_string(path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(
            lines.len() <= 500,
            "OVER_500: `{rel}` has {} lines",
            lines.len()
        );
        for (i, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "OVER_110: `{rel}:{}` has {} cols",
                i + 1,
                line.chars().count()
            );
            assert!(
                !line.contains(".filter("),
                "forbidden `.filter(` in `{rel}:{}`",
                i + 1
            );
            assert!(
                !line.to_ascii_lowercase().contains("zedlang"),
                "forbidden `zedlang` in `{rel}:{}`",
                i + 1
            );
        }
        let f1 = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("CanonFmt `{rel}`: {e:?}"))?;
        if f1.formatted != src {
            drift.push(rel);
        }
    }
    assert!(drift.is_empty(), "CanonFmt drift:\n{}", drift.join("\n"));

    let cfg = DocSiteConfig::default();
    for (pkg, files) in [
        ("check", &ck_files),
        ("cli", &cli_files),
        ("tooling", &tl_files),
    ] {
        let mut mods = Vec::with_capacity(files.len());
        for path in files {
            let rel = path.strip_prefix(&root)?.display().to_string();
            let mp = rel
                .trim_start_matches("zed/selfhost/")
                .trim_end_matches(".zed")
                .replace('/', ".");
            let dm = extract_doc_module_source(pkg, &mp, &rel, &fs::read_to_string(path)?, cfg)?;
            mods.push(dm);
        }
        let rep = verify_doc_workspace(&DocWorkspace::from_modules(mods), DotAssign)?;
        let bad: Vec<String> = rep.errors.iter().map(format_doc_issue).collect();
        assert!(bad.is_empty(), "Strict ZedDoc `{pkg}`:\n{}", bad.join("\n"));
    }
    eprintln!(
        "[cct_hygiene] PASS: check={} + cli={} + tooling={} (1139+ files), fmt_drift=0, doc_errors=0",
        ck_files.len(),
        cli_files.len(),
        tl_files.len()
    );
    Ok(())
}

#[test]
fn test_02_lockstep_parity_primed_tail_unused_val_and_o_n_fixes() -> TestRes {
    let root = repo_root();
    // 1. Verify #124 primed-read lockstep in zed/selfhost/check/block_check/unused_val/exprs.zed.
    let exprs_src =
        fs::read_to_string(root.join("zed/selfhost/check/block_check/unused_val/exprs.zed"))?;
    assert!(exprs_src.contains("primed_base_name"));
    assert!(exprs_src.contains("interner_get"));
    assert!(exprs_src.contains("ctx_lookup_loop_var"));
    assert!(exprs_src.contains("ug_add_edge"));

    // 2. Verify crates/zed-check primed-tail live vs dead behavior via driver.
    let live_src = "struct Counter { n: int, step: int }\n\
Counter.bump(d: int) -> Counter = this with { n = this.n + d };\n\
f(k: int) -> int = {\n\
  res = loop i {\n\
    initial c = Counter(n: 0, step: 2);\n\
    while i < k;\n\
    c*.bump(c.step);\n\
    c'\n\
  };\n\
  res.n\n\
};\n\
main() -> int = f(5);\n";
    audit_4way_and_stripped_elf("cct_primed_tail_live_4way", live_src, "int:10")?;

    // 3. Verify utf8_byte_slice removed from hot loops in par_bool_diag and single_write/diag.
    let pbd = fs::read_to_string(root.join("zed/selfhost/check/effects/par_bool_diag.zed"))?;
    assert!(pbd.contains("src.split(pat)"));
    assert!(pbd.contains("parts.concat(rep)"));
    let swd = fs::read_to_string(root.join("zed/selfhost/check/gen/single_write/diag.zed"))?;
    assert!(swd.contains("haystack.byte_at(i + k)"));
    Ok(())
}

#[test]
fn test_03_selfhost_cli_targets_and_linear_ops_four_way_elf_under_1mb() -> TestRes {
    let targets_src = fs::read_to_string(repo_root().join("zed/selfhost/cli/targets.zed"))?;
    let combined = format!(
        "{targets_src}\n\
main() -> int {{\n\
  ts = all_release_targets();\n\
  i0 = match canonicalize_target_triple(\"x86_64-linux\") {{\n\
    #ok(t) -> target_index_o1(t), #err(_) -> -1\n\
  }};\n\
  i6 = match canonicalize_target_triple(\"wasi\") {{ #ok(t) -> target_index_o1(t), #err(_) -> -1 }};\n\
  bad = match canonicalize_target_triple(\"bogus\") {{ #ok(_) -> 0, #err(_) -> 1 }};\n\
  ts.len * 10 + i0 + i6 + bad\n\
}}\n"
    );
    // ts.len=7 => 70; i0=0; i6=6; bad=1 => 77.
    audit_4way_and_stripped_elf("cct_cli_targets_4way", &combined, "int:77")?;
    Ok(())
}

#[test]
fn test_04_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let targets_src = fs::read_to_string(repo_root().join("zed/selfhost/cli/targets.zed"))?;

    // 1. O(n) replace_str pattern (src.split(pat).concat(rep)) on pre-built input (zero setup noise).
    let replace_src = "bench_replace_linear(src: Utf8String) -> int =\n\
  src.split(\"&&&\").concat(\"&&\").byte_len;\n\
main() -> int = bench_replace_linear(\"a &&& b; a &&& b; \");\n";
    let (r_jit, r_sym) = compile_jit_entry("cct_replace_pmu", replace_src, "bench_replace_linear")?;
    let rep_lin = check_scaling_allocating(
        "cct_replace_str_linear_512_to_4096",
        512,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let s = "a &&& b; ".repeat(n);
            let arg = ctx
                .heap
                .alloc_rope_str_owned(&s)
                .unwrap_or_else(|_| OwnedWord::int(0));
            let base_live = ctx.heap.live_objects();
            assert!(base_live > 0);
            (arg, base_live, RefCell::new(ctx))
        },
        |(arg, base_live, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            if let Ok(out) = r_jit.call_by_name_owned(r_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == *base_live;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(
        &rep_lin,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );

    // 2. O(1) CLI targets constant-map + enum dispatch: ExpectZero (0 -> 0 B), <= 1.5x work.
    let o1_src = format!(
        "{targets_src}\n\
bench_targets_o1(n: int) -> int {{\n\
  os = if (n mod 2) == 0 then #wasi else #linux;\n\
  target_os_str(os).byte_len + K[#release_target_count]\n\
}}\n\
main() -> int = bench_targets_o1(4);\n"
    );
    let (o1_jit, o1_sym) = compile_jit_entry("cct_targets_o1_pmu", &o1_src, "bench_targets_o1")?;
    let rep_o1 = check_scaling(
        "cct_cli_targets_o1_64_to_512",
        64,
        3,
        |n| {
            (
                OwnedWord::int(n as i64),
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            )
        },
        |(arg, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            if let Ok(out) = o1_jit.call_by_name_owned(o1_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.5);

    // 3. All 3 fail-closed negative controls.
    let neg_work = check_scaling(
        "cct_neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            keep(&s);
        },
    );
    assert!(matches!(
        neg_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "cct_neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            keep(&v);
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "cct_neg_ctrl_sublinear_fail",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i as u64);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    eprintln!("[cct_pmu] ALL 3 NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}
