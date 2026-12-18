//! Pre-retirement lockstep parity, hygiene, strict ZedDoc, 4-way `< 1 MB` stripped AOT ELF,
//! and Core-0 Hardware-PMU `1x -> 8x` scaling audit for `zed/selfhost/kernel/**` (144 files)
//! and `zed/selfhost/stage1_driver/**` (79 files).

#![forbid(unsafe_code)]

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
        "zed_kernel_s1_audit_{tag}_{}_{}.{ext}",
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
    assert!(!unit.has_errors());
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
        "[kernel_s1_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[kernel_s1_pmu] {} ({:?}): work={:.3}x ({}->{}), bytes={:?} ({}->{})",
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
fn test_01_hygiene_canon_fmt_and_strict_doc_links_223_files() -> TestRes {
    let root = repo_root();
    let (mut k_files, mut s1_files) = (Vec::new(), Vec::new());
    walk_zed(&root.join("zed/selfhost/kernel"), &mut k_files)?;
    walk_zed(&root.join("zed/selfhost/stage1_driver"), &mut s1_files)?;
    assert!(
        k_files.len() >= 144 && s1_files.len() >= 79,
        "unexpected file counts: kernel={}, stage1_driver={}",
        k_files.len(),
        s1_files.len()
    );

    let mut drift = Vec::new();
    for path in k_files.iter().chain(&s1_files) {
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
        }
        let f1 = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("CanonFmt `{rel}`: {e:?}"))?;
        if f1.formatted != src {
            drift.push(rel);
        }
    }
    assert!(drift.is_empty(), "CanonFmt drift:\n{}", drift.join("\n"));

    let cfg = DocSiteConfig::default();
    for (pkg, files) in [("kernel", &k_files), ("stage1_driver", &s1_files)] {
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
        "[kernel_s1_hygiene] PASS: kernel={} + stage1_driver={} (223+ files), OVER_500=0, OVER_110=0, fmt_drift=0, doc_errors=0",
        k_files.len(),
        s1_files.len()
    );
    Ok(())
}

fn stage_parse_f64_source(_tag: &str, main_body: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root();
    let x64_consts = fs::read_to_string(root.join("zed/backend/x64_full/x64_enc_consts.zed"))?;
    let bytes_util = fs::read_to_string(root.join("zed/backend/x64_full/bytes_util.zed"))?
        .lines()
        .filter(|l| !l.trim_start().starts_with("import "))
        .collect::<Vec<_>>()
        .join("\n");
    let parse_f64 = fs::read_to_string(root.join("zed/selfhost/stage1_driver/parse_f64.zed"))?
        .lines()
        .filter(|l| !l.trim_start().starts_with("import "))
        .collect::<Vec<_>>()
        .join("\n");
    let body = main_body
        .lines()
        .filter(|l| !l.trim_start().starts_with("import "))
        .collect::<Vec<_>>()
        .join("\n");
    Ok(format!("{x64_consts}\n{bytes_util}\n{parse_f64}\n{body}\n"))
}

#[test]
fn test_02_kernel_and_stage1_four_way_parity_and_stripped_elf_under_1mb() -> TestRes {
    // 1. Kernel CPW_MODE constant map + KMP + dedup + windows 4-way ELF < 1 MB.
    let cpw_src =
        fs::read_to_string(repo_root().join("zed/selfhost/kernel/coll_part_win_prims.zed"))?;
    let kernel_combined = format!(
        "{cpw_src}\n\
main() -> int {{\n\
  m1 = CPW_MODE[#startsWith] + CPW_MODE[#distinct] + CPW_MODE[#countsBy2];\n\
  d1 = match classify_coll_part_win_mode(CPW_MODE[#startsWith]) {{ #seq_subseq -> 1, _ -> 0 }};\n\
  d2 = match classify_coll_part_win_mode(CPW_MODE[#distinct]) {{ #dedup_freq -> 1, _ -> 0 }};\n\
  d3 = match classify_coll_part_win_mode(CPW_MODE[#whereMap1]) {{ #higher_order -> 1, _ -> 0 }};\n\
  idx = kmp_index_of([1, 2, 1, 2, 3, 4], [1, 2, 3]);\n\
  ded = dedup_ints([1, 1, 2, 2, 2, 3]);\n\
  sr = if is_sorted_ints(ded) then 1 else 0;\n\
  wc = window_count(10, 3);\n\
  m1 + d1 + d2 + d3 + idx + ded.len + sr + wc\n\
}}\n"
    );
    // m1 = 17 + 28 + 35 = 80; d1+d2+d3 = 3; idx = 2; ded.len = 3; sr = 1; wc = 8 => 97.
    audit_4way_and_stripped_elf("selfhost_kernel_cpw_4way", &kernel_combined, "int:97")?;

    // 2. Stage1 driver parse_f64 4-way ELF < 1 MB via workspace linking.
    let linked = stage_parse_f64_source(
        "s1_ws",
        "import stage1_driver.parse_f64.{parse_f64_lit_bits};\n\
main() -> int {\n\
  a = match parse_f64_lit_bits(\"1.5\") { #badFloat -> 0, b -> if b == 4609434218613702656 then 10 else 1 };\n\
  b = match parse_f64_lit_bits(\"0.0\") { #badFloat -> 0, v -> if v == 0 then 20 else 2 };\n\
  c = match parse_f64_lit_bits(\"not_a_float\") { #badFloat -> 30, _ -> 3 };\n\
  a + b + c\n\
}\n",
    )?;
    audit_4way_and_stripped_elf("selfhost_stage1_parse_f64_4way", &linked, "int:60")?;
    Ok(())
}

#[test]
fn test_03_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let cpw_src =
        fs::read_to_string(repo_root().join("zed/selfhost/kernel/coll_part_win_prims.zed"))?;

    // 1. Kernel KMP + dedup_ints: O(n) MustAllocate 1x -> 8x.
    let k_lin_src = format!(
        "{cpw_src}\n\
bench_kmp_dedup(n: int) -> int {{\n\
  hay = loop i {{\n\
    initial .out: [int] = [];\n\
    while i < n;\n\
    out' = out.push(if i == n - 1 then 9 else (i mod 3));\n\
  }}.out;\n\
  idx = kmp_index_of(hay, [0, 1, 2, 9]);\n\
  ded = dedup_ints(hay);\n\
  idx + ded.len + CPW_MODE[#indexOfSubseq]\n\
}}\n\
bench_cpw_o1(n: int) -> int {{\n\
  tag = if (n mod 2) == 0 then CPW_MODE[#startsWith] else CPW_MODE[#distinct];\n\
  match classify_coll_part_win_mode(tag) {{ #seq_subseq -> 1, #dedup_freq -> 2, _ -> 0 }}\n\
}}\n\
main() -> int = bench_kmp_dedup(16) + bench_cpw_o1(16);\n"
    );
    let (k_jit, k_lin_sym) = compile_jit_entry("kernel_kmp_pmu", &k_lin_src, "bench_kmp_dedup")?;
    let rep_k_lin = check_scaling_allocating(
        "kernel_cpw_kmp_dedup_64_to_512",
        64,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            if let Ok(out) = k_jit.call_by_name_owned(k_lin_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(
        &rep_k_lin,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );

    // 2. Kernel CPW_MODE constant map dispatch: O(1) ExpectZero 1x -> 8x.
    let (k_o1_jit, k_o1_sym) = compile_jit_entry("kernel_cpw_o1", &k_lin_src, "bench_cpw_o1")?;
    let rep_k_o1 = check_scaling(
        "kernel_cpw_mode_o1_64_to_512",
        64,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            if let Ok(out) = k_o1_jit.call_by_name_owned(k_o1_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(&rep_k_o1, BytesExpectation::ExpectZero, 1.5, 1.5);

    // 3. Stage1 driver parse_f64_lit_bits: O(n) MustAllocate 1x -> 8x.
    let linked = stage_parse_f64_source(
        "s1_pmu",
        "import stage1_driver.parse_f64.{parse_f64_lit_bits};\n\
bench_parse_f64(n: int) -> int {\n\
  loop i {\n\
    initial .acc = 0;\n\
    while i < n;\n\
    raw = if (i mod 2) == 0 then \"3.14159265\" else \"2.71828182\";\n\
    v = match parse_f64_lit_bits(raw) { #badFloat -> 0, bits -> bits mod 1024 };\n\
    acc' = acc + v;\n\
  }.acc\n\
}\n\
main() -> int = bench_parse_f64(8);\n",
    )?;

    let (s1_jit, s1_sym) = compile_jit_entry("stage1_parse_f64_pmu", &linked, "bench_parse_f64")?;
    let rep_s1 = check_scaling_allocating(
        "stage1_parse_f64_64_to_512",
        64,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            if let Ok(out) = s1_jit.call_by_name_owned(s1_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(
        &rep_s1,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );

    // 4. All 3 fail-closed negative controls.
    let neg_work = check_scaling(
        "neg_ctrl_quadratic_work",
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
        "neg_ctrl_unexpected_alloc",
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
        "neg_ctrl_sublinear_fail",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    eprintln!("[kernel_s1_pmu] ALL 3 NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}
