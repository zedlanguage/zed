//! Core-0 Hardware-PMU scaling, 4-way `< 1 MB` stripped ELF parity, and
//! functional parity suite for CLI/tooling/driver hot-path optimizations:
//! - Lazy `SourceMap` construction in `format_source_verified*`
//! - Zero-`lstat` / `file_type()` filtering in `discover_zed_files` and `doc_site::discover`
//! - Single-pass `compute_mod_path` and pre-sized file reads / report rendering
//! - All 3 fail-closed PMU negative controls (including LCG `neg_sub`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DocSiteConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, SyntaxMode, build_aot, compile_source_with_mode, discover_zed_files,
    extract_doc_workspace, format_path, format_source_verified, format_source_verified_with_mode,
    verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_perf_cli_{tag}_{}_{seq}", std::process::id()));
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

fn build_synthetic_source(fn_count: usize) -> String {
    let mut s = String::with_capacity(fn_count * 72);
    for i in 0..fn_count {
        let _ = writeln!(s, "/// Computes f_{i}.\nf_{i}(x: int) -> int = x + {i};\n");
    }
    s
}

fn build_synthetic_tree(tag: &str, n_files: usize) -> Result<TempDirGuard, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"demo\";\n",
    )?;
    // Skipped directories and non-.zed noise files verify zero-alloc filtering.
    fs::create_dir_all(tmp.0.join(".hidden"))?;
    fs::write(tmp.0.join(".hidden/skip.zed"), "main() -> int = 0;\n")?;
    fs::create_dir_all(tmp.0.join("build"))?;
    fs::write(tmp.0.join("build/skip.zed"), "main() -> int = 0;\n")?;
    fs::create_dir_all(tmp.0.join("target"))?;
    fs::write(tmp.0.join("target/skip.zed"), "main() -> int = 0;\n")?;
    fs::write(tmp.0.join("README.txt"), "ignore\n")?;
    let src_dir = tmp.0.join("src");
    fs::create_dir_all(&src_dir)?;
    for i in 0..n_files {
        let sub = src_dir.join(format!("g{}", i % 4));
        fs::create_dir_all(&sub)?;
        let body = format!("/// Item {i}.\npub_fn_{i}(x: int) -> int = x + {i};\n");
        fs::write(sub.join(format!("mod_{i:04}.zed")), body)?;
    }
    Ok(tmp)
}

fn assert_pmu_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_w: f64,
    max_b: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(
        rep.metric,
        WorkMetric::RetiredInstructions,
        "{}: PMU required",
        rep.name
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= max_w,
        "{}: work {:.2}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(br <= max_b, "{}: bytes {:.2}x > {max_b:.2}x", rep.name, br);
    }
    Ok(())
}

const PARITY_SRC: &str = r#"
sum_linear(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  acc' = acc + bitAnd(i * 3 + 1, 255);
}.acc;

main() -> int = sum_linear(16);
"#;

#[test]
fn cli_tooling_functional_parity_and_edge_cases() -> TestRes {
    let tmp = build_synthetic_tree("func_parity", 12)?;
    let discovered = discover_zed_files(&tmp.0)?;
    assert_eq!(
        discovered.len(),
        12,
        "must skip .hidden, build, target, .txt"
    );
    assert!(discovered.windows(2).all(|w| w[0] <= w[1]));

    let check_rep = format_path(&tmp.0, true)?;
    assert!(check_rep.is_clean(true), "synthetic files should be clean");
    assert_eq!(check_rep.files.len(), 12);
    assert!(
        check_rep
            .render_summary(true)
            .contains("checked 12 file(s)")
    );

    let doc_ws = extract_doc_workspace(
        &tmp.0,
        DocSiteConfig {
            syntax_mode: SyntaxMode::DotAssign,
            document_private: false,
            strict_links: false,
        },
    )?;
    assert_eq!(doc_ws.modules.len(), 12);
    assert_eq!(doc_ws.total_items(), 12);
    assert!(doc_ws.modules.iter().all(|m| m.pkg == "demo"));

    // Happy-path and ParseFailed lazy-SourceMap paths on format_source_verified*.
    let ok_out = format_source_verified("ok.zed", "main() -> int = 1;\n")?;
    assert!(!ok_out.changed);
    let ok_dot = format_source_verified_with_mode(
        "ok_dot.zed",
        "main() -> int = 1;\n",
        SyntaxMode::DotAssign,
    )?;
    assert!(!ok_dot.changed);
    let bad = format_source_verified("bad.zed", "main( -> int = ;\n");
    assert!(bad.is_err(), "invalid syntax must still render diagnostics");
    Ok(())
}

#[test]
fn cli_tooling_4way_parity_and_stripped_elf() -> TestRes {
    let mut unit = compile_source_with_mode(
        "cli_tooling_4way",
        PARITY_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential("cli_tooling_4way", &mut unit, &OracleConfig::default())?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(
        outs.windows(2).all(|w| w[0] == w[1]),
        "4-way mismatch: {outs:?}"
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after main()");

    let tmp = TempDirGuard::new("cli_tooling_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("cli_tooling_aot"));
    bcfg.strip = true;
    let elf = fs::read(&build_aot(&unit, &bcfg)?.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "unexpected RPATH");
    eprintln!(
        "[4way+elf] cli_tooling: canonical={} stripped={} B, live=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn cli_tooling_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Format source verified 1x -> 8x scaling (lazy SourceMap fast path).
    let r_fmt = check_scaling_allocating(
        "format_source_verified_linear",
        16,
        3,
        build_synthetic_source,
        |src| {
            let out = format_source_verified_with_mode("bench.zed", src, SyntaxMode::DotAssign);
            assert!(out.is_ok());
            let _ = black_box(out);
        },
    )?;
    assert_pmu_report(
        &r_fmt,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // 2. Tree discovery 1x -> 8x scaling (zero-lstat file_type() filtering).
    let r_walk = check_scaling_allocating(
        "discover_zed_files_linear",
        16,
        3,
        |n| build_synthetic_tree("walk", n).expect("synthetic tree"),
        |tmp| {
            let files = discover_zed_files(&tmp.0);
            assert!(files.is_ok());
            let _ = black_box(files);
        },
    )?;
    assert_pmu_report(
        &r_walk,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // 3. Zero-alloc JIT baseline 1x -> 8x scaling.
    let unit = compile_source_with_mode(
        "cli_tooling_zero_alloc",
        PARITY_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let sym = unit
        .interner
        .get("sum_linear")
        .ok_or("missing sum_linear")?;
    let fid = jit.func_by_name(sym).ok_or("missing compiled sum_linear")?;
    let r_zero = check_scaling(
        "cli_tooling_jit_zero_alloc",
        500,
        5,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            let arg = OwnedWord::int(black_box(*n));
            let mut guard = ctx.borrow_mut();
            let out = jit.call_func_owned(fid, &mut guard, &[&arg]);
            assert!(out.is_ok());
            if let Ok(w) = out {
                let _ = guard.heap.release(w);
            }
            assert_eq!(guard.heap.live_objects(), 0);
        },
    )?;
    assert_pmu_report(
        &r_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // Negative control 1: O(n^2) work must fail closed with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // Negative control 2: sublinear/constant LCG work must fail linear min_ratio.
    let neg_sub = check_scaling(
        "neg_ctrl_sublinear_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            let bound = (n as u64).min(64);
            for i in 0..bound {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i | 1);
            }
            let _ = black_box(s);
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );

    // Negative control 3: allocation polarity mismatches must fail closed.
    assert!(r_fmt.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
