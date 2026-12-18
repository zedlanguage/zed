//! Pre-v0.0.1 Pure-Zed closure audit: hygiene across all 43 owned `zed/selfhost/check/*/`
//! analysis & facet subdirectories, 4-way differential parity (`< 1 MB` stripped ELF),
//! and Core-0 hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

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
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const OWNED_SUBDIRS: &[&str] = &[
    "ad",
    "algebras",
    "approx",
    "arrow_names",
    "block_check",
    "codec",
    "contracts",
    "cost_check",
    "descent",
    "effects",
    "erased",
    "error_bounds",
    "facet",
    "facet_wire",
    "ffi",
    "fix_check",
    "gen",
    "inexact",
    "intrinsics",
    "introspect",
    "join",
    "layout",
    "linalg",
    "obligations",
    "order",
    "order_facet",
    "persist_store_wire",
    "ports_consume",
    "quant",
    "rec",
    "rec_fold",
    "scan",
    "store_schema",
    "struct_import",
    "taint",
    "tensor",
    "theories",
    "theories_wire",
    "typed_holes",
    "unit_check",
    "user_grammar_wire",
    "where_refine",
    "witness",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_chk_audit_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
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
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(manifest)
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    for entry in fs::read_dir(dir)? {
        let p = entry?.path();
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            out.push(p);
        }
    }
    Ok(())
}

fn parse_imports(src: &str, out: &mut Vec<String>) {
    for ln in src.lines() {
        if let Some(rest) = ln.strip_prefix("import ")
            && let Some(idx) = rest.rfind(".{")
        {
            out.push(rest[..idx].trim().to_string());
        }
    }
}

fn stage_transitive_imports(selfhost: &Path, dst: &Path, root_src: &str) -> TestRes {
    let mut seen = std::collections::BTreeSet::new();
    let mut queue = Vec::new();
    parse_imports(root_src, &mut queue);
    while let Some(mod_path) = queue.pop() {
        if !seen.insert(mod_path.clone()) {
            continue;
        }
        let rel = format!("{}.zed", mod_path.replace('.', "/"));
        let src_file = selfhost.join(&rel);
        if !src_file.is_file() {
            continue;
        }
        let dst_file = dst.join(&rel);
        if let Some(parent) = dst_file.parent() {
            fs::create_dir_all(parent)?;
        }
        let body = fs::read_to_string(&src_file)?;
        parse_imports(&body, &mut queue);
        fs::write(&dst_file, body)?;
    }
    Ok(())
}

fn link_selfhost_driver(tag: &str, driver_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let selfhost = repo_root().join("zed/selfhost");
    fs::write(
        tmp.path().join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    stage_transitive_imports(&selfhost, tmp.path(), driver_src)?;
    let entry_path = tmp.path().join("_audit_driver.zed");
    fs::write(&entry_path, driver_src)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry_path, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_staged_jit(
    tag: &str,
    driver_src: &str,
    fns: &[&str],
) -> Result<(JitModule, Vec<zed_intern::SymId>), Box<dyn Error>> {
    let linked = link_selfhost_driver(tag, driver_src)?;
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
    let mut syms = Vec::with_capacity(fns.len());
    for name in fns {
        syms.push(
            unit.interner
                .get(name)
                .ok_or_else(|| format!("missing fn `{name}`"))?,
        );
    }
    Ok((jit, syms))
}

fn verify_four_way(tag: &str, driver_src: &str, expected: i64) -> TestRes {
    let linked = link_selfhost_driver(tag, driver_src)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("[{tag}] verify_differential_with_mode: {e}"))?;
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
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
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_chk_aot_{tag}_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[audit_selfhost_check_analyses_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "[{}] work ratio {:.2}x > preferred {:.2}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if matches!(bytes_exp, BytesExpectation::MustAllocate) {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(
            br <= PREFERRED_RATIO,
            "[{}] bytes ratio {:.2}x > preferred {:.2}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

const ANALYSES_DRIVER_SRC: &str = r#"
import check.inexact.lattice_a.{e_precision_leak, ord_is_le};
import check.linalg.structure.{e_linalg_shape_mismatch, structured_kind_from_prelude_name};
import check.order.lattice.{seq_order_join, seq_order_meet, seq_order_refine_trivial, seq_order_reverse};
import check.order.lattice_a.{order_key_identity, order_rel_strict_asc};
import check.taint.lattice_a.{
  taint_lattice_minimal_upper_names,
  taint_lattice_standard,
  taint_set_bit,
  taint_set_clean,
  taint_set_ideal_size,
  taint_set_join,
  taint_set_meet,
  taint_set_untrusted,
};

/// Pure unboxed lattice hot loop (`ExpectZero` heap allocations).
bench_analysis_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  t0 = taint_set_join(taint_set_clean(), taint_set_bit(i mod 120));
  t1 = taint_set_meet(t0, taint_set_untrusted());
  ex = if ord_is_le(#lt) && ord_is_le(#eq) then 1 else 0;
  acc' = acc + taint_set_ideal_size(t0) + taint_set_ideal_size(t1) + ex;
}.acc;

/// Linear allocating analysis loop (`MustAllocate` `O(n)` string + lattice work).
bench_analysis_alloc(n: int) -> int {
  lat = taint_lattice_standard();
  key = order_key_identity();
  rel_asc = #ordered(order_rel_strict_asc(key));
  code = e_precision_leak();
  lcode = e_linalg_shape_mismatch();
  parts = loop i {
    initial .out: [Utf8String] = [];
    while i < n;
    nms = taint_lattice_minimal_upper_names(lat, taint_set_untrusted());
    lbl = nms[0] else #outOfBounds -> "";
    ord_r = seq_order_join(rel_asc, seq_order_reverse(seq_order_reverse(rel_asc)));
    ord_ok = match seq_order_meet(ord_r, rel_asc) { #ordered(_) -> 1, _ -> 0 };
    triv_ok = match seq_order_refine_trivial(rel_asc, i == 0) { #trivial -> 1, _ -> 0 };
    mat_ok = match structured_kind_from_prelude_name("Symmetric") { #symmetric -> 1, _ -> 0 };
    tag = if ord_ok == 1 && triv_ok >= 0 && mat_ok == 1 && lcode.byte_len > 0 {
      lbl ++ ":" ++ code
    } else { "" };
    out' = out.push(tag);
  }.out;
  parts.concat(",").byte_len
}

main() -> int = bench_analysis_zero_alloc(32) + bench_analysis_alloc(16);
"#;

#[test]
fn hygiene_all_43_owned_check_subdirs() -> TestRes {
    let check_root = repo_root().join("zed/selfhost/check");
    let mut files = Vec::new();
    for sub in OWNED_SUBDIRS {
        let dir = check_root.join(sub);
        assert!(dir.is_dir(), "missing owned check subdir: {sub}");
        collect_zed_files(&dir, &mut files)?;
    }
    assert!(files.len() >= 600, "found only {} owned files", files.len());
    let (mut over_500, mut over_110, mut stale_filter) = (0usize, 0usize, 0usize);
    for path in &files {
        let src = fs::read_to_string(path)?;
        let lines: Vec<&str> = src.lines().collect();
        if lines.len() > 500 {
            over_500 += 1;
        }
        for ln in &lines {
            if ln.chars().count() > 110 {
                over_110 += 1;
            }
            if ln.split("//").next().unwrap_or("").contains(".filter(") {
                stale_filter += 1;
            }
            assert!(!ln.contains("/home/"), "raw /home/ in {}", path.display());
        }
    }
    assert_eq!((over_500, over_110, stale_filter), (0, 0, 0));
    Ok(())
}

#[test]
fn four_way_parity_check_analyses_under_1mb_elf() -> TestRes {
    // zero_alloc(32) = 97; alloc(16) = 16*14 + 15 = 239; total = 336.
    verify_four_way("check_analyses", ANALYSES_DRIVER_SRC, 496)
}

#[test]
fn pmu_core0_scaling_and_negative_controls() -> TestRes {
    let (jit, syms) = compile_staged_jit(
        "check_analyses_pmu",
        ANALYSES_DRIVER_SRC,
        &["bench_analysis_zero_alloc", "bench_analysis_alloc"],
    )?;
    let (zero_sym, alloc_sym) = (syms[0], syms[1]);

    let ctx_z = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let rep_z = check_scaling(
        "selfhost_check_lattice_zero_alloc",
        512,
        4096,
        |n| n as i64,
        |&n| {
            let mut ctx = ctx_z.borrow_mut();
            let arg = OwnedWord::int(n);
            if let Ok(out) = jit.call_by_name_owned(zero_sym, &mut ctx, &[&arg]) {
                let v = out
                    .as_ref(&ctx.heap)
                    .ok()
                    .and_then(|r| r.as_word().as_int());
                let _ = ctx.heap.release(out);
                black_box(v);
            }
        },
    )?;
    assert_eq!(ctx_z.borrow().heap.live_objects(), 0);
    assert_linear(&rep_z, BytesExpectation::ExpectZero)?;

    let ctx_a = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let rep_a = check_scaling(
        "selfhost_check_analyses_linear_alloc",
        128,
        1024,
        |n| n as i64,
        |&n| {
            let mut ctx = ctx_a.borrow_mut();
            let arg = OwnedWord::int(n);
            if let Ok(out) = jit.call_by_name_owned(alloc_sym, &mut ctx, &[&arg]) {
                let v = out
                    .as_ref(&ctx.heap)
                    .ok()
                    .and_then(|r| r.as_word().as_int());
                let _ = ctx.heap.release(out);
                black_box(v);
            }
        },
    )?;
    assert_eq!(ctx_a.borrow().heap.live_objects(), 0);
    assert_linear(&rep_a, BytesExpectation::MustAllocate)?;

    let err_w = check_scaling(
        "neg_ctrl_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc);
        },
    )
    .and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(
        matches!(err_w, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control did not fail closed: {err_w:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    let err_b = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(err_b, Err(BenchError::UnexpectedAllocation { .. })),
        "ExpectZero negative control did not fail closed: {err_b:?}"
    );
    Ok(())
}
