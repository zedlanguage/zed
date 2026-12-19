//! Rust <-> Pure-Zed (`zed/selfhost/syntax/fmt_indent4.zed`) bit-for-bit parity,
//! 4-way differential parity (`zed-kernel` == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//! `< 1 MB`, `0` compiler symbols, `live_objects() == 0`, `unique_poison_trips() == 0`),
//! and hardware-PMU `1x -> 8x` `O(n)` scaling + fail-closed negative controls for
//! `IndentWidth::Four` (`docs/TODO.md §1.2`).
//!
//! Run Core-0 hardware PMU verification with:
//! `ZED_BENCH_REQUIRE_PMU=1 ZED_RT_ASSERT_UNIQUE=1 taskset -c 0 cargo test --profile bench-test -p zed-driver --test feat_canonfmt_indent4_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
};
use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, kernel_to_word,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_differential_with_mode, word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_syntax::format::doc::{
    CANON_INDENT_WIDTH, CANON_LINE_WIDTH, DocArena, IndentWidth,
    format_source_canonical_with_indent,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

struct TempDirGuard(PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn stage_selfhost_entry(label: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_indent4_{label}_{}_{id}", std::process::id()));
    fs::create_dir(&dir)?;
    let tmp = TempDirGuard(fs::canonicalize(&dir)?);
    let src_root = repo_root().join("zed/selfhost");
    let manifest = src_root.join("zed.manifest");
    if manifest.exists() {
        fs::copy(&manifest, tmp.0.as_path().join("zed.manifest"))?;
    }
    let mut dirs: Vec<PathBuf> = ["span", "intern", "hash", "ds", "syntax"]
        .into_iter()
        .map(|sub| src_root.join(sub))
        .collect();
    while let Some(dir) = dirs.pop() {
        let dst_dir = tmp.0.as_path().join(dir.strip_prefix(&src_root)?);
        fs::create_dir_all(&dst_dir)?;
        for item in fs::read_dir(dir)? {
            let path = item?.path();
            let dst = tmp.0.as_path().join(path.strip_prefix(&src_root)?);
            if path.is_dir() {
                fs::create_dir_all(&dst)?;
                dirs.push(path);
            } else {
                fs::copy(path, dst)?;
            }
        }
    }
    let entry = tmp.0.as_path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    let ws = load_workspace_from_file(&entry, &dot_pkg_config())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_pruned_jit(
    linked: &str,
    entry_name: &str,
) -> Result<(JitModule, SymId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (parsed, resolved, typed) = zed_check::check_module_source_with_config(
        FileId(0),
        linked,
        &mut interner,
        zed_check::CheckConfig::DOT_ASSIGN,
    );
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(
        typed.diags.error_count() == 0 && typed.diags.warning_count() == 0,
        "{:?}",
        typed.diags
    );
    let suffix = format!("_pub_{entry_name}");
    let (def_id, sym) = resolved
        .defs
        .iter_enumerated()
        .find(|(_, d)| {
            if !d.is_top {
                return false;
            }
            let raw = interner.resolve_or_empty(d.name);
            raw == entry_name || (raw.starts_with("__zed_u") && raw.ends_with(&suffix))
        })
        .map(|(id, d)| (id, d.name))
        .ok_or_else(|| format!("missing entry `{entry_name}`"))?;
    let elab = elaborate_unit_checked_with_roots(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &[],
        &ElabReachRoots::Explicit(vec![def_id]),
        &interner,
    )?;
    let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &interner)?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Fast,
            atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, sym))
}

fn log_rep(r: &ScalingReport) {
    eprintln!(
        "[feat_canonfmt_indent4_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
}

const PARITY_PROBE_SRC: &str = r#"//! Rust <-> Pure-Zed `fmt_indent4` bit-identical parity probe.
import syntax.fmt_indent4.{canon4};

probe_canon4(src: Utf8String) -> Utf8String = match canon4(src) {
  #parseFailed(_) -> "__ERR_PARSE__",
  #reparseFailed(_) -> "__ERR_REPARSE__",
  #astMismatch(_) -> "__ERR_AST__",
  #commentRelocated(_) -> "__ERR_COMMENT__",
  out -> out,
};

main() -> int = 0;
"#;

const FOUR_WAY_INDENT4_SRC: &str = r#"//! 4-way differential parity kernel for `CANON_INDENT_WIDTH = 4` scaling & invariants.
scale_indent(raw: int, target: int) -> int {
  base = 2;
  if raw <= 0 { 0 } else if raw == base { target } else { raw * target / base }
}

max_line_cols(text: Utf8String) -> int {
  lines = text.split("\n");
  loop i {
    initial .best = 0;
    while i < lines.len;
    line = lines[i] else #outOfBounds -> "";
    best' = max(best, line.len);
  }.best
}

main() -> int {
  s0 = scale_indent(0, 4);
  s1 = scale_indent(2, 4);
  s2 = scale_indent(4, 4);
  s3 = scale_indent(6, 4);
  sample = "import a.one.{x};\nimport b.two.{y};\n\nf(n: int) -> int {\n    res = n + 1;\n    res\n}\n";
  cols = max_line_cols(sample);
  if s0 == 0 && s1 == 4 && s2 == 8 && s3 == 12 && cols <= 110 then 42 else 1
}
"#;

#[test]
fn test_01_rust_vs_selfhost_fmt_indent4_bit_identical_parity() -> TestRes {
    let linked = stage_selfhost_entry("parity", PARITY_PROBE_SRC)?;
    let (jit, probe_sym) = compile_pruned_jit(&linked, "probe_canon4")?;

    let mut samples: Vec<(&str, String)> = vec![
        (
            "nested_loop",
            "sum_to(n: int) -> int {\n  res = loop i {\n    initial .acc = 0;\n    while i < n;\n    acc' = acc + i;\n  }.acc;\n  res\n}\n".to_owned(),
        ),
        (
            "nested_match",
            "classify(x: int) -> int {\n  v = x + 1;\n  match v {\n    0 -> {\n      a = 1;\n      a + 1\n    },\n    _ -> 3,\n  }\n}\n".to_owned(),
        ),
        (
            "packed_imports",
            "//! Module header.\n\nimport a.b.{x};\n\n\nimport c.d.{y};\n\nh() -> int = 0;\n".to_owned(),
        ),
        (
            "boundary_110",
            "outer(a: int, b: int, c: int, d: int) -> int {\n  z = a + b;\n  combine_values_long_name(first_arg_value_alpha, second_arg_value_beta, third_arg_value_gamma, z + c + d)\n}\n".to_owned(),
        ),
        (
            "utf8_comments",
            "/// UTF-8 doc: café & λ.\nsafe_get(xs: [int], i: int) -> int {\n  // inline note: π\n  idx = i;\n  xs[idx] else #outOfBounds -> -1\n}\n".to_owned(),
        ),
        ("messy_unindented", "f(x: int) -> int {\ny = x + 1;\ny\n}\n".into()),
    ];

    for rel in [
        "zed/corpus/01-word-count.zed",
        "zed/corpus/02-histogram.zed",
        "zed/corpus/05-max-prefix-sum.zed",
        "zed/corpus/09-canonical-equal.zed",
        "zed/corpus/11-csv-split.zed",
    ] {
        samples.push((rel, fs::read_to_string(repo_root().join(rel))?));
    }

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for (name, src) in &samples {
        let rust_out = format_source_canonical_with_indent(FileId(0), src, IndentWidth::Four)?;
        let arg_word = kernel_to_word(&mut ctx, &Value::Str(src.clone()))?;
        let out_word = jit.call_by_name_owned(probe_sym, &mut ctx, &[&arg_word])?;
        let val = word_to_kernel(&ctx, out_word.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out_word)?;
        ctx.heap.release(arg_word)?;
        assert_eq!(ctx.heap.live_objects(), 0, "[{name}] JIT heap leak");
        assert_eq!(
            ctx.heap.unique_poison_trips(),
            0,
            "[{name}] unique poison trip"
        );
        let Value::Str(ref zed_out) = val else {
            return Err(format!("[{name}] expected Str from probe_canon4, got {val:?}").into());
        };
        assert_eq!(
            &rust_out.formatted, zed_out,
            "[{name}] Rust IndentWidth::Four != Pure-Zed fmt_indent4.zed"
        );
    }

    // Also run all 27 selfhost tests in `zed/selfhost/syntax/fmt_indent4_tests.zed`.
    let tests_path = repo_root().join("zed/selfhost/syntax/fmt_indent4_tests.zed");
    let ws = load_workspace_from_file(&tests_path, &dot_pkg_config())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let linked_tests = link_workspace_to_source(&ws);
    let (jit_t, main_t) = compile_pruned_jit(&linked_tests, "main")?;
    let mut ctx_t = RtContext::new(DEFAULT_STACK_LIMIT);
    let res_t = jit_t.call_by_name_owned(main_t, &mut ctx_t, &[])?;
    assert_eq!(res_t.as_ref(&ctx_t.heap)?.as_word().as_int(), Some(0));
    ctx_t.heap.release(res_t)?;
    assert_eq!(ctx_t.heap.live_objects(), 0, "fmt_indent4_tests leak");
    assert_eq!(
        ctx_t.heap.unique_poison_trips(),
        0,
        "fmt_indent4_tests poison"
    );
    eprintln!(
        "[feat_canonfmt_indent4_pmu] Rust == Pure-Zed bit-identical parity PASS ({} samples) + 27/27 fmt_indent4_tests PASS",
        samples.len()
    );
    Ok(())
}

#[test]
fn test_02_four_way_differential_parity_and_aot_elf() -> TestRes {
    let rep = verify_differential_with_mode(
        "fmt_indent4_4way",
        FOUR_WAY_INDENT4_SRC,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, "int:42");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES, "ELF >= 1 MB");

    let unit = compile_source_with_mode(
        "fmt_indent4_4way_aot",
        FOUR_WAY_INDENT4_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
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
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(42));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "4-way JIT heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "4-way poison trip");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_indent4_4way_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), "int:42");
    let _ = fs::remove_file(&built.binary.path);
    eprintln!(
        "[feat_canonfmt_indent4_pmu] 4-way PASS (int:42), stripped ELF={} B, 0 compiler syms, 0 leaks",
        audit.total_bytes
    );
    Ok(())
}

fn synth_zed_module(n_funcs: usize) -> String {
    let mut src = String::with_capacity(n_funcs.saturating_mul(140));
    src.push_str("import a.one.{alpha};\nimport b.two.{beta};\n\n");
    for i in 0..n_funcs {
        src.push_str(&format!(
            "fn_{i}(x: int, y: int) -> int {{\n  z = x + y + {i};\n  match z {{\n    0 -> z + 1,\n    _ -> z * 2,\n  }}\n}}\n\n"
        ));
    }
    src
}

fn synth_doc_arena(n_groups: usize) -> (DocArena, zed_syntax::format::doc::DocId) {
    let mut arena = DocArena::new();
    let mut items = Vec::with_capacity(n_groups);
    for i in 0..n_groups {
        let head = arena.text(&format!("fn_{i}(a, b) {{"));
        let body = arena.text(&format!("val_{i} = a + b;"));
        let nl = arena.hard_line();
        let inner = arena.concat(&[nl, body]);
        let nested = arena.nest(CANON_INDENT_WIDTH, inner);
        let rb = arena.static_text("}");
        let block = arena.concat(&[head, nested, nl, rb, nl]);
        items.push(arena.group(block));
    }
    let root = arena.concat(&items);
    (arena, root)
}

#[test]
fn test_03_canonfmt_indent4_linear_pmu_scaling_and_negative_controls() -> TestRes {
    let rep_src = check_scaling(
        "canonfmt_indent4_source_linear",
        32,
        5,
        synth_zed_module,
        |src| {
            let out =
                format_source_canonical_with_indent(FileId(0), black_box(src), IndentWidth::Four);
            black_box(out.map(|o| o.formatted.len()).unwrap_or(0))
        },
    )?;
    log_rep(&rep_src);
    rep_src.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_src.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_src.work_ratio < 10.5,
        "work_ratio {} >= 10.5",
        rep_src.work_ratio
    );

    let rep_doc = check_scaling(
        "doc_arena_render_indent4_linear",
        256,
        7,
        synth_doc_arena,
        |(arena, root)| {
            black_box(
                arena
                    .render_with_indent(*root, CANON_LINE_WIDTH, IndentWidth::Four)
                    .len(),
            )
        },
    )?;
    log_rep(&rep_doc);
    rep_doc.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_doc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_doc.work_ratio < 10.5,
        "doc work_ratio {} >= 10.5",
        rep_doc.work_ratio
    );

    let rep_o1 = check_scaling(
        "indent4_scale_indent_o1_zero_alloc",
        64,
        7,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..4096usize {
                acc = acc.wrapping_add(IndentWidth::Four.scale_indent(black_box((i + n) & 6)));
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_o1);
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // Fail-closed negative control A: deliberate O(n^2) loop MUST fail the 1x -> 8x scaling check.
    let neg_quad = check_scaling(
        "neg_control_quadratic_must_fail",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "O(n^2) negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );

    // Fail-closed negative control B: deliberate heap alloc MUST fail ExpectZero.
    let neg_alloc = check_scaling(
        "neg_control_unexpected_alloc_must_fail",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1u8; n];
            black_box(v.len())
        },
    )?;
    let alloc_check = neg_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_check, Err(BenchError::UnexpectedAllocation { .. })),
        "heap-alloc negative control must fail ExpectZero, got {alloc_check:?}"
    );
    Ok(())
}
