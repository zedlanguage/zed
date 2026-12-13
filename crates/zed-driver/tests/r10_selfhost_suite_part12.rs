//! End-to-end verification harness for Pure-Zed Selfhost Verification Suite Part 12
//! (`zed/tests/selfhost_suite_part12/`):
//!
//! 1. **Hygiene, `CanonFmt` 0-drift & `zedc test` 100% pass:** validates all 8 Part 12
//!    modules (`<= 499` LOC/file, `<= 80` LOC/fn, `<= 110` cols, zero host-home paths,
//!    0-drift `CanonFmt(DotAssign)`, `0` compiler warnings, `max_check_executions == 1`,
//!    and 132/132 passing pure-Zed test cases).
//! 2. **4-Way Differential Parity & Stripped AOT ELF Audit:** verifies exact parity across
//!    `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, with `0`
//!    compiler symbols, `0` RPATHs, and `live_objects() == 0` for every Part 12 module.
//! 3. **`zed-benchkit` `1x -> 8x` Scaling & RC Zero-Leak:** validates `O(n)` zero-alloc,
//!    `O(n)` allocating, and `O(1)` Part 12 compiled JIT workloads (`<= 9.0x` / `<= 1.5x`,
//!    `BytesExpectation::{ExpectZero, MustAllocate}`, `live_objects() == 0`) plus a
//!    quadratic negative control (`WorkLimitExceeded`).
//! 4. **Negative Controls:** proves test-failure, format-drift, type-error, and symbolic
//!    calculus arity/carrier/unit defect rejection on mutated Part 12 fixtures.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box,
    check_scaling_fresh,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel};
use zed_diag::Severity;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    SyntaxMode, compile_source_with_mode, emit_aot_object, format_source_verified, inspect_elf64,
    link_aot_object, run_tests_file_with_mode, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::ast::Decl;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
static SERIAL_GUARD: Mutex<()> = Mutex::new(());

const PART12_MODULES: &[(&str, &str, usize, &str)] = &[
    (
        "t01_w4_w8_tags",
        "t01_w4_w8_tag_completeness.zed",
        17,
        "int:4",
    ),
    (
        "t02_contify_scc",
        "t02_wave_o2_contify_scc.zed",
        16,
        "int:4",
    ),
    (
        "t03_o6_o7_licm",
        "t03_wave_o6_o7_byte_and_licm.zed",
        9,
        "int:4",
    ),
    (
        "t04_gardel_wf",
        "t04_gardel_and_wavefront_edges.zed",
        11,
        "int:4",
    ),
    (
        "t05_sym_units",
        "t05_symbolic_unit_calculus.zed",
        8,
        "int:4",
    ),
    (
        "t06_low_fp_int",
        "t06_low_float_and_subbyte_ints.zed",
        42,
        "int:4",
    ),
    (
        "t07_7plat_cli",
        "t07_cross_target_7plat_triples.zed",
        13,
        "int:4",
    ),
    (
        "t08_neg_guards",
        "t08_negative_controls_and_invariants.zed",
        16,
        "int:4",
    ),
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_part12_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn part12_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/tests/selfhost_suite_part12")
}

fn assert_function_loc_limit(path: &Path, src: &str) {
    let mut interner = Interner::new();
    let parsed =
        zed_syntax::parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "{}: parse errors", path.display());
    let line_starts: Vec<usize> = std::iter::once(0)
        .chain(src.match_indices('\n').map(|(i, _)| i + 1))
        .collect();
    let line_of = |pos: usize| line_starts.partition_point(|&s| s <= pos);

    for &raw_id in &parsed.top_decls {
        if matches!(
            parsed.arena.decl(raw_id),
            Some(Decl::Function { .. } | Decl::Method { .. })
        ) && let Some(sp) = parsed.arena.decl_span(raw_id)
        {
            let fn_lines = line_of(sp.end.as_usize().saturating_sub(1))
                .saturating_sub(line_of(sp.start.as_usize()))
                + 1;
            assert!(fn_lines <= 80, "{}: fn {fn_lines} LOC > 80", path.display());
        }
    }
}

struct JitBenchFn {
    jit: JitModule,
    fid: zed_zir::FuncId,
}

impl JitBenchFn {
    fn compile(name: &str, src: &str, fn_name: &str) -> Result<Self, Box<dyn Error>> {
        let cfg = CompileConfig {
            middle_end: MiddleEndLevel::Release,
            ..CompileConfig::default()
        };
        let unit = compile_source_with_mode(name, src, cfg, SyntaxMode::DotAssign)?;
        assert!(!unit.has_errors(), "{name}: compile errors");
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
            },
        )?;
        let sym = unit
            .interner
            .get(fn_name)
            .ok_or("missing bench fn symbol")?;
        let fid = jit.func_by_name(sym).ok_or("missing compiled bench fn")?;
        Ok(Self { jit, fid })
    }

    fn run_once(&self, mut rt: RtContext, n: i64) -> (RtContext, i64) {
        let arg = OwnedWord::int(black_box(n));
        let Ok(out) = self.jit.call_func_owned(self.fid, &mut rt, &[&arg]) else {
            return (rt, -1);
        };
        let val = out.as_int().unwrap_or(-1);
        let _ = rt.heap.release(out);
        assert_eq!(rt.heap.live_objects(), 0, "JIT bench call leaked RC heap");
        (rt, black_box(val))
    }
}

#[test]
fn part12_hygiene_canon_fmt_and_test_pass() -> TestRes {
    let _guard = SERIAL_GUARD.lock().map_err(|_| "serial lock")?;
    let root = part12_root();
    assert!(root.join("zed.manifest").is_file(), "missing zed.manifest");

    let mut total_passed = 0usize;
    for &(_tag, file_name, expected_cases, _expected_main) in PART12_MODULES {
        let path = root.join(file_name);
        let src = fs::read_to_string(&path)?;
        assert!(src.lines().count() <= 499, "{file_name}: > 499 LOC");
        assert!(
            src.lines().all(|l| l.chars().count() <= 110),
            "{file_name}: > 110 cols"
        );
        assert!(
            !src.contains(concat!("/", "home/")),
            "{file_name}: host path leak"
        );
        assert_function_loc_limit(&path, &src);

        let formatted = format_source_verified(file_name, &src)?.formatted;
        assert_eq!(formatted, src, "{file_name}: CanonFmt drift");

        let unit = compile_source_with_mode(
            file_name,
            &src,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(!unit.has_errors(), "{file_name}: compile errors");
        assert_eq!(
            unit.staged.metrics.max_check_executions, 1,
            "{file_name}: duplicate check"
        );
        let warnings = unit
            .diagnostics
            .as_slice()
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count();
        assert_eq!(warnings, 0, "{file_name}: unexpected warnings");

        let report = run_tests_file_with_mode(&path, &RunConfig::default(), SyntaxMode::DotAssign)?;
        assert_eq!(report.failed, 0, "{file_name}: test failures");
        assert_eq!(report.passed, expected_cases, "{file_name}: case count");
        total_passed += report.passed;
    }
    assert_eq!(total_passed, 132);
    Ok(())
}

#[test]
fn part12_four_way_differential_parity_and_stripped_elf_audit() -> TestRes {
    let _guard = SERIAL_GUARD.lock().map_err(|_| "serial lock")?;
    let root = part12_root();
    for &(tag, file_name, _cases, expected) in PART12_MODULES {
        let path = root.join(file_name);
        let src = fs::read_to_string(&path)?;
        let rep = verify_differential_with_mode(
            tag,
            &src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicate check");
        assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel");
        assert_eq!(rep.jit_pre_pe_canonical, expected, "[{tag}] pre-PE JIT");
        assert_eq!(rep.jit_post_pe_canonical, expected, "[{tag}] post-PE JIT");
        assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT ELF");
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

        let unit = compile_source_with_mode(
            file_name,
            &src,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        let tmp = TempDirGuard::new(tag)?;
        let build_cfg = BuildConfig {
            strip: true,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            output_mode: AotOutputMode::PrintResult,
            ..BuildConfig::new(tmp.0.join(tag))
        };
        let obj = emit_aot_object(&unit, &build_cfg)?;
        let linked = link_aot_object(&obj, &build_cfg)?;
        assert!(linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);

        let elf_bytes = fs::read(&linked.binary.path)?;
        let info = inspect_elf64(&elf_bytes)?;
        for sym in info
            .defined
            .iter()
            .map(|s| s.name.as_str())
            .chain(info.undefined.iter().map(String::as_str))
        {
            let low = sym.to_ascii_lowercase();
            assert!(
                COMPILER_SYMBOL_DENYLIST
                    .iter()
                    .all(|bad| !low.contains(bad))
            );
        }
        assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

        let out = Command::new(&linked.binary.path).output()?;
        assert!(out.status.success());
        assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);
        eprintln!(
            "[part12-elf] {tag}: stripped_elf={} bytes (< 1 MB), 4-way={expected}, symbols=0, rpaths=0",
            linked.binary.size_bytes
        );
    }
    Ok(())
}

#[test]
fn part12_zed_benchkit_scaling_and_rc_zero_leak() -> TestRes {
    let _guard = SERIAL_GUARD.lock().map_err(|_| "serial lock")?;
    let root = part12_root();
    let t02 = fs::read_to_string(root.join("t02_wave_o2_contify_scc.zed"))?;
    let t06 = fs::read_to_string(root.join("t06_low_float_and_subbyte_ints.zed"))?;

    let lin_zero_src = format!(
        "{t02}\nbench_p12_zero_scc(n: int) -> int = run_two_node_scc(n);\n\
         bench_p12_o1_scc(n: int) -> int = even_acc(n mod 8, 0);\n\
         local quad_in(i: int, j: int, lim: int, acc: int) -> int = \
         if j >= lim then acc else quad_in(i, j + 1, lim, acc + ((i + j) mod 7));\n\
         local quad_out(i: int, lim: int, acc: int) -> int = \
         if i >= lim then acc else quad_out(i + 1, lim, quad_in(i, 0, lim, acc));\n\
         bench_p12_quad_neg(n: int) -> int = quad_out(0, n, 0);\n"
    );
    let lin_alloc_src = format!(
        "{t06}\nbench_p12_alloc_fp8(n: int) -> int {{\n  xs = loop i {{\n    \
         initial .buf = [0];\n    while i < n;\n    \
         buf' = buf.push(fp8_e5m2_canon_nan(i mod 256));\n  }}.buf;\n  xs.len\n}}\n"
    );

    let lin_zero = JitBenchFn::compile("p12_lin_zero", &lin_zero_src, "bench_p12_zero_scc")?;
    let rep_zero = check_scaling_fresh(
        "r10_part12_linear_zero",
        64,
        5,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| lin_zero.run_once(rt, n),
    )?;
    rep_zero.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep_zero.work_ratio <= 9.0);
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;

    let lin_alloc = JitBenchFn::compile("p12_lin_alloc", &lin_alloc_src, "bench_p12_alloc_fp8")?;
    let rep_alloc = check_scaling_fresh(
        "r10_part12_linear_alloc",
        64,
        5,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| lin_alloc.run_once(rt, n),
    )?;
    rep_alloc.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep_alloc.work_ratio <= 9.0);
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;

    let o1_fn = JitBenchFn::compile("p12_o1_scc", &lin_zero_src, "bench_p12_o1_scc")?;
    let rep_o1 = check_scaling_fresh(
        "r10_part12_o1_scc",
        64,
        5,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| o1_fn.run_once(rt, n),
    )?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    let quad = JitBenchFn::compile("p12_quad_neg", &lin_zero_src, "bench_p12_quad_neg")?;
    let quad_res = check_scaling_fresh(
        "r10_part12_quad_neg",
        16,
        3,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| quad.run_once(rt, n),
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn part12_negative_controls_prove_defect_rejection() -> TestRes {
    let _guard = SERIAL_GUARD.lock().map_err(|_| "serial lock")?;
    let root = part12_root();
    let tmp = TempDirGuard::new("neg_controls")?;

    // 1. Mutating an inline test expectation must fail `run_tests_file_with_mode`.
    let t02 = fs::read_to_string(root.join("t02_wave_o2_contify_scc.zed"))?;
    let broken_test = t02.replacen("10 -> 135", "10 -> 999", 1);
    assert_ne!(broken_test, t02);
    let broken_path = tmp.0.join("broken_test.zed");
    fs::write(&broken_path, &broken_test)?;
    let rep = run_tests_file_with_mode(&broken_path, &RunConfig::default(), SyntaxMode::DotAssign)?;
    assert!(rep.failed >= 1, "expected test failure on mutated fixture");

    // 2. Mutating whitespace must be caught by `format_source_verified`.
    let t07 = fs::read_to_string(root.join("t07_cross_target_7plat_triples.zed"))?;
    let unformatted = t07.replacen(") -> bool {", ")   ->   bool   {", 1);
    assert_ne!(unformatted, t07);
    let canon = format_source_verified("unformatted.zed", &unformatted)?.formatted;
    assert_ne!(canon, unformatted, "expected CanonFmt drift detection");

    // 3. Injecting a type error must be rejected by `compile_source_with_mode`.
    let t08 = fs::read_to_string(root.join("t08_negative_controls_and_invariants.zed"))?;
    let bad_type = format!("{t08}\nbad_return() -> int {{ true }}\n");
    let unit = compile_source_with_mode(
        "bad_type.zed",
        &bad_type,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(unit.has_errors(), "expected type error diagnostic");

    // 4. Symbolic calculus fail-closed static rejections (arity & non-differentiable carrier).
    for (src, code) in [
        (
            "main() -> rat = integral((x: rat, y: rat) -> x + y, 1r, 2r);",
            "E_AD_ARITY_MISMATCH",
        ),
        (
            "main() -> bool = integral((b: bool) -> b, true, false);",
            "E_AD_NON_DIFFERENTIABLE_TYPE",
        ),
    ] {
        let mut interner = Interner::new();
        let (parsed, resolved, typed) =
            check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
        assert!(parsed.errors.is_empty() && resolved.errors.is_empty());
        assert!(
            typed.diags.as_slice().iter().any(|d| d.code == code),
            "expected diagnostic {code}, got {:?}",
            typed.diags
        );
    }
    Ok(())
}
