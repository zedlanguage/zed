//! Pure-Zed Selfhost Scaling & Performance Benchmark Suite parity harness (`zed/tests/selfhost_bench_suite/`):
//! hygiene/CanonFmt, pure-Zed tests, 4-way differential parity + stripped <1 MB ELF, `zed-benchkit`
//! `1x -> 8x` scaling + negative controls, and `zedc bench --json` CLI verification.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel};
use zed_diag::Severity;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, PackageConfig, RunConfig, SyntaxMode, compile_source_with_mode,
    compile_workspace_file, emit_aot_object, format_source_verified, inspect_elf64,
    link_aot_object, run_jit, run_tests_file_with_mode, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::ast::Decl;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const BENCH_MODULES: &[(&str, &str, &str, usize)] = &[
    ("sb_b01_lex", "b01_lexer_parser.zed", "int:5", 5),
    ("sb_b02_res", "b02_resolver_scopes.zed", "int:5", 5),
    ("sb_b03_typ", "b03_typechecker_domains.zed", "int:5", 5),
    ("sb_b04_zir", "b04_zir_rc_perceus.zed", "int:5", 5),
    ("sb_b05_opt", "b05_egraph_opt_verify.zed", "int:5", 5),
    ("sb_b06_col", "b06_runtime_collections.zed", "int:6", 6),
    ("sb_b07_net", "b07_codecs_net_crypto.zed", "int:5", 5),
    ("sb_b08_bke", "b08_pure_zed_backends.zed", "int:5", 5),
    ("sb_b09_neg", "b09_negative_controls.zed", "int:6", 6),
];

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_bench_suite_{tag}_{}_{}",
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

fn suite_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/tests/selfhost_bench_suite")
}

fn check_fn_loc_limit(path: &Path, src: &str) -> TestRes {
    let mut interner = Interner::new();
    let parsed =
        zed_syntax::parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "{}: parse errors", path.display());
    let starts: Vec<usize> = std::iter::once(0)
        .chain(src.match_indices('\n').map(|(i, _)| i + 1))
        .collect();
    let line_of = |pos: usize| starts.partition_point(|&s| s <= pos);
    for &raw_id in &parsed.top_decls {
        let mut id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(id) {
            id = *decl;
        }
        if !matches!(
            parsed.arena.decl(id),
            Some(Decl::Function { .. } | Decl::Method { .. })
        ) {
            continue;
        }
        if let Some(sp) = parsed.arena.decl_span(id) {
            let loc = line_of(sp.end.as_usize().saturating_sub(1))
                .saturating_sub(line_of(sp.start.as_usize()))
                + 1;
            assert!(loc <= 80, "{}: fn has {loc} LOC > 80", path.display());
        }
    }
    Ok(())
}

fn verify_stripped_elf_binary(tag: &str, unit: &CompiledUnit, expected: &str) -> TestRes {
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.0.join(tag);
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(unit, &build_cfg)?;
    let linked = link_aot_object(&obj, &build_cfg)?;
    assert!(
        linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF >= 1 MB"
    );
    let elf_bytes = fs::read(&linked.binary.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    let syms = info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str));
    for sym in syms {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "[{tag}] compiler symbol `{sym}` leaked");
        }
    }
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "[{tag}] RPATH leaked"
    );
    let out = Command::new(&linked.binary.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT exit {:?}", out.status);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        expected,
        "[{tag}] AOT stdout"
    );
    Ok(())
}

fn verify_module_4way_and_stripped_elf(tag: &str, file_name: &str, expected: &str) -> TestRes {
    let src = fs::read_to_string(suite_dir().join(file_name))?;
    let rep =
        verify_differential_with_mode(tag, &src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicate check");
    for val in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(val, expected, "[{tag}] 4-way mismatch");
    }
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT >= 1 MB"
    );
    let unit = compile_source_with_mode(
        file_name,
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_run.canonical, expected, "[{tag}] JIT run mismatch");
    assert_eq!(jit_run.live_objects, 0, "[{tag}] JIT RC leak");
    verify_stripped_elf_binary(tag, &unit, expected)
}

fn run_benchkit(
    file: &Path,
    fn_name: &str,
    label: &str,
    small_n: usize,
    trials: usize,
) -> Result<Result<ScalingReport, BenchError>, Box<dyn Error>> {
    let src = fs::read_to_string(file)?;
    let cfg = CompileConfig {
        middle_end: MiddleEndLevel::Release,
        ..CompileConfig::default()
    };
    let unit = compile_source_with_mode(
        &file.display().to_string(),
        &src,
        cfg,
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{}: compile errors", file.display());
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
        .ok_or_else(|| format!("missing `{fn_name}`"))?;
    let fid = jit
        .func_by_name(sym)
        .ok_or_else(|| format!("no func `{fn_name}`"))?;
    Ok(check_scaling_fresh(
        label,
        small_n,
        trials,
        |n| (RtContext::default(), n as i64),
        |(mut rt, n)| {
            let arg = OwnedWord::int(black_box(n));
            let val = match jit.call_func_owned(fid, &mut rt, &[&arg]) {
                Ok(out) => {
                    let v = out.as_int().unwrap_or(-1);
                    let _ = rt.heap.release(out);
                    v
                }
                Err(_) => -1,
            };
            assert_eq!(rt.heap.live_objects(), 0, "JIT bench call leaked RC heap");
            (rt, black_box(val))
        },
    ))
}

fn locate_or_build_zedc() -> Result<PathBuf, Box<dyn Error>> {
    if let Some(pb) = std::env::var_os("CARGO_BIN_EXE_zedc")
        .map(PathBuf::from)
        .filter(|p| p.is_file())
    {
        return Ok(pb);
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let rel = root.join("build/cargo/release/zedc");
    if rel.is_file() {
        return Ok(rel);
    }
    if let Some(pb) = std::env::current_exe()?
        .ancestors()
        .skip(1)
        .map(|a| a.join("zedc"))
        .find(|p| p.is_file())
    {
        return Ok(pb);
    }
    let out = Command::new("cargo")
        .current_dir(&root)
        .args(["build", "--offline", "-p", "zedc", "--bin", "zedc"])
        .output()?;
    assert!(out.status.success(), "cargo build zedc failed");
    Ok(root.join("build/cargo/debug/zedc"))
}

fn verify_benchkit_positives(dir: &Path) -> TestRes {
    let cases = [
        (
            "b01_lexer_parser.zed",
            "bench_o1_token_tag_classify",
            "sb_o1",
            WorkExpectation::Sublinear { max_ratio: 1.5 },
            BytesExpectation::ExpectZero,
            1.5,
        ),
        (
            "b06_runtime_collections.zed",
            "bench_ologn_zero_sorted_rank_bsearch",
            "sb_olog",
            WorkExpectation::Sublinear { max_ratio: 2.0 },
            BytesExpectation::ExpectZero,
            2.0,
        ),
        (
            "b08_pure_zed_backends.zed",
            "bench_zero_linear_scan_regalloc",
            "sb_lz",
            WorkExpectation::Linear { min_ratio: 4.0 },
            BytesExpectation::ExpectZero,
            9.0,
        ),
        (
            "b06_runtime_collections.zed",
            "bench_alloc_map_set_roundtrip",
            "sb_la",
            WorkExpectation::Linear { min_ratio: 4.0 },
            BytesExpectation::MustAllocate,
            9.0,
        ),
    ];
    for (file, func, label, work, bytes, max_ratio) in cases {
        let rep = run_benchkit(&dir.join(file), func, label, 64, 5)??;
        rep.assert_work(work)?;
        assert!(
            rep.work_ratio <= max_ratio,
            "{label}: {:.2}x > {max_ratio}x",
            rep.work_ratio
        );
        rep.assert_bytes(bytes)?;
    }
    Ok(())
}

fn verify_benchkit_negatives(dir: &Path) -> TestRes {
    let neg = dir.join("b09_negative_controls.zed");
    assert!(matches!(
        run_benchkit(&neg, "bench_zero_neg_quadratic_pairs", "sb_nq", 16, 3)?,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let r_o1 = run_benchkit(&neg, "bench_o1_neg_hidden_linear", "sb_no1", 32, 3)??;
    assert!(matches!(
        r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    let r_ha = run_benchkit(&neg, "bench_zero_neg_hidden_alloc", "sb_nha", 32, 3)??;
    assert!(matches!(
        r_ha.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let r_zb = run_benchkit(&neg, "bench_alloc_neg_zero_bytes", "sb_nzb", 32, 3)??;
    assert!(matches!(
        r_zb.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(matches!(
        run_benchkit(&neg, "bench_alloc_neg_quadratic_bytes", "sb_nqb", 32, 3)?,
        Err(BenchError::BytesLimitExceeded { .. } | BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn selfhost_bench_suite_hygiene_canon_fmt_and_check() -> TestRes {
    let dir = suite_dir();
    let manifest = fs::read_to_string(dir.join("zed.manifest"))?;
    assert!(!manifest.contains("/home/") && !manifest.contains("/working_dir/"));
    for &(_, file_name, _, _) in BENCH_MODULES {
        let path = dir.join(file_name);
        let src = fs::read_to_string(&path)?;
        assert!(src.lines().count() <= 500, "{file_name}: > 500 LOC");
        for (idx, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{file_name}:{}: > 110 cols",
                idx + 1
            );
        }
        assert!(
            !src.contains("/home/") && !src.contains("/working_dir/"),
            "{file_name}: host path"
        );
        assert_eq!(
            format_source_verified(file_name, &src)?.formatted,
            src,
            "{file_name}: drift"
        );
        check_fn_loc_limit(&path, &src)?;
        let cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let cw = compile_workspace_file(&path, cfg)?;
        assert!(
            !cw.has_errors(),
            "{file_name}: {}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
        let warns = cw
            .diagnostics
            .as_slice()
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count();
        assert_eq!(warns, 0, "{file_name}: unexpected warnings");
        assert_eq!(
            cw.require_compiled()?.metrics().max_check_executions,
            1,
            "{file_name}: dup check"
        );
    }
    Ok(())
}

#[test]
fn selfhost_bench_suite_pure_zed_tests_and_zero_leaks() -> TestRes {
    let dir = suite_dir();
    let mut total_passed = 0usize;
    for &(_, file_name, _, _) in BENCH_MODULES {
        let rep = run_tests_file_with_mode(
            &dir.join(file_name),
            &RunConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(rep.failed, 0, "{file_name}: failures: {:?}", rep.cases);
        assert!(rep.passed > 0, "{file_name}: expected >0 tests");
        total_passed += rep.passed;
    }
    assert!(
        total_passed >= 140,
        "expected >= 140 tests, got {total_passed}"
    );
    Ok(())
}

#[test]
fn selfhost_bench_suite_four_way_parity_and_stripped_elf() -> TestRes {
    for &(tag, file_name, expected, _) in BENCH_MODULES {
        verify_module_4way_and_stripped_elf(tag, file_name, expected)?;
    }
    Ok(())
}

#[test]
fn selfhost_bench_suite_benchkit_1x_to_8x_and_negative_controls() -> TestRes {
    let dir = suite_dir();
    verify_benchkit_positives(&dir)?;
    verify_benchkit_negatives(&dir)
}

#[test]
fn selfhost_bench_suite_zedc_bench_cli_positive_and_negative() -> TestRes {
    let zedc = locate_or_build_zedc()?;
    let dir = suite_dir();
    let mut total_passed = 0usize;
    for &(_, file_name, _, expected_cases) in &BENCH_MODULES[..8] {
        let out = Command::new(&zedc)
            .args(["bench", "--dot-assign", "--size", "64", "--json"])
            .arg(dir.join(file_name))
            .output()?;
        let stdout = String::from_utf8(out.stdout)?;
        let stderr = String::from_utf8(out.stderr)?;
        assert!(
            out.status.success(),
            "zedc bench failed on {file_name}:\n{stdout}\n{stderr}"
        );
        assert!(stdout.contains("\"schema\":\"zedc.bench.v1\""));
        assert!(stdout.contains(&format!("\"passed\":{expected_cases},\"failed\":0")));
        total_passed += expected_cases;
    }
    assert_eq!(total_passed, 41, "expected 41 positive benchmarks");

    let neg_path = dir.join("b09_negative_controls.zed");
    let expected_fails: Vec<(String, String)> = fs::read_to_string(&neg_path)?
        .lines()
        .filter_map(|line| {
            let mut parts = line.split("expect-bench-fail:").nth(1)?.split_whitespace();
            Some((parts.next()?.to_owned(), parts.next()?.to_owned()))
        })
        .collect();
    assert_eq!(expected_fails.len(), 6, "expected 6 negative controls");
    let out = Command::new(&zedc)
        .args(["bench", "--dot-assign", "--size", "64", "--json"])
        .arg(&neg_path)
        .output()?;
    let stdout = String::from_utf8(out.stdout)?;
    let stderr = String::from_utf8(out.stderr)?;
    let payload = if stdout.contains("\"schema\":\"zedc.bench.v1\"") {
        &stdout
    } else {
        &stderr
    };
    assert!(!out.status.success(), "b09 unexpectedly passed:\n{payload}");
    assert!(
        payload.contains("\"passed\":0,\"failed\":6"),
        "b09 JSON:\n{payload}"
    );
    for (fn_name, reason) in &expected_fails {
        let slice = &payload[payload
            .find(&format!("\"name\":\"{fn_name}\""))
            .ok_or("missing case")?..];
        let v_key = "\"verdict\":\"";
        let tail = &slice[slice.find(v_key).ok_or("missing verdict")? + v_key.len()..];
        let verdict = &tail[..tail.find('"').ok_or("unterminated verdict")?];
        let frag = match reason.as_str() {
            "WorkLimitExceeded" => "exceeded limit 10.5x",
            "SublinearLimitExceeded" => "exceeded limit",
            "UnexpectedAllocation" => "unexpected allocation under ExpectZero",
            "UnexpectedZeroBytes" => "zero allocation under MustAllocate",
            "BytesLimitExceeded" => "bytes ratio",
            _ => "UNKNOWN_REASON",
        };
        assert!(
            verdict.contains(frag),
            "{fn_name}: expected `{frag}`, got `{verdict}`"
        );
    }
    Ok(())
}
