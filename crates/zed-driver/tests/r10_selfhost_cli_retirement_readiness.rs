//! Pre-retirement pure-Zed selfhost CLI (`zed/selfhost/cli/`) parity, cross-target, and scaling
//! harness: hygiene/`CanonFmt`, pure-Zed tests, 4-way differential parity + stripped `< 1 MB` AOT
//! ELF across all 9 subcommands, 7 release targets, and fail-closed negative controls, plus
//! `zed-benchkit` `1x -> 8x` scaling (`ExpectZero`, `MustAllocate`, and quadratic negative control).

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

const CLI_MODULES: &[&str] = &[
    "targets.zed",
    "args_types.zed",
    "args_parse.zed",
    "args_tools.zed",
    "dispatch.zed",
    "gardel_dispatch.zed",
];

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_cli_ready_{tag}_{}_{}",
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

fn selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

fn cli_dir() -> PathBuf {
    selfhost_dir().join("cli")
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

fn verify_stripped_elf(tag: &str, unit: &CompiledUnit, expected: &str) -> TestRes {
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
            assert!(!low.contains(bad), "[{tag}] leaked symbol `{sym}`");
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

fn stage_cli_parity_workspace(entry_src: &str) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new("parity_ws")?;
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let dst_cli = tmp.0.join("cli");
    let dst_tooling = tmp.0.join("tooling");
    let dst_diag = tmp.0.join("diag");
    fs::create_dir_all(&dst_cli)?;
    fs::create_dir_all(&dst_tooling)?;
    fs::create_dir_all(&dst_diag)?;
    for &name in CLI_MODULES {
        fs::copy(cli_dir().join(name), dst_cli.join(name))?;
    }
    fs::copy(
        selfhost_dir().join("tooling/bindings_gen.zed"),
        dst_tooling.join("bindings_gen.zed"),
    )?;
    fs::copy(
        selfhost_dir().join("diag/text_util.zed"),
        dst_diag.join("text_util.zed"),
    )?;
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    Ok((tmp, entry))
}

fn run_benchkit_workspace(
    entry_file: &Path,
    fn_name: &str,
    label: &str,
    small_n: usize,
    trials: usize,
) -> Result<Result<ScalingReport, BenchError>, Box<dyn Error>> {
    let cw = compile_workspace_file(
        entry_file,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            middle_end: MiddleEndLevel::Release,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !cw.has_errors(),
        "bench compile errors:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let unit = cw.require_compiled()?;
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
            assert_eq!(rt.heap.live_objects(), 0, "JIT bench leaked RC heap");
            (rt, black_box(val))
        },
    ))
}

#[test]
fn selfhost_cli_hygiene_canon_fmt_and_check() -> TestRes {
    let dir = cli_dir();
    for &file_name in CLI_MODULES {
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
        let fmt_res = format_source_verified(file_name, &src)?;
        assert_eq!(fmt_res.formatted, src, "{file_name}: CanonFmt drift");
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
            "{file_name}: duplicate check"
        );
    }
    Ok(())
}

#[test]
fn selfhost_cli_pure_zed_tests_and_zero_leaks() -> TestRes {
    let dir = cli_dir();
    let mut total_passed = 0usize;
    for file_name in ["targets.zed", "args_types.zed", "dispatch.zed"] {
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
        total_passed >= 24,
        "expected >= 24 pure-Zed CLI tests, got {total_passed}"
    );
    Ok(())
}

#[test]
fn selfhost_cli_four_way_parity_and_stripped_elf() -> TestRes {
    let entry_src = r#"
import cli.dispatch.{dispatch_cli};
import cli.gardel_dispatch.{parse_gardel_dispatch};
import cli.targets.{all_release_targets};

main() -> int {
  ok_sub = dispatch_cli(["zedc", "check", "--deny-warnings", "--dot-assign", "--json", "a.zed"]).exit_code == 0
    && dispatch_cli(["zedc", "fmt", "--check", "--dot-assign", "a.zed"]).exit_code == 0
    && dispatch_cli(["zedc", "--format", "--check", "a.zed"]).exit_code == 0
    && dispatch_cli(["zedc", "test", "--no-cache", "--dot-assign", "a.zed"]).exit_code == 0
    && dispatch_cli(["zedc", "run", "--single-core", "--no-threads", "--freestanding", "a.zed"]).exit_code == 0
    && dispatch_cli(["zedc", "bench", "--size", "64", "--json", "--dot-assign", "a.zed"]).exit_code == 0
    && dispatch_cli(["zedc", "doc", "--strict-links", "--dot-assign", "a.zed"]).exit_code == 0
    && dispatch_cli(["zedc", "inspect", "--emit", "clif", "--json", "a.zed"]).exit_code == 0
    && dispatch_cli(["zedc", "version", "--json"]).exit_code == 0
    && dispatch_cli(["zedc", "--version"]).exit_code == 0
    && dispatch_cli(["zedc", "-V"]).exit_code == 0;
  ts = all_release_targets();
  ok_t = loop {
    initial i = 0;
    initial .all_ok = ts.len == 7;
    while i < ts.len && all_ok;
    t = ts[i] else #outOfBounds -> "";
    r = dispatch_cli(["zedc", "build", "--opt", "release", "--strip", "--dot-assign", "--target", t, "--single-core", "--no-threads", "--freestanding", "--emit-target-json"]);
    all_ok' = r.exit_code == 0;
    i' = i + 1;
  }.all_ok;
  ok_g = match parse_gardel_dispatch(["test", "--mutate", "--max-mutants", "250", "a.zed"]) {
    #testMutate(_, cap, _, _) -> cap == 250,
    _ -> false,
  };
  ok_neg = dispatch_cli(["zedc"]).exit_code == 2
    && dispatch_cli(["zedc", "unknown"]).exit_code == 2
    && dispatch_cli(["zedc", "build", "--target", "riscv64-unknown-none", "a.zed"]).exit_code == 2
    && dispatch_cli(["zedc", "check", "--bogus-flag", "a.zed"]).exit_code == 2
    && dispatch_cli(["zedc", "bench", "--size", "0", "a.zed"]).exit_code == 2
    && dispatch_cli(["zedc", "build"]).exit_code == 2;
  if ok_sub && ok_t && ok_g && ok_neg then 7 else 0
}
"#;
    let (_tmp, entry_path) = stage_cli_parity_workspace(entry_src)?;
    let cw = compile_workspace_file(
        &entry_path,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !cw.has_errors(),
        "parity compile errors:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let linked_src = cw.linked_source.as_deref().ok_or("missing linked_source")?;
    let expected = "int:7";
    let rep = verify_differential_with_mode(
        "r10_cli_ready",
        linked_src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1);
    for val in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(val, expected, "4-way CLI parity mismatch");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(
        "cli_ready_linked.zed",
        linked_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let jit_run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_run.canonical, expected);
    assert_eq!(jit_run.live_objects, 0, "JIT RC leak");
    verify_stripped_elf("r10_cli_ready", &unit, expected)
}

#[test]
fn selfhost_cli_benchkit_1x_to_8x_scaling_and_negative_control() -> TestRes {
    let dispatch_file = cli_dir().join("dispatch.zed");

    // 1. O(1) target triple lookup (`<= 1.5x`, `ExpectZero`).
    let r_o1 = run_benchkit_workspace(
        &dispatch_file,
        "bench_o1_target_resolve",
        "cli_o1_tgt",
        64,
        5,
    )??;
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. O(n) zero-allocation CLI flag scan (`<= 9.0x`, `ExpectZero`).
    let r_zero = run_benchkit_workspace(
        &dispatch_file,
        "bench_zero_cli_flag_scan",
        "cli_lin_zero",
        64,
        5,
    )??;
    r_zero.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        r_zero.work_ratio <= 9.0,
        "O(n) zero CLI scan {:.2}x > 9.0x",
        r_zero.work_ratio
    );
    r_zero.assert_bytes(BytesExpectation::ExpectZero)?;

    // 3. O(n) allocating CLI parse+dispatch batch (`<= 9.0x`, `MustAllocate`).
    let r_alloc = run_benchkit_workspace(
        &dispatch_file,
        "bench_alloc_cli_dispatch_batch",
        "cli_lin_alloc",
        32,
        5,
    )??;
    r_alloc.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        r_alloc.work_ratio <= 9.0,
        "O(n) alloc CLI dispatch {:.2}x > 9.0x",
        r_alloc.work_ratio
    );
    r_alloc.assert_bytes(BytesExpectation::MustAllocate)?;

    // 4. Negative control: quadratic O(n^2) scan fails closed with WorkLimitExceeded.
    let neg_res = run_benchkit_workspace(
        &dispatch_file,
        "bench_neg_quadratic_cli_scan",
        "cli_neg_quad",
        16,
        3,
    )?;
    assert!(
        matches!(neg_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic CLI scan, got {neg_res:?}"
    );
    Ok(())
}
