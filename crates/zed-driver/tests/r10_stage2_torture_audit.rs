//! End-to-end torture audit & regression suite for the pure-Zed `Stage2` self-hosted compiler
//! (`zed/selfhost/stage1_driver/`).
//!
//! Verifies:
//! 1. Real `Stage1 -> Stage2 == Stage3` bit-identical ELF64 `.o` and executable fixpoint.
//! 2. Every real bug fixed in `Stage2` (ZERO Rust compiler at runtime) + fail-closed negative controls:
//!    - Target triple & alias canonicalization (`linux-x64`, `macos-arm64`, `wasm32-wasi`, etc.)
//!    - Exact argument-count rejection on `version`, `targets`, `info`, `emit-obj`
//!    - `test` blocks with brace-terminated boolean expressions, `stmt; tail_expr`, bare identifier
//!      test names, and standalone `test`-only modules
//!    - `test_eval` short-circuiting `&&`/`||`, negative modulus fail-closed, negative top-level consts
//!    - `bench --size` positive integer validation (and rejection on non-`bench` commands)
//! 3. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).
//! 4. `zed-benchkit` `1x -> 8x` scaling (`MustAllocate` + `ExpectZero` + negative controls).

#![forbid(unsafe_code)]

#[expect(
    dead_code,
    reason = "shared stage1 harness exposes helpers for sibling suites"
)]
#[path = "common/real_stage1.rs"]
mod real_stage1;

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use real_stage1::{
    Stage1Config, TempDirGuard, ensure_native_stage1_exe, self_compile_stage,
    stage_combined_workspace,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, black_box, check_scaling,
    check_scaling_allocating,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, verify_differential};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn run_exe(exe: &Path, args: &[&str]) -> Result<Output, Box<dyn Error>> {
    Ok(Command::new(exe).args(args).output()?)
}

fn out_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn err_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn assert_target_and_cli_regressions(stage2: &Path, tmp: &Path) -> TestRes {
    let app = tmp.join("app.zed");
    let obj = tmp.join("app.o");
    fs::write(&app, "NEG = -5;\nmain() -> int = NEG + 10;\n")?;
    let app_s = app.to_str().ok_or("utf8")?;
    let obj_s = obj.to_str().ok_or("utf8")?;

    // Target canonicalization across advertised triples & short aliases:
    // host x86-64 Linux builds cleanly; non-Linux-x64 targets fail closed with exit code 2
    // naming the canonicalized triple (STAGE1-01..02).
    let linux_out = run_exe(
        stage2,
        &["build", "--target", "linux-x64", app_s, "-o", obj_s],
    )?;
    assert!(
        linux_out.status.success(),
        "target linux-x64: {}",
        err_str(&linux_out)
    );
    assert!(
        out_str(&linux_out).contains("target=x86_64-unknown-linux-gnu"),
        "expected canon x86_64-unknown-linux-gnu, got {}",
        out_str(&linux_out)
    );
    for (input, canon) in [
        ("x86_64-apple-darwin", "x86_64-apple-darwin"),
        ("aarch64-pc-windows-msvc", "aarch64-pc-windows-msvc"),
        ("wasm32-wasi", "wasm32-unknown-unknown"),
        ("linux-arm64", "aarch64-unknown-linux-gnu"),
        ("macos-arm64", "aarch64-apple-darwin"),
        ("windows-x64", "x86_64-pc-windows-msvc"),
    ] {
        let out = run_exe(stage2, &["build", "--target", input, app_s, "-o", obj_s])?;
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected fail-closed exit 2 for unsupported stage1 target {input}, got {:?}: {}",
            out.status.code(),
            err_str(&out)
        );
        assert!(
            err_str(&out).contains(&format!("target '{canon}'")),
            "expected canonicalized unsupported target '{canon}' in stderr, got {}",
            err_str(&out)
        );
    }

    // Negative control: unknown target fails closed with exit code 2.
    let bad_t = run_exe(stage2, &["build", "--target", "sparc64-none", app_s])?;
    assert_eq!(bad_t.status.code(), Some(2));

    // Negative controls: extra trailing args fail closed with exit code 2.
    for args in [
        vec!["version", "extra"],
        vec!["--version", "extra"],
        vec!["targets", "extra"],
        vec!["info", "--json", "extra"],
        vec!["emit-obj", app_s, obj_s, "extra"],
    ] {
        let out = run_exe(stage2, &args)?;
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit 2 for {args:?}, got {:?}",
            out.status.code()
        );
    }

    // `bench --size` validation (rejects non-integer, zero, and non-bench `--size`).
    let ok_b = run_exe(stage2, &["bench", "--size", "64", app_s])?;
    assert!(ok_b.status.success(), "bench ok failed: {}", err_str(&ok_b));
    assert_eq!(out_str(&ok_b), "ok: main() => 5\n");
    for bad in [
        vec!["bench", "--size", "bogus", app_s],
        vec!["bench", "--size", "0", app_s],
        vec!["run", "--size", "64", app_s],
    ] {
        let out = run_exe(stage2, &bad)?;
        assert_eq!(out.status.code(), Some(2), "expected exit 2 for {bad:?}");
    }
    Ok(())
}

fn assert_test_and_eval_regressions(stage2: &Path, tmp: &Path) -> TestRes {
    // 1. Brace-terminated boolean `test` blocks: false MUST fail, true MUST pass.
    let brace_fail = tmp.join("brace_fail.zed");
    fs::write(
        &brace_fail,
        "id(x: int) -> int = x;\ntest \"if_false\" { if id(1) == 1 { false } else { true } }\n",
    )?;
    let r = run_exe(stage2, &["test", brace_fail.to_str().ok_or("utf8")?])?;
    assert!(!r.status.success(), "brace false test must fail closed");
    assert!(err_str(&r).contains("evaluated to false"));

    let brace_ok = tmp.join("brace_ok.zed");
    fs::write(
        &brace_ok,
        "id(x: int) -> int = x;\ntest \"if_true\" { if id(1) == 1 { true } else { false } }\n",
    )?;
    let r = run_exe(stage2, &["test", brace_ok.to_str().ok_or("utf8")?])?;
    assert!(r.status.success(), "brace true failed: {}", err_str(&r));

    // 2. `stmt; tail_expr` test bodies + bare identifier test names + standalone test-only file.
    let multi = tmp.join("multi_test.zed");
    fs::write(
        &multi,
        "test bare_ident_test {\n  x = 20;\n  x + 22 == 42\n}\n",
    )?;
    let r = run_exe(stage2, &["test", multi.to_str().ok_or("utf8")?])?;
    assert!(r.status.success(), "multi_test failed: {}", err_str(&r));
    assert!(out_str(&r).contains("ok: 1/1 tests passed"));

    let multi_fail = tmp.join("multi_fail.zed");
    fs::write(&multi_fail, "test bare_fail {\n  x = 1;\n  x == 2\n}\n")?;
    let r = run_exe(stage2, &["test", multi_fail.to_str().ok_or("utf8")?])?;
    assert!(!r.status.success(), "stmt+false tail must fail closed");

    // 3. `&&` / `||` short-circuiting prevents division-by-zero in unevaluated RHS.
    let sc = tmp.join("short_circuit.zed");
    fs::write(
        &sc,
        "id(x: int) -> int = x;\nmain() -> bool = (false && (1 div id(0) == 0)) || (true || (1 div id(0) == 0));\n",
    )?;
    let r = run_exe(stage2, &["run", sc.to_str().ok_or("utf8")?])?;
    assert!(r.status.success(), "short-circuit failed: {}", err_str(&r));
    assert_eq!(out_str(&r), "ok: main() => true\n");

    // 4. Negative modulus fails closed in evaluator.
    let neg_mod = tmp.join("neg_mod.zed");
    fs::write(
        &neg_mod,
        "id(x: int) -> int = x;\nmain() -> int = 5 mod id(-3);\n",
    )?;
    let r = run_exe(stage2, &["run", neg_mod.to_str().ok_or("utf8")?])?;
    assert!(!r.status.success(), "negative modulus must fail closed");
    assert!(err_str(&r).contains("modulus must be strictly positive"));
    Ok(())
}

/// Builds real `Stage1 -> Stage2 == Stage3` and runs all torture-audit regressions on `Stage2`.
#[test]
fn r10_stage2_fixpoint_and_bug_regressions() -> TestRes {
    let stage1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let ws = stage_combined_workspace("r10_stage2_torture_ws")?;
    let out = TempDirGuard::new("r10_stage2_torture_out")?;

    let stage2 = self_compile_stage("stage2", &stage1.path, ws.path(), out.path(), "stage2")?;
    let stage3 = self_compile_stage("stage3", &stage2.exe_path, ws.path(), out.path(), "stage3")?;

    assert_eq!(
        stage2.obj_sha256, stage3.obj_sha256,
        "Stage2 != Stage3 object SHA-256"
    );
    assert_eq!(
        stage2.exe_sha256, stage3.exe_sha256,
        "Stage2 != Stage3 executable SHA-256"
    );
    assert_eq!(stage2.obj_blake3, stage3.obj_blake3);
    assert_eq!(stage2.exe_blake3, stage3.exe_blake3);

    let cases = TempDirGuard::new("r10_stage2_cases")?;
    assert_target_and_cli_regressions(&stage2.exe_path, cases.path())?;
    assert_test_and_eval_regressions(&stage2.exe_path, cases.path())?;
    Ok(())
}

/// Verifies 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF < 1 MB`).
#[test]
fn r10_stage2_four_way_differential_parity() -> TestRes {
    let src = r#"
NEG = -5;
id(x: int) -> int = x;
main() -> (int, bool, int) = {
    sc = (false && ((1 div id(0)) == 0)) || (true || ((1 div id(0)) == 0));
    rem = (17 mod id(5)) else #divByZero -> -1;
    (NEG + 10, sc, rem)
};
"#;
    let rep = verify_differential("r10_stage2_parity", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF exceeded 1 MB: {} B",
        rep.aot_size_bytes
    );
    assert!(rep.kernel_canonical.contains('5'));
    assert!(rep.kernel_canonical.contains("true"));
    assert!(rep.kernel_canonical.contains('2'));
    Ok(())
}

fn gen_fmt_module(n: usize) -> String {
    let mut s = String::with_capacity(n * 48 + 32);
    for i in 0..n {
        let _ = writeln!(s, "f{i}(x: int) -> int = x + {i};");
    }
    s.push_str("main() -> int = f0(41);\n");
    s
}

/// Verifies `1x -> 8x` scaling via `zed-benchkit` (`MustAllocate` + `ExpectZero` + negative controls).
#[test]
fn r10_stage2_benchkit_scaling_1x_to_8x() -> TestRes {
    let alloc_rep =
        check_scaling_allocating("stage2_canon_fmt_linear", 16, 128, gen_fmt_module, |src| {
            let formatted =
                format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign)
                    .expect("valid generated zed module");
            black_box(formatted.formatted.len());
        })?;
    alloc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        alloc_rep.work_ratio <= PREFERRED_RATIO,
        "fmt scaling {:.2}x > {:.1}x",
        alloc_rep.work_ratio,
        PREFERRED_RATIO
    );

    let zero_rep = check_scaling(
        "stage2_target_scan_zero_alloc",
        128,
        1024,
        |n| vec!["wasm32-wasi"; n],
        |items| {
            let mut hits = 0usize;
            for &t in items {
                if matches!(t, "x86_64-unknown-linux-gnu" | "wasm32-wasi" | "linux-x64") {
                    hits += 1;
                }
            }
            black_box(hits);
        },
    )?;
    zero_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        zero_rep.work_ratio <= PREFERRED_RATIO,
        "target scan scaling {:.2}x > {:.1}x",
        zero_rep.work_ratio,
        PREFERRED_RATIO
    );

    // Negative control: allocating closure MUST fail `BytesExpectation::ExpectZero`.
    let leaky = check_scaling_allocating(
        "neg_control_unexpected_alloc",
        32,
        256,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1u8; n * 64];
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        leaky.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
