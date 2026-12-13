//! End-to-end verification of `v0.0.1` post-retirement CI CLI subcommands on the real compiled
//! Pure-Zed `stage1` binary (`zed/selfhost/stage1_driver/`).
//!
//! Exercises `--version`, `version`, `info [--json]`, `targets`, `fmt [--check]`,
//! `check --deny-warnings --dot-assign`, `test --no-cache --dot-assign`, `run --dot-assign`,
//! `build --dot-assign --opt release --strip --no-dwarf --target <triple>`, `check-exe`, `bench`,
//! and `emit-obj`, alongside fail-closed negative controls for malformed syntax, format drift,
//! failing assertions, unknown target triples, bad optimization tiers, and bad/oversized/dirty
//! binaries in `check-exe`.

#![forbid(unsafe_code)]

#[expect(
    dead_code,
    reason = "shared stage1 harness exposes helpers for sibling suites"
)]
#[path = "common/real_stage1.rs"]
mod real_stage1;

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

use real_stage1::{Stage1Binary, Stage1Config, TempDirGuard, ensure_native_stage1_exe};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    DocSiteConfig, extract_doc_workspace, format_doc_issue, inspect_elf64, verify_doc_workspace,
};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

fn run_cli(bin: &Stage1Binary, args: &[&str]) -> Result<Output, Box<dyn Error>> {
    Ok(Command::new(&bin.path).args(args).output()?)
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

/// Verifies `version`, `--version`, `info`, `info --json`, and `targets` on the native Pure-Zed binary.
#[test]
fn r10_post_retirement_metadata_and_targets() -> TestRes {
    let stage1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;

    for flag in ["version", "--version", "-V"] {
        let out = run_cli(&stage1, &[flag])?;
        assert!(out.status.success(), "{flag} failed: {}", stderr_str(&out));
        let s = stdout_str(&out);
        assert!(
            s.contains("zed-stage1 0.1.0"),
            "unexpected version output for {flag}: {s:?}"
        );
    }

    let info_plain = run_cli(&stage1, &["info"])?;
    assert!(info_plain.status.success());
    let plain = stdout_str(&info_plain);
    assert!(plain.contains("compiler: zed-stage1"));
    assert!(plain.contains("self_hosted: true"));
    assert!(plain.contains("targets: 7"));

    let info_json = run_cli(&stage1, &["info", "--json"])?;
    assert!(info_json.status.success());
    let j = stdout_str(&info_json);
    assert!(j.starts_with('{') && j.trim_end().ends_with('}'));
    assert!(j.contains("\"self_hosted\":true"));
    assert!(j.contains("\"max_standalone_bytes\":1000000"));
    assert!(j.contains("\"wasm32-unknown-unknown\""));

    let bad_info = run_cli(&stage1, &["info", "--bogus"])?;
    assert_eq!(bad_info.status.code(), Some(2));

    let targets = run_cli(&stage1, &["targets"])?;
    assert!(targets.status.success());
    let t = stdout_str(&targets);
    for triple in [
        "x86_64-unknown-linux-gnu",
        "x86_64-unknown-linux-musl",
        "aarch64-unknown-linux-gnu",
        "aarch64-unknown-linux-musl",
        "aarch64-apple-darwin",
        "x86_64-pc-windows-msvc",
        "wasm32-unknown-unknown",
    ] {
        assert!(t.contains(triple), "missing target {triple} in:\n{t}");
    }
    Ok(())
}

/// Verifies `fmt [--check]` and `check --deny-warnings --dot-assign` plus negative controls.
#[test]
fn r10_post_retirement_fmt_and_check_with_negative_controls() -> TestRes {
    let stage1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let tmp = TempDirGuard::new("fmt_check")?;

    let messy = tmp.path().join("messy.zed");
    fs::write(
        &messy,
        "add(a:int,b:int)->int=a+b;\nmain()->int=add(20,22);\n",
    )?;

    // Negative control: `fmt --check` MUST fail on unformatted input.
    let drift = run_cli(&stage1, &["fmt", "--check", messy.to_str().ok_or("utf8")?])?;
    assert!(
        !drift.status.success(),
        "fmt --check should fail on unformatted source"
    );
    assert!(stderr_str(&drift).contains("format drift"));

    // Format with `stage1 fmt` and re-verify `fmt --check` passes cleanly.
    let formatted_out = run_cli(&stage1, &["fmt", messy.to_str().ok_or("utf8")?])?;
    assert!(formatted_out.status.success());
    let clean = tmp.path().join("clean.zed");
    fs::write(&clean, &formatted_out.stdout)?;
    let check_clean = run_cli(&stage1, &["fmt", "--check", clean.to_str().ok_or("utf8")?])?;
    assert!(
        check_clean.status.success(),
        "fmt --check failed on canonical source: {}",
        stderr_str(&check_clean)
    );

    // `check --deny-warnings --dot-assign` succeeds on valid source.
    let chk_ok = run_cli(
        &stage1,
        &[
            "check",
            "--deny-warnings",
            "--dot-assign",
            "--no-cache",
            clean.to_str().ok_or("utf8")?,
        ],
    )?;
    assert!(
        chk_ok.status.success(),
        "check failed: {}",
        stderr_str(&chk_ok)
    );
    assert!(stdout_str(&chk_ok).contains("ok: functions=2"));

    // Negative control: malformed syntax MUST fail `check` non-zero.
    let bad = tmp.path().join("bad.zed");
    fs::write(&bad, "broken(x: int) -> int = { 1 + ; }\n")?;
    let chk_bad = run_cli(
        &stage1,
        &[
            "check",
            "--deny-warnings",
            "--dot-assign",
            bad.to_str().ok_or("utf8")?,
        ],
    )?;
    assert!(
        !chk_bad.status.success(),
        "check must fail closed on malformed syntax"
    );
    Ok(())
}

/// Verifies `test --no-cache --dot-assign`, `run --dot-assign`, and `bench` + negative controls.
#[test]
fn r10_post_retirement_test_run_bench_and_negative_controls() -> TestRes {
    let stage1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let tmp = TempDirGuard::new("test_run")?;

    let passing = tmp.path().join("suite_ok.zed");
    fs::write(
        &passing,
        "BASE = 10;\n\
         scale(x: int) -> int = x * 3 + BASE;\n\
         choose(flag: bool, a: int, b: int) -> int = if flag then a else b;\n\
         main() -> int = choose(true, scale(10) + 2, 0);\n\
         test \"arith_and_const\" {\n\
           v = scale(4);\n\
           assert(v == 22);\n\
           assert_eq(v + 20, 42);\n\
         }\n\
         test \"branch_helper\" {\n\
           assert_eq(choose(false, 1, 99), 99);\n\
           assert(!false && (3 < 5));\n\
         }\n\
         test \"expr_tail_style\" {\n\
           scale(10) == 40\n\
         }\n",
    )?;

    let t_ok = run_cli(
        &stage1,
        &[
            "test",
            "--no-cache",
            "--dot-assign",
            passing.to_str().ok_or("utf8")?,
        ],
    )?;
    assert!(t_ok.status.success(), "test failed: {}", stderr_str(&t_ok));
    assert!(
        stdout_str(&t_ok).contains("ok: 3/3 tests passed"),
        "unexpected test output: {}",
        stdout_str(&t_ok)
    );

    // Negative control: failing assertion in a `test` block MUST exit non-zero.
    let failing = tmp.path().join("suite_fail.zed");
    fs::write(
        &failing,
        "double(x: int) -> int = x * 2;\n\
         test \"passes\" { assert_eq(double(3), 6); }\n\
         test \"fails_intentionally\" { assert_eq(double(3), 7); }\n",
    )?;
    let t_fail = run_cli(
        &stage1,
        &[
            "test",
            "--no-cache",
            "--dot-assign",
            failing.to_str().ok_or("utf8")?,
        ],
    )?;
    assert!(
        !t_fail.status.success(),
        "test must fail closed on failing assertion"
    );
    assert!(
        stderr_str(&t_fail).contains("FAIL: test \"fails_intentionally\""),
        "unexpected failure stderr: {}",
        stderr_str(&t_fail)
    );

    // `run --dot-assign` and `bench --dot-assign --size 64` evaluate `main() => 42`.
    let runnable = tmp.path().join("run_ok.zed");
    fs::write(
        &runnable,
        "BASE = 10;\n\
         scale(x: int) -> int = x * 3 + BASE;\n\
         main() -> int = scale(10) + 2;\n",
    )?;
    let r_ok = run_cli(
        &stage1,
        &["run", "--dot-assign", runnable.to_str().ok_or("utf8")?],
    )?;
    assert!(r_ok.status.success(), "run failed: {}", stderr_str(&r_ok));
    assert_eq!(stdout_str(&r_ok), "ok: main() => 42\n");

    let b_ok = run_cli(
        &stage1,
        &[
            "bench",
            "--dot-assign",
            "--size",
            "64",
            runnable.to_str().ok_or("utf8")?,
        ],
    )?;
    assert!(b_ok.status.success(), "bench failed: {}", stderr_str(&b_ok));
    assert_eq!(stdout_str(&b_ok), "ok: main() => 42\n");

    // Negative control: `run` on a module without `main()` fails closed.
    let no_main = tmp.path().join("no_main.zed");
    fs::write(&no_main, "helper(x: int) -> int = x + 1;\n")?;
    let r_fail = run_cli(
        &stage1,
        &["run", "--dot-assign", no_main.to_str().ok_or("utf8")?],
    )?;
    assert!(!r_fail.status.success());
    assert!(stderr_str(&r_fail).contains("missing function `main`"));
    Ok(())
}

/// Verifies `build`, `emit-obj`, and `check-exe` (including bad/dirty/oversized negative controls).
#[test]
fn r10_post_retirement_build_and_check_exe_with_negative_controls() -> TestRes {
    let stage1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let tmp = TempDirGuard::new("build_chk")?;

    let src = tmp.path().join("app.zed");
    let obj = tmp.path().join("app.o");
    fs::write(
        &src,
        "add(a: int, b: int) -> int = a + b;\nmain() -> int = add(19, 23);\n",
    )?;

    let built = run_cli(
        &stage1,
        &[
            "build",
            "--dot-assign",
            "--opt",
            "release",
            "--strip",
            "--no-dwarf",
            "--target",
            "x86_64-unknown-linux-gnu",
            src.to_str().ok_or("utf8")?,
            "-o",
            obj.to_str().ok_or("utf8")?,
        ],
    )?;
    assert!(
        built.status.success(),
        "build failed: {}",
        stderr_str(&built)
    );
    assert!(stdout_str(&built).contains("target=x86_64-unknown-linux-gnu"));
    let obj_bytes = fs::read(&obj)?;
    let elf_info = inspect_elf64(&obj_bytes)?;
    assert!(elf_info.text_bytes > 0);

    // `check-exe` succeeds on the emitted ELF64 binary.
    let chk_ok = run_cli(&stage1, &["check-exe", obj.to_str().ok_or("utf8")?])?;
    assert!(
        chk_ok.status.success(),
        "check-exe failed on valid ELF64: {}",
        stderr_str(&chk_ok)
    );
    assert!(stdout_str(&chk_ok).contains("format=elf64"));

    // Negative controls for `build`: unknown target & invalid opt tier exit 2.
    let bad_tgt = run_cli(
        &stage1,
        &[
            "build",
            "--target",
            "sparc64-unknown-none",
            src.to_str().ok_or("utf8")?,
        ],
    )?;
    assert_eq!(bad_tgt.status.code(), Some(2));
    assert!(stderr_str(&bad_tgt).contains("unsupported target triple"));

    let bad_opt = run_cli(
        &stage1,
        &["build", "--opt", "ludicrous", src.to_str().ok_or("utf8")?],
    )?;
    assert_eq!(bad_opt.status.code(), Some(2));

    // Negative control 1 for `check-exe`: garbage non-binary fails closed.
    let garbage = tmp.path().join("garbage.bin");
    fs::write(&garbage, b"not an elf binary at all")?;
    let chk_garbage = run_cli(&stage1, &["check-exe", garbage.to_str().ok_or("utf8")?])?;
    assert!(!chk_garbage.status.success());
    assert!(stderr_str(&chk_garbage).contains("unrecognized or truncated binary format"));

    // Negative control 2 for `check-exe`: ELF64 containing forbidden `.debug_info` marker fails closed.
    let mut dirty = obj_bytes.clone();
    dirty.extend_from_slice(b"\0.debug_info\0");
    let dirty_path = tmp.path().join("dirty.o");
    fs::write(&dirty_path, &dirty)?;
    let chk_dirty = run_cli(&stage1, &["check-exe", dirty_path.to_str().ok_or("utf8")?])?;
    assert!(!chk_dirty.status.success());
    assert!(stderr_str(&chk_dirty).contains("forbidden compiler/debug marker"));

    // Negative control 3 for `check-exe`: >= 1,000,000-byte ELF64 fails unless `--no-size-limit`.
    let mut big = obj_bytes;
    big.resize(1_000_064, 0);
    let big_path = tmp.path().join("big.o");
    fs::write(&big_path, &big)?;
    let chk_big = run_cli(&stage1, &["check-exe", big_path.to_str().ok_or("utf8")?])?;
    assert!(!chk_big.status.success());
    assert!(stderr_str(&chk_big).contains("1,000,000-byte standalone budget"));

    let chk_big_ok = run_cli(
        &stage1,
        &[
            "check-exe",
            "--no-size-limit",
            big_path.to_str().ok_or("utf8")?,
        ],
    )?;
    assert!(
        chk_big_ok.status.success(),
        "check-exe --no-size-limit should pass: {}",
        stderr_str(&chk_big_ok)
    );
    Ok(())
}

/// Verifies `<= 500` LOC, 0-drift `CanonFmt(DotAssign)`, and strict ZedDoc on all new `stage1_driver` files.
#[test]
fn r10_post_retirement_zed_hygiene_and_doc_gate() -> TestRes {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/stage1_driver");
    for name in [
        "fs_io.zed",
        "cli_post_retire.zed",
        "test_eval.zed",
        "test_runner.zed",
        "main.zed",
    ] {
        let p = dir.join(name);
        let src = fs::read_to_string(&p)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{name} exceeds 500 LOC ({loc})");
        let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("{name} fmt error: {e:?}"))?;
        assert_eq!(src, fmt.formatted, "{name} drifts from CanonFmt(DotAssign)");
    }
    let doc_ws = extract_doc_workspace(
        &dir,
        DocSiteConfig {
            syntax_mode: DotAssign,
            document_private: true,
            strict_links: true,
        },
    )?;
    let doc_rep = verify_doc_workspace(&doc_ws, DotAssign)?;
    assert!(
        doc_rep.errors.is_empty(),
        "doc errors:\n{}",
        doc_rep
            .errors
            .iter()
            .map(format_doc_issue)
            .collect::<Vec<_>>()
            .join("\n")
    );
    Ok(())
}
