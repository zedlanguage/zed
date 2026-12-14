//! `R3-03a2` / `wire-zed-opt-pipeline` through the `zedc` binary: `zedc build`
//! and `zedc run` on a real on-disk program report a `Release` middle end with
//! more than zero rewrites (`--debug` selects `Debug`), and the optimized
//! stripped ELF prints the same value as the `--debug` build.
//!
//! `Legacy` input is a single on-disk file. `--dot-assign` input is the on-disk
//! `zed/selfhost/span` package staged next to a small entry file under
//! `CARGO_TARGET_TMPDIR`, because no standalone on-disk file parses in
//! `DotAssign` mode.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

type TestRes = Result<(), Box<dyn Error>>;

const PROGRAM: &str = "bootstrap_full/rt/retained_port/handle_table.zed";

const SPAN_ENTRY: &str = "import span.lib.{span_facade_smoke};
import span.tests.{span_run_all_tests};

main() -> int = span_facade_smoke() + span_run_all_tests();
";

const SELFHOST_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n\
cprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";

fn disk(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed")
        .join(rel)
}

/// Copies the on-disk `zed/selfhost/span` package next to an entry file under
/// `CARGO_TARGET_TMPDIR` (overwritten on every run) and returns the entry path.
fn staged_span_entry() -> Result<PathBuf, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("r3_wire_opt_cli_span");
    fs::create_dir_all(root.join("span"))?;
    for ent in fs::read_dir(disk("selfhost/span"))? {
        let path = ent?.path();
        if path.extension().is_some_and(|e| e == "zed") {
            fs::copy(
                &path,
                root.join("span").join(path.file_name().ok_or("no name")?),
            )?;
        }
    }
    fs::write(root.join("zed.manifest"), SELFHOST_MANIFEST)?;
    let entry = root.join("entry.zed");
    fs::write(&entry, SPAN_ENTRY)?;
    Ok(entry)
}

fn zedc(args: &[&str], file: &Path) -> Result<Output, Box<dyn Error>> {
    let out = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args(args)
        .arg(file)
        .output()?;
    assert!(out.status.success(), "zedc {args:?}: {out:?}");
    Ok(out)
}

/// Returns the `middle-end:` line from `text`, or an empty string.
fn middle_end_line(text: &[u8]) -> String {
    String::from_utf8_lossy(text)
        .lines()
        .find(|l| l.starts_with("middle-end:"))
        .unwrap_or_default()
        .to_owned()
}

fn law_rewrites(line: &str) -> Result<usize, Box<dyn Error>> {
    let field = line
        .split(' ')
        .find_map(|f| f.strip_prefix("law_rewrites="))
        .ok_or("no law_rewrites field")?;
    Ok(field.parse()?)
}

/// Builds `file` with `extra` flags, checks the middle-end line, runs the
/// ELF, and returns its stdout.
fn build_and_run(
    file: &Path,
    tag: &str,
    extra: &[&str],
    level: &str,
) -> Result<String, Box<dyn Error>> {
    let exe = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("r3_wire_opt_cli_{tag}"));
    let exe_s = exe.to_str().ok_or("non-UTF-8 path")?;
    let mut args = vec!["build", "--remarks=opt", "-o", exe_s];
    args.extend_from_slice(extra);
    let out = zedc(&args, file)?;
    let line = middle_end_line(&out.stdout);
    assert!(
        line.starts_with(&format!("middle-end: level={level} applied=true")),
        "{line}"
    );
    // `Debug` runs the location-preserving subset, which may rewrite nothing.
    assert!(level != "Release" || law_rewrites(&line)? > 0, "{line}");
    let run = Command::new(&exe).output()?;
    assert!(run.status.success(), "{run:?}");
    Ok(String::from_utf8(run.stdout)?)
}

#[test]
fn zedc_build_reports_real_rewrites_and_matches_debug_build() -> TestRes {
    let file = disk(PROGRAM);
    let release = build_and_run(&file, "release", &["--strip", "--dot-assign"], "Release")?;
    let debug = build_and_run(&file, "debug", &["--debug", "--dot-assign"], "Debug")?;
    assert!(!release.is_empty());
    assert_eq!(release, debug);
    let span = staged_span_entry()?;
    let dot = build_and_run(&span, "dot", &["--strip", "--dot-assign"], "Release")?;
    let dot_debug = build_and_run(&span, "dot_debug", &["--debug", "--dot-assign"], "Debug")?;
    assert!(!dot.is_empty());
    assert_eq!(dot, dot_debug);
    Ok(())
}

#[test]
fn zedc_run_prints_middle_end_line_only_with_opt_remarks() -> TestRes {
    let span = staged_span_entry()?;
    for (file, mode) in [
        (disk(PROGRAM), &["--dot-assign"][..]),
        (span, &["--dot-assign"][..]),
    ] {
        let quiet = zedc(&[&["run"][..], mode].concat(), &file)?;
        assert_eq!(middle_end_line(&quiet.stderr), "");
        for remarks in ["--remarks=opt", "--remarks=all"] {
            let out = zedc(&[&["run", remarks][..], mode].concat(), &file)?;
            let line = middle_end_line(&out.stderr);
            assert!(
                line.starts_with("middle-end: level=Release applied=true"),
                "{line}"
            );
            assert!(law_rewrites(&line)? > 0, "{line}");
            assert_eq!(out.stdout, quiet.stdout);
        }
    }
    let crypto = zedc(
        &["run", "--dot-assign", "--remarks=opt"],
        &disk("lib/crypto/x25519.zed"),
    )?;
    let crypto_line = middle_end_line(&crypto.stderr);
    assert!(
        crypto_line.starts_with("middle-end: level=Release applied=true"),
        "mixed @cryptosafe module optimizes non-secret code safely: {crypto_line}"
    );
    Ok(())
}

#[test]
fn zedc_opt_flag_controls_middle_end_and_cpu_tiers_remarks_match_linked_unit() -> TestRes {
    let file = disk(PROGRAM);
    let baseline = zedc(
        &["run", "--dot-assign", "--opt", "off", "--remarks=opt"],
        &file,
    )?;
    let off_line = middle_end_line(&baseline.stderr);
    assert!(
        off_line.starts_with("middle-end: level=Off applied=false"),
        "{off_line}"
    );
    assert_eq!(law_rewrites(&off_line)?, 0, "{off_line}");

    for (opt_flag, expected_level) in [
        ("debug", "Debug"),
        ("fast", "Debug"),
        ("release", "Release"),
        ("speed", "Release"),
    ] {
        let out = zedc(
            &["run", "--dot-assign", "--opt", opt_flag, "--remarks=opt"],
            &file,
        )?;
        let line = middle_end_line(&out.stderr);
        assert!(
            line.starts_with(&format!("middle-end: level={expected_level} applied=true")),
            "run --opt {opt_flag}: {line}"
        );
        assert_eq!(out.stdout, baseline.stdout, "run --opt {opt_flag} mismatch");
    }

    // `zedc build --opt off|debug|release` matches middle-end remarks and output.
    let exe_off = Path::new(env!("CARGO_TARGET_TMPDIR")).join("r3_wire_opt_cli_build_off");
    let out_off = zedc(
        &[
            "build",
            "--dot-assign",
            "--opt",
            "off",
            "--remarks=opt",
            "-o",
            exe_off.to_str().ok_or("non-UTF-8 path")?,
        ],
        &file,
    )?;
    let line_off = middle_end_line(&out_off.stdout);
    assert!(
        line_off.starts_with("middle-end: level=Off applied=false"),
        "{line_off}"
    );
    let run_off = Command::new(&exe_off).output()?;
    assert!(run_off.status.success());

    // `zedc build --cpu-tiers baseline --strip --remarks=opt` reports from the
    // ACTUAL compiled unit that is linked (both `--opt release`, `--opt off`, and `@cryptosafe`).
    let exe_tier = Path::new(env!("CARGO_TARGET_TMPDIR")).join("r3_wire_opt_cli_tier_rel");
    let out_tier = zedc(
        &[
            "build",
            "--dot-assign",
            "--cpu-tiers",
            "baseline",
            "--strip",
            "--remarks=opt",
            "-o",
            exe_tier.to_str().ok_or("non-UTF-8 path")?,
        ],
        &file,
    )?;
    let tier_line = middle_end_line(&out_tier.stdout);
    assert!(
        tier_line.starts_with("middle-end: level=Release applied=true")
            && tier_line.contains("tier_vector_plans=1"),
        "cpu-tiers release must report linked-unit middle-end metrics: {tier_line}"
    );
    assert!(law_rewrites(&tier_line)? > 0, "{tier_line}");
    let run_tier = Command::new(&exe_tier).output()?;
    assert!(run_tier.status.success());
    assert_eq!(run_tier.stdout, run_off.stdout);

    let exe_tier_off = Path::new(env!("CARGO_TARGET_TMPDIR")).join("r3_wire_opt_cli_tier_off");
    let out_tier_off = zedc(
        &[
            "build",
            "--dot-assign",
            "--cpu-tiers",
            "baseline",
            "--opt",
            "off",
            "--strip",
            "--remarks=opt",
            "-o",
            exe_tier_off.to_str().ok_or("non-UTF-8 path")?,
        ],
        &file,
    )?;
    let tier_off_line = middle_end_line(&out_tier_off.stdout);
    assert!(
        tier_off_line.starts_with("middle-end: level=Off applied=false")
            && tier_off_line.ends_with(" skipped=disabled"),
        "cpu-tiers off: {tier_off_line}"
    );

    let exe_tier_cs = Path::new(env!("CARGO_TARGET_TMPDIR")).join("r3_wire_opt_cli_tier_cs");
    let out_tier_cs = zedc(
        &[
            "build",
            "--dot-assign",
            "--cpu-tiers",
            "baseline",
            "--strip",
            "--remarks=opt",
            "-o",
            exe_tier_cs.to_str().ok_or("non-UTF-8 path")?,
        ],
        &disk("lib/crypto/x25519.zed"),
    )?;
    let tier_cs_line = middle_end_line(&out_tier_cs.stdout);
    assert!(
        tier_cs_line.starts_with("middle-end: level=Release applied=true")
            && tier_cs_line.contains("tier_vector_plans=1"),
        "cpu-tiers cryptosafe: {tier_cs_line}"
    );

    // `--cpu-tiers` with a compile error must fail closed via `build_cpu_tiers_pkg`.
    let bad_src = Path::new(env!("CARGO_TARGET_TMPDIR")).join("r3_wire_opt_cli_bad_tier.zed");
    let bad_exe = Path::new(env!("CARGO_TARGET_TMPDIR")).join("r3_wire_opt_cli_bad_tier");
    std::fs::write(&bad_src, "main() -> int = \"oops\";\n")?;
    let bad_out = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args([
            "build",
            "--cpu-tiers",
            "baseline",
            "-o",
            bad_exe.to_str().ok_or("non-UTF-8 path")?,
        ])
        .arg(&bad_src)
        .output()?;
    assert!(
        !bad_out.status.success(),
        "expected non-zero exit on invalid cpu-tiers source"
    );
    let bad_tier = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args([
            "build",
            "--cpu-tiers",
            "bogus_tier",
            "-o",
            bad_exe.to_str().ok_or("non-UTF-8 path")?,
        ])
        .arg(&file)
        .output()?;
    assert!(!bad_tier.status.success());
    let missing_src = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args([
            "build",
            "--cpu-tiers",
            "baseline",
            "-o",
            bad_exe.to_str().ok_or("non-UTF-8 path")?,
        ])
        .arg(Path::new(env!("CARGO_TARGET_TMPDIR")).join("does_not_exist_wire_opt.zed"))
        .output()?;
    assert!(!missing_src.status.success());
    let bad_interp = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args(["run", "--interp"])
        .arg(&bad_src)
        .output()?;
    assert!(!bad_interp.status.success());
    let fix_ok = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args(["check", "--dot-assign", "--fix-plan"])
        .arg(&file)
        .output()?;
    assert!(fix_ok.status.success());
    let conflict_target = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args([
            "build",
            "--c-library",
            "--target",
            "wasm32",
            "-o",
            bad_exe.to_str().ok_or("non-UTF-8 path")?,
        ])
        .arg(&file)
        .output()?;
    assert!(!conflict_target.status.success());
    let missing_path = Path::new(env!("CARGO_TARGET_TMPDIR")).join("does_not_exist_wire_opt.zed");
    for bad_args in [
        vec![
            "pin".to_owned(),
            missing_path.to_string_lossy().into_owned(),
        ],
        vec![
            "check".to_owned(),
            missing_path.to_string_lossy().into_owned(),
        ],
        vec![
            "check".to_owned(),
            "--fix-plan".to_owned(),
            "--max-safety".to_owned(),
            "bogus_safety".to_owned(),
            file.to_string_lossy().into_owned(),
        ],
        vec![
            "check".to_owned(),
            "--remarks=bogus".to_owned(),
            file.to_string_lossy().into_owned(),
        ],
        vec![
            "run".to_owned(),
            "--remarks=bogus".to_owned(),
            file.to_string_lossy().into_owned(),
        ],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_zedc"))
            .args(&bad_args)
            .output()?;
        assert!(!out.status.success(), "expected failure for {bad_args:?}");
    }
    let with_extra_arg = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args(["run", "--dot-assign"])
        .arg(&file)
        .args(["--", "extra_arg"])
        .output()?;
    assert!(with_extra_arg.status.success());
    let tiny_src = Path::new(env!("CARGO_TARGET_TMPDIR")).join("r3_wire_opt_cli_tiny.zed");
    let tiny_exe = Path::new(env!("CARGO_TARGET_TMPDIR")).join("r3_wire_opt_cli_tiny_tier");
    std::fs::write(&tiny_src, "main() -> int = 1 + 2;\n")?;
    let diff_ok = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args(["run", "--diff-interp"])
        .arg(&tiny_src)
        .output()?;
    assert!(diff_ok.status.success(), "diff-interp failed: {diff_ok:?}");
    let tier_deny = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args([
            "build",
            "--cpu-tiers",
            "baseline",
            "--deny-warnings",
            "-o",
            tiny_exe.to_str().ok_or("non-UTF-8 path")?,
        ])
        .arg(&tiny_src)
        .output()?;
    assert!(
        tier_deny.status.success(),
        "cpu-tiers --deny-warnings failed: {tier_deny:?}"
    );
    Ok(())
}
