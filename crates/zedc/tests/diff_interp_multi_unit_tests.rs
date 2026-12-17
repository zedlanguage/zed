//! Integration tests for `zedc run --diff-interp` over multi-unit `zed.manifest`
//! workspaces, external `libzed` path dependencies, CLI `MainArgs` entries,
//! single-file / shebang scripts, and fail-closed error-path negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    CompileConfig, DriverError, MiddleEndLevel, OracleConfig, PackageConfig, SyntaxMode,
    compile_source_with_mode, compile_workspace_file, verify_unit_cli_differential,
    verify_unit_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zedc-diff-interp-multi-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn zedc_bin() -> &'static str {
    env!("CARGO_BIN_EXE_zedc")
}

fn parse_aot_bytes(stdout: &str) -> Option<u64> {
    let marker = "aot_bytes=";
    let pos = stdout.find(marker)? + marker.len();
    let digits: String = stdout[pos..]
        .chars()
        .take_while(|c| c.is_ascii_digit())
        .collect();
    digits.parse::<u64>().ok()
}

#[test]
fn diff_interp_multi_unit_zero_arg_manifest_workspace() -> TestRes {
    let tmp = TempDir::new("zero_arg")?;
    let root = tmp.path();
    fs::write(
        root.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    fs::write(
        root.join("math.zed"),
        "square(x: int) -> int = x * x;\nadd_scaled(a: int, b: int) -> int = square(a) + b * 2;\n",
    )?;
    let entry = root.join("main.zed");
    fs::write(
        &entry,
        "import math.{add_scaled};\nmain() -> int = add_scaled(5, 8) + 1;\n",
    )?;

    let out = Command::new(zedc_bin())
        .args(["run", "--diff-interp"])
        .arg(&entry)
        .output()?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "zedc run --diff-interp failed on multi-unit workspace:\nstdout={stdout}\nstderr={stderr}"
    );
    assert!(
        stdout.contains("diff-interp OK: int:42 (4-way parity verified, aot_bytes="),
        "unexpected stdout: {stdout}"
    );
    let bytes = parse_aot_bytes(&stdout).ok_or("missing aot_bytes in stdout")?;
    assert!(
        bytes > 0 && bytes < 1_000_000,
        "stripped AOT ELF must be < 1 MB, got {bytes}"
    );
    Ok(())
}

#[test]
fn diff_interp_multi_unit_cli_main_args_with_stdout() -> TestRes {
    let tmp = TempDir::new("cli_args")?;
    let root = tmp.path();
    fs::write(
        root.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ngrants = \"main: stdio, port(MainArgs);\";\n",
    )?;
    fs::write(
        root.join("greet.zed"),
        "format_banner(prefix: Utf8String, count: int) -> Utf8String = if count > 1 then prefix ++ \":multi\" else prefix ++ \":solo\";\n",
    )?;
    let entry = root.join("main.zed");
    fs::write(
        &entry,
        "import greet.{format_banner};\n\
         main(m: MainArgs) -> int {\n\
           msg = format_banner(\"ok\", m.args.len);\n\
           m.stdout <- (msg ++ \"\\n\");\n\
           m.args.len\n\
         }\n",
    )?;

    let out = Command::new(zedc_bin())
        .args(["run", "--diff-interp"])
        .arg(&entry)
        .args(["--", "alpha", "beta"])
        .output()?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "zedc run --diff-interp CLI failed:\nstdout={stdout}\nstderr={stderr}"
    );
    assert!(
        stdout.contains("diff-interp OK (4-way parity verified: exit=3, aot_bytes="),
        "unexpected CLI stdout: {stdout}"
    );
    let bytes = parse_aot_bytes(&stdout).ok_or("missing aot_bytes in CLI stdout")?;
    assert!(
        bytes > 0 && bytes < 1_000_000,
        "stripped CLI AOT ELF must be < 1 MB, got {bytes}"
    );
    Ok(())
}

#[test]
fn diff_interp_external_libzed_path_dep_and_middle_end_propagation() -> TestRes {
    let tmp = TempDir::new("libzed_dep")?;
    let lz_dir = tmp.path().join("fake_libzed");
    fs::create_dir_all(lz_dir.join("src/math"))?;
    fs::write(
        lz_dir.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    fs::write(
        lz_dir.join("src/math/calc.zed"),
        "poly(x: int) -> int = (x * x) + (3 * x) + 2;\n",
    )?;

    let app_dir = tmp.path().join("bench_app");
    fs::create_dir_all(&app_dir)?;
    fs::write(
        app_dir.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let entry = app_dir.join("main.zed");
    fs::write(
        &entry,
        "import libzed.src.math.calc.{poly};\nmain() -> int = poly(6);\n",
    )?;

    for me in ["off", "release"] {
        let out = Command::new(zedc_bin())
            .env("ZED_LIBZED_DIR", &lz_dir)
            .args(["run", "--diff-interp", "--opt", me])
            .arg(&entry)
            .output()?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "zedc run --diff-interp --middle-end {me} failed:\nstdout={stdout}\nstderr={stderr}"
        );
        assert!(
            stdout.contains("diff-interp OK: int:56 (4-way parity verified, aot_bytes="),
            "unexpected stdout for --middle-end {me}: {stdout}"
        );
    }

    // Direct driver API check verifying `middle_end` propagation on pre-compiled multi-unit.
    let local_dir = tmp.path().join("local_multi");
    fs::create_dir_all(&local_dir)?;
    fs::write(local_dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        local_dir.join("poly.zed"),
        "poly(x: int) -> int = (x * x) + (3 * x) + 2;\n",
    )?;
    let local_entry = local_dir.join("main.zed");
    fs::write(
        &local_entry,
        "import poly.{poly};\nmain() -> int = poly(6);\n",
    )?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        middle_end: MiddleEndLevel::Off,
        ..PackageConfig::default()
    };
    let mut ws = compile_workspace_file(&local_entry, cfg)?;
    assert!(!ws.has_errors(), "{:?}", ws.diagnostics);
    let unit = ws.compiled.as_mut().ok_or("missing compiled unit")?;
    let ocfg = OracleConfig {
        middle_end: MiddleEndLevel::Off,
        ..OracleConfig::default()
    };
    let rep = verify_unit_differential("local_multi_direct", unit, &ocfg)?;
    assert_eq!(rep.kernel_canonical, "int:56");
    assert_eq!(rep.aot_canonical, "int:56");
    assert!(rep.aot_size_bytes < 1_000_000);
    Ok(())
}

#[test]
fn diff_interp_single_file_shebang_and_debug_nan_origin() -> TestRes {
    let tmp = TempDir::new("single_shebang")?;

    // 1. Single-file 0-arg with shebang + `--debug-nan-origin`
    let sh_file = tmp.path().join("script.zed");
    fs::write(&sh_file, "#!/usr/bin/env zedc\nmain() -> int = 19 + 23;\n")?;
    let out = Command::new(zedc_bin())
        .args(["run", "--diff-interp", "--debug-nan-origin"])
        .arg(&sh_file)
        .output()?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "shebang --diff-interp failed:\nstdout={stdout}\nstderr={stderr}"
    );
    assert!(
        stdout.contains("diff-interp OK: int:42"),
        "unexpected shebang stdout: {stdout}"
    );

    // 2. Single-file CLI `MainArgs`
    let cli_file = tmp.path().join("echo_len.zed");
    fs::write(
        &cli_file,
        "main(m: MainArgs) -> int {\n  m.stdout <- \"hi\\n\";\n  m.args.len\n}\n",
    )?;
    let out_cli = Command::new(zedc_bin())
        .args(["run", "--diff-interp"])
        .arg(&cli_file)
        .args(["--", "one"])
        .output()?;
    let cli_stdout = String::from_utf8_lossy(&out_cli.stdout);
    let cli_stderr = String::from_utf8_lossy(&out_cli.stderr);
    assert!(
        out_cli.status.success(),
        "single-file CLI --diff-interp failed:\nstdout={cli_stdout}\nstderr={cli_stderr}"
    );
    assert!(
        cli_stdout.contains("diff-interp OK (4-way parity verified: exit=2, aot_bytes="),
        "unexpected single-file CLI stdout: {cli_stdout}"
    );
    Ok(())
}

#[test]
fn diff_interp_negative_controls_compile_error_and_missing_main() -> TestRes {
    let tmp = TempDir::new("neg_controls")?;

    // 1. Compile error in imported sibling module fails cleanly via CLI
    let bad_dir = tmp.path().join("bad_sibling");
    fs::create_dir_all(&bad_dir)?;
    fs::write(bad_dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        bad_dir.join("broken.zed"),
        "bad() -> int = \"not_an_int\";\n",
    )?;
    let bad_entry = bad_dir.join("main.zed");
    fs::write(&bad_entry, "import broken.{bad};\nmain() -> int = bad();\n")?;
    let bad_out = Command::new(zedc_bin())
        .args(["run", "--diff-interp"])
        .arg(&bad_entry)
        .output()?;
    assert!(
        !bad_out.status.success(),
        "imported module type error must fail under --diff-interp"
    );

    // 2. Direct driver API negative controls: CompileFailed on errored CompiledUnit
    let mut err_unit = compile_source_with_mode(
        "err_unit.zed",
        "main() -> int = \"wrong\";\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(err_unit.has_errors());
    let err_zero =
        verify_unit_differential("err_zero", &mut err_unit, &OracleConfig::default()).unwrap_err();
    assert!(
        matches!(err_zero, DriverError::CompileFailed { error_count, .. } if error_count >= 1),
        "expected CompileFailed from verify_unit_differential, got {err_zero:?}"
    );
    let err_cli = verify_unit_cli_differential(
        "err_cli",
        &mut err_unit,
        &["prog"],
        &OracleConfig::default(),
    )
    .unwrap_err();
    assert!(
        matches!(err_cli, DriverError::CompileFailed { error_count, .. } if error_count >= 1),
        "expected CompileFailed from verify_unit_cli_differential, got {err_cli:?}"
    );

    // 3. Missing `main` fails cleanly under `zedc run --diff-interp`
    let no_main = tmp.path().join("no_main.zed");
    fs::write(&no_main, "helper(x: int) -> int = x + 1;\n")?;
    let no_main_out = Command::new(zedc_bin())
        .args(["run", "--diff-interp"])
        .arg(&no_main)
        .output()?;
    assert!(
        !no_main_out.status.success(),
        "missing main must fail cleanly under --diff-interp"
    );
    Ok(())
}

#[test]
fn diff_interp_edge_modes_and_oracle_paths() -> TestRes {
    let tmp = TempDir::new("edge_modes")?;

    // 1. `inspect_compiled_function` + `verify_native_parity` (`check_kernel = false`)
    let info = zed_driver::inspect_compiled_function(
        "main() -> int = 20 + 22;\n",
        "main",
        &zed_driver::InspectConfig::default(),
    )?;
    assert!(!info.clif.is_empty());

    let no_k = zed_driver::verify_native_parity(
        "no_kernel_po",
        "main() -> int = 20 + 22;\n",
        &OracleConfig::default(),
    )?;
    assert_eq!(no_k.aot_canonical, "int:42");

    // 2. CLI `MainArgs` returning a user atom (`exit=1`) exercises atom exit-code mapping
    let mut atom_unit = compile_source_with_mode(
        "cli_atom.zed",
        "main(m: MainArgs) -> int | #boom {\n  m.stdout <- \"atom\\n\";\n  #boom\n}\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let atom_rep = verify_unit_cli_differential(
        "cli_atom",
        &mut atom_unit,
        &["prog"],
        &OracleConfig::default(),
    )?;
    assert_eq!(atom_rep.exit_code, 1);
    assert_eq!(atom_rep.aot_stdout, b"atom\n");

    // 3. `pkg_commands` edge paths.
    let good = tmp.path().join("good.zed");
    fs::write(&good, "main() -> int = 7;\n")?;
    let interp_nan = Command::new(zedc_bin())
        .args(["run", "--interp", "--debug-nan-origin"])
        .arg(&good)
        .output()?;
    assert!(
        interp_nan.status.success(),
        "interp --debug-nan-origin failed: {}",
        String::from_utf8_lossy(&interp_nan.stderr)
    );

    let broken = tmp.path().join("broken.zed");
    fs::write(&broken, "main() -> int = \"bad\";\n")?;
    let interp_err = Command::new(zedc_bin())
        .args(["run", "--interp"])
        .arg(&broken)
        .output()?;
    assert!(!interp_err.status.success());

    let out_lib = tmp.path().join("libgood.a");
    let conflict = Command::new(zedc_bin())
        .args(["build", "--cpu-tiers", "x86_64:avx2", "--c-library", "-o"])
        .arg(&out_lib)
        .arg(&good)
        .output()?;
    assert!(!conflict.status.success());
    assert!(
        String::from_utf8_lossy(&conflict.stderr).contains("cannot be combined"),
        "unexpected conflict stderr: {}",
        String::from_utf8_lossy(&conflict.stderr)
    );

    // 4. Additional `oracle.rs` edge paths.
    let mut arena = zed_types::TypeArena::new();
    let any_ty = arena.intern(zed_types::TypeNode::Any);
    let norm_ok = zed_driver::oracle::verify_kernel_wire_parity_typed(
        0,
        "array:[int:1]",
        "tuple:(int:1)",
        false,
        Some(any_ty),
        &arena,
    )?;
    assert_eq!(norm_ok, "tuple:(int:1)");
    assert!(
        zed_driver::oracle::verify_kernel_wire_parity_typed(
            0, "int:1", "int:2", false, None, &arena,
        )
        .is_err()
    );
    let mut ok_unit = compile_source_with_mode(
        "nul_tag.zed",
        "main() -> int = 1;\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(verify_unit_differential("bad\0tag", &mut ok_unit, &OracleConfig::default()).is_err());
    assert!(
        zed_driver::verify_native_parity(
            "bad\0native",
            "main() -> int = 1;\n",
            &OracleConfig::default(),
        )
        .is_err()
    );
    assert!(
        zed_driver::verify_differential(
            "err_diff",
            "main() -> int = \"bad\";\n",
            &OracleConfig::default(),
        )
        .is_err()
    );

    // 5. Additional `pkg_commands.rs` error-propagation paths
    let no_main = tmp.path().join("no_main_edge.zed");
    fs::write(&no_main, "helper() -> int = 1;\n")?;
    assert!(
        !Command::new(zedc_bin())
            .args(["run", "--interp"])
            .arg(&no_main)
            .output()?
            .status
            .success()
    );
    assert!(
        !Command::new(zedc_bin())
            .args(["run", "--diff-interp"])
            .arg(&no_main)
            .output()?
            .status
            .success()
    );
    assert!(
        !Command::new(zedc_bin())
            .args(["run"])
            .arg(tmp.path().join("does_not_exist.zed"))
            .output()?
            .status
            .success()
    );
    let div0 = tmp.path().join("div0.zed");
    fs::write(&div0, "main() -> int = 1 / 0;\n")?;
    let (g0, d0) = (good.to_string_lossy(), div0.to_string_lossy());
    for args in [
        &[
            "build",
            "--cpu-tiers",
            "baseline",
            "-o",
            "/nonexistent_zedc_dir/t",
            &g0,
        ][..],
        &["run", "--interp", &d0][..],
        &["run", &d0][..],
    ] {
        assert!(
            !Command::new(zedc_bin())
                .args(args)
                .output()?
                .status
                .success(),
            "{args:?}"
        );
    }
    Ok(())
}
