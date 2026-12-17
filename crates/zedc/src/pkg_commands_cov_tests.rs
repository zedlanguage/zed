//! Unit tests covering error branches, 0-arg differential NaN-origin reporting,
//! pinned shebang packages, and `--cpu-tiers` fallback paths in `pkg_commands`.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::strategy::TargetSpec;
use zed_diag::DiagBag;
use zed_driver::{AotOutputMode, CompiledWorkspace, DEFAULT_STACK_LIMIT};

use crate::port_cli::RunPortArgs;

use super::*;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct ScopedDir(PathBuf);

impl ScopedDir {
    fn new(tag: &str) -> Result<Self> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let raw =
            std::env::temp_dir().join(format!("zedc_pkg_cov_{tag}_{}_{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&raw);
        fs::create_dir_all(&raw)?;
        Ok(Self(fs::canonicalize(&raw)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScopedDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn base_check_opts(file: &Path) -> CheckOpts<'_> {
    CheckOpts {
        file,
        format: DiagFormat::Plain,
        verify_pins: false,
        fix_plan: false,
        max_safety: None,
        json: false,
        opt: OptLevel::Fast,
        middle_end: MiddleEndLevel::Release,
        remarks: None,
        deny_warnings: false,
        syntax_mode: SyntaxMode::DotAssign,
        incremental: false,
    }
}

fn base_run_args<'a>(file: &'a Path, cli_args: &'a [String]) -> RunArgs<'a> {
    RunArgs {
        file,
        stack_limit: DEFAULT_STACK_LIMIT,
        replay_record: None,
        port: RunPortArgs::default(),
        opt: OptLevel::Fast,
        middle_end: MiddleEndLevel::Release,
        enable_proof_opts: true,
        remarks: None,
        deny_warnings: false,
        syntax_mode: SyntaxMode::DotAssign,
        interp: false,
        diff_interp: false,
        debug_nan_origin: false,
        target: TargetSpec::default(),
        cli_args,
    }
}

fn base_build_args<'a>(file: &'a Path, output: &'a Path) -> BuildArgs<'a> {
    BuildArgs {
        file,
        output,
        strip: true,
        emit_dwarf: false,
        no_dwarf_explicit: false,
        opt: OptLevel::Fast,
        middle_end: MiddleEndLevel::Release,
        enable_proof_opts: true,
        stack_limit: DEFAULT_STACK_LIMIT,
        output_mode: AotOutputMode::PrintResult,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: None,
        syntax_mode: SyntaxMode::DotAssign,
        c_library: false,
        debug: false,
        debug_info: false,
        strict: false,
        target: TargetSpec::default(),
    }
}

#[test]
fn pin_and_check_pkg_cover_remark_errors_warnings_fix_plan_and_incremental() -> Result<()> {
    let dir = ScopedDir::new("pin_check")?;
    assert!(cmd_pin(&dir.path().join("missing_pin_dir"), false, false).is_err());

    let div_f = dir.path().join("div.zed");
    fs::write(&div_f, "main() -> int = 10 div 0;\n")?;
    let clean_f = dir.path().join("clean.zed");
    fs::write(&clean_f, "main() -> int = 42;\n")?;
    let warn_f = dir.path().join("warn.zed");
    fs::write(&warn_f, "main() -> int = (1 + 2) else #divByZero -> 0;\n")?;

    assert!(
        cmd_check_pkg(&CheckOpts {
            remarks: Some("bogus_remark"),
            ..base_check_opts(&clean_f)
        })
        .is_err()
    );
    assert!(cmd_check_pkg(&base_check_opts(&dir.path().join("no_such.zed"))).is_err());

    let fp_plain = cmd_check_pkg(&CheckOpts {
        fix_plan: true,
        ..base_check_opts(&div_f)
    })?;
    assert!(!fp_plain.is_empty());
    let fp_json = cmd_check_pkg(&CheckOpts {
        fix_plan: true,
        max_safety: Some("local-control-or-fallback"),
        json: true,
        ..base_check_opts(&div_f)
    })?;
    assert!(fp_json.contains('{') || fp_json.contains('['));

    let clean_json = cmd_check_pkg(&CheckOpts {
        json: true,
        ..base_check_opts(&clean_f)
    })?;
    assert!(clean_json.contains('['));
    let clean_inc = cmd_check_pkg(&CheckOpts {
        remarks: Some("all"),
        incremental: true,
        deny_warnings: true,
        ..base_check_opts(&clean_f)
    })?;
    assert!(clean_inc.contains("checked "));

    let warn_ok = cmd_check_pkg(&base_check_opts(&warn_f))?;
    assert!(warn_ok.contains("checked "));
    assert!(
        cmd_check_pkg(&CheckOpts {
            deny_warnings: true,
            ..base_check_opts(&warn_f)
        })
        .is_err()
    );

    let bad_ws = dir.path().join("bad_ws");
    fs::create_dir_all(&bad_ws)?;
    fs::write(bad_ws.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let bad_entry = bad_ws.join("main.zed");
    fs::write(&bad_entry, "import missing_unit;\nmain() -> int = 0;\n")?;
    assert!(cmd_check_pkg(&base_check_opts(&bad_entry)).is_err());
    Ok(())
}

#[test]
fn run_pkg_covers_zero_arg_diff_interp_nan_origin_remarks_and_shebang_pins() -> Result<()> {
    let dir = ScopedDir::new("run_cov")?;
    let zero_f = dir.path().join("zero.zed");
    fs::write(&zero_f, "main() -> int = 42;\n")?;
    let empty_cli: [String; 0] = [];

    let diff_nan = cmd_run_pkg(
        &RunArgs {
            diff_interp: true,
            debug_nan_origin: true,
            ..base_run_args(&zero_f, &empty_cli)
        },
        false,
    )?;
    assert!(diff_nan.contains("diff-interp OK"));

    let run_rem = cmd_run_pkg(
        &RunArgs {
            remarks: Some("all"),
            deny_warnings: true,
            ..base_run_args(&zero_f, &empty_cli)
        },
        false,
    )?;
    assert_eq!(run_rem, "42");

    assert!(
        cmd_run_pkg(
            &RunArgs {
                remarks: Some("bogus_filter"),
                ..base_run_args(&zero_f, &empty_cli)
            },
            false,
        )
        .is_err()
    );

    let standalone_sh = dir.path().join("standalone_sh.zed");
    fs::write(&standalone_sh, "#!/usr/bin/env zedc\nmain() -> int = 9;\n")?;
    assert!(cmd_run_pkg(&base_run_args(&standalone_sh, &empty_cli), true).is_err());

    let pkg_dir = dir.path().join("pinned_shebang");
    fs::create_dir_all(&pkg_dir)?;
    fs::write(pkg_dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let sh_entry = pkg_dir.join("main.zed");
    fs::write(&sh_entry, "#!/usr/bin/env zedc\nmain() -> int = 7;\n")?;
    assert!(cmd_pin(&pkg_dir, false, false)?.contains("pinned"));
    assert!(fs::read_to_string(&sh_entry)?.starts_with("#!"));
    let sh_out = cmd_run_pkg(&base_run_args(&sh_entry, &empty_cli), true)?;
    assert_eq!(sh_out, "7");
    Ok(())
}

#[test]
fn build_pkg_and_cpu_tiers_cover_fallback_source_custom_prelude_and_errors() -> Result<()> {
    let dir = ScopedDir::new("build_cov")?;
    let ok_f = dir.path().join("ok.zed");
    fs::write(&ok_f, "main() -> int = 42;\n")?;
    let err_f = dir.path().join("err.zed");
    fs::write(&err_f, "main() -> int = true;\n")?;
    let warn_f = dir.path().join("warn.zed");
    fs::write(&warn_f, "main() -> int = (1 + 2) else #divByZero -> 0;\n")?;
    let out_bin = dir.path().join("out_bin");

    let empty_ws = CompiledWorkspace {
        workspace: None,
        linked_source: None,
        compiled: None,
        diagnostics: DiagBag::new(),
    };
    let tiers = parse_cpu_tiers_flag("baseline")?;
    let ok_bargs = base_build_args(&ok_f, &out_bin);
    let bcfg = make_build_config(&ok_bargs);
    let (built_fb, rem_fb) = build_cpu_tiers_pkg(
        &ok_bargs,
        &empty_ws,
        &tiers,
        &bcfg,
        RemarkFilter::Opt,
        false,
        DiagFormat::Plain,
    )?;
    assert!(built_fb.binary.size_bytes > 0 && !rem_fb.is_empty());

    let miss_f = dir.path().join("missing_tier.zed");
    let miss_bargs = base_build_args(&miss_f, &out_bin);
    assert!(
        build_cpu_tiers_pkg(
            &miss_bargs,
            &empty_ws,
            &tiers,
            &bcfg,
            RemarkFilter::None,
            false,
            DiagFormat::Plain,
        )
        .is_err()
    );
    let err_bargs = base_build_args(&err_f, &out_bin);
    assert!(
        build_cpu_tiers_pkg(
            &err_bargs,
            &empty_ws,
            &tiers,
            &bcfg,
            RemarkFilter::None,
            false,
            DiagFormat::Plain,
        )
        .is_err()
    );
    let warn_bargs = base_build_args(&warn_f, &out_bin);
    assert!(
        build_cpu_tiers_pkg(
            &warn_bargs,
            &empty_ws,
            &tiers,
            &bcfg,
            RemarkFilter::None,
            true,
            DiagFormat::Plain,
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn build_pkg_covers_strict_warnings_backend_validation_and_custom_prelude() -> Result<()> {
    let dir = ScopedDir::new("build_flags")?;
    let ok_f = dir.path().join("ok.zed");
    fs::write(&ok_f, "main() -> int = 42;\n")?;
    let warn_f = dir.path().join("warn.zed");
    fs::write(&warn_f, "main() -> int = (1 + 2) else #divByZero -> 0;\n")?;
    let out_bin = dir.path().join("out_bin");
    let ok_bargs = base_build_args(&ok_f, &out_bin);

    assert!(
        cmd_build_pkg(
            &BuildArgs {
                strict: true,
                ..base_build_args(&warn_f, &out_bin)
            },
            false,
            None,
            None,
            false,
        )
        .is_err()
    );
    assert!(cmd_build_pkg(&ok_bargs, false, None, Some("bogus_be"), true).is_err());
    assert!(cmd_build_pkg(&ok_bargs, false, None, Some("bogus_be"), false).is_err());

    let ok_clif = cmd_build_pkg(
        &BuildArgs {
            remarks: Some("reactive"),
            debug_info: true,
            ..base_build_args(&ok_f, &out_bin)
        },
        false,
        None,
        Some("cranelift"),
        false,
    )?;
    assert!(ok_clif.contains("built "));

    let prel_dir = dir.path().join("custom_prel_ws");
    fs::create_dir_all(prel_dir.join("custom"))?;
    fs::write(
        prel_dir.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"custom.prel\";\n",
    )?;
    fs::write(
        prel_dir.join("custom/prel.zed"),
        "prel_answer() -> int = 42;\n",
    )?;
    let prel_main = prel_dir.join("main.zed");
    fs::write(&prel_main, "main() -> int = prel_answer();\n")?;
    let prel_out = dir.path().join("prel_bin");
    let prel_res = cmd_build_pkg(
        &BuildArgs {
            cpu_tiers: Some("baseline"),
            ..base_build_args(&prel_main, &prel_out)
        },
        false,
        None,
        None,
        false,
    )?;
    assert!(prel_res.contains("built "));
    assert!(
        cmd_run_pkg(
            &RunArgs {
                interp: true,
                debug_nan_origin: true,
                ..base_run_args(&ok_f, &[])
            },
            false,
        )?
        .contains("42")
    );
    let div0_f = dir.path().join("div0_cov.zed");
    fs::write(&div0_f, "main() -> int = 1 / 0;\n")?;
    assert!(
        cmd_run_pkg(
            &RunArgs {
                interp: true,
                ..base_run_args(&div0_f, &[])
            },
            false,
        )
        .is_err()
    );
    assert!(
        cmd_check_pkg(&CheckOpts {
            fix_plan: true,
            max_safety: Some("bogus"),
            ..base_check_opts(&ok_f)
        })
        .is_err()
    );
    let bad_out = PathBuf::from("/nonexistent_zedc_dir_cov/out_bin");
    assert!(
        cmd_build_pkg(
            &BuildArgs {
                cpu_tiers: Some("baseline"),
                ..base_build_args(&ok_f, &bad_out)
            },
            false,
            None,
            None,
            false,
        )
        .is_err()
    );
    assert!(
        cmd_run_pkg(
            &RunArgs {
                deny_warnings: true,
                ..base_run_args(&warn_f, &[])
            },
            false,
        )
        .is_err()
    );
    let err_f = dir.path().join("err_cov.zed");
    fs::write(&err_f, "main() -> int = true;\n")?;
    let err_unit = zed_driver::compile_source(
        "err_cov.zed",
        "main() -> int = true;\n",
        zed_driver::CompileConfig::default(),
    )?;
    super::report_nan_origin(&err_f, &err_unit, "NaN");
    super::report_nan_origin(&err_f, &err_unit, "42");
    assert!(
        cmd_build_pkg(
            &base_build_args(&ok_f, Path::new("")),
            false,
            None,
            None,
            false
        )
        .is_err()
    );
    assert!(cmd_build_pkg(&base_build_args(&err_f, &out_bin), false, None, None, true).is_err());
    assert!(cmd_build_pkg(&base_build_args(&ok_f, &bad_out), false, None, None, false).is_err());
    let clib_f = dir.path().join("clib_cov.zed");
    fs::write(&clib_f, "@export(\"c\") add_c(x: i64) -> i64 = x;\n")?;
    let clib_out = dir.path().join("clib_cov");
    let _ = cmd_build_pkg(
        &BuildArgs {
            c_library: true,
            remarks: Some("all"),
            ..base_build_args(&clib_f, &clib_out)
        },
        false,
        None,
        None,
        false,
    )?;
    let _ = cmd_build_pkg(
        &BuildArgs {
            c_library: true,
            ..base_build_args(&clib_f, &clib_out)
        },
        false,
        None,
        None,
        true,
    )?;
    Ok(())
}
