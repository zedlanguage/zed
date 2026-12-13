//! Unit tests for `zedc --format` top-level argument normalization and directory `cmd_fmt`.

use std::ffi::OsString;
use std::fs;
use std::path::PathBuf;

use clap::Parser;

use crate::commands::cmd_fmt;
use crate::{Cli, CliDiagFormat, Command, normalize_top_level_format_args};

fn parse_cli(args: &[&str]) -> anyhow::Result<Cli> {
    let normalized = normalize_top_level_format_args(args.iter().map(OsString::from));
    Ok(Cli::try_parse_from(normalized)?)
}

#[test]
fn top_level_format_flag_normalizes_all_permutations_without_check_conflict() -> anyhow::Result<()>
{
    let p1 = parse_cli(&["zedc", "--format", "src"])?;
    assert!(matches!(
        p1.command,
        Command::Fmt { ref file, check: false } if file == &PathBuf::from("src")
    ));

    let p2 = parse_cli(&["zedc", "--format=src/a.zed"])?;
    assert!(matches!(
        p2.command,
        Command::Fmt { ref file, check: false } if file == &PathBuf::from("src/a.zed")
    ));

    let p3 = parse_cli(&["zedc", "--format", "--check", "src"])?;
    assert!(matches!(
        p3.command,
        Command::Fmt { ref file, check: true } if file == &PathBuf::from("src")
    ));

    let p4 = parse_cli(&["zedc", "--format", "src", "--check"])?;
    assert!(matches!(
        p4.command,
        Command::Fmt { ref file, check: true } if file == &PathBuf::from("src")
    ));

    let p5 = parse_cli(&["zedc", "--check", "--format", "src"])?;
    assert!(matches!(
        p5.command,
        Command::Fmt { ref file, check: true } if file == &PathBuf::from("src")
    ));

    let p6 = parse_cli(&["zedc", "--check", "--format=src"])?;
    assert!(matches!(
        p6.command,
        Command::Fmt { ref file, check: true } if file == &PathBuf::from("src")
    ));

    let p7 = parse_cli(&["zedc", "check", "app.zed", "--format", "json"])?;
    assert!(matches!(
        p7.command,
        Command::Check {
            format: CliDiagFormat::Json,
            ..
        }
    ));

    assert!(parse_cli(&["zedc"]).is_err());
    assert!(parse_cli(&["zedc", "--format"]).is_err());
    Ok(())
}

#[test]
fn cmd_fmt_handles_directory_tree_and_per_file_failure_isolation() -> anyhow::Result<()> {
    let dir = std::env::temp_dir().join(format!("zedc-cmd-fmt-tree-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;

    assert!(cmd_fmt(&dir.join("missing.zed"), false).is_err());

    let good = dir.join("good.zed");
    let broken = dir.join("broken.zed");
    fs::write(&good, "f(x:int)->int = x+1;\n")?;
    fs::write(&broken, "bad(x = ;\n")?;

    assert!(cmd_fmt(&broken, false).is_err());
    assert_eq!(fs::read_to_string(&broken)?, "bad(x = ;\n");

    let chk_err = cmd_fmt(&dir, true)
        .err()
        .map_or_else(String::new, |e| e.to_string());
    assert!(chk_err.contains("1 need formatting, 1 failed"));
    assert_eq!(fs::read_to_string(&good)?, "f(x:int)->int = x+1;\n");

    let fmt_err = cmd_fmt(&dir, false)
        .err()
        .map_or_else(String::new, |e| e.to_string());
    assert!(fmt_err.contains("1 formatted, 0 unchanged, 1 failed"));
    assert_eq!(fs::read_to_string(&good)?, "f(x: int) -> int = x + 1;\n");
    assert_eq!(fs::read_to_string(&broken)?, "bad(x = ;\n");

    fs::remove_file(&broken)?;
    let ok_fmt = cmd_fmt(&dir, false)?;
    assert!(ok_fmt.contains("0 formatted, 1 unchanged, 0 failed"));
    let ok_chk = cmd_fmt(&dir, true)?;
    assert!(ok_chk.contains("1 formatted, 0 need formatting, 0 failed"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn port_cli_policy_modes_and_bench_wrappers() -> anyhow::Result<()> {
    use crate::commands::RunArgs;
    use crate::port_cli::{
        RunPortArgs, bench_a9_audit_zir_ports, bench_a9_build_export_spec,
        bench_a9_collect_public_doc_items, bench_a9_has_doc_hidden, bench_a9_merge_three_way,
        bench_lsp_non_comment_reflow_check, resolve_build_policy, resolve_run_policy,
        run_with_port_mode,
    };
    use zed_codegen::OptLevel;
    use zed_codegen::c_abi::CTypeArena;
    use zed_driver::{
        CompileConfig, DEFAULT_STACK_LIMIT, MiddleEndLevel, SyntaxMode, compile_source_with_mode,
        compile_workspace_file,
    };
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::parse_module;

    let mut flags = RunPortArgs::default();
    assert!(!flags.has_any());
    flags.max_steps = Some(100);
    assert!(flags.has_any());
    flags.max_wall_ms = Some(50);
    flags.max_heap_bytes = Some(4096);
    flags.mock_ports = true;

    let dir = std::env::temp_dir().join(format!("zedc_port_cli_unit_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let main_f = dir.join("main.zed");
    fs::write(&main_f, "main() -> int { 42 }\n")?;
    let ws = compile_workspace_file(
        &main_f,
        zed_driver::PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..zed_driver::PackageConfig::default()
        },
    )?;
    let pol = resolve_run_policy(&ws, DEFAULT_STACK_LIMIT + 1, &flags);
    assert_eq!(pol.main_limits.max_steps, Some(100));
    assert_eq!(pol.main_limits.max_wall_ns, Some(50_000_000));
    assert_eq!(pol.main_limits.max_heap_bytes, Some(4096));
    assert_eq!(
        pol.main_limits.max_stack_depth,
        Some(DEFAULT_STACK_LIMIT + 1)
    );
    let _bpol = resolve_build_policy(&ws, DEFAULT_STACK_LIMIT);

    let unit = compile_source_with_mode(
        "main.zed",
        "main() -> int { 42 }\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let log_f = dir.join("rec.zlog");
    let mut ran_nan = false;
    let rec_args = RunArgs {
        file: &main_f,
        opt: OptLevel::Fast,
        middle_end: MiddleEndLevel::Off,
        stack_limit: DEFAULT_STACK_LIMIT,
        replay_record: Some(&log_f),
        enable_proof_opts: false,
        remarks: None,
        deny_warnings: false,
        interp: false,
        diff_interp: false,
        debug_nan_origin: true,
        cli_args: &[],
        syntax_mode: SyntaxMode::DotAssign,
        port: flags.clone(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let out1 = run_with_port_mode(&unit, &rec_args, &pol, |_| ran_nan = true)?;
    assert_eq!(out1, "42");
    assert!(ran_nan);

    // Live StdPortHost record + replay-log + live mock run:
    let rec_live = RunArgs {
        port: RunPortArgs::default(),
        ..rec_args
    };
    assert_eq!(run_with_port_mode(&unit, &rec_live, &pol, |_| {})?, "42");
    let rep_args = RunArgs {
        replay_record: None,
        port: RunPortArgs {
            replay_log: Some(log_f.clone()),
            ..RunPortArgs::default()
        },
        ..rec_live
    };
    assert_eq!(run_with_port_mode(&unit, &rep_args, &pol, |_| {})?, "42");
    let mock_args = RunArgs {
        replay_record: None,
        port: flags,
        ..rep_args
    };
    assert_eq!(run_with_port_mode(&unit, &mock_args, &pol, |_| {})?, "42");

    // Exercise scaling-harness re-exports:
    let src = "/// doc\n@export(\"c\")\nf(x: int) -> int = x + 1;\n";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let _ = bench_a9_has_doc_hidden(&parsed.arena, parsed.top_decls[0], &interner);
    let _ = bench_a9_collect_public_doc_items(src, &parsed.arena, &parsed.top_decls, &interner);
    let mut cty = CTypeArena::new();
    let _ = bench_a9_build_export_spec(&mut cty, &parsed.arena, &parsed.top_decls, &interner, "p");
    if let Some(res) = unit.residual() {
        let _ = bench_a9_audit_zir_ports(&res.residual_module, &unit.interner);
    }
    let _ = bench_a9_merge_three_way(src, src, src, SyntaxMode::Legacy);
    assert!(!bench_lsp_non_comment_reflow_check(src, 1, 0, 80));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
