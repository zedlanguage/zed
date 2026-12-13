//! Unit tests exercising all `zedc` subcommand happy and error paths.

use std::fs;
use std::path::PathBuf;

use crate::commands::write_bytes;
use crate::{BuildCliArgs, CliDiagFormat, CliOptLevel, CliOutputMode, Command, execute};

fn check_cmd(file: PathBuf, format: CliDiagFormat, verify_pins: bool) -> Command {
    Command::Check {
        file,
        format,
        json: false,
        fix_plan: false,
        max_safety: None,
        verify_pins,
        opt: CliOptLevel::Fast,
        remarks: None,
        deny_warnings: false,
        dot_assign: false,
        incremental: false,
    }
}

fn build_cmd(
    file: PathBuf,
    output: PathBuf,
    strip: bool,
    no_dwarf: bool,
    opt: CliOptLevel,
    output_mode: CliOutputMode,
    verify_pins: bool,
) -> Command {
    Command::Build(BuildCliArgs {
        file,
        output,
        strip,
        no_dwarf,
        opt,
        stack_limit: 64,
        output_mode,
        target: None,
        backend: None,
        json: false,
        verify_pins,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: None,
        dot_assign: false,
        c_library: false,
        debug: false,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    })
}

fn run_cmd(
    file: PathBuf,
    replay_record: Option<PathBuf>,
    opt: CliOptLevel,
    no_proof_opts: bool,
    verify_pins: bool,
) -> Command {
    Command::Run {
        file,
        stack_limit: 64,
        replay_record,
        port: Default::default(),
        opt,
        no_proof_opts,
        verify_pins,
        remarks: None,
        deny_warnings: false,
        dot_assign: false,
        interp: false,
        diff_interp: false,
        debug_nan_origin: false,
        args: Vec::new(),
        target_spec: crate::TargetSpecArgs::default(),
    }
}

#[test]
fn all_commands_execute_happy_and_error_paths() {
    let dir = std::env::temp_dir().join(format!("zedc-cmd-unit-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let src = dir.join("u.zed");
    fs::write(
        &src,
        "inc(x: int) -> int = x+1 test { 1 -> 2 }\nmain() -> int = inc(41);\n",
    )
    .unwrap();

    assert!(
        execute(Command::Fmt {
            file: src.clone(),
            check: true
        })
        .is_err()
    );
    assert!(
        execute(Command::Fmt {
            file: src.clone(),
            check: false
        })
        .is_ok()
    );
    assert!(
        execute(Command::Fmt {
            file: src.clone(),
            check: true
        })
        .is_ok()
    );
    assert!(
        execute(Command::Fmt {
            file: src.clone(),
            check: false
        })
        .is_ok()
    );
    assert!(execute(check_cmd(src.clone(), CliDiagFormat::Plain, false)).is_ok());
    assert!(execute(check_cmd(src.clone(), CliDiagFormat::Json, false)).is_ok());

    let warn_f = dir.join("warn.zed");
    fs::write(&warn_f, "main() -> int = (1 + 2) else #divByZero -> 0;\n").unwrap();
    let wp = execute(check_cmd(warn_f.clone(), CliDiagFormat::Plain, false)).unwrap();
    assert!(wp.contains("warning[") && wp.contains("0 errors"));
    let wa = execute(check_cmd(warn_f, CliDiagFormat::Ansi, false)).unwrap();
    assert!(wa.contains("\x1b[") && wa.contains("0 errors"));
    assert!(
        execute(Command::Test(crate::info_and_test::TestArgs {
            file: src.clone(),
            stack_limit: 64,
            only: None,
            skip: None,
            replay_only: false,
            mutate: false,
            json: false,
            dot_assign: false,
        }))
        .is_ok()
    );

    let log = dir.join("sub/r.zedrlog");
    assert_eq!(
        execute(run_cmd(
            src.clone(),
            Some(log.clone()),
            CliOptLevel::Fast,
            false,
            false
        ))
        .unwrap(),
        "42"
    );
    assert_eq!(
        execute(run_cmd(src.clone(), None, CliOptLevel::Speed, true, false)).unwrap(),
        "42"
    );
    let rep = execute(Command::Replay {
        check: None,
        file: src.clone(),
        log: Some(log),
        stack_limit: 64,
        json: false,
        dot_assign: false,
    })
    .unwrap();
    assert!(rep.contains("0 events verified"));

    let out_bin = dir.join("u_bin");
    let built = execute(build_cmd(
        src.clone(),
        out_bin,
        true,
        false,
        CliOptLevel::Speed,
        CliOutputMode::Print,
        false,
    ))
    .unwrap();
    assert!(built.contains("stripped=true"));

    let bad = dir.join("bad.zed");
    fs::write(&bad, "f(x: int) -> int = x + 1\ntest { 1 -> 9 }\n").unwrap();
    assert!(
        execute(Command::Test(crate::info_and_test::TestArgs {
            file: bad.clone(),
            stack_limit: 64,
            only: None,
            skip: None,
            replay_only: false,
            mutate: false,
            json: false,
            dot_assign: false,
        }))
        .is_err()
    );
    fs::write(&bad, "main() -> bool = 1;\n").unwrap();
    assert!(execute(check_cmd(bad.clone(), CliDiagFormat::Plain, false)).is_err());
    assert!(execute(check_cmd(bad.clone(), CliDiagFormat::Ansi, false)).is_err());
    assert!(execute(run_cmd(bad.clone(), None, CliOptLevel::Fast, false, false)).is_err());
    assert!(
        execute(build_cmd(
            bad,
            dir.join("never_bin"),
            false,
            true,
            CliOptLevel::Fast,
            CliOutputMode::Silent,
            false,
        ))
        .is_err()
    );

    let missing = dir.join("missing.zed");
    assert!(execute(check_cmd(missing.clone(), CliDiagFormat::Plain, false)).is_err());
    assert!(
        execute(run_cmd(
            missing.clone(),
            None,
            CliOptLevel::Fast,
            false,
            false
        ))
        .is_err()
    );
    assert!(
        execute(build_cmd(
            missing.clone(),
            dir.join("m_bin"),
            true,
            false,
            CliOptLevel::Fast,
            CliOutputMode::Print,
            false,
        ))
        .is_err()
    );
    assert!(
        execute(Command::Fmt {
            file: missing.clone(),
            check: false
        })
        .is_err()
    );
    assert!(
        execute(Command::Test(crate::info_and_test::TestArgs {
            file: missing.clone(),
            stack_limit: 64,
            only: None,
            skip: None,
            replay_only: false,
            mutate: false,
            json: false,
            dot_assign: false,
        }))
        .is_err()
    );
    assert!(
        execute(Command::Replay {
            check: None,
            file: missing.clone(),
            log: Some(dir.join("sub/r.zedrlog")),
            stack_limit: 64,
            json: false,
            dot_assign: false,
        })
        .is_err()
    );
    assert!(
        execute(Command::Replay {
            check: None,
            file: src.clone(),
            log: Some(missing),
            stack_limit: 64,
            json: false,
            dot_assign: false,
        })
        .is_err()
    );
    assert!(
        execute(run_cmd(
            dir.join("bad.zed"),
            Some(dir.join("never.zedrlog")),
            CliOptLevel::Fast,
            false,
            false,
        ))
        .is_err()
    );
    assert!(
        execute(run_cmd(
            src.clone(),
            Some(dir.clone()),
            CliOptLevel::Fast,
            false,
            false,
        ))
        .is_err()
    );
    assert!(
        execute(Command::Test(crate::info_and_test::TestArgs {
            file: dir.join("bad.zed"),
            stack_limit: 64,
            only: None,
            skip: None,
            replay_only: false,
            mutate: false,
            json: false,
            dot_assign: false,
        }))
        .is_err()
    );
    assert!(
        execute(Command::Replay {
            check: None,
            file: dir.join("bad.zed"),
            log: Some(dir.join("sub/r.zedrlog")),
            stack_limit: 64,
            json: false,
            dot_assign: false,
        })
        .is_err()
    );
    let syntax_err = dir.join("syntax_err.zed");
    fs::write(&syntax_err, "main( -> = ;\n").unwrap();
    assert!(
        execute(Command::Fmt {
            file: syntax_err,
            check: false
        })
        .is_err()
    );
    let bad_log = dir.join("bad.zedrlog");
    fs::write(&bad_log, b"JUNK").unwrap();
    assert!(
        execute(Command::Replay {
            check: None,
            file: src.clone(),
            log: Some(bad_log),
            stack_limit: 64,
            json: false,
            dot_assign: false,
        })
        .is_err()
    );
    assert!(write_bytes(&dir, b"x").is_err());
    assert!(write_bytes(&src.join("child"), b"x").is_err());
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pkg_commands_execute_multi_unit_check_run_build_and_pin() {
    let dir = std::env::temp_dir().join(format!("zedc-pkg-unit-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();

    fs::write(dir.join("zed.manifest"), "version = \"1.0.0\";\n").unwrap();
    fs::write(
        dir.join("math.zed"),
        "local bias = 2;\nadd(a: int, b: int) -> int = a + b + bias;\n",
    )
    .unwrap();
    let main_file = dir.join("main.zed");
    fs::write(
        &main_file,
        "import math as m;\nmain() -> int = m.add(19, 21);\n",
    )
    .unwrap();

    assert!(
        execute(Command::Pin {
            path: dir.clone(),
            check: true,
            repin: false
        })
        .is_err()
    );
    assert!(execute(check_cmd(main_file.clone(), CliDiagFormat::Plain, true)).is_err());

    let pinned = execute(Command::Pin {
        path: dir.clone(),
        check: false,
        repin: false,
    })
    .unwrap();
    assert!(pinned.contains("pinned"));
    let checked_pins = execute(Command::Pin {
        path: dir.clone(),
        check: true,
        repin: false,
    })
    .unwrap();
    assert!(checked_pins.contains("verified"));

    let checked = execute(check_cmd(main_file.clone(), CliDiagFormat::Plain, true)).unwrap();
    assert!(checked.contains("2 units, 0 errors"));

    let run_out = execute(run_cmd(
        main_file.clone(),
        None,
        CliOptLevel::Fast,
        false,
        true,
    ))
    .unwrap();
    assert_eq!(run_out, "42");

    let bin = dir.join("app_bin");
    let built = execute(build_cmd(
        main_file.clone(),
        bin,
        true,
        false,
        CliOptLevel::Speed,
        CliOutputMode::Print,
        true,
    ))
    .unwrap();
    assert!(built.contains("stripped=true"));

    fs::write(
        dir.join("math.zed"),
        "local bias = 3;\nadd(a: int, b: int) -> int = a + b + bias;\n",
    )
    .unwrap();
    let err = execute(Command::Pin {
        path: main_file.clone(),
        check: true,
        repin: false,
    })
    .unwrap_err()
    .to_string();
    assert!(err.contains("expected") && err.contains("actual"));

    let repinned = execute(Command::Pin {
        path: main_file.clone(),
        check: false,
        repin: true,
    })
    .unwrap();
    assert!(repinned.contains("pinned"));
    assert_eq!(
        execute(run_cmd(main_file, None, CliOptLevel::Fast, false, true)).unwrap(),
        "43"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_enum_conversions_and_info_parse() -> anyhow::Result<()> {
    use crate::{Cli, ToolingCommand};
    use clap::Parser;
    use zed_driver::{AotOutputMode, DiagFormat, OptLevel};

    let info = execute(Command::Tooling(ToolingCommand::Info(
        crate::info_and_test::InfoArgs {
            path: None,
            json: false,
        },
    )))?;
    assert!(info.starts_with("zedc "));
    let parsed = Cli::try_parse_from(["zedc", "info"])?;
    assert!(matches!(
        parsed.command,
        Command::Tooling(ToolingCommand::Info(_))
    ));
    let pin_parsed = Cli::try_parse_from(["zedc", "pin", "--check", "--repin", "pkg"])?;
    assert!(matches!(
        pin_parsed.command,
        Command::Pin {
            check: true,
            repin: true,
            ..
        }
    ));
    let skills_parsed = Cli::try_parse_from(["zedc", "skills", "get", "core", "--json"])?;
    assert!(matches!(skills_parsed.command, Command::Skills(_)));
    let targets_parsed = Cli::try_parse_from(["zedc", "targets", "--json"])?;
    assert!(matches!(targets_parsed.command, Command::Targets(_)));
    let explain_parsed = Cli::try_parse_from(["zedc", "explain", "E_TYPE_MISMATCH"])?;
    assert!(matches!(explain_parsed.command, Command::Explain(_)));
    let inspect_parsed = Cli::try_parse_from([
        "zedc", "inspect", "--emit", "vcode", "app.zed", "--fn", "sum", "--json",
    ])?;
    assert!(crate::command_wants_json(&inspect_parsed.command));
    assert!(matches!(inspect_parsed.command, Command::Inspect(_)));
    let check_rem_parsed = Cli::try_parse_from([
        "zedc",
        "check",
        "app.zed",
        "--remarks=all",
        "--deny-warnings",
        "--opt",
        "speed",
    ])?;
    assert!(matches!(
        check_rem_parsed.command,
        Command::Check {
            deny_warnings: true,
            opt: CliOptLevel::Speed,
            ..
        }
    ));
    assert_eq!(DiagFormat::from(CliDiagFormat::Plain), DiagFormat::Plain);
    assert_eq!(DiagFormat::from(CliDiagFormat::Ansi), DiagFormat::Ansi);
    assert_eq!(DiagFormat::from(CliDiagFormat::Json), DiagFormat::Json);
    assert_eq!(OptLevel::from(CliOptLevel::Fast), OptLevel::Fast);
    assert_eq!(OptLevel::from(CliOptLevel::Speed), OptLevel::Speed);
    assert_eq!(
        AotOutputMode::from(CliOutputMode::Print),
        AotOutputMode::PrintResult
    );
    assert_eq!(
        AotOutputMode::from(CliOutputMode::Silent),
        AotOutputMode::Silent
    );
    assert_eq!(
        AotOutputMode::from(CliOutputMode::ExitCode),
        AotOutputMode::ExitCode
    );
    Ok(())
}

#[test]
fn remarks_deny_warnings_and_inspect_subcommand_unit_paths() -> anyhow::Result<()> {
    use crate::inspect_commands::InspectArgs;

    let dir = std::env::temp_dir().join(format!("zedc-rem-insp-unit-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;

    let tail_file = dir.join("tail.zed");
    fs::write(
        &tail_file,
        "sum_tail(n: int, acc: int) -> int = if n <= 0 { acc } else { sum_tail(n - 1, acc + n) };\nmain() -> int = sum_tail(10, 0);\n",
    )?;
    let warn_file = dir.join("warn.zed");
    fs::write(
        &warn_file,
        "main() -> int = (1 + 2) else #divByZero -> 0;\n",
    )?;

    // Check with --remarks=all --deny-warnings passes cleanly (remarks != warnings).
    let chk = execute(Command::Check {
        file: tail_file.clone(),
        format: CliDiagFormat::Plain,
        json: false,
        fix_plan: false,
        max_safety: None,
        verify_pins: false,
        opt: CliOptLevel::Speed,
        remarks: Some("all".to_owned()),
        deny_warnings: true,
        dot_assign: false,
        incremental: false,
    })?;
    assert!(chk.contains("remark[R_OPT_TAILCALL]:"));

    // Check with --deny-warnings fails on a real warning; bogus --remarks fails cleanly.
    assert!(
        execute(Command::Check {
            file: warn_file.clone(),
            format: CliDiagFormat::Plain,
            json: false,
            fix_plan: false,
            max_safety: None,
            verify_pins: false,
            opt: CliOptLevel::Fast,
            remarks: None,
            deny_warnings: true,
            dot_assign: false,
            incremental: false,
        })
        .is_err()
    );
    assert!(
        execute(Command::Check {
            file: tail_file.clone(),
            format: CliDiagFormat::Plain,
            json: false,
            fix_plan: false,
            max_safety: None,
            verify_pins: false,
            opt: CliOptLevel::Fast,
            remarks: Some("bogus".to_owned()),
            deny_warnings: false,
            dot_assign: false,
            incremental: false,
        })
        .is_err()
    );

    // Run with --remarks=tailcall --deny-warnings succeeds; zero-match --remarks=reuse succeeds; bogus --remarks and warning + --deny-warnings fail.
    let run_ok = execute(Command::Run {
        file: tail_file.clone(),
        stack_limit: 64,
        replay_record: None,
        port: Default::default(),
        opt: CliOptLevel::Speed,
        no_proof_opts: false,
        verify_pins: false,
        remarks: Some("tailcall".to_owned()),
        deny_warnings: true,
        dot_assign: false,
        interp: false,
        diff_interp: false,
        debug_nan_origin: false,
        args: Vec::new(),
        target_spec: crate::TargetSpecArgs::default(),
    })?;
    assert_eq!(run_ok, "55");
    assert_eq!(
        execute(Command::Run {
            file: tail_file.clone(),
            stack_limit: 64,
            replay_record: None,
            port: Default::default(),
            opt: CliOptLevel::Speed,
            no_proof_opts: false,
            verify_pins: false,
            remarks: Some("reuse".to_owned()),
            deny_warnings: true,
            dot_assign: false,
            interp: false,
            diff_interp: false,
            debug_nan_origin: false,
            args: Vec::new(),
            target_spec: crate::TargetSpecArgs::default(),
        })?,
        "55"
    );
    assert!(
        execute(Command::Run {
            file: tail_file.clone(),
            stack_limit: 64,
            replay_record: None,
            port: Default::default(),
            opt: CliOptLevel::Fast,
            no_proof_opts: false,
            verify_pins: false,
            remarks: Some("bogus".to_owned()),
            deny_warnings: false,
            dot_assign: false,
            interp: false,
            diff_interp: false,
            debug_nan_origin: false,
            args: Vec::new(),
            target_spec: crate::TargetSpecArgs::default(),
        })
        .is_err()
    );
    assert!(
        execute(Command::Run {
            file: warn_file.clone(),
            stack_limit: 64,
            replay_record: None,
            port: Default::default(),
            opt: CliOptLevel::Fast,
            no_proof_opts: false,
            verify_pins: false,
            remarks: None,
            deny_warnings: true,
            dot_assign: false,
            interp: false,
            diff_interp: false,
            debug_nan_origin: false,
            args: Vec::new(),
            target_spec: crate::TargetSpecArgs::default(),
        })
        .is_err()
    );

    // Build with --remarks=all --deny-warnings succeeds & reports remarks; zero-match --remarks=reuse returns plain summary; bogus --remarks & warnings fail.
    let bin_path = dir.join("tail_bin");
    let built = execute(Command::Build(BuildCliArgs {
        file: tail_file.clone(),
        output: bin_path.clone(),
        strip: true,
        no_dwarf: true,
        opt: CliOptLevel::Speed,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        target: None,
        backend: None,
        json: false,
        verify_pins: false,
        remarks: Some("all".to_owned()),
        deny_warnings: true,
        cpu_tiers: None,
        dot_assign: false,
        c_library: false,
        debug: false,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    }))?;
    assert!(built.contains("remark[R_OPT_TAILCALL]:") && built.contains("built "));
    let built_no_rem = execute(Command::Build(BuildCliArgs {
        file: tail_file.clone(),
        output: bin_path,
        strip: true,
        no_dwarf: true,
        opt: CliOptLevel::Speed,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        target: None,
        backend: None,
        json: false,
        verify_pins: false,
        remarks: Some("reuse".to_owned()),
        deny_warnings: true,
        cpu_tiers: None,
        dot_assign: false,
        c_library: false,
        debug: false,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    }))?;
    assert!(!built_no_rem.contains("remark[") && built_no_rem.contains("built "));
    assert!(
        execute(Command::Build(BuildCliArgs {
            file: tail_file.clone(),
            output: dir.join("bogus_bin"),
            strip: true,
            no_dwarf: true,
            opt: CliOptLevel::Fast,
            stack_limit: 64,
            output_mode: CliOutputMode::Print,
            target: None,
            backend: None,
            json: false,
            verify_pins: false,
            remarks: Some("bogus".to_owned()),
            deny_warnings: false,
            cpu_tiers: None,
            dot_assign: false,
            c_library: false,
            debug: false,
            debug_info: false,
            strict: false,
            target_spec: crate::TargetSpecArgs::default(),
        }))
        .is_err()
    );
    let err_file = dir.join("err.zed");
    fs::write(&err_file, "main() -> bool = 1;\n")?;
    assert!(
        execute(Command::Build(BuildCliArgs {
            file: err_file,
            output: dir.join("err_bin"),
            strip: true,
            no_dwarf: true,
            opt: CliOptLevel::Fast,
            stack_limit: 64,
            output_mode: CliOutputMode::Print,
            target: None,
            backend: None,
            json: true,
            verify_pins: false,
            remarks: None,
            deny_warnings: false,
            cpu_tiers: None,
            dot_assign: false,
            c_library: false,
            debug: false,
            debug_info: false,
            strict: false,
            target_spec: crate::TargetSpecArgs::default(),
        }))
        .is_err()
    );
    for as_json in [false, true] {
        assert!(
            execute(Command::Build(BuildCliArgs {
                file: warn_file.clone(),
                output: dir.join("warn_bin"),
                strip: true,
                no_dwarf: true,
                opt: CliOptLevel::Fast,
                stack_limit: 64,
                output_mode: CliOutputMode::Print,
                target: None,
                backend: None,
                json: as_json,
                verify_pins: false,
                remarks: None,
                deny_warnings: true,
                cpu_tiers: None,
                dot_assign: false,
                c_library: false,
                debug: false,
                debug_info: false,
                strict: false,
                target_spec: crate::TargetSpecArgs::default(),
            }))
            .is_err()
        );
    }

    // Inspect subcommand happy + error paths (clif, vcode, json, --cpu-tiers, bogus emit, missing fn).
    let clif_out = execute(Command::Inspect(InspectArgs {
        emit: "clif".to_owned(),
        file: tail_file.clone(),
        func: Some("sum_tail".to_owned()),
        opt: CliOptLevel::Speed,
        no_proof_opts: false,
        json: false,
        cpu_tiers: None,
        relevant_laws: None,
    }))?;
    assert!(clif_out.contains("; fn sum_tail (emit=clif") && clif_out.contains("jump block"));
    let vcode_json = execute(Command::Inspect(InspectArgs {
        emit: "vcode".to_owned(),
        file: tail_file.clone(),
        func: None,
        opt: CliOptLevel::Speed,
        no_proof_opts: false,
        json: true,
        cpu_tiers: None,
        relevant_laws: None,
    }))?;
    assert!(vcode_json.contains("\"schema\":\"zedc.inspect.v1\""));
    let tiers_inspect = execute(Command::Inspect(InspectArgs {
        emit: "clif".to_owned(),
        file: tail_file.clone(),
        func: Some("sum_tail".to_owned()),
        opt: CliOptLevel::Speed,
        no_proof_opts: false,
        json: false,
        cpu_tiers: Some("baseline,v3".to_owned()),
        relevant_laws: None,
    }))?;
    assert!(tiers_inspect.contains("; fn sum_tail"));
    let tiers_build = execute(Command::Build(BuildCliArgs {
        file: tail_file.clone(),
        output: dir.join("tiers_bin"),
        strip: true,
        no_dwarf: true,
        opt: CliOptLevel::Speed,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        target: None,
        backend: None,
        json: false,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: Some("baseline,v3".to_owned()),
        dot_assign: false,
        c_library: false,
        debug: false,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    }))?;
    assert!(tiers_build.contains("built "));
    assert!(
        execute(Command::Build(BuildCliArgs {
            file: tail_file.clone(),
            output: dir.join("tiers_bad_bin"),
            strip: true,
            no_dwarf: true,
            opt: CliOptLevel::Speed,
            stack_limit: 64,
            output_mode: CliOutputMode::Print,
            target: None,
            backend: None,
            json: false,
            verify_pins: false,
            remarks: None,
            deny_warnings: false,
            cpu_tiers: Some("bogus_tier_name".to_owned()),
            dot_assign: false,
            c_library: false,
            debug: false,
            debug_info: false,
            strict: false,
            target_spec: crate::TargetSpecArgs::default(),
        }))
        .is_err()
    );
    assert!(
        execute(Command::Inspect(InspectArgs {
            emit: "bogus".to_owned(),
            file: tail_file.clone(),
            func: None,
            opt: CliOptLevel::Fast,
            no_proof_opts: true,
            json: false,
            cpu_tiers: None,
            relevant_laws: None,
        }))
        .is_err()
    );
    assert!(
        execute(Command::Inspect(InspectArgs {
            emit: "vcode".to_owned(),
            file: tail_file,
            func: Some("no_such_fn".to_owned()),
            opt: CliOptLevel::Speed,
            no_proof_opts: false,
            json: false,
            cpu_tiers: None,
            relevant_laws: None,
        }))
        .is_err()
    );

    let _ = fs::remove_dir_all(&dir);
    assert_eq!(crate::commands::nonzero_exit_u8(1), 1);
    assert_eq!(crate::commands::nonzero_exit_u8(42), 42);
    assert_eq!(crate::commands::nonzero_exit_u8(256), 1);
    assert_eq!(crate::commands::nonzero_exit_u8(512), 1);
    assert_eq!(crate::commands::nonzero_exit_u8(-256), 1);

    // Cover `cover_and_ports::audit_zir_ports` when `module.entry` is `None` (exported root BFS).
    let mut interner = zed_intern::Interner::new();
    let sp = zed_span::Span::synthetic();
    let int_f = zed_zir::EdgeFact::typed(zed_zir::ZirType::Int);
    let mut bm = zed_zir::ModuleBuilder::new();
    let (f_helper, r_h, _) = bm.begin_function(interner.intern("port_leaf"), &[], false, sp)?;
    let (_f_exp, r_e, _) = bm.begin_function(interner.intern("api_root"), &[], true, sp)?;
    let port_sym = interner.intern("Stdout");
    let (_, c0) = bm.emit_const(r_h, zed_zir::ConstVal::Int(1.into()), int_f.clone(), sp)?;
    let (_, pc) = bm.emit_port_call(
        r_h,
        port_sym,
        zed_zir::PortOp::Push,
        &[c0],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    bm.set_region_results(r_h, &pc)?;
    let (_, call_h) = bm.emit_apply(
        r_e,
        zed_zir::ApplyTarget::Direct(f_helper),
        &[],
        &[int_f],
        sp,
    )?;
    bm.set_region_results(r_e, &call_h)?;
    let zm = bm.finish();
    let audit = crate::cover_and_ports::audit_zir_ports(&zm, &interner);
    assert_eq!(audit.len(), 1);
    assert!(format!("{audit:?}").contains("Stdout"));
    assert!(format!("{audit:?}").contains("api_root"));
    Ok(())
}
