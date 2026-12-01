//! Unit tests exercising all `zedc` subcommand happy and error paths.

use std::fs;
use std::path::PathBuf;

use crate::commands::write_bytes;
use crate::{CliDiagFormat, CliOptLevel, CliOutputMode, Command, execute};

fn check_cmd(file: PathBuf, format: CliDiagFormat, verify_pins: bool) -> Command {
    Command::Check {
        file,
        format,
        json: false,
        fix_plan: false,
        max_safety: None,
        verify_pins,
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
    Command::Build {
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
        execute(Command::Test {
            file: src.clone(),
            stack_limit: 64
        })
        .is_ok()
    );

    let log = dir.join("sub/r.zedrlog");
    assert_eq!(
        execute(Command::Run {
            file: src.clone(),
            stack_limit: 64,
            replay_record: Some(log.clone()),
            opt: CliOptLevel::Fast,
            no_proof_opts: false,
            verify_pins: false,
        })
        .unwrap(),
        "42"
    );
    assert_eq!(
        execute(Command::Run {
            file: src.clone(),
            stack_limit: 64,
            replay_record: None,
            opt: CliOptLevel::Speed,
            no_proof_opts: true,
            verify_pins: false,
        })
        .unwrap(),
        "42"
    );
    let rep = execute(Command::Replay {
        file: src.clone(),
        log,
        stack_limit: 64,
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
        execute(Command::Test {
            file: bad.clone(),
            stack_limit: 64
        })
        .is_err()
    );
    fs::write(&bad, "main() -> bool = 1;\n").unwrap();
    assert!(execute(check_cmd(bad.clone(), CliDiagFormat::Plain, false)).is_err());
    assert!(execute(check_cmd(bad.clone(), CliDiagFormat::Ansi, false)).is_err());
    assert!(
        execute(Command::Run {
            file: bad.clone(),
            stack_limit: 64,
            replay_record: None,
            opt: CliOptLevel::Fast,
            no_proof_opts: false,
            verify_pins: false,
        })
        .is_err()
    );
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
        execute(Command::Run {
            file: missing.clone(),
            stack_limit: 64,
            replay_record: None,
            opt: CliOptLevel::Fast,
            no_proof_opts: false,
            verify_pins: false,
        })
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
        execute(Command::Test {
            file: missing.clone(),
            stack_limit: 64
        })
        .is_err()
    );
    assert!(
        execute(Command::Replay {
            file: missing.clone(),
            log: dir.join("sub/r.zedrlog"),
            stack_limit: 64
        })
        .is_err()
    );
    assert!(
        execute(Command::Replay {
            file: src.clone(),
            log: missing,
            stack_limit: 64
        })
        .is_err()
    );
    assert!(
        execute(Command::Run {
            file: dir.join("bad.zed"),
            stack_limit: 64,
            replay_record: Some(dir.join("never.zedrlog")),
            opt: CliOptLevel::Fast,
            no_proof_opts: false,
            verify_pins: false,
        })
        .is_err()
    );
    assert!(
        execute(Command::Run {
            file: src.clone(),
            stack_limit: 64,
            replay_record: Some(dir.clone()),
            opt: CliOptLevel::Fast,
            no_proof_opts: false,
            verify_pins: false,
        })
        .is_err()
    );
    assert!(
        execute(Command::Test {
            file: dir.join("bad.zed"),
            stack_limit: 64
        })
        .is_err()
    );
    assert!(
        execute(Command::Replay {
            file: dir.join("bad.zed"),
            log: dir.join("sub/r.zedrlog"),
            stack_limit: 64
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
            file: src.clone(),
            log: bad_log,
            stack_limit: 64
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

    let run_out = execute(Command::Run {
        file: main_file.clone(),
        stack_limit: 64,
        replay_record: None,
        opt: CliOptLevel::Fast,
        no_proof_opts: false,
        verify_pins: true,
    })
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
        execute(Command::Run {
            file: main_file,
            stack_limit: 64,
            replay_record: None,
            opt: CliOptLevel::Fast,
            no_proof_opts: false,
            verify_pins: true,
        })
        .unwrap(),
        "43"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_enum_conversions_and_info_parse() -> anyhow::Result<()> {
    use crate::{AotOutputMode, Cli, DiagFormat, OptLevel};
    use clap::Parser;

    let info = execute(Command::Info)?;
    assert!(info.starts_with("zedc "));
    let parsed = Cli::try_parse_from(["zedc", "info"])?;
    assert!(matches!(parsed.command, Command::Info));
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
