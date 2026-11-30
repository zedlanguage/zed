//! Unit tests exercising all `zedc` subcommand happy and error paths.

use std::fs;

use crate::commands::write_bytes;
use crate::{CliDiagFormat, CliOptLevel, CliOutputMode, Command, execute};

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
    assert!(
        execute(Command::Check {
            file: src.clone(),
            format: CliDiagFormat::Plain,
            verify_pins: false,
        })
        .is_ok()
    );
    assert!(
        execute(Command::Check {
            file: src.clone(),
            format: CliDiagFormat::Json,
            verify_pins: false,
        })
        .is_ok()
    );
    let warn_f = dir.join("warn.zed");
    fs::write(&warn_f, "main() -> int = (1 + 2) else #divByZero -> 0;\n").unwrap();
    let wp = execute(Command::Check {
        file: warn_f.clone(),
        format: CliDiagFormat::Plain,
        verify_pins: false,
    })
    .unwrap();
    assert!(wp.contains("warning[") && wp.contains("0 errors"));
    let wa = execute(Command::Check {
        file: warn_f,
        format: CliDiagFormat::Ansi,
        verify_pins: false,
    })
    .unwrap();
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
    let built = execute(Command::Build {
        file: src.clone(),
        output: out_bin,
        strip: true,
        no_dwarf: false,
        opt: CliOptLevel::Speed,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        verify_pins: false,
    })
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
    assert!(
        execute(Command::Check {
            file: bad.clone(),
            format: CliDiagFormat::Plain,
            verify_pins: false,
        })
        .is_err()
    );
    assert!(
        execute(Command::Check {
            file: bad.clone(),
            format: CliDiagFormat::Ansi,
            verify_pins: false,
        })
        .is_err()
    );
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
        execute(Command::Build {
            file: bad,
            output: dir.join("never_bin"),
            strip: false,
            no_dwarf: true,
            opt: CliOptLevel::Fast,
            stack_limit: 64,
            output_mode: CliOutputMode::Silent,
            verify_pins: false,
        })
        .is_err()
    );

    let missing = dir.join("missing.zed");
    assert!(
        execute(Command::Check {
            file: missing.clone(),
            format: CliDiagFormat::Plain,
            verify_pins: false,
        })
        .is_err()
    );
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
        execute(Command::Build {
            file: missing.clone(),
            output: dir.join("m_bin"),
            strip: true,
            no_dwarf: false,
            opt: CliOptLevel::Fast,
            stack_limit: 64,
            output_mode: CliOutputMode::Print,
            verify_pins: false,
        })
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

    // Unpinned strict verify fails cleanly.
    assert!(
        execute(Command::Pin {
            path: dir.clone(),
            check: true,
            repin: false,
        })
        .is_err()
    );
    assert!(
        execute(Command::Check {
            file: main_file.clone(),
            format: CliDiagFormat::Plain,
            verify_pins: true,
        })
        .is_err()
    );

    // Pin the package, then verify `--check` and `--verify-pins` pass!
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

    let checked = execute(Command::Check {
        file: main_file.clone(),
        format: CliDiagFormat::Plain,
        verify_pins: true,
    })
    .unwrap();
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
    let built = execute(Command::Build {
        file: main_file.clone(),
        output: bin,
        strip: true,
        no_dwarf: false,
        opt: CliOptLevel::Speed,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        verify_pins: true,
    })
    .unwrap();
    assert!(built.contains("stripped=true"));

    // Tamper `math.zed` -> pin check fails with exact expected vs actual hash, `--repin` updates!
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
