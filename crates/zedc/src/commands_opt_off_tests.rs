//! Unit tests for CLI opt-off routing, output modes, exit codes, and target dispatch.
#![forbid(unsafe_code)]

use super::*;
use clap::Parser;

#[test]
fn opt_off_output_mode_exit_code_and_wants_json_variants() -> Result<()> {
    assert_eq!(CliOptLevel::Off.middle_end(), MiddleEndLevel::Off);
    assert_eq!(CliOptLevel::Release.middle_end(), MiddleEndLevel::Release);
    assert_eq!(
        zed_driver::AotOutputMode::from(CliOutputMode::Silent),
        zed_driver::AotOutputMode::Silent
    );
    assert_eq!(
        zed_driver::AotOutputMode::from(CliOutputMode::ExitCode),
        zed_driver::AotOutputMode::ExitCode
    );
    assert_eq!(nonzero_exit_u8(0), 1);
    assert_eq!(nonzero_exit_u8(256), 1);
    assert_eq!(nonzero_exit_u8(7), 7);
    assert!(CliExitCode(7).to_string().contains('7'));
    let _ = (
        zed_driver::DiagFormat::from(CliDiagFormat::Plain),
        zed_driver::DiagFormat::from(CliDiagFormat::Ansi),
        zed_driver::DiagFormat::from(CliDiagFormat::Json),
        zed_driver::OptLevel::from(CliOptLevel::Off),
        zed_driver::OptLevel::from(CliOptLevel::Debug),
        zed_driver::OptLevel::from(CliOptLevel::Fast),
        zed_driver::OptLevel::from(CliOptLevel::Release),
        zed_driver::OptLevel::from(CliOptLevel::Speed),
        CliOptLevel::Debug.middle_end(),
        CliOptLevel::Fast.middle_end(),
        CliOptLevel::Speed.middle_end(),
        zed_driver::AotOutputMode::from(CliOutputMode::Print),
    );
    assert!(format_json_error_payload("plain err").contains("zedc.error.v1"));
    assert_eq!(format_json_error_payload("{\"a\":1}"), "{\"a\":1}");
    assert_eq!(format_json_error_payload("[1]"), "[1]");
    assert!(
        cmd_replay(
            Path::new("/no_file.zed"),
            Path::new("/no_log.bin"),
            64,
            SyntaxMode::Legacy
        )
        .is_err()
    );
    assert!(write_bytes(Path::new("/proc/nonexistent_ump8/out"), b"x").is_err());
    assert!(write_bytes(Path::new("/tmp"), b"x").is_err());
    for bargv in [
        ["zedc", "build", "--target", "wasm", "/no_ump8.zed"].as_slice(),
        [
            "zedc",
            "build",
            "--target",
            "aarch64-unknown-linux-gnu",
            "/no_ump8.zed",
        ]
        .as_slice(),
    ] {
        let cli = crate::Cli::try_parse_from(bargv)?;
        if let crate::Command::Build(b) = cli.command {
            assert!(execute_build_command(b).is_err());
        }
    }
    assert!(cmd_fmt(Path::new("/nonexistent_ump8_fmt.zed"), false).is_err());
    let tmp = std::env::temp_dir().join(format!("zedc_cmd_cov_{}", std::process::id()));
    let _ = fs::create_dir_all(&tmp);
    let bad_log = tmp.join("bad.log");
    let _ = fs::write(&bad_log, b"not-a-valid-replay-log");
    assert!(cmd_replay(Path::new("/no_file.zed"), &bad_log, 64, SyntaxMode::Legacy).is_err());
    let good_log = tmp.join("empty.log");
    let _ = fs::write(&good_log, ReplayLog::default().encode());
    assert!(cmd_replay(Path::new("/no_file.zed"), &good_log, 64, SyntaxMode::Legacy).is_err());
    let bad_src = tmp.join("bad.zed");
    let _ = fs::write(&bad_src, "main( = ;");
    assert!(cmd_replay(&bad_src, &good_log, 64, SyntaxMode::Legacy).is_err());
    let _ = fs::remove_dir_all(&tmp);
    for argv in [
        [
            "zedc",
            "--target",
            "wasm32-wasi",
            "--standalone",
            "run",
            "a.zed",
        ]
        .as_slice(),
        ["zedc", "--target", "cpu", "fmt", "a.zed"].as_slice(),
        ["zedc", "--standalone", "run", "a.zed"].as_slice(),
        ["zedc", "--wasi", "run", "a.zed"].as_slice(),
        ["zedc", "--target", "wasm", "--standalone", "run", "a.zed"].as_slice(),
        ["zedc", "--target", "bogus-x", "run", "a.zed"].as_slice(),
        ["zedc", "--target", "wasm", "run", "/no_ump8.zed"].as_slice(),
        ["zedc", "--target", "wasm", "build", "/no_ump8.zed"].as_slice(),
        ["zedc", "build", "--opt", "off", "/no_ump8.zed"].as_slice(),
        ["zedc", "build", "--debug", "/no_ump8.zed"].as_slice(),
        ["zedc", "build", "--target", "gpu", "/no_ump8.zed"].as_slice(),
        ["zedc", "build", "--target", "wasm", "/no_ump8.zed"].as_slice(),
    ] {
        let cli = crate::Cli::try_parse_from(argv)?;
        assert!(execute_target(cli).is_err());
    }
    for args in [
        ["zedc", "rewrite", "a.zed", "--json"].as_slice(),
        ["zedc", "doc", "a.zed", "--json"].as_slice(),
        ["zedc", "merge-driver", "a.zed", "b.zed", "c.zed", "--json"].as_slice(),
        ["zedc", "proof", "inspect", "a.zed", "--json"].as_slice(),
        ["zedc", "abi", "dump", "a.zed"].as_slice(),
        ["zedc", "abi", "bindings", "a.zed", "--lang", "c"].as_slice(),
        ["zedc", "cover", "a.zed", "--json"].as_slice(),
        ["zedc", "ports", "a.zed", "--json"].as_slice(),
        ["zedc", "live-debug", "a.zed", "--json"].as_slice(),
        ["zedc", "skill", "--json"].as_slice(),
        ["zedc", "spec", "a.zed", "--json"].as_slice(),
        ["zedc", "context", "a.zed", "--json"].as_slice(),
        ["zedc", "check-exe", "a.bin", "--json"].as_slice(),
    ] {
        if let Ok(cli) = crate::Cli::try_parse_from(args) {
            let _ = command_wants_json(&cli.command);
        }
    }
    Ok(())
}
