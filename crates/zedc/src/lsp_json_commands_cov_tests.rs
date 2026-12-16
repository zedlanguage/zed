//! Targeted branch-coverage tests for `lsp_json` and `commands`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::io::Cursor;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use clap::Parser;
use zed_codegen::{AotOutputMode, OptLevel};
use zed_driver::{DiagFormat, MiddleEndLevel, SyntaxMode};

use crate::Cli;
use crate::commands::{
    CliDiagFormat, CliExitCode, CliOptLevel, CliOutputMode, cmd_fmt, cmd_replay,
    command_wants_json, execute_build_command, execute_target, format_json_error_payload,
    nonzero_exit_u8, normalize_top_level_format_args, read_source, write_bytes,
};
use crate::lsp_json::{
    JsonVal, RpcId, full_doc_end_position, line_span_at, lsp_pos_to_byte_offset, parse_json,
    read_lsp_frame, scalar_col_to_utf16_col, utf16_col_to_scalar_col, write_lsp_frame,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zedc_cov_{tag}_{}_{id}", std::process::id()));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn lsp_json_values_and_escapes_cover_all_paths() -> Result<(), Box<dyn Error>> {
    let doc = r#"{"a":[true,false,null,-0,42,3.14e+2,1E-3,{},[]],"s":"\"\\\/\b\f\n\r\t\u0041\u006a\u006F\uD83D\uDE00"}"#;
    let val = parse_json(doc).map_err(|e| format!("parse failed: {e}"))?;
    assert!(val.as_obj().is_some());
    assert!(val.as_arr().is_none());
    assert!(val.as_str().is_none());
    assert!(val.as_usize().is_none());

    let arr = val.get("a").and_then(JsonVal::as_arr).ok_or("missing a")?;
    assert_eq!(arr.len(), 9);
    assert!(arr[0].as_obj().is_none());
    assert!(arr[0].get("x").is_none());
    assert!(RpcId::from_val(&arr[0]).is_none());
    assert!(matches!(RpcId::from_val(&arr[2]), Some(RpcId::Null)));
    assert_eq!(arr[4].as_usize(), Some(42));
    assert!(matches!(RpcId::from_val(&arr[4]), Some(RpcId::Num(_))));

    let s = val.get("s").ok_or("missing s")?;
    assert_eq!(s.as_str(), Some("\"\\/\u{0008}\u{000C}\n\r\tAjo\u{1F600}"));
    assert!(matches!(RpcId::from_val(s), Some(RpcId::Str(_))));

    // Explicitly exercise iterative Drop on deeply nested arrays & objects.
    let nested = parse_json(r#"{"k":[[1,{"m":[true,null,"z"]}]]}"#)
        .map_err(|e| format!("nested parse failed: {e}"))?;
    drop(nested);
    Ok(())
}

#[test]
fn lsp_json_parser_rejects_malformed_inputs() {
    let cases = [
        ("", "unexpected end of json"),
        ("@", "unexpected json token"),
        ("1 2", "trailing tokens"),
        ("\"unterminated", "unterminated string"),
        ("\"\\", "dangling escape"),
        ("\"\\x\"", "unknown string escape"),
        ("\"\x01\"", "unescaped control byte"),
        ("\"\\u12", "truncated unicode escape"),
        ("\"\\u123g\"", "invalid hex digit"),
        ("\"\\uD83Dabc\"", "unpaired high surrogate"),
        ("\"\\uD83D\\u0041\"", "invalid low surrogate"),
        ("\"\\uDC00\"", "unpaired low surrogate"),
        ("-a", "invalid number"),
        ("1.", "missing fraction digits"),
        ("1e+", "missing exponent digits"),
        ("1E-", "missing exponent digits"),
        ("tru", "unexpected keyword"),
        ("fal", "unexpected keyword"),
        ("nul", "unexpected keyword"),
        ("{1:2}", "expected string quote"),
        ("{\"a\" 1}", "expected ':'"),
        ("[1 2]", "expected ',' or ']'"),
        ("{\"a\":1 \"b\":2}", "expected ',' or '}'"),
    ];
    for (src, needle) in cases {
        let err = parse_json(src).err().unwrap_or_default();
        assert!(
            err.contains(needle),
            "input `{src}`: expected `{needle}`, got `{err}`"
        );
    }
}

#[test]
fn lsp_frame_io_and_position_helpers_cover_all_paths() -> Result<(), Box<dyn Error>> {
    // Round-trip write_lsp_frame -> read_lsp_frame.
    let mut wire = Vec::new();
    write_lsp_frame(&mut wire, r#"{"jsonrpc":"2.0"}"#)?;
    let mut cur = Cursor::new(wire);
    assert_eq!(
        read_lsp_frame(&mut cur)?.as_deref(),
        Some(r#"{"jsonrpc":"2.0"}"#)
    );
    // Clean EOF on empty stream.
    assert_eq!(read_lsp_frame(&mut cur)?, None);

    // Leading blank lines before headers.
    let mut blank_lead = Cursor::new(b"\r\n\r\nContent-Length: 2\r\n\r\n{}".as_slice());
    assert_eq!(read_lsp_frame(&mut blank_lead)?.as_deref(), Some("{}"));

    // Error branches in read_lsp_frame.
    let bad_frames: &[(&[u8], &str)] = &[
        (b"Content-Length: 2\r\n", "unexpected eof"),
        (b"X-Header: 1\r\n\r\n", "missing Content-Length"),
        (b"Content-Length: abc\r\n\r\n", "invalid Content-Length"),
        (
            b"Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}",
            "duplicate Content-Length",
        ),
        (
            b"Content-Length: 99999999\r\n\r\n",
            "exceeds maximum frame size",
        ),
        (b"Content-Length: 2\r\n\r\n\xff\xfe", "non-utf8"),
    ];
    for (raw, needle) in bad_frames {
        let mut r = Cursor::new(*raw);
        let msg = read_lsp_frame(&mut r)
            .err()
            .map(|e| e.to_string())
            .unwrap_or_default();
        assert!(msg.contains(needle), "expected `{needle}`, got `{msg}`");
    }

    // Header count > 64 and header line > 8192.
    let many_headers = "X-H: 1\r\n".repeat(65) + "\r\n";
    let mut r_many = Cursor::new(many_headers.as_bytes());
    assert!(
        read_lsp_frame(&mut r_many)
            .err()
            .is_some_and(|e| e.to_string().contains("too many lsp header"))
    );
    let long_header = format!("X-Long: {}\r\n\r\n", "a".repeat(17000));
    let mut r_long = Cursor::new(long_header.as_bytes());
    assert!(
        read_lsp_frame(&mut r_long)
            .err()
            .is_some_and(|e| e.to_string().contains("exceeds maximum allowed size"))
    );

    // Line span, UTF-16 <-> scalar, full_doc_end_position, and byte offsets.
    let src = "abc\na\u{1F600}b\r\nend\r";
    let l0 = line_span_at(src, 0).ok_or("missing line 0")?;
    assert_eq!((l0.text, l0.has_newline, l0.is_crlf), ("abc", true, false));
    let l1 = line_span_at(src, 1).ok_or("missing line 1")?;
    assert_eq!(
        (l1.text, l1.has_newline, l1.is_crlf),
        ("a\u{1F600}b", true, true)
    );
    let l2 = line_span_at(src, 2).ok_or("missing line 2")?;
    assert_eq!(
        (l2.text, l2.has_newline, l2.is_crlf),
        ("end\r", false, false)
    );
    assert!(line_span_at(src, 3).is_none());

    assert_eq!(utf16_col_to_scalar_col("a\u{1F600}b", 0), 0);
    assert_eq!(utf16_col_to_scalar_col("a\u{1F600}b", 1), 1);
    assert_eq!(utf16_col_to_scalar_col("a\u{1F600}b", 2), 1); // mid-surrogate
    assert_eq!(utf16_col_to_scalar_col("a\u{1F600}b", 3), 2);
    assert_eq!(utf16_col_to_scalar_col("a\u{1F600}b", 99), 3);
    assert_eq!(scalar_col_to_utf16_col("a\u{1F600}b", 2), 3);

    assert_eq!(full_doc_end_position(src), (2, 3));
    assert_eq!(lsp_pos_to_byte_offset(src, 1, 0), 4);
    assert_eq!(lsp_pos_to_byte_offset(src, 1, 2), 5); // mid-surrogate clamps to emoji start
    assert_eq!(lsp_pos_to_byte_offset(src, 1, 99), 4 + "a\u{1F600}b".len());
    assert_eq!(lsp_pos_to_byte_offset(src, 99, 0), src.len());
    Ok(())
}

#[test]
fn commands_enums_io_fmt_and_replay_errors() -> Result<(), Box<dyn Error>> {
    assert_eq!(DiagFormat::from(CliDiagFormat::Plain), DiagFormat::Plain);
    assert_eq!(DiagFormat::from(CliDiagFormat::Ansi), DiagFormat::Ansi);
    assert_eq!(DiagFormat::from(CliDiagFormat::Json), DiagFormat::Json);

    assert_eq!(OptLevel::from(CliOptLevel::Off), OptLevel::Fast);
    assert_eq!(OptLevel::from(CliOptLevel::Debug), OptLevel::Fast);
    assert_eq!(OptLevel::from(CliOptLevel::Fast), OptLevel::Fast);
    assert_eq!(OptLevel::from(CliOptLevel::Release), OptLevel::Speed);
    assert_eq!(OptLevel::from(CliOptLevel::Speed), OptLevel::Speed);
    assert_eq!(CliOptLevel::Off.middle_end(), MiddleEndLevel::Off);
    assert_eq!(CliOptLevel::Debug.middle_end(), MiddleEndLevel::Debug);
    assert_eq!(CliOptLevel::Fast.middle_end(), MiddleEndLevel::Debug);
    assert_eq!(CliOptLevel::Release.middle_end(), MiddleEndLevel::Release);
    assert_eq!(CliOptLevel::Speed.middle_end(), MiddleEndLevel::Release);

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

    assert_eq!(CliExitCode(7).to_string(), "program exited with status 7");
    assert_eq!(nonzero_exit_u8(0), 1);
    assert_eq!(nonzero_exit_u8(256), 1);
    assert_eq!(nonzero_exit_u8(42), 42);

    assert_eq!(
        format_json_error_payload(r#"{"ok":false}"#),
        r#"{"ok":false}"#
    );
    assert_eq!(format_json_error_payload(r#"[1,2]"#), r#"[1,2]"#);
    assert!(format_json_error_payload("{not json}").contains("zedc.error.v1"));
    assert!(format_json_error_payload("[not json]").contains("zedc.error.v1"));
    assert!(format_json_error_payload("plain err").contains("zedc.error.v1"));

    // normalize_top_level_format_args branches
    let norm = |xs: &[&str]| -> Vec<String> {
        normalize_top_level_format_args(xs.iter().map(Into::into))
            .into_iter()
            .map(|s| s.to_string_lossy().into_owned())
            .collect()
    };
    assert_eq!(norm(&["zedc"]), vec!["zedc"]);
    assert_eq!(
        norm(&["zedc", "--format", "a.zed"]),
        vec!["zedc", "fmt", "a.zed"]
    );
    assert_eq!(
        norm(&["zedc", "--format=a.zed"]),
        vec!["zedc", "fmt", "a.zed"]
    );
    assert_eq!(
        norm(&["zedc", "--format=", "a.zed"]),
        vec!["zedc", "fmt", "a.zed"]
    );
    assert_eq!(
        norm(&["zedc", "--check", "--format", "a.zed"]),
        vec!["zedc", "fmt", "--check", "a.zed"]
    );
    assert_eq!(
        norm(&["zedc", "--check", "--format=a.zed"]),
        vec!["zedc", "fmt", "--check", "a.zed"]
    );
    assert_eq!(
        norm(&["zedc", "--check", "--format=", "a.zed"]),
        vec!["zedc", "fmt", "--check", "a.zed"]
    );
    assert_eq!(norm(&["zedc", "info"]), vec!["zedc", "info"]);

    // write_bytes + read_source + cmd_fmt + cmd_replay error paths
    let dir = temp_dir("io")?;
    let nested = dir.join("sub/sample.zed");
    write_bytes(&nested, b"main()  ->   Int =  1;\n")?;
    let (name, src) = read_source(&nested)?;
    assert!(name.ends_with("sample.zed") && src.contains("main"));
    assert!(read_source(&dir.join("missing.zed")).is_err());

    assert!(cmd_fmt(&nested, true).is_err());
    assert!(cmd_fmt(&nested, false)?.starts_with("formatted "));
    assert!(cmd_fmt(&nested, true)?.ends_with("is formatted"));
    assert!(cmd_fmt(&nested, false)?.ends_with("unchanged"));

    let bad_zed = dir.join("bad.zed");
    write_bytes(&bad_zed, b"fn ((\n")?;
    assert!(cmd_fmt(&bad_zed, true).is_err());
    assert!(cmd_fmt(&dir, true).is_err());
    fs::remove_file(&bad_zed)?;
    assert!(cmd_fmt(&dir, true).is_ok());

    let bad_log = dir.join("bad.log");
    write_bytes(&bad_log, b"not-a-replay-log")?;
    assert!(cmd_replay(&nested, &dir.join("no.log"), 64, SyntaxMode::DotAssign).is_err());
    assert!(cmd_replay(&nested, &bad_log, 64, SyntaxMode::DotAssign).is_err());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn commands_wants_json_and_target_dispatch_cover_all_variants() -> Result<(), Box<dyn Error>> {
    let cases: &[(&str, bool)] = &[
        ("zedc build a.zed -o a.out --json", true),
        ("zedc check a.zed --json", true),
        ("zedc check a.zed --format json", true),
        ("zedc test a.zed --json", true),
        ("zedc skills --json", true),
        ("zedc view a.zed --json", true),
        ("zedc query a.zed --json", true),
        ("zedc edit a.zed --expect-hash 00 --json", true),
        ("zedc dev a.zed --json", true),
        ("zedc mem a.zed --json", true),
        ("zedc size a.zed --json", true),
        ("zedc targets --json", true),
        ("zedc explain E_PARSE --json", true),
        ("zedc inspect a.zed --json", true),
        ("zedc doc a.zed --json", true),
        ("zedc diff a.zed b.zed --json", true),
        ("zedc merge-driver a.zed b.zed c.zed --json", true),
        ("zedc proof check a.zed --json", true),
        ("zedc abi dump a.zed", true),
        ("zedc abi dump a.zed --header", false),
        ("zedc abi bindings a.zed --lang c", false),
        ("zedc cover a.zed --json", true),
        ("zedc ports a.zed --json", true),
        ("zedc info --json", true),
        ("zedc live-debug a.zed --json", true),
        ("zedc skill --json", true),
        ("zedc spec a.zed --json", true),
        ("zedc context a.zed --json", true),
        ("zedc check-exe a.out a.zed --json", true),
        ("zedc mcp", false),
        ("zedc lsp", false),
        ("zedc kernel", false),
        ("zedc replay a.zed a.log --json", true),
        ("zedc run a.zed", false),
        ("zedc pin a.zed", false),
        ("zedc fmt a.zed", false),
    ];
    for (cmdline, expected) in cases {
        let cli = Cli::try_parse_from(cmdline.split_whitespace())
            .map_err(|e| format!("parse `{cmdline}`: {e}"))?;
        assert_eq!(command_wants_json(&cli.command), *expected, "{cmdline}");
    }
    let rw_cli = Cli::try_parse_from(["zedc", "rewrite", "$A => $A", "a.zed", "--json"])
        .map_err(|e| e.to_string())?;
    assert!(command_wants_json(&rw_cli.command));

    // execute_target guard branches
    let target_err_cases: &[(&[&str], &str)] = &[
        (
            &["zedc", "--standalone", "build", "a.zed", "-o", "a.out"],
            "require --target wasm",
        ),
        (
            &["zedc", "--wasi", "build", "a.zed", "-o", "a.out"],
            "require --target wasm",
        ),
        (
            &["zedc", "--target", "cpu", "info"],
            "--target requires build or run",
        ),
        (
            &["zedc", "--target", "bogus-target", "run", "missing.zed"],
            "bogus-target",
        ),
    ];
    for (argv, needle) in target_err_cases {
        let cli = Cli::try_parse_from(*argv).map_err(|e| format!("parse {argv:?}: {e}"))?;
        let msg = execute_target(cli)
            .err()
            .map(|e| format!("{e:#}"))
            .unwrap_or_default();
        assert!(
            msg.to_ascii_lowercase()
                .contains(&needle.to_ascii_lowercase()),
            "argv {argv:?}: expected `{needle}`, got `{msg}`"
        );
    }

    // execute_target dispatch branches across cpu/wasm/gpu/release-triple/non-build
    let target_dispatch_err: &[&[&str]] = &[
        &[
            "zedc",
            "--target",
            "gpu",
            "build",
            "no_such_file.zed",
            "-o",
            "out.bin",
        ],
        &["zedc", "--target", "gpu", "run", "no_such_file.zed"],
        &[
            "zedc",
            "--target",
            "x86_64-unknown-linux-gnu",
            "--debug-nan-origin",
            "run",
            "no_such_file.zed",
        ],
        &[
            "zedc",
            "--target",
            "x86_64-unknown-linux-gnu",
            "build",
            "no_such_file.zed",
            "-o",
            "out.bin",
            "--c-library",
        ],
        &["zedc", "--target", "wasm", "run", "no_such_file.zed"],
        &[
            "zedc",
            "--target",
            "wasm",
            "build",
            "no_such_file.zed",
            "-o",
            "out.wasm",
        ],
        &["zedc", "--target", "cpu", "run", "no_such_file.zed"],
        &["zedc", "build", "no_such_file.zed", "-o", "out.bin"],
    ];
    for argv in target_dispatch_err {
        let cli = Cli::try_parse_from(*argv).map_err(|e| format!("parse {argv:?}: {e}"))?;
        assert!(execute_target(cli).is_err(), "expected error for {argv:?}");
    }
    let info_cli = Cli::try_parse_from(["zedc", "info"]).map_err(|e| e.to_string())?;
    assert!(execute_target(info_cli).is_ok());

    // execute_build_command dispatch branches on missing input file / fast-fail flag conflict
    let build_cases: &[&[&str]] = &[
        &[
            "zedc",
            "build",
            "no_such_file.zed",
            "-o",
            "out.bin",
            "--opt",
            "off",
        ],
        &[
            "zedc",
            "build",
            "no_such_file.zed",
            "-o",
            "out.bin",
            "--debug",
        ],
        &[
            "zedc",
            "build",
            "no_such_file.zed",
            "-o",
            "out.wasm",
            "--target",
            "wasm",
        ],
        &[
            "zedc",
            "build",
            "no_such_file.zed",
            "-o",
            "out.bin",
            "--target",
            "gpu",
        ],
        &[
            "zedc",
            "build",
            "no_such_file.zed",
            "-o",
            "out.bin",
            "--target",
            "x86_64-unknown-linux-gnu",
            "--c-library",
        ],
    ];
    for argv in build_cases {
        let cli = Cli::try_parse_from(*argv).map_err(|e| format!("parse {argv:?}: {e}"))?;
        if let crate::Command::Build(b) = cli.command {
            assert!(execute_build_command(b).is_err());
        }
    }

    // write_bytes error paths + cmd_replay happy path with valid empty ReplayLog
    let dir = temp_dir("replay_ok")?;
    let src_path = dir.join("ok.zed");
    write_bytes(&src_path, b"main() -> int = 7;\n")?;
    assert!(write_bytes(&src_path.join("child"), b"x").is_err());
    assert!(write_bytes(&dir, b"x").is_err());
    let log_path = dir.join("ok.log");
    let log_bytes = zed_driver::ReplayLog::new().encode();
    write_bytes(&log_path, &log_bytes)?;
    let out = cmd_replay(&src_path, &log_path, 64, SyntaxMode::DotAssign)?;
    assert!(out.contains("replayed "));
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
