//! Additional security & coverage regression tests for `zedc`.

#![forbid(unsafe_code)]

use std::fs;
use std::io::Cursor;

use crate::lsp_workspace::{load_doc_on_demand, load_scoped_imports_for_doc, path_to_file_uri};
use crate::repl::{ReplArgs, run_io};

#[test]
fn commands_remaining_arms_lsp_queue_cap_and_repl_bench_edges() {
    use std::os::unix::fs::PermissionsExt as _;

    use crate::Cli;
    use crate::commands::{
        CliOutputMode, command_wants_json, execute_build_command, execute_target,
    };
    use clap::Parser;

    assert_eq!(
        zed_driver::AotOutputMode::from(CliOutputMode::ExitCode),
        zed_driver::AotOutputMode::ExitCode
    );

    let json_cmds: &[&[&str]] = &[
        &["zedc", "inspect", "a.zed", "--json"],
        &["zedc", "rewrite", "a.zed", "--json"],
        &["zedc", "skill", "--json"],
        &["zedc", "spec", "a.zed", "--json"],
        &["zedc", "check-exe", "a.out", "a.zed", "--json"],
    ];
    for argv in json_cmds {
        let cli = Cli::try_parse_from(*argv).unwrap();
        assert!(command_wants_json(&cli.command));
    }

    for argv in [
        &["zedc", "--target", "gpu", "build", "missing_gpu.zed"][..],
        &["zedc", "--target", "wasm32-wasi", "run", "missing_wasi.zed"][..],
        &[
            "zedc",
            "--target",
            "wasm32-wasi",
            "build",
            "missing_wasi.zed",
        ][..],
    ] {
        let cli = Cli::try_parse_from(argv).unwrap();
        assert!(execute_target(cli).is_err());
    }
    let cli_b = Cli::try_parse_from(["zedc", "build", "--target", "wasm32-wasi", "m.zed"]).unwrap();
    if let crate::Command::Build(b) = cli_b.command {
        assert!(execute_build_command(b).is_err());
    }

    // lsp_workspace: unreadable file skip during scoped import & on-demand load.
    let tmp = std::env::temp_dir().join(format!("sec_v2_qcap_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let sub = tmp.join("sub");
    fs::create_dir_all(&sub).unwrap();
    fs::write(tmp.join("a.zed"), "import unreadable;\na() = 1;\n").unwrap();
    let unreadable = tmp.join("unreadable.zed");
    fs::write(&unreadable, "u() = 3;\n").unwrap();
    fs::set_permissions(&unreadable, fs::Permissions::from_mode(0o000)).unwrap();
    let mut docs = zed_hash::FastHashMap::default();
    let _ = load_scoped_imports_for_doc(
        &path_to_file_uri(&tmp.join("a.zed")),
        "import unreadable;\na() = 1;\n",
        std::slice::from_ref(&tmp),
        &mut docs,
    );
    assert!(
        load_doc_on_demand(
            &path_to_file_uri(&unreadable),
            std::slice::from_ref(&tmp),
            &mut docs
        )
        .is_none()
    );
    fs::set_permissions(&unreadable, fs::Permissions::from_mode(0o600)).unwrap();
    let _ = fs::remove_dir_all(&tmp);

    // repl/session: bench_repl_session + :vars/:defs/:stats/:mode/:reset commands.
    let mut bench = crate::repl::bench_repl_session().unwrap();
    assert_eq!(bench().unwrap(), "11");
    let args = ReplArgs::scripted(false, false, 256);
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let mut input = Cursor::new(b":vars\n:defs\n:stats\n:mode auto\n:reset\n:q\n".as_slice());
    let _ = run_io(&args, false, &mut input, &mut out, &mut err);
}

#[test]
fn repl_session_error_and_reserved_ident_edges() {
    let tmp = std::env::temp_dir().join(format!("sec_repl_err_{}", std::process::id()));
    let _ = fs::create_dir_all(&tmp);
    let bad_init = tmp.join("bad_init.zed");
    fs::write(&bad_init, "bad_v = no_such_ident + 1;\n").unwrap();

    let load_bad_init = format!(":load {}\n", bad_init.display());
    let cases: [&str; 5] = [
        ":unknown_cmd\n",
        ":load /nonexistent/zed_repl_missing.zed\n",
        "__zed_repl_value = 1;\n",
        "bad_x = 1 + \"oops\";\n",
        &load_bad_init,
    ];
    let args = ReplArgs::scripted(false, false, 256);
    for src in cases {
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let mut input = Cursor::new(src.as_bytes());
        run_io(&args, false, &mut input, &mut out, &mut err).unwrap();
        assert!(String::from_utf8(out).unwrap().contains("error:"));
    }
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn protocol_commands_mcp_missing_args_and_default_explain_edges() {
    let lines = concat!(
        r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"dev","arguments":{}}}"#,
        "
",
        r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"ports","arguments":{}}}"#,
        "
",
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"cover","arguments":{}}}"#,
        "
",
        r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"explain","arguments":{}}}"#,
        "
",
        r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"explain","arguments":{"rule_id":"NO_SUCH_RULE_XYZ"}}}"#,
        "
",
    );
    let mut input = Cursor::new(lines.as_bytes());
    let mut out = Vec::new();
    crate::protocol_commands::serve_mcp_io(&mut input, &mut out, false).unwrap();
    let text = String::from_utf8(out).unwrap();
    assert!(text.contains("missing `file` argument"), "{text}");
    assert!(text.contains(r#""id":4,"result""#), "{text}");
    assert!(
        text.contains(r#""id":5,"result""#) && text.contains(r#""isError":true"#),
        "{text}"
    );
}

#[test]
fn lsp_framing_io_error_and_workspace_flush_dirty_sibling_edges() {
    use std::io::{self, BufRead, Read};

    struct FailingReader;
    impl Read for FailingReader {
        fn read(&mut self, _buf: &mut [u8]) -> io::Result<usize> {
            Err(io::Error::other("injected read failure"))
        }
    }
    impl BufRead for FailingReader {
        fn fill_buf(&mut self) -> io::Result<&[u8]> {
            Err(io::Error::other("injected bufread failure"))
        }
        fn consume(&mut self, _amt: usize) {}
    }

    let mut raw = Vec::new();
    let mut fr = FailingReader;
    assert!(crate::lsp_framing::read_bounded_line(&mut fr, &mut raw, 64).is_err());
    assert!(crate::lsp_framing::read_lsp_frame(&mut fr).is_err());
    let mut trunc = Cursor::new(b"Content-Length: 10\r\n\r\nhi".as_slice());
    assert!(crate::lsp_framing::read_lsp_frame(&mut trunc).is_err());

    // path_to_file_uri escaping for '#' and '%'
    let encoded = crate::lsp_workspace::path_to_file_uri(std::path::Path::new("/tmp/a#b%c.zed"));
    assert!(
        encoded.contains("%23") && encoded.contains("%25"),
        "{encoded}"
    );

    // flush_dirty_docs_into_session with dirty sibling containing `import `
    let tmp = std::env::temp_dir().join(format!("sec_flush_dirty_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    let main_p = tmp.join("main.zed");
    let sib_p = tmp.join("sib.zed");
    let helper_p = tmp.join("helper.zed");
    fs::write(
        &helper_p,
        "pub h() -> int = 7;
",
    )
    .unwrap();
    fs::write(
        &sib_p,
        "import helper;
pub s() -> int = helper.h();
",
    )
    .unwrap();
    fs::write(
        &main_p,
        "import sib;
main() -> int = sib.s();
",
    )
    .unwrap();
    let main_uri = crate::lsp_workspace::path_to_file_uri(&main_p);
    let sib_uri = crate::lsp_workspace::path_to_file_uri(&sib_p);
    let mut docs = zed_hash::FastHashMap::default();
    docs.insert(
        main_uri.clone(),
        "import sib;
main() -> int = sib.s();
"
        .to_owned(),
    );
    docs.insert(
        sib_uri.clone(),
        "import helper;
pub s() -> int = helper.h();
"
        .to_owned(),
    );
    let mut dirty = zed_hash::FastHashSet::default();
    dirty.insert(sib_uri);
    let mut doc_imports = zed_hash::FastHashMap::default();
    let mut session = zed_driver::LspWorkspaceSession::new(zed_driver::LspSessionConfig::default());
    let mut doc_import_specs = zed_hash::FastHashMap::default();
    crate::lsp_workspace::flush_dirty_docs_into_session(
        Some(&main_uri),
        &mut dirty,
        std::slice::from_ref(&tmp),
        &mut docs,
        &mut doc_imports,
        &mut doc_import_specs,
        &mut session,
    );
    assert!(dirty.is_empty());
    let _ = fs::remove_dir_all(&tmp);
}
