//! In-process unit coverage tests for `R9-04c` `A9` + `C1` + `C2` (`info`,
//! `test` flags, `abi`, `proof`, `cover`, `ports`, `doc`, `diff`, `merge-driver`,
//! `mcp`, `kernel`, and `run`/`build` flags).

#![forbid(unsafe_code)]

use std::fs;
use std::io::Cursor;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use clap::Parser;

use crate::abi_and_proof::{AbiAction, AbiArgs, ProofAction, ProofArgs};
use crate::cover_and_ports::{CoverArgs, PortsArgs};
use crate::diff_commands::DiffArgs;
use crate::doc_commands::DocArgs;
use crate::info_and_test::{InfoArgs, TestArgs, host_target_triple};
use crate::merge_driver::MergeDriverArgs;
use crate::protocol_commands::{
    KernelArgs, McpArgs, extract_json_str, serve_kernel_io, serve_mcp_io,
};
use crate::{
    BuildCliArgs, Cli, CliOptLevel, CliOutputMode, Command, ToolingCommand, command_wants_json,
    execute,
};

fn execute_tool(t: ToolingCommand) -> anyhow::Result<String> {
    execute(Command::Tooling(t))
}

static A9_SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let seq = A9_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zedc-a9-unit-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

#[test]
fn info_c_library_run_and_build_flags_cover_all_paths() {
    let dir = tmp_dir("info_flags");
    let src = dir.join("app.zed");
    fs::write(
        &src,
        "add(a: int, b: int) -> int = a + b;\nmain() -> int = add(20, 22);\n",
    )
    .unwrap();
    let ws_dir = dir.join("pkg");
    fs::create_dir_all(&ws_dir).unwrap();
    fs::write(
        ws_dir.join("zed.manifest"),
        "package = \"demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    // C1: zedc info plain + json, with workspace & without workspace
    assert!(!host_target_triple().is_empty());
    let plain_no_ws = execute_tool(ToolingCommand::Info(InfoArgs {
        path: Some(dir.clone()),
        json: false,
    }))
    .unwrap();
    assert!(plain_no_ws.contains("prelude_blake3:") && plain_no_ws.contains("target:"));
    let json_ws = execute_tool(ToolingCommand::Info(InfoArgs {
        path: Some(ws_dir.clone()),
        json: true,
    }))
    .unwrap();
    assert!(
        json_ws.contains("\"schema\":\"zedc.info.v1\"")
            && json_ws.contains("\"manifest_present\":true")
    );
    let json_no_ws = execute_tool(ToolingCommand::Info(InfoArgs {
        path: Some(dir.clone()),
        json: true,
    }))
    .unwrap();
    assert!(json_no_ws.contains("\"manifest_present\":false"));
    let default_info = execute_tool(ToolingCommand::Info(InfoArgs {
        path: None,
        json: false,
    }))
    .unwrap();
    assert!(default_info.starts_with("zedc "));

    // A9 run flags: --interp, --diff-interp (0-arg & 1-arg MainArgs), --debug-nan-origin
    let interp_out = execute(Command::Run {
        file: src.clone(),
        stack_limit: 64,
        replay_record: None,
        port: Default::default(),
        opt: CliOptLevel::Fast,
        no_proof_opts: false,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        dot_assign: false,
        interp: true,
        diff_interp: false,
        debug_nan_origin: true,
        args: Vec::new(),
        target_spec: crate::TargetSpecArgs::default(),
    })
    .unwrap();
    assert_eq!(interp_out, "42");

    let diff_out = execute(Command::Run {
        file: src.clone(),
        stack_limit: 64,
        replay_record: None,
        port: Default::default(),
        opt: CliOptLevel::Fast,
        no_proof_opts: false,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        dot_assign: false,
        interp: false,
        diff_interp: true,
        debug_nan_origin: true,
        args: Vec::new(),
        target_spec: crate::TargetSpecArgs::default(),
    })
    .unwrap();
    assert!(diff_out.contains("diff-interp OK") && diff_out.contains("int:42"));

    let cli_src = dir.join("cli_main.zed");
    fs::write(
        &cli_src,
        "main(m: MainArgs) {\n    v = m.args[1] else #outOfBounds -> \"d\";\n    m.stdout <- v;\n}\n",
    )
    .unwrap();
    let diff_cli = execute(Command::Run {
        file: cli_src,
        stack_limit: 64,
        replay_record: None,
        port: Default::default(),
        opt: CliOptLevel::Fast,
        no_proof_opts: false,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        dot_assign: true,
        interp: false,
        diff_interp: true,
        debug_nan_origin: false,
        args: vec!["hi".to_owned()],
        target_spec: crate::TargetSpecArgs::default(),
    })
    .unwrap();
    assert!(diff_cli.contains("4-way parity verified"));

    let nan_src = dir.join("nan.zed");
    fs::write(&nan_src, "main() -> f64 = 0.0 / 0.0;\n").unwrap();
    let nan_out = execute(Command::Run {
        file: nan_src,
        stack_limit: 64,
        replay_record: None,
        port: Default::default(),
        opt: CliOptLevel::Fast,
        no_proof_opts: false,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        dot_assign: false,
        interp: false,
        diff_interp: false,
        debug_nan_origin: true,
        args: Vec::new(),
        target_spec: crate::TargetSpecArgs::default(),
    })
    .unwrap();
    assert!(nan_out.contains("NaN"));

    // C2 + A9 build flags: --c-library, conflict with --target, --debug, --debug-info, conflict with --no-dwarf, --strict
    let clib_err = execute(Command::Build(BuildCliArgs {
        file: src.clone(),
        output: dir.join("libout"),
        strip: false,
        no_dwarf: false,
        opt: CliOptLevel::Speed,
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
        c_library: true,
        debug: false,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    }))
    .unwrap_err();
    assert!(clib_err.to_string().contains("c-library"));

    assert!(
        execute(Command::Build(BuildCliArgs {
            file: src.clone(),
            output: dir.join("conflict"),
            strip: false,
            no_dwarf: false,
            opt: CliOptLevel::Speed,
            stack_limit: 64,
            output_mode: CliOutputMode::Print,
            target: Some("cpu".to_owned()),
            backend: None,
            json: false,
            verify_pins: false,
            remarks: None,
            deny_warnings: false,
            cpu_tiers: None,
            dot_assign: false,
            c_library: true,
            debug: false,
            debug_info: false,
            strict: false,
            target_spec: crate::TargetSpecArgs::default(),
        }))
        .is_err()
    );
    assert!(
        execute(Command::Build(BuildCliArgs {
            file: src.clone(),
            output: dir.join("conflict_dbg"),
            strip: false,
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
            cpu_tiers: None,
            dot_assign: false,
            c_library: false,
            debug: false,
            debug_info: true,
            strict: false,
            target_spec: crate::TargetSpecArgs::default(),
        }))
        .is_err()
    );

    let dbg_built = execute(Command::Build(BuildCliArgs {
        file: src.clone(),
        output: dir.join("dbg_bin"),
        strip: true,
        no_dwarf: false,
        opt: CliOptLevel::Speed,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        target: None,
        backend: None,
        json: false,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: None,
        dot_assign: false,
        c_library: false,
        debug: true,
        debug_info: true,
        strict: true,
        target_spec: crate::TargetSpecArgs::default(),
    }))
    .unwrap();
    assert!(dbg_built.contains("stripped=false"));

    let warn_src = dir.join("warn.zed");
    fs::write(&warn_src, "main() -> int = (1 + 2) else #divByZero -> 0;\n").unwrap();
    assert!(
        execute(Command::Build(BuildCliArgs {
            file: warn_src,
            output: dir.join("strict_fail"),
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
            cpu_tiers: None,
            dot_assign: false,
            c_library: false,
            debug: false,
            debug_info: false,
            strict: true,
            target_spec: crate::TargetSpecArgs::default(),
        }))
        .is_err()
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_flags_abi_proof_cover_and_ports_cover_all_paths() {
    let dir = tmp_dir("abi_proof_cover");
    let src = dir.join("math_lib.zed");
    fs::write(
        &src,
        "struct Pt { x: f64, y: f64 }\n\
clamp_pos(x: int) -> int = if x < 0 { 0 } else { x } test { -1 -> 0, 5 -> 5 }\n\
sum_two(a: i32, b: i32 = 1) -> i64 = a + b;\n\
greet(s: Utf8String) -> bool = true;\n\
helper_atom(k: int) -> int | #bad = if k == 0 { #bad } else { k };\n\
checked_call(k: int) -> int = helper_atom(k) else #bad -> 99 test { 0 -> 99, 1 -> 1 }\n\
main() -> int = checked_call(1) + clamp_pos(3);\n",
    )
    .unwrap();

    // zedc test --only, --skip, --json, --mutate
    let only_ok = execute(Command::Test(TestArgs {
        file: src.clone(),
        stack_limit: 64,
        only: Some("clamp_pos".to_owned()),
        skip: Some("[1]".to_owned()),
        replay_only: false,
        mutate: false,
        json: true,
        dot_assign: false,
    }))
    .unwrap();
    assert!(only_ok.contains("\"passed\":1"));

    let mut_plain = execute(Command::Test(TestArgs {
        file: src.clone(),
        stack_limit: 64,
        only: None,
        skip: None,
        replay_only: false,
        mutate: true,
        json: false,
        dot_assign: false,
    }))
    .unwrap();
    assert!(mut_plain.contains("mutation summary:"));
    let mut_json = execute(Command::Test(TestArgs {
        file: src.clone(),
        stack_limit: 64,
        only: None,
        skip: None,
        replay_only: false,
        mutate: true,
        json: true,
        dot_assign: false,
    }))
    .unwrap();
    assert!(mut_json.contains("\"schema\":\"zedc.mutate.v1\""));

    let fail_test = dir.join("fail_t.zed");
    fs::write(&fail_test, "f(x: int) -> int = x test { 1 -> 2 }\n").unwrap();
    assert!(
        execute(Command::Test(TestArgs {
            file: fail_test.clone(),
            stack_limit: 64,
            only: None,
            skip: None,
            replay_only: false,
            mutate: true,
            json: true,
            dot_assign: false,
        }))
        .is_err()
    );

    // zedc proof update / check / inspect + zedc test --replay-only + tamper rejection
    let p_upd = execute_tool(ToolingCommand::Proof(ProofArgs {
        action: ProofAction::Update {
            file: src.clone(),
            proof_file: None,
            json: false,
            dot_assign: false,
        },
    }))
    .unwrap();
    assert!(p_upd.contains("updated "));
    let p_upd_json = execute_tool(ToolingCommand::Proof(ProofArgs {
        action: ProofAction::Update {
            file: src.clone(),
            proof_file: None,
            json: true,
            dot_assign: false,
        },
    }))
    .unwrap();
    assert!(p_upd_json.contains("\"schema\":\"zed.proof.v2\""));
    let p_chk = execute_tool(ToolingCommand::Proof(ProofArgs {
        action: ProofAction::Check {
            file: src.clone(),
            proof_file: None,
            json: false,
            dot_assign: false,
            replay_only: false,
        },
    }))
    .unwrap();
    assert!(p_chk.contains("proof check OK"));
    let p_replay = execute(Command::Test(TestArgs {
        file: src.clone(),
        stack_limit: 64,
        only: None,
        skip: None,
        replay_only: true,
        mutate: false,
        json: true,
        dot_assign: false,
    }))
    .unwrap();
    assert!(p_replay.contains("\"action\":\"check\""));
    let p_insp = execute_tool(ToolingCommand::Proof(ProofArgs {
        action: ProofAction::Inspect {
            file: src.clone(),
            proof_file: None,
            json: false,
            dot_assign: false,
        },
    }))
    .unwrap();
    assert!(p_insp.contains("proof inspect:"));
    let p_insp_j = execute_tool(ToolingCommand::Proof(ProofArgs {
        action: ProofAction::Inspect {
            file: src.clone(),
            proof_file: None,
            json: true,
            dot_assign: false,
        },
    }))
    .unwrap();
    assert!(p_insp_j.contains("\"proof_file_present\":true"));

    // Tamper zed.proof -> check rejects fail-closed!
    fs::write(dir.join("zed.proof"), "{\"zir_blake3\":\"deadbeef\"}").unwrap();
    assert!(
        execute_tool(ToolingCommand::Proof(ProofArgs {
            action: ProofAction::Check {
                file: src.clone(),
                proof_file: None,
                json: false,
                dot_assign: false,
                replay_only: true,
            },
        }))
        .is_err()
    );

    // zedc abi dump (--json and --header)
    let abi_src = dir.join("math_lib_c.zed");
    fs::write(
        &abi_src,
        "struct Pt { x: f64, y: f64 }\n\
@export(\"c\")\nclamp_pos(x: i64) -> i64 = if x < 0 { 0 } else { x };\n\
@export(\"c\")\nsum_two(a: i32, b: i32 = 1) -> i64 = a + b;\n\
main() -> int = 0;\n",
    )
    .unwrap();
    let abi_json = execute_tool(ToolingCommand::Abi(AbiArgs {
        action: AbiAction::Dump {
            file: abi_src.clone(),
            prefix: Some("math_lib".to_owned()),
            header: false,
            json: true,
            dot_assign: false,
            target_abi: None,
            std: None,
        },
    }))
    .unwrap();
    assert!(abi_json.contains("\"abi_hash\"") && abi_json.contains("math_lib_clamp_pos"));
    let abi_hdr = execute_tool(ToolingCommand::Abi(AbiArgs {
        action: AbiAction::Dump {
            file: abi_src.clone(),
            prefix: Some("9bad".to_owned()),
            header: true,
            json: false,
            dot_assign: false,
            target_abi: None,
            std: None,
        },
    }));
    assert!(abi_hdr.is_err());
    let abi_hdr_ok = execute_tool(ToolingCommand::Abi(AbiArgs {
        action: AbiAction::Dump {
            file: abi_src,
            prefix: Some("demo".to_owned()),
            header: true,
            json: false,
            dot_assign: false,
            target_abi: Some("sysv-amd64".to_owned()),
            std: Some("cpp11".to_owned()),
        },
    }))
    .unwrap();
    assert!(abi_hdr_ok.contains("#define DEMO_VERSION"));

    // zedc cover (plain + json) and zedc ports (pure + active port call)
    let cov_plain = execute_tool(ToolingCommand::Cover(CoverArgs {
        file: src.clone(),
        json: false,
        dot_assign: false,
    }))
    .unwrap();
    assert!(cov_plain.contains("cover ") && cov_plain.contains("failure-exit"));
    let cov_json = execute_tool(ToolingCommand::Cover(CoverArgs {
        file: src.clone(),
        json: true,
        dot_assign: false,
    }))
    .unwrap();
    assert!(cov_json.contains("\"schema\":\"zedc.cover.v1\""));

    let ports_pure = execute_tool(ToolingCommand::Ports(PortsArgs {
        file: src.clone(),
        json: false,
        dot_assign: false,
    }))
    .unwrap();
    assert!(ports_pure.contains("0 external ports reachable"));

    let port_file = dir.join("io_app.zed");
    fs::write(
        &port_file,
        "emit_line(m: MainArgs) {\n    m.stdout <- \"ok\\n\";\n}\nmain(m: MainArgs) {\n    emit_line(m);\n}\n",
    )
    .unwrap();
    let ports_io = execute_tool(ToolingCommand::Ports(PortsArgs {
        file: port_file.clone(),
        json: false,
        dot_assign: true,
    }))
    .unwrap();
    assert!(ports_io.contains("port=stdout") && ports_io.contains("main -> emit_line"));
    let ports_io_json = execute_tool(ToolingCommand::Ports(PortsArgs {
        file: port_file,
        json: true,
        dot_assign: true,
    }))
    .unwrap();
    assert!(
        ports_io_json.contains("\"host_path_leaks\":0") && ports_io_json.contains("\"stdout\"")
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn doc_diff_merge_driver_mcp_kernel_and_json_flags_cover_all_paths() {
    let dir = tmp_dir("doc_diff_merge");
    let doc_src = dir.join("documented.zed");
    fs::write(
        &doc_src,
        "/// Adds one. See {@link add_one} and {@eval 2 + 3}.\n\
/// ```zed\n\
/// main() -> int = 1 + 2;\n\
/// ```\n\
/// ```zed\n\
/// main() -> bool = 1; ✗ E_TYPE_MISMATCH\n\
/// ```\n\
/// ```zed,pseudo\n\
/// not valid zed\n\
/// ```\n\
add_one(x: int) -> int = x + 1;\n\
@docHidden\n\
secret_helper(x: int) -> int = x;\n\
local priv_fn(x: int) -> int = x;\n\
struct Boxed { v: int }\n\
type Num = int;\n",
    )
    .unwrap();

    let doc_ok = execute_tool(ToolingCommand::Doc(DocArgs {
        file: doc_src.clone(),
        out: None,
        test: true,
        json: false,
        markdown: false,
        document_private: false,
        strict_links: false,
        dot_assign: false,
    }))
    .unwrap();
    assert!(
        doc_ok.contains("add_one")
            && !doc_ok.contains("secret_helper")
            && doc_ok.contains("fences_ok=2")
    );
    let doc_json = execute_tool(ToolingCommand::Doc(DocArgs {
        file: doc_src.clone(),
        out: None,
        test: false,
        json: true,
        markdown: false,
        document_private: false,
        strict_links: false,
        dot_assign: false,
    }))
    .unwrap();
    assert!(doc_json.contains("\"schema\":\"zedc.doc.v1\""));

    let bad_doc = dir.join("bad_doc.zed");
    fs::write(
        &bad_doc,
        "/// Broken {@link nonexistent}\nf() -> int = 1;\n",
    )
    .unwrap();
    assert!(
        execute_tool(ToolingCommand::Doc(DocArgs {
            file: bad_doc,
            out: None,
            test: true,
            json: false,
            markdown: false,
            document_private: false,
            strict_links: false,
            dot_assign: false,
        }))
        .is_err()
    );

    // zedc diff (no-change formatting diff, semantic changes, --impact, old..new, --json)
    let v1 = dir.join("v1.zed");
    let v1_reformatted = dir.join("v1_fmt.zed");
    let v2 = dir.join("v2.zed");
    fs::write(
        &v1,
        "struct S { a: int }\ntype T = int;\nkeep(x: int) -> int = x + 1;\nchange_sig(x: int) -> int = x;\ndrop_me() -> int = 0;\n",
    )
    .unwrap();
    fs::write(
        &v1_reformatted,
        "// comment ignored and parameter alpha-renamed\nstruct S { a: int }\ntype T = int;\nkeep(alpha_param: int) -> int = alpha_param + 1;\nchange_sig(y: int) -> int = y;\ndrop_me() -> int = 0;\n",
    )
    .unwrap();
    fs::write(
        &v2,
        "struct S { a: int }\ntype T = int;\nkeep(x: int) -> int = x + 2;\nchange_sig(x: f64) -> f64 = x;\nadded_fn() -> int = 7;\n",
    )
    .unwrap();
    let no_diff = execute_tool(ToolingCommand::Diff(DiffArgs {
        old: format!("{}..{}", v1.display(), v1_reformatted.display()),
        new: None,
        impact: false,
        json: false,
        dot_assign: false,
    }))
    .unwrap();
    assert!(no_diff.contains("0 semantic changes"));
    let sem_diff = execute_tool(ToolingCommand::Diff(DiffArgs {
        old: v1.display().to_string(),
        new: Some(v2.clone()),
        impact: true,
        json: false,
        dot_assign: false,
    }))
    .unwrap();
    assert!(
        sem_diff.contains("signature-changed")
            && sem_diff.contains("removed")
            && sem_diff.contains("added")
            && sem_diff.contains("body-changed")
    );
    let sem_diff_json = execute_tool(ToolingCommand::Diff(DiffArgs {
        old: v1.display().to_string(),
        new: Some(v2.clone()),
        impact: true,
        json: true,
        dot_assign: false,
    }))
    .unwrap();
    assert!(sem_diff_json.contains("\"schema\":\"zedc.diff.v1\""));
    assert!(
        execute_tool(ToolingCommand::Diff(DiffArgs {
            old: "no_dots_no_new".to_owned(),
            new: None,
            impact: false,
            json: false,
            dot_assign: false,
        }))
        .is_err()
    );

    // zedc merge-driver (clean 3-way structural merge + conflicting edit)
    let m_base = dir.join("m_base.zed");
    let m_ours = dir.join("m_ours.zed");
    let m_theirs = dir.join("m_theirs.zed");
    let m_out = dir.join("m_out.zed");
    fs::write(
        &m_base,
        "a() -> int = 1;\nb() -> int = 2;\nc() -> int = 3;\n",
    )
    .unwrap();
    fs::write(
        &m_ours,
        "a() -> int = 10;\nb() -> int = 2;\nours_new() -> int = 4;\n",
    )
    .unwrap();
    fs::write(
        &m_theirs,
        "a() -> int = 1;\nb() -> int = 20;\nc() -> int = 3;\ntheirs_new() -> int = 5;\n",
    )
    .unwrap();
    let m_ok = execute_tool(ToolingCommand::MergeDriver(MergeDriverArgs {
        base: m_base.clone(),
        ours: m_ours.clone(),
        theirs: m_theirs.clone(),
        output: Some(m_out.clone()),
        json: false,
        dot_assign: false,
    }))
    .unwrap();
    assert!(m_ok.contains("0 conflicts"));
    let merged = fs::read_to_string(&m_out).unwrap();
    assert!(
        merged.contains("10")
            && merged.contains("20")
            && merged.contains("ours_new")
            && merged.contains("theirs_new")
            && !merged.contains("c()")
    );

    let m_conf = dir.join("m_conf.zed");
    fs::write(
        &m_conf,
        "a() -> int = 99;\nb() -> int = 2;\nc() -> int = 3;\n",
    )
    .unwrap();
    assert!(
        execute_tool(ToolingCommand::MergeDriver(MergeDriverArgs {
            base: m_base,
            ours: m_ours,
            theirs: m_conf,
            output: Some(dir.join("m_conf_out.zed")),
            json: true,
            dot_assign: false,
        }))
        .is_err()
    );

    // MCP stdio framing (`initialize`, `tools/list`, `tools/call`, errors, blank lines)
    let mcp_in = format!(
        "\n{{\"jsonrpc\":\"2.0\",\"id\":\"1\",\"method\":\"initialize\"}}\n\
         {{\"jsonrpc\":\"2.0\",\"id\":\"2\",\"method\":\"tools/list\"}}\n\
         {{\"jsonrpc\":\"2.0\",\"id\":\"3\",\"method\":\"tools/call\",\"params\":{{\"name\":\"explain\",\"rule_id\":\"E_TYPE_MISMATCH\"}}}}\n\
         {{\"jsonrpc\":\"2.0\",\"id\":\"4\",\"method\":\"tools/call\",\"params\":{{\"name\":\"skills\"}}}}\n\
         {{\"jsonrpc\":\"2.0\",\"id\":\"5\",\"method\":\"tools/call\",\"params\":{{\"name\":\"dev\",\"file\":\"{}\"}}}}\n\
         {{\"jsonrpc\":\"2.0\",\"id\":\"6\",\"method\":\"tools/call\",\"params\":{{\"name\":\"ports\",\"file\":\"{}\"}}}}\n\
         {{\"jsonrpc\":\"2.0\",\"id\":\"7\",\"method\":\"tools/call\",\"params\":{{\"name\":\"cover\",\"file\":\"{}\"}}}}\n\
         {{\"jsonrpc\":\"2.0\",\"id\":\"8\",\"method\":\"tools/call\",\"params\":{{\"name\":\"bogus\"}}}}\n\
         {{\"jsonrpc\":\"2.0\",\"id\":\"9\",\"method\":\"unknown\"}}\n",
        v1.display(),
        v1.display(),
        v1.display()
    );
    let mut mcp_out = Vec::new();
    let mcp_n = serve_mcp_io(&mut Cursor::new(mcp_in.as_bytes()), &mut mcp_out, false).unwrap();
    assert_eq!(mcp_n, 9);
    let mcp_text = String::from_utf8(mcp_out).unwrap();
    assert!(
        mcp_text.contains("zedc-mcp")
            && mcp_text.contains("E_TYPE_MISMATCH")
            && mcp_text.contains("method not found")
    );

    // Kernel JSON-framed loop (`kernel_info`, `execute`, `inspect`, `shutdown`, unknown, escapes)
    let k_in = "\n{\"msg_type\":\"kernel_info_request\"}\n\
                {\"msg_type\":\"execute_request\",\"code\":\"20 + 22\"}\n\
                {\"msg_type\":\"execute_request\",\"code\":\"main() -> int = 7;\"}\n\
                {\"msg_type\":\"execute_request\",\"code\":\"1 + \\\"bad\\\"\"}\n\
                {\"msg_type\":\"inspect_request\",\"code\":\"f(x: int) -> int = x;\"}\n\
                {\"msg_type\":\"unknown_req\"}\n\
                {\"msg_type\":\"shutdown_request\"}\n";
    let mut k_out = Vec::new();
    let k_n = serve_kernel_io(
        &mut Cursor::new(k_in.as_bytes()),
        &mut k_out,
        zed_driver::SyntaxMode::Legacy,
        false,
    )
    .unwrap();
    assert_eq!(k_n, 7);
    let k_text = String::from_utf8(k_out).unwrap();
    assert!(
        k_text.contains("kernel_info_reply")
            && k_text.contains("\"value\":\"42\"")
            && k_text.contains("shutdown_reply")
    );
    assert_eq!(
        extract_json_str("{\"k\":\"a\\nb\\tc\\\"\\\\\\r\"}", "k").as_deref(),
        Some("a\nb\tc\"\\\r")
    );

    // Clap parsing & command_wants_json across all new subcommands
    for argv in [
        vec!["zedc", "doc", "a.zed", "--json"],
        vec!["zedc", "diff", "a.zed", "b.zed", "--json"],
        vec!["zedc", "merge-driver", "b.zed", "o.zed", "t.zed", "--json"],
        vec!["zedc", "proof", "check", "a.zed", "--json"],
        vec!["zedc", "abi", "dump", "a.zed"],
        vec!["zedc", "cover", "a.zed", "--json"],
        vec!["zedc", "ports", "a.zed", "--json"],
        vec!["zedc", "info", "--json"],
        vec!["zedc", "test", "a.zed", "--json"],
    ] {
        let parsed = Cli::try_parse_from(argv).unwrap();
        assert!(command_wants_json(&parsed.command));
    }
    assert!(!command_wants_json(&Command::Tooling(ToolingCommand::Mcp(
        McpArgs {
            once: true,
            root: None,
        }
    ))));
    assert!(!command_wants_json(&Command::Tooling(
        ToolingCommand::Kernel(KernelArgs {
            connection_file: None,
            once: true,
            dot_assign: false,
        })
    )));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn c_spec_and_types_direct_coverage_and_fail_closed_edges() {
    use zed_codegen::c_abi::{AbiStandard, CAbiTarget, CTypeArena};
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::parse_module;

    let parse_spec = |src: &str, only_ann: bool| {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "parse errors: {:?}",
            parsed.errors
        );
        let mut arena = CTypeArena::new();
        crate::abi_and_proof::c_spec::build_export_spec_checked(
            &mut arena,
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            "cspec",
            CAbiTarget::SysVAmd64,
            AbiStandard::C11,
            only_ann,
        )
    };

    let ok_src = r#"
@foreign
struct EmptyOpaque {}

struct Boxed {
    arr: [u16; 4],
    p: Ptr(u8) | #none,
    flag: bool with nonNull(),
}

@export("c", arena: true)
fn_atoms() -> (#ok | #err) | #retry = #ok;

@export("c", arena: true)
fn_slice(s: Utf8String) -> [i64] = [1];

@export("c", arena: true)
fn_map(s: Utf8String) -> Map(i64, i64) = {};

@export("c", arena: true)
fn_rec(s: Utf8String) -> { a: i64 } = { a = 1 };

@export("c", arena: true)
fn_scalar(x: i32) -> i32 | #bad = x;

@export("c")
fn_unit_ty(b: Boxed) -> Unit = ();

@export("c")
fn_deep_ptr(p: Ptr(Ptr(u8)), a: [[u8; 2]; 2]) -> Ptr(u8) | #none = #none;

@erased(ghost, 123)
struct WithGhost {
    ghost: u64,
    real: u32,
}

struct InnerImp { x: u32 }
struct OuterImp { import InnerImp, y: u32 }
struct DiaA { v: u32 }
struct DiaB { a: DiaA }
struct DiaC { a: DiaA }
struct DiaD { b: DiaB, c: DiaC }

@export("c")
fn_ghost(g: WithGhost, o: OuterImp, d: DiaD) -> u32 = g.real + o.y + d.b.a.v;

@export("rust")
ignored_rust(x: int) -> int = x;
"#;
    assert_eq!(
        parse_spec(ok_src, true).map(|s| s.functions.len()).ok(),
        Some(8)
    );
    assert!(parse_spec("@export(\"c\") bad_dim(a: [u8; 0]) -> i32 = 0;", true).is_err());
    assert!(parse_spec("@export(\"c\") bad_dyn(a: [u8; _]) -> i32 = 0;", true).is_err());
    assert!(parse_spec("@export(\"c\") bad_2d(a: [u8; 2, 2]) -> i32 = 0;", true).is_err());
    assert!(
        parse_spec(
            "@export(\"c\") bad_ovf(a: [u8; 99999999999999999999999999999]) -> i32 = 0;",
            true
        )
        .is_err()
    );
    assert!(parse_spec("@export(\"c\") bad_none(x: u32 | #none) -> i32 = 0;", true).is_err());
    assert!(
        parse_spec(
            "struct BadF { x: int }\n@export(\"c\") f(a: BadF) -> i32 = 0;",
            true
        )
        .is_err()
    );
    assert!(
        parse_spec(
            "@packed(3)\nstruct BadP { x: u8 }\n@export(\"c\") f(a: BadP) -> i32 = 0;",
            true
        )
        .is_err()
    );
    assert!(
        parse_spec(
            "@align(3)\nstruct BadA { x: u8 }\n@export(\"c\") f(a: BadA) -> i32 = 0;",
            true
        )
        .is_err()
    );
    assert!(
        parse_spec(
            "struct BadAt { x: u32 with at(\"x\") }\n@export(\"c\") f(a: BadAt) -> i32 = 0;",
            true
        )
        .is_err()
    );

    let fail_cases = [
        ("@export(\"c\") f(x) -> i32 = 0;", true),
        ("@export(\"c\") f(x: i32) = x;", true),
        ("@export(\"c\", arena: true) f() -> i32 | f64 = 1;", true),
        ("f(x: i32) -> i32 = x;", true),
        ("@foreign\n@align(\"bad\")\nstruct S { a: u8 }", false),
        ("@foreign\n@packed(3)\nstruct S { a: u8 }", false),
        ("@foreign\nstruct S { a: u8 with at(\"bad\") }", false),
        ("@foreign\nstruct S { a: u8 with align(\"bad\") }", false),
        ("@foreign\nstruct S { a: u32 with bits(\"bad\") }", false),
        ("@export(\"c\") f(x: NoSuchType) -> i32 = 0;", true),
        ("@export(\"c\") f(x: int) -> i32 = 0;", true),
        ("@export(\"c\") f(x: Map(i32, i32)) -> i32 = 0;", true),
        ("@export(\"c\") f(x: [u8]) -> i32 = 0;", true),
        ("@export(\"c\") f(x: [u8; 2, 3]) -> i32 = 0;", true),
        ("@export(\"c\") f(x: [u8; N]) -> i32 = 0;", true),
        ("@export(\"c\") f(x: (i32) -> i32) -> i32 = 0;", true),
        ("@export(\"c\") f(x: i32 | #none) -> i32 = 0;", true),
        ("@export(\"c\") f(x: i32 | f64) -> i32 = 0;", true),
        ("@export(\"c\") f(x: (i32 | f64) | #bad) -> i32 = 0;", true),
        ("@export(\"c\") f(x: Ptr(NoSuchType)) -> i32 = 0;", true),
        ("@export(\"c\") f(x: [NoSuchType; 4]) -> i32 = 0;", true),
        ("@export(\"c\") f(x: NoSuchType | #none) -> i32 = 0;", true),
        (
            "@foreign\nstruct S { a: u8 with align(999999999999) }",
            false,
        ),
        ("@foreign\nstruct S { a: u32 with bits(999) }", false),
        ("@export() f(x: i32) -> i32 = 0;", true),
        ("@export(123) f(x: i32) -> i32 = 0;", true),
        ("struct A { b: B }\nstruct B { a: A }", false),
    ];
    for (src, only_ann) in fail_cases {
        assert!(
            parse_spec(src, only_ann).is_err(),
            "expected failure for:\n{src}"
        );
    }
}
