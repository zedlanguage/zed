//! Edge-case and error-path unit coverage tests for `R9-04c` `A9` + `C1` + `C2`
//! modules (`abi_and_proof`, `cover_and_ports`, `diff_commands`, `doc_commands`,
//! `info_and_test`, `merge_driver`, `protocol_commands`).

#![forbid(unsafe_code)]

use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::abi_and_proof::{AbiAction, AbiArgs, ProofAction, ProofArgs};
use crate::cover_and_ports::{CoverArgs, PortsArgs, port_op_label, push_child_regions};
use crate::diff_commands::DiffArgs;
use crate::doc_commands::DocArgs;
use crate::info_and_test::{TestArgs, default_proof_path, target_triple_for};
use crate::merge_driver::MergeDriverArgs;
use crate::protocol_commands::{
    JsonRpcId, extract_json_id, extract_json_str, serve_kernel_io, serve_mcp_io,
};
use crate::{BuildCliArgs, CliOptLevel, CliOutputMode, Command, ToolingCommand, execute};

static EDGE_SEQ: AtomicU64 = AtomicU64::new(0);

fn edge_dir(tag: &str) -> PathBuf {
    let seq = EDGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zedc-a9-edge-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn exec_tool(t: ToolingCommand) -> anyhow::Result<String> {
    execute(Command::Tooling(t))
}

#[test]
fn abi_proof_cover_and_ports_edge_paths() {
    let dir = edge_dir("abi_cover_ports");

    // 1. Digit-prefixed hyphenated file covering sanitize_c_prefix + all C prims + struct param + dot_assign.
    let cfile = dir.join("9-capi.zed");
    fs::write(
        &cfile,
        "struct Pt { x: f64, y: f32 }\n\
@export(\"c\")\n\
all_prims(a: i8, b: u8, c: i16, d: u16, e: u32, f: u64, g: f32, p: Pt) -> i64 = 1;\n\
@export(\"c\")\n\
explicit_unit() -> () = ();\n\
main() -> int = 0;\n",
    )
    .unwrap();
    let abi_hdr = exec_tool(ToolingCommand::Abi(AbiArgs {
        action: AbiAction::Dump {
            file: cfile.clone(),
            prefix: None,
            header: true,
            json: false,
            dot_assign: true,
            target_abi: None,
            std: Some("c11".to_owned()),
        },
    }))
    .unwrap();
    assert!(abi_hdr.contains("zed_9_capi_all_prims"));
    let bad_abi = dir.join("bad_abi.zed");
    fs::write(&bad_abi, "bad_fn(x: int) -> int = x;\n").unwrap();
    assert!(
        exec_tool(ToolingCommand::Abi(AbiArgs {
            action: AbiAction::Dump {
                file: bad_abi,
                prefix: None,
                header: false,
                json: true,
                dot_assign: false,
                target_abi: Some("sysv-amd64".to_owned()),
                std: None,
            },
        }))
        .is_err()
    );

    // 2. Proof update with dot_assign + error paths (compile error + missing proof artifact).
    let p_dot = exec_tool(ToolingCommand::Proof(ProofArgs {
        action: ProofAction::Update {
            file: cfile.clone(),
            proof_file: None,
            json: false,
            dot_assign: true,
        },
    }))
    .unwrap();
    assert!(p_dot.contains("updated "));

    let broken = dir.join("broken.zed");
    fs::write(&broken, "main() -> bool = 123;\n").unwrap();
    assert!(
        exec_tool(ToolingCommand::Proof(ProofArgs {
            action: ProofAction::Update {
                file: broken.clone(),
                proof_file: None,
                json: false,
                dot_assign: false,
            },
        }))
        .is_err()
    );
    assert!(
        exec_tool(ToolingCommand::Proof(ProofArgs {
            action: ProofAction::Check {
                file: broken,
                proof_file: Some(dir.join("missing.proof")),
                json: false,
                dot_assign: false,
                replay_only: false,
            },
        }))
        .is_err()
    );

    // 3. Cover + Ports edge cases: dot_assign, default `else 0`, lambda, AtomWrap, `__` skip, diamond BFS, port_op_label, library without `main`.
    assert_eq!(port_op_label(zed_zir::PortOp::Push), "push");
    assert_eq!(port_op_label(zed_zir::PortOp::Read), "read");
    assert_eq!(port_op_label(zed_zir::PortOp::Sync), "sync");
    let empty_zir = zed_zir::ZirModule::new();
    let mut rstack = Vec::new();
    push_child_regions(
        &empty_zir,
        &zed_zir::NodeKind::Theta {
            body: zed_zir::RegionId(0),
        },
        &mut rstack,
    );
    push_child_regions(
        &empty_zir,
        &zed_zir::NodeKind::Lambda {
            body: zed_zir::RegionId(1),
            param_count: 1,
            result_count: 1,
        },
        &mut rstack,
    );
    push_child_regions(
        &empty_zir,
        &zed_zir::NodeKind::Gamma {
            branches: zed_zir::IdSpan { start: 99, len: 1 },
        },
        &mut rstack,
    );
    assert_eq!(rstack.len(), 2);

    let cov_src = dir.join("cov_edge.zed");
    fs::write(
        &cov_src,
        "__hidden_helper(x: int) -> int = x;\n\
fail_with_payload(k: int) -> int | #err(int) = if k == 0 { #err(k) } else { k } test { 1 -> 1, 2 -> 99 }\n\
handle_all(k: int) -> int = fail_with_payload(k) else _ -> 0 test { 0 -> 0, 1 -> 1 }\n\
par_check(a: bool, b: bool) -> bool = a &&& b;\n\
apply_lam(x: int) -> int = { f = (y: int) -> y + 1; f(x) };\n\
main() -> int = if par_check(true, true) { handle_all(1) + apply_lam(2) + __hidden_helper(0) } else { 0 };\n",
    )
    .unwrap();
    let cov_dot = exec_tool(ToolingCommand::Cover(CoverArgs {
        file: cov_src.clone(),
        json: true,
        dot_assign: true,
    }))
    .unwrap();
    assert!(cov_dot.contains("\"schema\":\"zedc.cover.v1\"") && cov_dot.contains("\"err\""));
    let ports_par = exec_tool(ToolingCommand::Ports(PortsArgs {
        file: cov_src.clone(),
        json: false,
        dot_assign: true,
    }))
    .unwrap();
    assert!(ports_par.contains("host_path_leaks=0"));

    // Cover & Ports error paths (missing file + compile error).
    let missing_f = dir.join("does_not_exist.zed");
    let bad_type_f = dir.join("bad_type.zed");
    fs::write(&bad_type_f, "main() -> bool = 42;\n").unwrap();
    for f in [missing_f.clone(), bad_type_f.clone()] {
        assert!(
            exec_tool(ToolingCommand::Cover(CoverArgs {
                file: f.clone(),
                json: false,
                dot_assign: false,
            }))
            .is_err()
        );
        assert!(
            exec_tool(ToolingCommand::Ports(PortsArgs {
                file: f,
                json: false,
                dot_assign: false,
            }))
            .is_err()
        );
    }

    let lib_no_main = dir.join("lib_only.zed");
    fs::write(
        &lib_no_main,
        "leaf(x: int) -> int = if x > 0 { x } else { 0 };\n\
branch_a(x: int) -> int = leaf(x);\n\
branch_b(x: int) -> int = leaf(x);\n\
fail_p(k: int) -> int | #oops = if k == 0 { #oops } else { k };\n\
exported_fn(x: int) -> int = { f = (y: int) -> y + 1; f(fail_p(branch_a(x) + branch_b(x)) else _ -> 0) };\n",
    )
    .unwrap();
    let ports_lib = exec_tool(ToolingCommand::Ports(PortsArgs {
        file: lib_no_main.clone(),
        json: false,
        dot_assign: false,
    }))
    .unwrap();
    assert!(ports_lib.contains("host_path_leaks=0"));

    // 4. pkg_commands edge paths: --interp --debug-nan-origin, --interp missing main, --diff-interp with cli_args + --debug-nan-origin, --c-library --target c-library, --debug without --debug-info.
    let nan_interp = execute(Command::Run {
        file: cov_src.clone(),
        stack_limit: 64,
        replay_record: None,
        port: Default::default(),
        opt: CliOptLevel::Fast,
        no_proof_opts: false,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        dot_assign: true,
        interp: true,
        diff_interp: false,
        debug_nan_origin: true,
        args: Vec::new(),
        target_spec: crate::TargetSpecArgs::default(),
    })
    .unwrap();
    assert_eq!(nan_interp, "4");
    assert!(
        execute(Command::Run {
            file: lib_no_main.clone(),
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
            debug_nan_origin: false,
            args: Vec::new(),
            target_spec: crate::TargetSpecArgs::default(),
        })
        .is_err()
    );
    // Library without `main()` triggers error paths in `--replay-record` and `--diff-interp`.
    assert!(
        execute(Command::Run {
            file: lib_no_main.clone(),
            stack_limit: 64,
            replay_record: Some(dir.join("never_written.log")),
            port: Default::default(),
            opt: CliOptLevel::Fast,
            no_proof_opts: false,
            verify_pins: false,
            remarks: None,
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
            file: lib_no_main.clone(),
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
            debug_nan_origin: false,
            args: Vec::new(),
            target_spec: crate::TargetSpecArgs::default(),
        })
        .is_err()
    );
    // Plain `run` on library without `main()` succeeds cleanly; `--diff-interp` & `check` on missing file fail.
    assert!(
        execute(Command::Run {
            file: lib_no_main,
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
            debug_nan_origin: false,
            args: Vec::new(),
            target_spec: crate::TargetSpecArgs::default(),
        })
        .is_ok()
    );
    assert!(
        execute(Command::Run {
            file: missing_f.clone(),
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
            debug_nan_origin: false,
            args: Vec::new(),
            target_spec: crate::TargetSpecArgs::default(),
        })
        .is_err()
    );
    assert!(
        execute(Command::Check {
            file: missing_f,
            format: crate::CliDiagFormat::Plain,
            json: false,
            fix_plan: false,
            max_safety: None,
            verify_pins: false,
            opt: CliOptLevel::Fast,
            remarks: None,
            deny_warnings: false,
            dot_assign: false,
            incremental: false,
        })
        .is_err()
    );
    let cli_app = dir.join("cli_args_diff.zed");
    fs::write(
        &cli_app,
        "main(m: MainArgs) -> int = { m.stdout <- \"ok\"; 0 };\n",
    )
    .unwrap();
    let cli_diff = execute(Command::Run {
        file: cli_app,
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
        args: vec!["arg1".to_owned()],
        target_spec: crate::TargetSpecArgs::default(),
    })
    .unwrap();
    assert!(cli_diff.contains("diff-interp OK"));
    let clib_same = execute(Command::Build(BuildCliArgs {
        file: cov_src.clone(),
        output: dir.join("clib_same"),
        strip: false,
        no_dwarf: false,
        opt: CliOptLevel::Speed,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        target: Some("c-library".to_owned()),
        backend: None,
        json: false,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: None,
        dot_assign: true,
        c_library: true,
        debug: false,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    }))
    .unwrap_err();
    assert!(clib_same.to_string().contains("c-library"));
    let dbg_only = execute(Command::Build(BuildCliArgs {
        file: cfile.clone(),
        output: dir.join("dbg_only_bin"),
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
        dot_assign: true,
        c_library: false,
        debug: true,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    }))
    .unwrap();
    assert!(dbg_only.contains("stripped=false"));
    // Fail replay write & AOT write to existing directory to cover error paths cleanly.
    assert!(
        execute(Command::Run {
            file: cfile.clone(),
            stack_limit: 64,
            replay_record: Some(dir.clone()),
            port: Default::default(),
            opt: CliOptLevel::Fast,
            no_proof_opts: false,
            verify_pins: false,
            remarks: None,
            deny_warnings: false,
            dot_assign: true,
            interp: false,
            diff_interp: false,
            debug_nan_origin: false,
            args: Vec::new(),
            target_spec: crate::TargetSpecArgs::default(),
        })
        .is_err()
    );
    for tiers in [None, Some("baseline,v3".to_owned())] {
        assert!(
            execute(Command::Build(BuildCliArgs {
                file: cfile.clone(),
                output: dir.clone(),
                strip: true,
                no_dwarf: true,
                opt: CliOptLevel::Fast,
                stack_limit: 64,
                output_mode: CliOutputMode::Print,
                target: None,
                backend: None,
                json: false,
                verify_pins: false,
                remarks: None,
                deny_warnings: false,
                cpu_tiers: tiers,
                dot_assign: true,
                c_library: false,
                debug: false,
                debug_info: false,
                strict: false,
                target_spec: crate::TargetSpecArgs::default(),
            }))
            .is_err()
        );
    }
    // pkg_commands error paths: invalid --max-safety, --interp/--diff-interp on type-error file.
    assert!(
        execute(Command::Check {
            file: bad_type_f.clone(),
            format: crate::CliDiagFormat::Plain,
            json: false,
            fix_plan: true,
            max_safety: Some("bogus-safety".to_owned()),
            verify_pins: false,
            opt: CliOptLevel::Fast,
            remarks: None,
            deny_warnings: false,
            dot_assign: false,
            incremental: false,
        })
        .is_err()
    );
    for (interp, diff_interp) in [(true, false), (false, true)] {
        assert!(
            execute(Command::Run {
                file: bad_type_f.clone(),
                stack_limit: 64,
                replay_record: None,
                port: Default::default(),
                opt: CliOptLevel::Fast,
                no_proof_opts: false,
                verify_pins: false,
                remarks: None,
                deny_warnings: false,
                dot_assign: false,
                interp,
                diff_interp,
                debug_nan_origin: false,
                args: Vec::new(),
                target_spec: crate::TargetSpecArgs::default(),
            })
            .is_err()
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn doc_diff_merge_info_test_and_protocol_edge_paths() {
    let dir = edge_dir("doc_diff_merge_proto");

    // 1. target_triple_for + default_proof_path edge cases + mutation operators + failing test JSON.
    assert_eq!(
        target_triple_for("x86_64", "linux"),
        "x86_64-unknown-linux-gnu"
    );
    assert_eq!(
        target_triple_for("aarch64", "macos"),
        "aarch64-apple-darwin"
    );
    assert_eq!(
        target_triple_for("x86_64", "windows"),
        "x86_64-pc-windows-msvc"
    );
    assert_eq!(
        target_triple_for("x86_64", "freebsd"),
        "x86_64-unknown-freebsd"
    );
    assert_eq!(
        default_proof_path(Path::new("solo.zed")),
        PathBuf::from("./zed.proof")
    );

    let ops_file = dir.join("ops.zed");
    fs::write(
        &ops_file,
        "ops_check(a: int, b: int) -> bool = (a <= b && a > 0) || (a >= b && a != b && (a - b) == 0) test { (1, 1) -> true }\n\
main() -> bool = ops_check(1, 1);\n",
    )
    .unwrap();
    let mut_out = execute(Command::Test(TestArgs {
        file: ops_file,
        stack_limit: 64,
        only: None,
        skip: None,
        replay_only: false,
        mutate: true,
        json: false,
        dot_assign: false,
    }))
    .unwrap();
    assert!(mut_out.contains("mutation summary:"));

    let fail_test = dir.join("fail_test.zed");
    fs::write(
        &fail_test,
        "bad_fn(x: int) -> int = x + 1 test { 1 -> 99 }\nmain() -> int = bad_fn(1);\n",
    )
    .unwrap();
    assert!(
        execute(Command::Test(TestArgs {
            file: fail_test,
            stack_limit: 64,
            only: None,
            skip: None,
            replay_only: false,
            mutate: false,
            json: true,
            dot_assign: false,
        }))
        .is_err()
    );

    // 2. Doc edge cases: dot_assign, stacked annotation above doc, parse err, unclosed/unknown/bad-eval/bad-fences.
    let doc_edge = dir.join("doc_edge.zed");
    fs::write(
        &doc_edge,
        "/// Annotated doc.\n@pure\ninc(x: int) -> int = x + 1;\n",
    )
    .unwrap();
    let d_dot = exec_tool(ToolingCommand::Doc(DocArgs {
        file: doc_edge,
        out: None,
        test: false,
        json: false,
        markdown: false,
        document_private: false,
        strict_links: false,
        dot_assign: true,
    }))
    .unwrap();
    assert!(d_dot.contains("inc") && d_dot.contains("Annotated doc."));

    for (tag, src) in [
        ("parse_err", "broken(x = ;\n"),
        ("unclosed", "/// Bad {@link foo\nf() -> int = 1;\n"),
        ("unknown_dir", "/// Bad {@bogus x}\nf() -> int = 1;\n"),
        ("bad_eval", "/// Bad {@eval 1 + true}\nf() -> int = 1;\n"),
        (
            "unexpected_ok_fence",
            "/// ```zed\n/// main() -> int = 1; ✗ E_ERR\n/// ```\nf() -> int = 1;\n",
        ),
        (
            "bad_fence",
            "/// ```zed\n/// main() -> bool = 1;\n/// ```\nf() -> int = 1;\n",
        ),
    ] {
        let p = dir.join(format!("doc_{tag}.zed"));
        fs::write(&p, src).unwrap();
        assert!(
            exec_tool(ToolingCommand::Doc(DocArgs {
                file: p,
                out: None,
                test: true,
                json: false,
                markdown: false,
                document_private: false,
                strict_links: false,
                dot_assign: false,
            }))
            .is_err(),
            "expected doc error for {tag}"
        );
    }

    // 3. Diff edge cases: dot_assign, impact=false, unannotated params/ret, type-err fallback, parse-err.
    let d1 = dir.join("d1.zed");
    let d2 = dir.join("d2.zed");
    let d_bad = dir.join("d_bad.zed");
    fs::write(&d1, "f(x) = x + true;\n").unwrap();
    fs::write(&d2, "f(x) = x + false;\n").unwrap();
    fs::write(&d_bad, "bad( = ;\n").unwrap();
    let d_plain = exec_tool(ToolingCommand::Diff(DiffArgs {
        old: d1.display().to_string(),
        new: Some(d2),
        impact: false,
        json: false,
        dot_assign: true,
    }))
    .unwrap();
    assert!(d_plain.contains("[body-changed] fn f"));
    assert!(
        exec_tool(ToolingCommand::Diff(DiffArgs {
            old: d_bad.display().to_string(),
            new: Some(d1),
            impact: false,
            json: false,
            dot_assign: false,
        }))
        .is_err()
    );

    // 4. Merge-driver edge cases: clean JSON, dot_assign, struct/type/annotated decls, plain conflict & delete conflicts, parse error.
    let mb = dir.join("m_base.zed");
    let mo = dir.join("m_ours.zed");
    let mt = dir.join("m_theirs.zed");
    let mout = dir.join("m_out.zed");
    fs::write(
        &mb,
        "@pure\nstruct Box { v: int }\ntype Id = int;\nconst_c = 3;\na() -> int = 1;\nb() -> int = 2;\ndel_by_ours() -> int = 5;\ndel_by_theirs() -> int = 6;\n",
    )
    .unwrap();
    fs::write(
        &mo,
        "@pure\nstruct Box { v: int }\ntype Id = int;\nconst_c = 3;\na() -> int = 10;\nb() -> int = 2;\ndel_by_theirs() -> int = 6;\nshared_new() -> int = 7;\n",
    )
    .unwrap();
    fs::write(
        &mt,
        "@pure\nstruct Box { v: int }\ntype Id = int;\nconst_c = 3;\na() -> int = 1;\nb() -> int = 20;\ndel_by_ours() -> int = 5;\nshared_new() -> int = 7;\n",
    )
    .unwrap();
    let m_json = exec_tool(ToolingCommand::MergeDriver(MergeDriverArgs {
        base: mb.clone(),
        ours: mo.clone(),
        theirs: mt.clone(),
        output: Some(mout.clone()),
        json: true,
        dot_assign: true,
    }))
    .unwrap();
    assert!(m_json.contains("\"clean\":true"));

    // Modify-vs-delete conflicts in BOTH directions (plain text error output).
    let mo_del = dir.join("m_ours_del.zed");
    let mt_del = dir.join("m_theirs_del.zed");
    fs::write(&mo_del, "a() -> int = 99;\n").unwrap();
    fs::write(&mt_del, "b() -> int = 88;\n").unwrap();
    let m_plain_err = exec_tool(ToolingCommand::MergeDriver(MergeDriverArgs {
        base: mb,
        ours: mo_del,
        theirs: mt_del,
        output: Some(mout),
        json: false,
        dot_assign: false,
    }))
    .unwrap_err();
    assert!(m_plain_err.to_string().contains("merge conflict"));
    assert!(
        exec_tool(ToolingCommand::MergeDriver(MergeDriverArgs {
            base: d_bad.clone(),
            ours: mo.clone(),
            theirs: mt.clone(),
            output: None,
            json: false,
            dot_assign: false,
        }))
        .is_err()
    );
    // Merge-driver missing files & ours/theirs parse errors.
    for (b, o, t) in [
        (dir.join("no_b.zed"), mo.clone(), mt.clone()),
        (mo.clone(), dir.join("no_o.zed"), mt.clone()),
        (mo.clone(), mt.clone(), dir.join("no_t.zed")),
        (mo.clone(), d_bad.clone(), mt.clone()),
        (mo.clone(), mt.clone(), d_bad),
    ] {
        assert!(
            exec_tool(ToolingCommand::MergeDriver(MergeDriverArgs {
                base: b,
                ours: o,
                theirs: t,
                output: None,
                json: false,
                dot_assign: false,
            }))
            .is_err()
        );
    }

    // 5. Protocol edge cases: blank lines, once=true, EOF, missing `file` for dev/ports/cover, execute_request error & full main, inspect error, unknown escape & unterminated JSON str.
    let mcp_errs = concat!(
        "\n",
        "{\"jsonrpc\":\"2.0\",\"id\":\"1\",\"method\":\"tools/call\",\"name\":\"explain\",\"rule_id\":\"E_NO_SUCH_RULE\"}\n",
        "{\"jsonrpc\":\"2.0\",\"id\":\"2\",\"method\":\"tools/call\",\"name\":\"dev\"}\n",
        "{\"jsonrpc\":\"2.0\",\"id\":\"3\",\"method\":\"tools/call\",\"name\":\"dev\",\"file\":\"/nonexistent/zed_missing.zed\"}\n",
        "{\"jsonrpc\":\"2.0\",\"id\":\"4\",\"method\":\"tools/call\",\"name\":\"ports\"}\n",
        "{\"jsonrpc\":\"2.0\",\"id\":\"5\",\"method\":\"tools/call\",\"name\":\"cover\"}\n",
    );
    let mut out = Vec::new();
    let mut cur = Cursor::new(mcp_errs.as_bytes());
    let n = serve_mcp_io(&mut cur, &mut out, false).unwrap();
    assert_eq!(n, 5);
    assert!(
        String::from_utf8(out)
            .unwrap()
            .contains("missing `file` argument")
    );
    let mut once_out = Vec::new();
    let mut once_cur =
        Cursor::new(b"{\"jsonrpc\":\"2.0\",\"id\":\"9\",\"method\":\"initialize\"}\n".as_slice());
    assert_eq!(serve_mcp_io(&mut once_cur, &mut once_out, true).unwrap(), 1);

    let k_edge = concat!(
        "\n",
        "{\"msg_type\":\"inspect_request\",\"code\":\"broken( = ;\"}\n",
        "{\"msg_type\":\"execute_request\",\"code\":\"main() -> int = 7;\"}\n",
        "{\"msg_type\":\"execute_request\",\"code\":\"main() -> bool = 1;\"}\n",
    );
    let mut kout = Vec::new();
    let mut kcur = Cursor::new(k_edge.as_bytes());
    let kn = serve_kernel_io(&mut kcur, &mut kout, zed_driver::SyntaxMode::Legacy, false).unwrap();
    assert_eq!(kn, 3);
    let ks = String::from_utf8(kout).unwrap();
    assert!(ks.contains("\"value\":\"7\"") && ks.contains("\"status\":\"error\""));
    let mut keof_out = Vec::new();
    let mut keof_cur = Cursor::new(b"".as_slice());
    assert_eq!(
        serve_kernel_io(
            &mut keof_cur,
            &mut keof_out,
            zed_driver::SyntaxMode::Legacy,
            true
        )
        .unwrap(),
        0
    );

    // Strict RFC-8259 parser rejects invalid `\z` escape sequences.
    assert_eq!(extract_json_str("{\"k\":\"a\\zb\"}", "k"), None);
    assert_eq!(extract_json_str("{\"k\":\"unterminated", "k"), None);
    assert_eq!(extract_json_str("{\"k\" 1}", "k"), None);
    assert_eq!(extract_json_str("{\"k\":123}", "k"), None);
    assert_eq!(extract_json_str("{\"k\":\"\\", "k"), None);

    struct FailWrite;
    impl std::io::Write for FailWrite {
        fn write(&mut self, _buf: &[u8]) -> std::io::Result<usize> {
            Err(std::io::Error::other("broken pipe"))
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Err(std::io::Error::other("broken pipe"))
        }
    }
    let mut fw = FailWrite;
    let mut mc =
        Cursor::new(b"{\"jsonrpc\":\"2.0\",\"id\":\"1\",\"method\":\"initialize\"}\n".as_slice());
    assert!(serve_mcp_io(&mut mc, &mut fw, true).is_err());
    let mut kc = Cursor::new(b"{\"msg_type\":\"kernel_info_request\"}\n".as_slice());
    assert!(serve_kernel_io(&mut kc, &mut fw, zed_driver::SyntaxMode::Legacy, true).is_err());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn round2_regressions_interp_diags_dot_assign_proof_merge_json_id_and_bench_hooks() {
    let dir = edge_dir("r2_regressions");

    // P0-3a: `--interp` on single-file type error reports compiler diagnostics (not missing oracle).
    let type_err_f = dir.join("interp_type_err.zed");
    fs::write(&type_err_f, "main() -> bool = 42;\n").unwrap();
    let interp_err = execute(Command::Run {
        file: type_err_f,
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
        debug_nan_origin: false,
        args: Vec::new(),
        target_spec: crate::TargetSpecArgs::default(),
    })
    .unwrap_err();
    assert!(
        interp_err.to_string().contains("E_RETURN_TYPE_MISMATCH"),
        "expected diagnostic error, got: {interp_err}"
    );

    // Fail-fast `--cpu-tiers` on missing source file.
    assert!(
        execute(Command::Build(BuildCliArgs {
            file: dir.join("no_such_tiers.zed"),
            output: dir.join("never"),
            strip: true,
            no_dwarf: true,
            opt: CliOptLevel::Fast,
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
        }))
        .is_err()
    );

    // P0-3b: DotAssign-only file round-trips `proof update|check|inspect --dot-assign` & `test --replay-only --dot-assign`.
    let dot_f = dir.join("dot_only.zed");
    let dot_src = "inc(x: int) -> int = { y = x + 1; y };\nmain() -> int = inc(41);\n";
    fs::write(&dot_f, dot_src).unwrap();
    let upd = exec_tool(ToolingCommand::Proof(ProofArgs {
        action: ProofAction::Update {
            file: dot_f.clone(),
            proof_file: None,
            json: false,
            dot_assign: true,
        },
    }))
    .unwrap();
    assert!(upd.contains("updated "));
    let chk = exec_tool(ToolingCommand::Proof(ProofArgs {
        action: ProofAction::Check {
            file: dot_f.clone(),
            proof_file: None,
            json: false,
            dot_assign: true,
            replay_only: true,
        },
    }))
    .unwrap();
    assert!(chk.contains("proof check OK"));
    let insp = exec_tool(ToolingCommand::Proof(ProofArgs {
        action: ProofAction::Inspect {
            file: dot_f.clone(),
            proof_file: None,
            json: false,
            dot_assign: true,
        },
    }))
    .unwrap();
    assert!(insp.contains("proof inspect:"));
    let rep = execute(Command::Test(TestArgs {
        file: dot_f.clone(),
        stack_limit: 64,
        only: None,
        skip: None,
        replay_only: true,
        mutate: false,
        json: false,
        dot_assign: true,
    }))
    .unwrap();
    assert!(rep.contains("proof check OK"));
    // With `DotAssign` as the default mode, `--dot-assign` is a no-op so `dot_assign: false` also succeeds.
    assert!(
        exec_tool(ToolingCommand::Proof(ProofArgs {
            action: ProofAction::Check {
                file: dot_f,
                proof_file: None,
                json: false,
                dot_assign: false,
                replay_only: false,
            },
        }))
        .is_ok()
    );

    // P0-3c: DotAssign-only 3-way merge formats canonically under `SyntaxMode::DotAssign`.
    let mb = dir.join("dot_b.zed");
    let mo = dir.join("dot_o.zed");
    let mt = dir.join("dot_t.zed");
    let mout = dir.join("dot_merged.zed");
    let b_src = "a(x:int)->int={y=x+1;y};\nb(x:int)->int={y=x+2;y};\n";
    let o_src = "a(x:int)->int={y=x+10;y};\nb(x:int)->int={y=x+2;y};\n";
    let t_src = "a(x:int)->int={y=x+1;y};\nb(x:int)->int={y=x+20;y};\n";
    fs::write(&mb, b_src).unwrap();
    fs::write(&mo, o_src).unwrap();
    fs::write(&mt, t_src).unwrap();
    let m_ok = exec_tool(ToolingCommand::MergeDriver(MergeDriverArgs {
        base: mb,
        ours: mo,
        theirs: mt,
        output: Some(mout.clone()),
        json: false,
        dot_assign: true,
    }))
    .unwrap();
    assert!(m_ok.contains("0 conflicts"));
    let merged = fs::read_to_string(&mout).unwrap();
    assert!(merged.contains("y = x + 10;") && merged.contains("y = x + 20;"));

    // P1: JSON-RPC 2.0 numeric `"id"` support + fallback.
    assert_eq!(
        extract_json_id("{\"id\": 1}"),
        JsonRpcId::Num("1".to_owned())
    );
    assert_eq!(
        extract_json_id("{\"id\": -7}"),
        JsonRpcId::Num("-7".to_owned())
    );
    assert_eq!(
        extract_json_id("{\"id\": \"s\"}"),
        JsonRpcId::Str("s".to_owned())
    );
    assert_eq!(
        extract_json_id("{\"id\": -}"),
        JsonRpcId::Str("0".to_owned())
    );
    assert_eq!(extract_json_id("{}"), JsonRpcId::Str("0".to_owned()));
    let mut num_out = Vec::new();
    let mut num_cur =
        Cursor::new(b"{\"jsonrpc\":\"2.0\",\"id\":42,\"method\":\"initialize\"}\n".as_slice());
    assert_eq!(serve_mcp_io(&mut num_cur, &mut num_out, true).unwrap(), 1);
    assert!(String::from_utf8(num_out).unwrap().contains("\"id\":42,"));

    // Exercise all 5 `bench_a9_*` public library entrypoints cleanly.
    let sample_src = "/// Doc.\nstruct Pt { x: i64 }\napi(p: Pt) -> i64 = 1;\n";
    let mut interner = zed_intern::Interner::new();
    let parsed = zed_syntax::parse_module_with_mode(
        zed_span::FileId(0),
        sample_src,
        &mut interner,
        zed_driver::SyntaxMode::Legacy,
    );
    assert!(!crate::bench_a9_has_doc_hidden(
        &parsed.arena,
        parsed.top_decls[0],
        &interner
    ));
    assert_eq!(
        crate::bench_a9_collect_public_doc_items(
            sample_src,
            &parsed.arena,
            &parsed.top_decls,
            &interner
        ),
        2
    );
    let mut carena = zed_codegen::c_abi::CTypeArena::new();
    assert_eq!(
        crate::bench_a9_build_export_spec(
            &mut carena,
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            "pkg"
        ),
        1
    );
    assert_eq!(
        crate::bench_a9_audit_zir_ports(&zed_zir::ZirModule::new(), &interner),
        0
    );
    assert_eq!(
        crate::bench_a9_merge_three_way(b_src, o_src, t_src, zed_driver::SyntaxMode::DotAssign),
        2
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pure_zed_cmd_and_target_backend_cli_paths() {
    use crate::inspect_commands::TargetsArgs;
    use crate::pure_zed_cmd::{
        build_pure_zed_from_cli, is_pure_zed, parse_opt_output, resolve_output_path, run_pure_zed,
    };
    use clap::Parser;

    let dir = edge_dir("pure_zed_cmd");
    let src = dir.join("app.zed");
    fs::write(
        &src,
        "add(a: int, b: int) -> int = a + b;\nmain() -> int = add(20, 22);\n",
    )
    .unwrap();
    let cli_raw = dir.join("raw_out.zed");
    fs::write(
        &cli_raw,
        "main(m: MainArgs) -> int {\n  a = m.args[1] else #outOfBounds -> \"ok\";\n  if a == \"raw\" { m.stdout <- \"no_nl\"; 0 }\n  else if a == \"err\" { m.stdout <- \"out\\n\"; m.stderr <- \"err\\n\"; 5 }\n  else { 0 }\n}\n",
    )
    .unwrap();

    assert!(is_pure_zed(Some("pure-zed")) && is_pure_zed(Some("PURE-ZED")));
    assert!(!is_pure_zed(Some("cranelift")) && !is_pure_zed(None));
    assert_eq!(parse_opt_output("").unwrap(), PathBuf::new());
    assert_eq!(parse_opt_output("a.out").unwrap(), PathBuf::from("a.out"));
    assert_eq!(
        resolve_output_path(Path::new("foo.zed"), Path::new("bar"), None),
        PathBuf::from("bar")
    );
    assert_eq!(
        resolve_output_path(Path::new("foo.zed"), Path::new(""), Some("o")),
        PathBuf::from("foo.o")
    );
    assert_eq!(
        resolve_output_path(Path::new("foo.zed"), Path::new(""), None),
        PathBuf::from("foo")
    );
    assert_eq!(
        resolve_output_path(Path::new("noext"), Path::new(""), None),
        PathBuf::from("noext.out")
    );

    // `zedc targets --check cpu --backend pure-zed` (plain & json).
    let t_json = execute(Command::Targets(TargetsArgs {
        check: Some("cpu".to_owned()),
        backend: Some("pure-zed".to_owned()),
        json: true,
    }))
    .unwrap();
    assert!(t_json.contains("\"backend\":\"pure-zed\"") && t_json.contains("\"ready\":true"));
    let t_plain = execute(Command::Targets(TargetsArgs {
        check: Some("c-library".to_owned()),
        backend: Some("pure-zed".to_owned()),
        json: false,
    }))
    .unwrap();
    assert!(t_plain.contains("ready on backend pure-zed"));

    // Programmatic `execute(Command::Build)` with `pure-zed` (plain + json + c-library).
    let exe_out = dir.join("app_exe");
    let built_plain = execute(Command::Build(BuildCliArgs {
        file: src.clone(),
        output: exe_out.clone(),
        strip: true,
        no_dwarf: true,
        opt: CliOptLevel::Release,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        target: None,
        backend: Some("pure-zed".to_owned()),
        json: false,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: None,
        dot_assign: true,
        c_library: false,
        debug: false,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    }))
    .unwrap();
    assert!(built_plain.contains("backend=pure-zed") && exe_out.is_file());

    let built_json = execute(Command::Build(BuildCliArgs {
        file: src.clone(),
        output: dir.join("app_exe_json"),
        strip: false,
        no_dwarf: true,
        opt: CliOptLevel::Debug,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        target: None,
        backend: Some("pure-zed".to_owned()),
        json: true,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: None,
        dot_assign: true,
        c_library: false,
        debug: true,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    }))
    .unwrap();
    assert!(
        built_json.contains("\"kind\":\"executable\"") && built_json.contains("\"stripped\":false")
    );

    // `--c-library --backend pure-zed` (plain + json + conflict).
    let clib_a = dir.join("libapp.a");
    let clib_plain = execute(Command::Build(BuildCliArgs {
        file: src.clone(),
        output: clib_a.clone(),
        strip: true,
        no_dwarf: true,
        opt: CliOptLevel::Release,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        target: Some("c-library".to_owned()),
        backend: Some("pure-zed".to_owned()),
        json: false,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: None,
        dot_assign: true,
        c_library: true,
        debug: false,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    }))
    .unwrap();
    assert!(clib_plain.contains("built c-library") && clib_a.is_file());
    let clib_json = execute(Command::Build(BuildCliArgs {
        file: src.clone(),
        output: dir.join("libapp.o"),
        strip: true,
        no_dwarf: true,
        opt: CliOptLevel::Release,
        stack_limit: 64,
        output_mode: CliOutputMode::Print,
        target: None,
        backend: Some("pure-zed".to_owned()),
        json: true,
        verify_pins: false,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: None,
        dot_assign: true,
        c_library: true,
        debug: false,
        debug_info: false,
        strict: false,
        target_spec: crate::TargetSpecArgs::default(),
    }))
    .unwrap();
    assert!(clib_json.contains("\"kind\":\"c-library\""));

    // Full `Cli::try_parse_from` + `commands::execute_target` coverage for `build` (`--emit-obj`, default `-o`, errors) and `run`.
    let src_s = src.to_str().unwrap();
    let raw_s = cli_raw.to_str().unwrap();
    let obj_p = dir.join("emitted.o");
    let obj_s = obj_p.to_str().unwrap();
    let cli_obj_plain = crate::Cli::try_parse_from([
        "zedc",
        "build",
        "--backend",
        "pure-zed",
        "--emit-obj",
        src_s,
        "-o",
        obj_s,
    ])
    .unwrap();
    assert!(
        crate::commands::execute_target(cli_obj_plain)
            .unwrap()
            .contains("emitted ")
    );
    let cli_obj_json = crate::Cli::try_parse_from([
        "zedc",
        "build",
        "--backend",
        "pure-zed",
        "--emit-obj",
        "--json",
        src_s,
    ])
    .unwrap();
    assert!(
        crate::commands::execute_target(cli_obj_json)
            .unwrap()
            .contains("\"kind\":\"object\"")
    );

    // `zedc run --backend pure-zed`: stdout with newline, raw without newline, empty stdout, stderr + nonzero exit.
    let cli_run_ok =
        crate::Cli::try_parse_from(["zedc", "run", "--backend", "pure-zed", src_s]).unwrap();
    assert_eq!(crate::commands::execute_target(cli_run_ok).unwrap(), "42");
    let cli_run_raw =
        crate::Cli::try_parse_from(["zedc", "run", "--backend", "pure-zed", raw_s, "--", "raw"])
            .unwrap();
    assert_eq!(crate::commands::execute_target(cli_run_raw).unwrap(), "");
    let cli_run_empty =
        crate::Cli::try_parse_from(["zedc", "run", "--backend", "pure-zed", raw_s, "--", "quiet"])
            .unwrap();
    assert_eq!(crate::commands::execute_target(cli_run_empty).unwrap(), "");
    let cli_run_err =
        crate::Cli::try_parse_from(["zedc", "run", "--backend", "pure-zed", raw_s, "--", "err"])
            .unwrap();
    assert!(crate::commands::execute_target(cli_run_err).is_err());

    // Fail-closed error branches across `pure_zed_cmd`, `gpu_commands`, `commands`, and `pkg_commands`.
    for bad_argv in [
        vec!["zedc", "run", "--emit-obj", src_s],
        vec!["zedc", "build", "--emit-obj", src_s, "-o", obj_s],
        vec![
            "zedc",
            "build",
            "--backend",
            "pure-zed",
            "--debug-nan-origin",
            src_s,
        ],
        vec![
            "zedc",
            "build",
            "--backend",
            "pure-zed",
            "--cpu-tiers",
            "baseline,v3",
            src_s,
        ],
        vec![
            "zedc",
            "build",
            "--backend",
            "pure-zed",
            "--remarks",
            "all",
            src_s,
        ],
        vec![
            "zedc",
            "build",
            "--backend",
            "pure-zed",
            "--emit-obj",
            "--c-library",
            src_s,
        ],
        vec![
            "zedc",
            "build",
            "--backend",
            "pure-zed",
            "--c-library",
            "--target",
            "cpu",
            src_s,
        ],
        vec![
            "zedc",
            "build",
            "--backend",
            "pure-zed",
            "--target",
            "wasm",
            src_s,
        ],
        vec![
            "zedc",
            "run",
            "--backend",
            "pure-zed",
            "--target",
            "c-library",
            src_s,
        ],
        vec![
            "zedc",
            "run",
            "--backend",
            "pure-zed",
            "--debug-nan-origin",
            src_s,
        ],
        vec!["zedc", "run", "--backend", "pure-zed", "--interp", src_s],
        vec![
            "zedc",
            "run",
            "--backend",
            "pure-zed",
            "--target",
            "wasm",
            src_s,
        ],
        vec!["zedc", "build", src_s],
        vec!["zedc", "build", "--target", "wasm", src_s],
        vec!["zedc", "build", "--backend", "mlir-llvm", src_s],
    ] {
        let parsed = crate::Cli::try_parse_from(bad_argv.iter().copied()).unwrap();
        assert!(
            crate::commands::execute_target(parsed).is_err(),
            "expected error for {bad_argv:?}"
        );
    }

    // Direct defensive mismatch guards on `build_pure_zed_from_cli` and `run_pure_zed`.
    let non_build = crate::Cli::try_parse_from(["zedc", "targets"]).unwrap();
    assert!(build_pure_zed_from_cli(&non_build).is_err());
    assert!(run_pure_zed(&non_build).is_err());

    // Cover remaining `pkg_commands` / `lib` branches: `--cpu-tiers` + `--c-library`,
    // `--cpu-tiers` compile error, `--c-library` + `--remarks`, `--debug-nan-origin` finite + NaN, and `--opt off`.
    let bad_c_src = dir.join("bad_c.zed");
    fs::write(&bad_c_src, "main() -> int = true;\n").unwrap();
    let clib_src = dir.join("export_c.zed");
    fs::write(
        &clib_src,
        "@export(\"c\")\nadd_c(a: i16, b: i16) -> i64 = a + b;\nmain() -> int = 0;\n",
    )
    .unwrap();
    let nan_src = dir.join("nan_run.zed");
    fs::write(&nan_src, "main() -> f64 = 0.0 / 0.0;\n").unwrap();
    let clib_a = dir.join("rem_clib.a");
    let clib_s = clib_a.to_str().unwrap();
    let clib_src_s = clib_src.to_str().unwrap();
    let bad_c_s = bad_c_src.to_str().unwrap();
    let nan_s = nan_src.to_str().unwrap();

    for bad_pkg_argv in [
        vec![
            "zedc",
            "build",
            "--c-library",
            "--cpu-tiers",
            "baseline",
            clib_src_s,
            "-o",
            clib_s,
        ],
        vec![
            "zedc",
            "build",
            "--cpu-tiers",
            "baseline",
            bad_c_s,
            "-o",
            clib_s,
        ],
        vec![
            "zedc",
            "build",
            "--debug-info",
            "--no-dwarf",
            src_s,
            "-o",
            clib_s,
        ],
        vec![
            "zedc",
            "build",
            "--c-library",
            "--target",
            "cpu",
            clib_src_s,
            "-o",
            clib_s,
        ],
    ] {
        let parsed = crate::Cli::try_parse_from(bad_pkg_argv.iter().copied()).unwrap();
        assert!(crate::commands::execute_target(parsed).is_err());
    }
    let rem_clib = crate::Cli::try_parse_from([
        "zedc",
        "build",
        "--c-library",
        "--remarks",
        "all",
        clib_src_s,
        "-o",
        clib_s,
    ])
    .unwrap();
    assert!(crate::commands::execute_target(rem_clib).is_ok());

    let run_opt_off =
        crate::Cli::try_parse_from(["zedc", "run", "--opt", "off", "--debug-nan-origin", src_s])
            .unwrap();
    assert_eq!(crate::commands::execute_target(run_opt_off).unwrap(), "42");
    let run_nan = crate::Cli::try_parse_from(["zedc", "run", "--debug-nan-origin", nan_s]).unwrap();
    assert!(
        crate::commands::execute_target(run_nan)
            .unwrap()
            .contains("NaN")
    );
    let run_interp_ok =
        crate::Cli::try_parse_from(["zedc", "run", "--interp", "--debug-nan-origin", src_s])
            .unwrap();
    assert_eq!(
        crate::commands::execute_target(run_interp_ok).unwrap(),
        "42"
    );
    let run_interp_nan =
        crate::Cli::try_parse_from(["zedc", "run", "--interp", "--debug-nan-origin", nan_s])
            .unwrap();
    assert!(
        crate::commands::execute_target(run_interp_nan)
            .unwrap()
            .contains("NaN")
    );
    // Cover fallback lines of `pkg_commands::report_nan_origin` when `inspect_nan_origin_unit` fails (errored unit).
    let err_unit = zed_driver::compile_source(
        "err_nan.zed",
        "main() -> int = true;\n",
        zed_driver::CompileConfig::default(),
    )
    .unwrap();
    crate::pkg_commands::report_nan_origin(Path::new("err_nan.zed"), &err_unit, "NaN");
    crate::pkg_commands::report_nan_origin(Path::new("err_nan.zed"), &err_unit, "42");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cpu_tiers_enforces_verify_pins_and_manifest_caps() {
    use clap::Parser;
    let dir = std::env::temp_dir().join(format!("zedc_cpu_tiers_policy_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("zed.manifest"), "version = \"1.0.0\";\n").unwrap();
    let main_src = dir.join("main.zed");
    fs::write(
        &main_src,
        "main(m: MainArgs) -> int = { m.stdout <- \"hi\"; 0 };\n",
    )
    .unwrap();
    let out_bin = dir.join("app_tier");
    let main_s = main_src.to_str().unwrap();
    let out_s = out_bin.to_str().unwrap();

    // 1. `--verify-pins` with `--cpu-tiers` must fail closed when `zed.pins` is tampered.
    fs::write(dir.join("zed.pins"), "bogus_tampered_pins_file\n").unwrap();
    let cli_pins = crate::Cli::try_parse_from([
        "zedc",
        "build",
        "--verify-pins",
        "--cpu-tiers",
        "baseline",
        main_s,
        "-o",
        out_s,
    ])
    .unwrap();
    assert!(
        crate::commands::execute_target(cli_pins).is_err(),
        "expected `--verify-pins --cpu-tiers` to fail closed on tampered zed.pins"
    );
    let _ = fs::remove_file(dir.join("zed.pins"));

    // 2. Without `grants = "main: stdio;";`, `zed.manifest` denies `stdio` fail-closed.
    let cli_denied = crate::Cli::try_parse_from([
        "zedc",
        "build",
        "--cpu-tiers",
        "baseline",
        main_s,
        "-o",
        out_s,
    ])
    .unwrap();
    let denied_err = crate::commands::execute_target(cli_denied).unwrap_err();
    assert!(
        denied_err.to_string().contains("E_CAP_UNGRANTED"),
        "expected E_CAP_UNGRANTED under manifest without stdio grant, got: {denied_err}"
    );

    // 3. Granting `stdio` in `zed.manifest` allows `--cpu-tiers` build and execution.
    fs::write(
        dir.join("zed.manifest"),
        "version = \"1.0.0\";\ngrants = \"main: stdio;\";\n",
    )
    .unwrap();
    let cli_ok = crate::Cli::try_parse_from([
        "zedc",
        "build",
        "--cpu-tiers",
        "baseline",
        main_s,
        "-o",
        out_s,
    ])
    .unwrap();
    crate::commands::execute_target(cli_ok).unwrap();
    let run_out = std::process::Command::new(&out_bin).output().unwrap();
    assert!(run_out.status.success());
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "hi");

    // 4. Exercise `--debug-info --no-dwarf` conflict, empty `-o`, and `report_nan_origin` fallback.
    let cli_conflict = crate::Cli::try_parse_from([
        "zedc",
        "build",
        "--debug-info",
        "--no-dwarf",
        main_s,
        "-o",
        out_s,
    ])
    .unwrap();
    assert!(crate::commands::execute_target(cli_conflict).is_err());
    let cli_empty_o = crate::Cli::try_parse_from(["zedc", "build", main_s, "-o", ""]).unwrap();
    assert!(crate::commands::execute_target(cli_empty_o).is_err());
    let err_unit = zed_driver::compile_source(
        "err_nan_tier.zed",
        "main() -> int = true;\n",
        zed_driver::CompileConfig::default(),
    )
    .unwrap();
    crate::pkg_commands::report_nan_origin(Path::new("err_nan_tier.zed"), &err_unit, "NaN");
    crate::pkg_commands::report_nan_origin(Path::new("err_nan_tier.zed"), &err_unit, "42");
    // 5. Exercise `--target` validation blocker, `--debug`, `--c-library --remarks`, and `--json`.
    let cli_bad_tgt = crate::Cli::try_parse_from([
        "zedc",
        "build",
        "--target",
        "bogus_target",
        main_s,
        "-o",
        out_s,
    ])
    .unwrap();
    assert!(crate::commands::execute_target(cli_bad_tgt).is_err());
    let cli_dbg =
        crate::Cli::try_parse_from(["zedc", "build", "--debug", main_s, "-o", out_s]).unwrap();
    assert!(crate::commands::execute_target(cli_dbg).is_ok());
    let clib_src = dir.join("exp_c.zed");
    fs::write(
        &clib_src,
        "@export(\"c\")\nadd_c(a: i16, b: i16) -> i64 = a + b;\nmain() -> int = 0;\n",
    )
    .unwrap();
    let clib_out = dir.join("exp_c.a");
    let cli_clib = crate::Cli::try_parse_from([
        "zedc",
        "build",
        "--c-library",
        "--remarks",
        "all",
        clib_src.to_str().unwrap(),
        "-o",
        clib_out.to_str().unwrap(),
    ])
    .unwrap();
    assert!(crate::commands::execute_target(cli_clib).is_ok());
    let cli_clib_json = crate::Cli::try_parse_from([
        "zedc",
        "build",
        "--json",
        "--c-library",
        "--remarks",
        "all",
        clib_src.to_str().unwrap(),
        "-o",
        clib_out.to_str().unwrap(),
    ])
    .unwrap();
    assert!(crate::commands::execute_target(cli_clib_json).is_ok());
    let _ = fs::remove_dir_all(&dir);
}
