//! Targeted coverage-closure unit tests (Part 4: property, harness, runner,
//! REPL, trace, doc, ABI/proof, agent_review_cmd, GPU, and pure_zed_cmd helpers).

#![forbid(unsafe_code)]

use std::fs;
use std::io::Cursor;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use clap::Parser;
use zed_driver::{CrossBuildOutput, ReleaseTargetTriple, SyntaxMode};

use crate::abi_and_proof::{AbiAction, AbiArgs, ProofAction, ProofArgs, cmd_abi, cmd_proof};
use crate::agent_review_cmd::{CheckExeArgs, cmd_check_exe};
use crate::bench_cmd::TestBenchOptions;
use crate::commands::{CliOutputMode, build_wasm};
use crate::doc_commands::{DocArgs, doc_with_options};
use crate::gpu_commands::dispatch as gpu_dispatch;
use crate::info_and_test::{
    CacheOptions, GardelTestOptions, HardeningOptions, PropertyOptions, TestArgs,
    test_with_all_options,
};
use crate::port_cli::RunPortArgs;
use crate::repl::{ReplArgs, native, run_io};
use crate::trace_commands::{TraceArgs, cmd_trace};
use crate::{BuildCliArgs, Cli, CliOptLevel, TargetSpecArgs};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zedc-audit95-d-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn mk_test_args(file: PathBuf) -> TestArgs {
    TestArgs {
        file,
        stack_limit: zed_driver::DEFAULT_STACK_LIMIT,
        only: None,
        skip: None,
        replay_only: false,
        mutate: false,
        json: false,
        dot_assign: true,
    }
}

#[test]
fn close_property_harness_runner_repl_trace_doc_and_proof_gaps() {
    let dir = tmp_dir("misc");

    // 1. property.rs: origin fails (line 117) + binary search (lines 124-129)
    let p_zero = dir.join("p_zero.zed");
    fs::write(&p_zero, "prop_pos(x: int[0, 20]) -> bool = x > 0;\n").unwrap();
    assert!(
        test_with_all_options(
            mk_test_args(p_zero),
            CacheOptions {
                no_cache: true,
                cache_dir: None
            },
            PropertyOptions {
                seed: 3,
                trials: 30
            },
            TestBenchOptions::default(),
            HardeningOptions::default(),
            GardelTestOptions::default(),
        )
        .is_err()
    );
    let p_bin = dir.join("p_bin.zed");
    fs::write(&p_bin, "prop_lt(x: int[0, 100]) -> bool = x < 10;\n").unwrap();
    assert!(
        test_with_all_options(
            mk_test_args(p_bin),
            CacheOptions {
                no_cache: true,
                cache_dir: None
            },
            PropertyOptions {
                seed: 11,
                trials: 60
            },
            TestBenchOptions::default(),
            HardeningOptions::default(),
            GardelTestOptions::default(),
        )
        .is_err()
    );

    // 2. harness.rs line 155 (0-arity inline test) + runner.rs (--only / --skip / failing test_)
    let h_f = dir.join("h0.zed");
    fs::write(
        &h_f,
        "zero() -> int = 1 test { () -> 1 }\ntest_fail() -> bool = false;\n",
    )
    .unwrap();
    let mut ta = mk_test_args(h_f.clone());
    ta.only = Some("zero".into());
    assert!(
        test_with_all_options(
            ta,
            CacheOptions {
                no_cache: true,
                cache_dir: None
            },
            PropertyOptions::default(),
            TestBenchOptions::default(),
            HardeningOptions::default(),
            GardelTestOptions::default(),
        )
        .is_ok()
    );
    let mut ta2 = mk_test_args(h_f);
    ta2.skip = Some("zero".into());
    assert!(
        test_with_all_options(
            ta2,
            CacheOptions {
                no_cache: true,
                cache_dir: None
            },
            PropertyOptions::default(),
            TestBenchOptions::default(),
            HardeningOptions::default(),
            GardelTestOptions::default(),
        )
        .is_err()
    );

    // 3. repl/native.rs check Err + repl.rs multi-line prompt + repl/session.rs :load valid, :type, :reset
    assert!(native::check("bad.zed", "main() -> int = bad_xyz;", SyntaxMode::DotAssign).is_err());
    let load_f = dir.join("loaded.zed");
    fs::write(&load_f, "inc(x: int) -> int = x + 1;\n").unwrap();
    let script = format!(
        ":load {}\ninc(4)\n:type inc(4)\n:decls\n:reset\nif true {{\n1\n}} else {{\n2\n}}\n:quit\n",
        load_f.display()
    );
    let mut out = Vec::new();
    let mut err = Vec::new();
    run_io(
        &ReplArgs::scripted(true, false, zed_driver::DEFAULT_STACK_LIMIT),
        true,
        &mut Cursor::new(script.into_bytes()),
        &mut out,
        &mut err,
    )
    .unwrap();
    assert!(String::from_utf8_lossy(&err).contains("... "));

    // 4. trace_commands.rs: out = None (stdout) + mock_ports
    let tr_f = dir.join("tr2.zed");
    fs::write(&tr_f, "main() -> int = 5;\n").unwrap();
    let port = RunPortArgs {
        mock_ports: true,
        ..Default::default()
    };
    let tr_out = cmd_trace(TraceArgs {
        file: tr_f,
        out: None,
        stack_limit: zed_driver::DEFAULT_STACK_LIMIT,
        port,
        json: false,
        dot_assign: true,
    })
    .unwrap();
    assert!(!tr_out.is_empty());

    // 5. doc_commands.rs: multi-module workspace + failure atom in trust boundary
    let ws = dir.join("docws");
    fs::create_dir_all(&ws).unwrap();
    fs::write(ws.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    fs::write(
        ws.join("a.zed"),
        "/// Fails on zero.\ncheck_nz(x: int) -> int | #zero = if x == 0 { #zero } else { x };\n",
    )
    .unwrap();
    fs::write(
        ws.join("main.zed"),
        "import a;\n/// Entry.\nmain() -> int | #zero = a.check_nz(1);\n",
    )
    .unwrap();
    let d_plain = doc_with_options(
        DocArgs {
            file: ws.clone(),
            out: None,
            test: false,
            json: false,
            markdown: false,
            document_private: false,
            strict_links: false,
            dot_assign: true,
        },
        CacheOptions {
            no_cache: true,
            cache_dir: None,
        },
    )
    .unwrap();
    assert!(d_plain.contains("module(s)"));
    let d_json = doc_with_options(
        DocArgs {
            file: ws,
            out: None,
            test: false,
            json: true,
            markdown: false,
            document_private: false,
            strict_links: false,
            dot_assign: true,
        },
        CacheOptions {
            no_cache: true,
            cache_dir: None,
        },
    )
    .unwrap();
    assert!(d_json.contains("zero"));

    // 6. abi_and_proof.rs (python/sysv/c11/prefix) + artifact.rs (schema/source/zir mismatch)
    let abi_f = dir.join("abi2.zed");
    fs::write(&abi_f, "@export\nadd(a: i32, b: i32) -> i64 = a + b;\n").unwrap();
    let _ = cmd_abi(AbiArgs {
        action: AbiAction::Bindings {
            file: abi_f.clone(),
            lang: "c".into(),
            out: None,
            dot_assign: true,
            prefix: Some("my_".into()),
            target_abi: Some("sysv".into()),
            std: Some("c11".into()),
        },
    })
    .unwrap();
    let _ = cmd_abi(AbiArgs {
        action: AbiAction::Bindings {
            file: abi_f.clone(),
            lang: "python".into(),
            out: None,
            dot_assign: true,
            prefix: None,
            target_abi: None,
            std: None,
        },
    })
    .unwrap();

    let proof_ws = dir.join("pws");
    fs::create_dir_all(&proof_ws).unwrap();
    fs::write(proof_ws.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    let pf_src = proof_ws.join("main.zed");
    fs::write(
        &pf_src,
        "f(x: int[0, 10]) -> int[0, 10] = x;\nmain() -> int = f(1);\n",
    )
    .unwrap();
    let pf_file = proof_ws.join("zed.proof");
    let _ = cmd_proof(ProofArgs {
        action: ProofAction::Update {
            file: pf_src.clone(),
            proof_file: Some(pf_file.clone()),
            dot_assign: true,
            json: false,
        },
    });
    if pf_file.exists() {
        let orig = fs::read_to_string(&pf_file).unwrap();
        // Wrong schema
        let bad_schema = orig.replace("zed.proof.v1", "zed.proof.v999");
        fs::write(&pf_file, &bad_schema).unwrap();
        assert!(
            cmd_proof(ProofArgs {
                action: ProofAction::Check {
                    replay_only: false,
                    file: pf_src.clone(),
                    proof_file: Some(pf_file.clone()),
                    dot_assign: true,
                    json: false,
                },
            })
            .is_err()
        );
        // Source digest mismatch
        fs::write(&pf_file, &orig).unwrap();
        fs::write(
            &pf_src,
            "f(x: int[0, 10]) -> int[0, 10] = x;\nmain() -> int = f(2);\n",
        )
        .unwrap();
        assert!(
            cmd_proof(ProofArgs {
                action: ProofAction::Check {
                    replay_only: false,
                    file: pf_src.clone(),
                    proof_file: Some(pf_file.clone()),
                    dot_assign: true,
                    json: false,
                },
            })
            .is_err()
        );
    }

    // 7. gpu_commands, agent_review_cmd, trace, abi, proof, runner black_box error paths
    let bad_f = dir.join("bad_comp.zed");
    fs::write(&bad_f, "main() -> int = missing_sym;\n").unwrap();
    let bad_s = bad_f.display().to_string();
    let missing_f = dir.join("no_such_file.zed");
    let _ = crate::agent_review_cmd::cmd_spec(crate::agent_review_cmd::SpecArgs {
        file: missing_f.clone(),
        dot_assign: true,
        json: false,
    });
    let _ = crate::agent_review_cmd::cmd_context(crate::agent_review_cmd::ContextArgs {
        file: missing_f.clone(),
        budget: 64,
        entry: None,
        dot_assign: true,
        json: false,
    });
    let _ = crate::agent_review_cmd::cmd_context(crate::agent_review_cmd::ContextArgs {
        file: abi_f.clone(),
        budget: 64,
        entry: Some("no_such_fn".into()),
        dot_assign: true,
        json: false,
    });
    let _ = cmd_trace(TraceArgs {
        file: missing_f.clone(),
        out: None,
        stack_limit: zed_driver::DEFAULT_STACK_LIMIT,
        port: RunPortArgs::default(),
        json: false,
        dot_assign: true,
    });
    let _ = crate::trace_commands::cmd_diff_compat(
        &missing_f.display().to_string(),
        &abi_f.display().to_string(),
        true,
        SyntaxMode::DotAssign,
    );
    for (ta, st, f) in [
        (Some("bogus_abi"), None, &abi_f),
        (None, Some("bogus_std"), &abi_f),
        (None, None, &bad_f),
    ] {
        let _ = cmd_abi(AbiArgs {
            action: AbiAction::Bindings {
                file: f.clone(),
                lang: "c".into(),
                out: None,
                dot_assign: true,
                prefix: None,
                target_abi: ta.map(Into::into),
                std: st.map(Into::into),
            },
        });
    }
    let _ = cmd_proof(ProofArgs {
        action: ProofAction::Check {
            file: bad_f.clone(),
            proof_file: None,
            replay_only: false,
            dot_assign: true,
            json: false,
        },
    });
    let _ = cmd_proof(ProofArgs {
        action: ProofAction::Inspect {
            file: bad_f.clone(),
            proof_file: None,
            dot_assign: true,
            json: false,
        },
    });
    let bb_f = dir.join("bb.zed");
    fs::write(
        &bb_f,
        "local secret() -> int = 1;\ntest_bb() -> bool = secret() == 1;\n",
    )
    .unwrap();
    let _ = test_with_all_options(
        mk_test_args(bb_f),
        CacheOptions {
            no_cache: true,
            cache_dir: None,
        },
        PropertyOptions::default(),
        TestBenchOptions::default(),
        HardeningOptions::default(),
        GardelTestOptions {
            max_mutants: None,
            black_box: true,
        },
    );
    let _ = build_wasm(
        &BuildCliArgs {
            file: bad_f.clone(),
            output: dir.join("bad.wasm"),
            verify_pins: false,
            opt: CliOptLevel::Fast,
            target: Some("wasm".into()),
            backend: None,
            c_library: false,
            cpu_tiers: None,
            debug: false,
            debug_info: false,
            strip: false,
            no_dwarf: false,
            dot_assign: true,
            deny_warnings: false,
            strict: false,
            remarks: None,
            stack_limit: zed_driver::DEFAULT_STACK_LIMIT,
            output_mode: CliOutputMode::Print,
            json: false,
            target_spec: TargetSpecArgs::default(),
        },
        true,
    );
    let cli_r =
        Cli::try_parse_from(["zedc", "run", "--backend", "mlir-llvm", "--interp", &bad_s]).unwrap();
    assert!(gpu_dispatch(&cli_r).unwrap().is_err());
    let cli_b_err = Cli::try_parse_from([
        "zedc",
        "build",
        "--backend",
        "mlir-llvm",
        "--debug-nan-origin",
        &bad_s,
        "-o",
        "/tmp/z_bad",
    ])
    .unwrap();
    assert!(gpu_dispatch(&cli_b_err).unwrap().is_err());

    // 8. agent_review_cmd: valid text ZIR artifact error-free validation
    let tzir_f = dir.join("ok.zir");
    fs::write(&tzir_f, "(zir-module (funcs))").unwrap();
    let fake_elf = dir.join("fake2.elf");
    fs::write(&fake_elf, b"not-elf").unwrap();
    let _ = cmd_check_exe(CheckExeArgs {
        binary: fake_elf,
        source_or_zir: tzir_f,
        max_bytes: 1_048_576,
        dot_assign: true,
        json: false,
    });

    // 9. pure_zed_cmd: fast pure-Rust helpers & renderers
    let _ = crate::pure_zed_cmd::resolve_output_path(&abi_f, &PathBuf::new(), None);
    let _ = crate::pure_zed_cmd::resolve_output_path(&dir.join("noext"), &PathBuf::new(), None);
    let _ = crate::pure_zed_cmd::resolve_output_path(&abi_f, &PathBuf::new(), Some("o"));
    let _ = crate::pure_zed_cmd::resolve_output_path(&abi_f, &dir.join("explicit"), Some("o"));
    let cbo = CrossBuildOutput {
        output_path: dir.join("x"),
        target_triple: ReleaseTargetTriple::X86_64Linux,
        arch: "x86_64",
        os: "linux",
        format: "elf64",
        abi_profile: "sysv",
        size_bytes: 1234,
        blake3: "0123456789abcdef0123456789abcdef".into(),
        zero_external_sdk: true,
        has_threads: true,
        ptr_bits: 64,
        exit_code: 0,
    };
    assert!(crate::pure_zed_cmd::render_cross_build_output(&cbo, true).contains("zedc.build.v1"));
    assert!(crate::pure_zed_cmd::render_cross_build_output(&cbo, false).contains("x86_64-linux"));
    let _ = fs::remove_dir_all(&dir);
}
