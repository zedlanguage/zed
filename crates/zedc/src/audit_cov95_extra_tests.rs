//! Coverage-closure unit tests for `crates/zedc` (Part 2: property shrinking &
//! finite domains, doc caching & `@docHidden`, diff nominal/interface/bind,
//! multi-unit cover/harness remap, REPL IO, ABI bindings & artifact errors, trace).

#![forbid(unsafe_code)]

use std::fs;
use std::io::Cursor;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};

use crate::abi_and_proof::{AbiAction, AbiArgs, cmd_abi};
use crate::bench_cmd::TestBenchOptions;
use crate::cover_and_ports::{CoverArgs, bench_cover_probes, cmd_cover};
use crate::diff_commands::{DiffArgs, DiffExtraOptions, cmd_diff_with_options};
use crate::doc_commands::{DocArgs, doc_with_options, has_doc_hidden};
use crate::info_and_test::verdict::{bench_verdict_index, bench_verdict_lookup};
use crate::info_and_test::{
    CacheOptions, GardelTestOptions, HardeningOptions, PropertyOptions, TestArgs,
    test_with_all_options,
};
use crate::port_cli::RunPortArgs;
use crate::repl::{ReplArgs, bench_repl_session, run_io};
use crate::trace_commands::{TraceArgs, cmd_trace};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zedc-audit95-b-{tag}-{}-{n}", std::process::id()));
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
fn property_shrinking_finite_domain_and_error_paths() {
    let dir = tmp_dir("prop");

    // 1. Failing property where origin (0) passes so binary-search shrink runs
    let shrink_f = dir.join("shrink.zed");
    fs::write(&shrink_f, "prop_lt5(x: int[0, 100]) -> bool = x < 5;\n").unwrap();
    let res = test_with_all_options(
        mk_test_args(shrink_f.clone()),
        CacheOptions {
            no_cache: true,
            cache_dir: None,
        },
        PropertyOptions {
            seed: 7,
            trials: 40,
        },
        TestBenchOptions::default(),
        HardeningOptions::default(),
        GardelTestOptions::default(),
    );
    assert!(res.is_err());

    // 2. --trials 0 error
    let zero_err = test_with_all_options(
        mk_test_args(shrink_f),
        CacheOptions {
            no_cache: true,
            cache_dir: None,
        },
        PropertyOptions { seed: 0, trials: 0 },
        TestBenchOptions::default(),
        HardeningOptions::default(),
        GardelTestOptions::default(),
    );
    assert!(zero_err.is_err());

    // 3. Passing property with cached second run + finite-set domain
    let fin_f = dir.join("finite.zed");
    fs::write(&fin_f, "prop_fin(x: 1 | 2 | 3) -> bool = x >= 1;\n").unwrap();
    let cache_dir = dir.join("vcache");
    for _ in 0..2 {
        let out = test_with_all_options(
            mk_test_args(fin_f.clone()),
            CacheOptions {
                no_cache: false,
                cache_dir: Some(cache_dir.clone()),
            },
            PropertyOptions {
                seed: 1,
                trials: 10,
            },
            TestBenchOptions::default(),
            HardeningOptions::default(),
            GardelTestOptions::default(),
        )
        .unwrap();
        assert!(out.contains("prop_fin"));
    }

    // 4. Non-int param error
    let non_int = dir.join("non_int.zed");
    fs::write(&non_int, "prop_str(s: string) -> bool = true;\n").unwrap();
    assert!(
        test_with_all_options(
            mk_test_args(non_int),
            CacheOptions {
                no_cache: true,
                cache_dir: None,
            },
            PropertyOptions { seed: 0, trials: 5 },
            TestBenchOptions::default(),
            HardeningOptions::default(),
            GardelTestOptions::default(),
        )
        .is_err()
    );

    // 5. Non-bool return error
    let non_bool = dir.join("non_bool.zed");
    fs::write(&non_bool, "prop_num(x: int[0, 5]) -> int = x;\n").unwrap();
    assert!(
        test_with_all_options(
            mk_test_args(non_bool),
            CacheOptions {
                no_cache: true,
                cache_dir: None,
            },
            PropertyOptions { seed: 0, trials: 5 },
            TestBenchOptions::default(),
            HardeningOptions::default(),
            GardelTestOptions::default(),
        )
        .is_err()
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn doc_caching_doc_hidden_and_diff_nominal_coverage() {
    let dir = tmp_dir("doc_diff");
    let doc_f = dir.join("lib.zed");
    fs::write(
        &doc_f,
        "/// Adds one.\n///\n/// ```zed\n/// main() -> int = 1 + 1;\n/// ```\n/// {@eval 1 + 2}\nadd1(x: int) -> int = x + 1;\n\n@docHidden\nhidden() -> int = 0;\n",
    )
    .unwrap();

    // has_doc_hidden == true
    let compiled = compile_source_with_mode(
        "lib.zed",
        &fs::read_to_string(&doc_f).unwrap(),
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .unwrap();
    let parsed = &compiled.staged.parsed;
    assert!(
        parsed
            .top_decls
            .iter()
            .any(|&d| has_doc_hidden(&parsed.arena, d, &compiled.interner))
    );

    // doc_with_options with --test --out --json --document-private twice to hit verify_cached
    let out_site = dir.join("site");
    let cache_dir = dir.join("dcache");
    for _ in 0..2 {
        let j = doc_with_options(
            DocArgs {
                file: doc_f.clone(),
                out: Some(out_site.clone()),
                test: true,
                json: true,
                markdown: false,
                document_private: true,
                strict_links: false,
                dot_assign: true,
            },
            CacheOptions {
                no_cache: false,
                cache_dir: Some(cache_dir.clone()),
            },
        )
        .unwrap();
        assert!(j.contains("zedc.doc.v1"));
    }
    let plain = doc_with_options(
        DocArgs {
            file: doc_f,
            out: Some(out_site),
            test: true,
            json: false,
            markdown: false,
            document_private: true,
            strict_links: false,
            dot_assign: true,
        },
        CacheOptions {
            no_cache: false,
            cache_dir: Some(cache_dir),
        },
    )
    .unwrap();
    assert!(plain.contains("site"));

    // diff_commands: Bind (Name + Wild), Struct, TypeAlias, Interface (Field + Law + Import)
    let old_f = dir.join("old.zed");
    let new_f = dir.join("new.zed");
    fs::write(
        &old_f,
        "type Alias = int;\nstruct Pt { x: int }\ninterface Base { eq: (int, int) -> bool }\ninterface Ord { cmp: (int, int) -> int, import Base, law refl(a: int) = a == a }\nc = 1;\n_ = 2;\n",
    )
    .unwrap();
    fs::write(
        &new_f,
        "type Alias = int;\nstruct Pt { x: int, y: int }\ninterface Base { eq: (int, int) -> bool }\ninterface Ord { cmp: (int, int) -> int, import Base, law refl(a: int) = a == a }\nc = 2;\n_ = 3;\n",
    )
    .unwrap();
    let d_out = cmd_diff_with_options(
        DiffArgs {
            old: old_f.display().to_string(),
            new: Some(new_f),
            impact: false,
            json: false,
            dot_assign: true,
        },
        DiffExtraOptions {
            compat: false,
            dry_run: false,
        },
    )
    .unwrap();
    assert!(d_out.contains("Pt") || d_out.contains("c"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cover_multi_unit_remap_method_tests_and_bench_helpers() {
    let dir = tmp_dir("cover_ws");
    // Bench helper functions exported for PMU benchmarks
    let bench_unit = compile_source_with_mode(
        "b.zed",
        "f(x: int) -> int = if x > 0 { x } else { 0 };\ntest_f() -> bool = f(1) == 1;\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .unwrap();
    let _ = bench_cover_probes(&bench_unit).unwrap();
    let _ = bench_verdict_index(&bench_unit).unwrap();
    let lookup = bench_verdict_lookup(dir.join("vlu"), 4).unwrap();
    assert!(lookup().is_some());
    let mut repl_step = bench_repl_session().unwrap();
    assert!(repl_step().is_ok());
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    fs::write(dir.join("util.zed"), "dbl(x: int) -> int = x + x;\n").unwrap();
    let main_f = dir.join("main.zed");
    fs::write(
        &main_f,
        "import util;\nstruct Counter { n: int }\nCounter.inc(k: int) -> int = this.n + k test { (Counter(n: 1), 2) -> 3 }\nmain(m: MainArgs) -> int = util.dbl(1);\n",
    )
    .unwrap();

    // Multi-unit cover triggers harness::open(..., true) map_locations + runtime::remap + Method probe
    let cov = cmd_cover(CoverArgs {
        file: main_f.clone(),
        json: false,
        dot_assign: true,
    })
    .unwrap();
    assert!(cov.contains("cover"));

    // Single-file main(m: MainArgs) with no tests triggers arity == Some(1) branch in runtime.rs
    let m1 = dir.join("m1.zed");
    fs::write(&m1, "main(m: MainArgs) -> int = 0;\n").unwrap();
    let cov1 = cmd_cover(CoverArgs {
        file: m1,
        json: true,
        dot_assign: true,
    })
    .unwrap();
    assert!(cov1.contains("zedc.cover.v1"));

    // REPL run_io: prompt=true, multi-line EOF flush, plain error, json error, :load error
    let args_plain = ReplArgs::scripted(true, false, zed_driver::DEFAULT_STACK_LIMIT);
    let mut out = Vec::new();
    let mut err = Vec::new();
    run_io(
        &args_plain,
        true,
        &mut Cursor::new(b"1 + 2\n:load /nonexistent_zed_file_xyz.zed\n1 +\n".to_vec()),
        &mut out,
        &mut err,
    )
    .unwrap();
    assert!(String::from_utf8_lossy(&err).contains("zed> "));
    assert!(String::from_utf8_lossy(&out).contains("error:"));

    let args_json = ReplArgs::scripted(true, true, zed_driver::DEFAULT_STACK_LIMIT);
    let mut out_j = Vec::new();
    let mut err_j = Vec::new();
    run_io(
        &args_json,
        false,
        &mut Cursor::new(b"bad_ident_xyz\n:quit\n".to_vec()),
        &mut out_j,
        &mut err_j,
    )
    .unwrap();
    assert!(String::from_utf8_lossy(&out_j).contains("\"ok\":false"));

    // ABI bindings: stdout + --out + unsupported lang error
    let abi_f = dir.join("abi.zed");
    fs::write(&abi_f, "@export\nadd(a: i32, b: i32) -> i64 = a + b;\n").unwrap();
    let bind_stdout = cmd_abi(AbiArgs {
        action: AbiAction::Bindings {
            file: abi_f.clone(),
            lang: "c".into(),
            out: None,
            dot_assign: true,
            prefix: None,
            target_abi: None,
            std: None,
        },
    })
    .unwrap();
    assert!(!bind_stdout.is_empty());
    let bind_out = dir.join("abi.h");
    let bind_file = cmd_abi(AbiArgs {
        action: AbiAction::Bindings {
            file: abi_f.clone(),
            lang: "c".into(),
            out: Some(bind_out.clone()),
            dot_assign: true,
            prefix: None,
            target_abi: None,
            std: None,
        },
    })
    .unwrap();
    assert!(bind_file.contains("wrote") || bind_out.exists());
    assert!(
        cmd_abi(AbiArgs {
            action: AbiAction::Bindings {
                file: abi_f.clone(),
                lang: "cobol".into(),
                out: None,
                dot_assign: true,
                prefix: None,
                target_abi: None,
                std: None,
            },
        })
        .is_err()
    );

    // Trace with plain stdout + --out + --json
    let trace_f = dir.join("tr.zed");
    fs::write(&trace_f, "main() -> int = 7;\n").unwrap();
    let trace_out = dir.join("trace.jsonl");
    let tr = cmd_trace(TraceArgs {
        file: trace_f,
        out: Some(trace_out.clone()),
        stack_limit: zed_driver::DEFAULT_STACK_LIMIT,
        port: RunPortArgs::default(),
        json: true,
        dot_assign: true,
    })
    .unwrap();
    assert!(tr.contains("root") || trace_out.exists());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pure_zed_cmd_fast_cached_stage1_execution() {
    use crate::Cli;
    use crate::commands::execute_target;
    use clap::Parser;
    let dir = tmp_dir("pz_fast_exec");
    let src = dir.join("sum.zed");
    fs::write(&src, "main() -> int = 55;\n").unwrap();
    let bad = dir.join("bad.zed");
    fs::write(&bad, "main( = ;\n").unwrap();
    let (s, b, d) = (
        src.to_str().unwrap(),
        bad.to_str().unwrap(),
        dir.to_str().unwrap(),
    );
    let out = |n: &str| dir.join(n).display().to_string();
    for line in [
        format!(
            "zedc build --backend pure-zed --emit-obj {s} -o {}",
            out("a.o")
        ),
        format!(
            "zedc build --backend pure-zed --emit-obj --json {s} -o {}",
            out("b.o")
        ),
        format!("zedc build --backend pure-zed {s} -o {}", out("app")),
        format!(
            "zedc build --backend pure-zed --json {s} -o {}",
            out("app2")
        ),
        format!(
            "zedc build --backend pure-zed --c-library {s} -o {}",
            out("a.a")
        ),
        format!(
            "zedc build --backend pure-zed --c-library --json {s} -o {}",
            out("b.a")
        ),
        format!("zedc run --backend pure-zed {s}"),
        format!(
            "zedc build --backend pure-zed --target x86_64-linux --emit-obj {s} -o {}",
            out("lx.o")
        ),
    ] {
        let cli = Cli::try_parse_from(line.split_whitespace()).unwrap();
        assert!(execute_target(cli).is_ok(), "line={line}");
    }
    for line in [
        format!(
            "zedc build --backend pure-zed --emit-obj {b} -o {}",
            out("e1.o")
        ),
        format!("zedc build --backend pure-zed --emit-obj {s} -o {d}"),
        format!(
            "zedc build --backend pure-zed --c-library {b} -o {}",
            out("e.a")
        ),
        format!("zedc build --backend pure-zed {b} -o {}", out("e_app")),
        format!("zedc run --backend pure-zed {b}"),
        format!(
            "zedc build --backend pure-zed --target aarch64-linux --emit-obj {b} -o {}",
            out("a64.o")
        ),
        format!(
            "zedc build --backend pure-zed --target aarch64-macos --emit-obj {b} -o {}",
            out("mac.o")
        ),
        format!(
            "zedc build --backend pure-zed --target x86_64-linux --emit-obj {b} -o {}",
            out("e2.o")
        ),
        format!("zedc build --backend pure-zed --target x86_64-linux --emit-obj {s} -o {d}"),
    ] {
        let cli = Cli::try_parse_from(line.split_whitespace()).unwrap();
        assert!(execute_target(cli).is_err(), "line={line}");
    }
    let _ = fs::remove_dir_all(&dir);
}
