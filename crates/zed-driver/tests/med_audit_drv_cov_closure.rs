//! Coverage closure integration tests for `zed_driver::oracle_cli`,
//! `zed_driver::workspace_ext`, and `zed_driver::pipeline_aot`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    BuildConfig, CompileConfig, MainLimits, OracleConfig, PackageConfig, RunConfig, SyntaxMode,
    build_aot, compile_source, compile_workspace_file, discover_libzed_root,
    link_workspace_to_source, load_workspace_from_file, run_jit_with_cli_args,
    verify_cli_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_tmp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    static SEQ: AtomicU64 = AtomicU64::new(1);
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "zed_med_drv_closure_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn oracle_cli_stack_depth_oom_fuel_trap_and_non_suppressed_return() -> TestRes {
    // 1. 1-arg CLI entry returning `Utf8String` -> `classify_cli_exit` `(0, false)` arm
    //    AND `config.main_limits.max_stack_depth = Some(32)` arm!
    let str_src = r#"
main(m: MainArgs) -> Utf8String = m.args[1] else #outOfBounds -> "fallback";
"#;
    let str_unit = compile_source("cli_str.zed", str_src, CompileConfig::default())?;
    let stack_cfg = RunConfig {
        main_limits: MainLimits {
            max_stack_depth: Some(32),
            ..MainLimits::unbounded()
        },
        ..RunConfig::default()
    };
    let out = run_jit_with_cli_args(&str_unit, &stack_cfg, &["prog", "hello"], None)?;
    assert!(out.cli_entry);
    assert_eq!(out.exit_code, 0);
    assert!(!out.suppress_return_print);
    assert_eq!(out.run.live_objects, 0);

    // 2. Tiny `max_heap_bytes` triggers `alloc_jit_main_args` OOM in `run_jit_with_cli_args`.
    let oom_cfg = RunConfig {
        main_limits: MainLimits {
            max_heap_bytes: Some(16),
            ..MainLimits::unbounded()
        },
        ..RunConfig::default()
    };
    assert!(
        run_jit_with_cli_args(
            &str_unit,
            &oom_cfg,
            &["prog", "long_argument_payload"],
            None
        )
        .is_err()
    );

    // 3. 2-arg `main(a: int, b: int)` and closure-returning `main(m: MainArgs)` make
    //    `call_by_name_owned` return `Err`, exercising `res?` after releasing `main_args`.
    let bad_2arg = compile_source(
        "cli_bad2.zed",
        "main(a: int, b: int) -> int = a + b;\n",
        CompileConfig::default(),
    )?;
    assert!(run_jit_with_cli_args(&bad_2arg, &RunConfig::default(), &["prog"], None).is_err());

    let clos_unit = compile_source(
        "cli_clos.zed",
        "main(m: MainArgs) -> (int -> int) = (x: int) -> x + 1;\n",
        CompileConfig::default(),
    )?;
    assert!(run_jit_with_cli_args(&clos_unit, &RunConfig::default(), &["prog"], None).is_err());
    Ok(())
}

#[test]
fn oracle_cli_stdio_unstripped_pre_pe_oom_nul_tag_and_bigint_exit() -> TestRes {
    // 1. 4-way CLI parity with both stdout + stderr writes, non-zero exit code, and `strip_aot = false`.
    let stdio_src = r#"
main(m: MainArgs) -> int = {
  msg = m.args[1] else #outOfBounds -> "none";
  m.stdout <- msg;
  m.stderr <- "warn";
  5
};
"#;
    let unstripped_cfg = OracleConfig {
        strip_aot: false,
        ..OracleConfig::default()
    };
    let rep = verify_cli_differential_with_mode(
        "cli_stdio_dwarf",
        stdio_src,
        &["prog", "payload"],
        &unstripped_cfg,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.exit_code, 5);
    assert_eq!(rep.aot_stdout, b"payload");
    assert_eq!(rep.aot_stderr, b"warn");

    // 2. `eval_kernel_cli` succeeds while `run_jit_captured(..., false)` fails on OOM (line 344 `?`).
    let oom_oracle = OracleConfig {
        main_limits: MainLimits {
            max_heap_bytes: Some(16),
            ..MainLimits::unbounded()
        },
        ..OracleConfig::default()
    };
    assert!(
        verify_cli_differential_with_mode(
            "cli_pre_pe_oom",
            "main(m: MainArgs) -> int = 0;\n",
            &["prog", "arg_that_exceeds_sixteen_bytes"],
            &oom_oracle,
            SyntaxMode::DotAssign,
        )
        .is_err()
    );

    // 3. NUL byte in `tag` fails at `TempDirGuard::new(tag)?` after kernel + JIT succeed.
    assert!(
        verify_cli_differential_with_mode(
            "bad\0tag",
            "main(m: MainArgs) -> int = 0;\n",
            &["prog"],
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )
        .is_err()
    );

    // 4. BigInt return exercises `n.to_i64().unwrap_or(0)` `None` fallback in `eval_kernel_cli`.
    let _ = verify_cli_differential_with_mode(
        "cli_bigint_ret",
        "main(m: MainArgs) -> int = 99999999999999999999999999999;\n",
        &["prog"],
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    );

    // 5. `build_aot` on `"/"` exercises `staging_output_path` default stem `"zedc_out"`.
    let tiny = compile_source(
        "root_out.zed",
        "main() -> int = 1;\n",
        CompileConfig::default(),
    )?;
    assert!(build_aot(&tiny, &BuildConfig::new("/")).is_err());
    Ok(())
}

#[test]
fn workspace_ext_pruning_bind_pat_and_missing_libzed_diagnostics() -> TestRes {
    // Non-existent package root discovery via public `discover_libzed_root`.
    let _ = discover_libzed_root(Path::new("/zed_nonexistent_public_pkg_xyz/sub"));

    let dir = mk_tmp_dir("ws_bind_pat")?;
    let app = dir.join("app");
    let lib_core = dir.join("libzed").join("src").join("core");
    fs::create_dir_all(&app)?;
    fs::create_dir_all(&lib_core)?;
    fs::write(app.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.join("libzed").join("zed.manifest"),
        "version = \"0.1.0\";\n",
    )?;
    fs::write(
        lib_core.join("util.zed"),
        r#"
LIVE_CONST: int = 10;
DEAD_CONST: int = 999;
struct Tag { v: int }
unpack_tag(t: Tag) -> int = match t {
  Tag(v:) -> v + LIVE_CONST,
};
dead_helper(x: int) -> int = x + DEAD_CONST;
"#,
    )?;
    fs::write(
        app.join("main.zed"),
        r#"
import libzed.core.util.{Tag, unpack_tag};
main() -> int = unpack_tag(Tag(v: 5));
"#,
    )?;
    let pkg_cfg = PackageConfig {
        ignore_env_libzed: true,
        ..PackageConfig::default()
    };
    let cws = compile_workspace_file(&app.join("main.zed"), pkg_cfg)?;
    assert!(!cws.diagnostics.has_errors(), "{:?}", cws.diagnostics);
    let ws = cws.workspace.as_ref().ok_or("missing workspace")?;
    let linked = link_workspace_to_source(ws);
    assert!(linked.contains("LIVE_CONST"));
    assert!(!linked.contains("DEAD_CONST"));
    assert!(!linked.contains("dead_helper"));

    // Missing `libzed` module triggers `expected_dep_display` diagnostic formatting.
    let miss = app.join("missing_mod.zed");
    fs::write(
        &miss,
        "import libzed.core.does_not_exist;\nmain() -> int = 0;\n",
    )?;
    let loaded_miss = load_workspace_from_file(&miss, &pkg_cfg)?;
    assert!(loaded_miss.has_errors());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
