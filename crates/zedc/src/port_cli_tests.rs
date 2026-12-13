//! Focused unit tests for `port_cli` covering manifest-preserved stack depth
//! (`resolve_run_policy`) and replay execution with `debug_nan_origin = false`.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    CompileConfig, DEFAULT_STACK_LIMIT, MiddleEndLevel, PackageConfig, SyntaxMode,
    compile_source_with_mode, compile_workspace_file,
};

use super::{RunPortArgs, resolve_run_policy, run_with_port_mode};
use crate::commands::RunArgs;

static PORT_CLI_SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = PORT_CLI_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zedc-port-cli-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).expect("create temp dir");
    d
}

#[test]
fn port_cli_preserves_manifest_stack_depth_and_replays_without_nan_origin() -> anyhow::Result<()> {
    let dir = tmp_dir("manifest_stack");
    fs::write(
        dir.join("zed.manifest"),
        "version = \"0.1.0\";\noptions = \"max_stack_depth_128\";\n",
    )?;
    let app = dir.join("app.zed");
    fs::write(&app, "main() -> int = 42;\n")?;

    let mut ws = compile_workspace_file(&app, PackageConfig::default())?;
    if let Some(m) = ws.workspace.as_mut().and_then(|w| w.manifest.as_mut()) {
        m.options.push("max_stack_depth_128".to_owned());
    }
    // When stack_limit == DEFAULT_STACK_LIMIT and manifest already sets max_stack_depth,
    // resolve_run_policy preserves the manifest limit instead of overwriting it.
    let policy = resolve_run_policy(&ws, DEFAULT_STACK_LIMIT, &RunPortArgs::default());
    assert_eq!(policy.main_limits.max_stack_depth, Some(128));

    // Record a clean replay log, then replay with debug_nan_origin = false.
    let unit = compile_source_with_mode(
        "app.zed",
        "main() -> int = 42;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    let log_path = dir.join("clean.rlog");
    let rec_args = RunArgs {
        file: &app,
        stack_limit: 4096,
        replay_record: Some(&log_path),
        port: RunPortArgs {
            mock_ports: true,
            ..RunPortArgs::default()
        },
        opt: zed_codegen::OptLevel::Fast,
        middle_end: MiddleEndLevel::Off,
        enable_proof_opts: false,
        remarks: None,
        deny_warnings: false,
        syntax_mode: SyntaxMode::Legacy,
        interp: false,
        diff_interp: false,
        debug_nan_origin: false,
        cli_args: &[],
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let rec_out = run_with_port_mode(&unit, &rec_args, &policy, |_| {})?;
    assert_eq!(rec_out, "42");

    let rep_args = RunArgs {
        file: &app,
        stack_limit: 4096,
        replay_record: None,
        port: RunPortArgs {
            replay_log: Some(log_path),
            ..RunPortArgs::default()
        },
        opt: zed_codegen::OptLevel::Fast,
        middle_end: MiddleEndLevel::Off,
        enable_proof_opts: false,
        remarks: None,
        deny_warnings: false,
        syntax_mode: SyntaxMode::Legacy,
        interp: false,
        diff_interp: false,
        debug_nan_origin: false,
        cli_args: &[],
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let mut nan_called = false;
    let rep_out = run_with_port_mode(&unit, &rep_args, &policy, |_| nan_called = true)?;
    assert_eq!(rep_out, "42");
    assert!(!nan_called);

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
