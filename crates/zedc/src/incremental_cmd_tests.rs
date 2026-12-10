//! Unit tests for [`super`] incremental dirty-cone `zedc check --incremental`.

#![forbid(unsafe_code)]

use std::fs;

use crate::{CliDiagFormat, CliOptLevel, Command, execute};

#[test]
fn zedc_check_incremental_flag_validates_multi_unit_workspace() -> anyhow::Result<()> {
    let dir = std::env::temp_dir().join(format!("zedc-inc-check-unit-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    fs::write(dir.join("zed.manifest"), "version = \"1.0.0\";\n")?;
    fs::write(dir.join("math.zed"), "double(x: int) -> int = x * 2;\n")?;
    let app = dir.join("app.zed");
    fs::write(&app, "import math;\nmain() -> int = math.double(21);\n")?;

    let out = execute(Command::Check {
        file: app,
        format: CliDiagFormat::Plain,
        json: false,
        fix_plan: false,
        max_safety: None,
        verify_pins: false,
        opt: CliOptLevel::Fast,
        remarks: None,
        deny_warnings: false,
        dot_assign: false,
        incremental: true,
    })?;
    assert!(out.contains("dirty_cone_units=2"), "unexpected out: {out}");
    assert!(
        out.contains("rank_consistent=true"),
        "unexpected out: {out}"
    );

    // Missing file fails closed cleanly (both through `execute` and direct `run_incremental_check`).
    let missing = dir.join("missing.zed");
    let err = execute(Command::Check {
        file: missing.clone(),
        format: CliDiagFormat::Plain,
        json: false,
        fix_plan: false,
        max_safety: None,
        verify_pins: false,
        opt: CliOptLevel::Fast,
        remarks: None,
        deny_warnings: false,
        dot_assign: false,
        incremental: true,
    });
    assert!(err.is_err());

    let ws = zed_driver::compile_workspace_file(
        &dir.join("app.zed"),
        zed_driver::PackageConfig::default(),
    )?;
    assert!(
        super::run_incremental_check(&missing, zed_driver::PackageConfig::default(), &ws).is_err()
    );
    assert!(super::ensure_rank_consistent(false, &missing).is_err());

    // Cover `ws.compiled == None` branch cleanly.
    let mut ws_none = zed_driver::compile_workspace_file(
        &dir.join("app.zed"),
        zed_driver::PackageConfig::default(),
    )?;
    ws_none.compiled = None;
    let none_out = super::run_incremental_check(
        &dir.join("app.zed"),
        zed_driver::PackageConfig::default(),
        &ws_none,
    )?;
    assert!(none_out.contains("dirty_cone_units=2"));

    // Cover `verify_compiled_trace_order` error branch via missing `trace_order_cert`.
    let mut ws_bad_cert = zed_driver::compile_workspace_file(
        &dir.join("app.zed"),
        zed_driver::PackageConfig::default(),
    )?;
    if let Some(c) = ws_bad_cert.compiled.as_mut() {
        c.trace_order_cert = None;
    }
    assert!(
        super::run_incremental_check(
            &dir.join("app.zed"),
            zed_driver::PackageConfig::default(),
            &ws_bad_cert,
        )
        .is_err()
    );

    // Cover `finalize_incremental_check` rank-inconsistency abort path (`rank_ok = false`).
    let (sess, wave, _) = zed_driver::IncrementalWorkspaceSession::from_workspace_file(
        &dir.join("app.zed"),
        zed_driver::PackageConfig::default(),
        zed_driver::IncrementalSessionConfig::default(),
    )?;
    assert!(
        super::finalize_incremental_check(&dir.join("app.zed"), &ws, false, sess, &wave).is_err()
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
