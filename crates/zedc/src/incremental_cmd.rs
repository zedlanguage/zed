//! `zedc check --incremental` driver wiring [`zed_driver::IncrementalWorkspaceSession`]
//! and fail-closed `TraceOrderCert` verification (`R5-02b/dirty-cone`).

#![forbid(unsafe_code)]

use std::path::Path;

use anyhow::{Result, bail};
use zed_driver::{
    CompiledWorkspace, IncrementalSessionConfig, IncrementalWaveSummary,
    IncrementalWorkspaceSession, PackageConfig, verify_compiled_trace_order,
};

pub(crate) fn ensure_rank_consistent(ok: bool, file: &Path) -> Result<()> {
    if !ok {
        bail!(
            "incremental dirty-cone graph for `{}` failed VersionRank consistency check",
            file.display()
        );
    }
    Ok(())
}

/// Runs `DirtyConeEngine` incremental workspace validation and `TraceOrderCert`
/// verification on `file`, returning a concise summary fragment.
pub(crate) fn run_incremental_check(
    file: &Path,
    pkg_cfg: PackageConfig,
    ws: &CompiledWorkspace,
) -> Result<String> {
    let sess_cfg = IncrementalSessionConfig {
        syntax_mode: pkg_cfg.syntax_mode,
        ..IncrementalSessionConfig::default()
    };
    let (session, wave, _) =
        IncrementalWorkspaceSession::from_workspace_file(file, pkg_cfg, sess_cfg)?;
    let rank_ok = session.verify_rank_consistency();
    finalize_incremental_check(file, ws, rank_ok, session, &wave)
}

pub(crate) fn finalize_incremental_check(
    file: &Path,
    ws: &CompiledWorkspace,
    rank_ok: bool,
    session: IncrementalWorkspaceSession,
    wave: &IncrementalWaveSummary,
) -> Result<String> {
    ensure_rank_consistent(rank_ok, file)?;
    if let Some(unit) = ws.compiled.as_ref() {
        let _ = verify_compiled_trace_order(unit, true)?;
    }
    let unit_count = session.unit_count();
    let eval_count = wave.evaluated_units.len();
    let epoch = wave.epoch;
    let released = session.close()?;
    Ok(format!(
        "dirty_cone_units={unit_count}, evaluated={eval_count}, rank_consistent=true, epoch={epoch}, released={released}"
    ))
}

#[cfg(test)]
#[path = "incremental_cmd_tests.rs"]
mod tests;
