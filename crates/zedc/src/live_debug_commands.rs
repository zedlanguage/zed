//! CLI handler for `zedc live-debug` (`R9-01b/live-debug`):
//! - `--debug-nan-origin` numerical stage provenance inspection (`P13(2)` debug-only),
//! - Time-travel `Replay` / `Continue` checkpoint resume against an edited `.zed` unit.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

use anyhow::{Context, Result};
use clap::Args;
use zed_driver::{
    LiveDebugConfig, LiveDebugSession, NanOriginConfig, ReplayContinueMode, SyntaxMode, WaveBatch,
    WaveScriptStep, inspect_nan_origin_source,
};
use zed_rt::{MockPortHost, PortCaps, ReplayWaveStamp};

/// CLI arguments for `zedc live-debug`.
#[derive(Debug, Args)]
pub(crate) struct LiveDebugArgs {
    /// Primary `.zed` source file to inspect or record.
    pub(crate) file: PathBuf,
    /// Optional edited `.zed` source file to resume via `Replay` or `Continue`.
    #[arg(long)]
    pub(crate) edit_file: Option<PathBuf>,
    /// Resume mode checkpoint wave epoch (`None` = strict `Replay`, `Some(w)` = `Continue` at wave `w`).
    #[arg(long)]
    pub(crate) continue_from: Option<u64>,
    /// Enable debug-only numerical NaN/divergence stage provenance tracking.
    #[arg(long)]
    pub(crate) debug_nan_origin: bool,
    /// Emit deterministic RFC-8259 JSON report.
    #[arg(long)]
    pub(crate) json: bool,
    /// Parse `.zed` inputs using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
}

/// Executes `zedc live-debug <file> [--edit-file <path>] [--continue-from <wave>] [--debug-nan-origin] [--json]`.
pub(crate) fn cmd_live_debug(args: LiveDebugArgs) -> Result<String> {
    let mode = if args.dot_assign {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let label = args.file.display().to_string();
    let src = fs::read_to_string(&args.file)
        .with_context(|| format!("failed to read `{}`", args.file.display()))?;
    let nan_cfg = if args.debug_nan_origin {
        NanOriginConfig::enabled()
    } else {
        NanOriginConfig::disabled()
    };

    let Some(edit_path) = args.edit_file.as_deref() else {
        let rep = inspect_nan_origin_source(&label, &src, nan_cfg, mode)?;
        if args.json {
            return Ok(rep.render_json());
        }
        return Ok(if rep.enabled {
            rep.render_plain(&label)
        } else {
            format!("live-debug: `{label}` (nan-origin disabled; 0 overhead)")
        });
    };
    run_live_debug_edit_resume(
        &label,
        &src,
        edit_path,
        args.continue_from,
        nan_cfg,
        mode,
        args.json,
    )
}

fn run_live_debug_edit_resume(
    label: &str,
    src: &str,
    edit_path: &std::path::Path,
    continue_from: Option<u64>,
    nan_cfg: NanOriginConfig,
    mode: SyntaxMode,
    json: bool,
) -> Result<String> {
    let edited_src = fs::read_to_string(edit_path)
        .with_context(|| format!("failed to read `{}`", edit_path.display()))?;
    let caps = PortCaps::stdio();
    let mut session = LiveDebugSession::new(LiveDebugConfig {
        nan_origin: nan_cfg,
        syntax_mode: mode,
        port_caps: caps.clone(),
    });
    let waves = vec![
        WaveBatch {
            stamp: ReplayWaveStamp {
                wave_epoch: 1,
                arrival_seq: 0,
            },
            input_digest: 101,
            steps: vec![WaveScriptStep::Stdout(b"w1\n".to_vec())],
        },
        WaveBatch {
            stamp: ReplayWaveStamp {
                wave_epoch: 2,
                arrival_seq: 0,
            },
            input_digest: 202,
            steps: vec![WaveScriptStep::Stdout(b"w2\n".to_vec())],
        },
    ];
    let _ = session.record_run(label, src, 1, &waves, MockPortHost::new(caps.clone()))?;
    let rc_mode = match continue_from {
        Some(wave) => ReplayContinueMode::Continue {
            checkpoint_wave: wave,
            new_schema_hash: 1,
            migration_ok: None,
        },
        None => ReplayContinueMode::Replay,
    };
    let report = session.apply_live_edit_and_resume(
        &edit_path.display().to_string(),
        &edited_src,
        rc_mode,
        &waves,
        Some(MockPortHost::new(caps)),
    )?;
    if json {
        return Ok(report.render_json());
    }
    let mut out = format!(
        "live-debug {}: replayed={} continued={} suppressed={} output={} live_objects={}",
        report.mode_tag,
        report.waves_replayed,
        report.live_waves_continued,
        report.prior_outputs_suppressed,
        report.edited_run_canonical,
        report.edited_live_objects,
    );
    if report.nan_report.enabled {
        out.push('\n');
        out.push_str(
            &report
                .nan_report
                .render_plain(&edit_path.display().to_string()),
        );
    }
    Ok(out)
}
