//! CLI handler for `zedc live-debug` (`R9-01b/live-debug`):
//! - `--debug-nan-origin` numerical stage provenance inspection (`P13(2)` debug-only),
//! - Time-travel `Replay` / `Continue` checkpoint resume against an edited `.zed` unit.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

use anyhow::{Context, Result};
use clap::Args;
use zed_driver::{
    CompileConfig, LiveDebugConfig, LiveDebugSession, NanOriginConfig, ReplayContinueMode,
    RunConfig, SyntaxMode, WaveBatch, WaveScriptStep, compile_source_with_mode,
    inspect_nan_origin_source, record_trace_unit,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_rt::{MockPortHost, PortCaps, ReplayEvent, ReplayLog, ReplayWaveStamp};
use zed_span::FileId;
use zed_syntax::ast::{Decl, StructField};
use zed_syntax::{format_type, parse_module_with_mode};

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

/// Executes `zedc live-debug <file> [--edit-file <path>] [--continue-from <wave>]`
/// `[--debug-nan-origin] [--json]`.
pub(crate) fn cmd_live_debug(args: LiveDebugArgs) -> Result<String> {
    let mode = crate::syntax_mode_flag(args.dot_assign);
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
    let waves = derive_session_waves(label, src, mode, &caps);
    let old_schema = compute_struct_schema_hash(src, mode);
    let new_schema = compute_struct_schema_hash(&edited_src, mode);
    let _ = session.record_run(
        label,
        src,
        old_schema,
        &waves,
        MockPortHost::new(caps.clone()),
    )?;
    let rc_mode = match continue_from {
        Some(wave) => ReplayContinueMode::Continue {
            checkpoint_wave: wave,
            new_schema_hash: new_schema,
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

fn digest_u56(d: Digest) -> u64 {
    let b = d.as_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], 0])
}

fn source_digest_of(src: &str) -> Digest {
    let mut h = Hasher::new(Domain::Source);
    h.write_bytes(src.as_bytes());
    h.finish()
}

fn derive_wave_digest(src_digest: Digest, wave_epoch: u64) -> u64 {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str("zed.live_debug.wave_input.v1");
    h.write_bytes(src_digest.as_bytes());
    h.write_u64(wave_epoch);
    digest_u56(h.finish())
}

fn derive_session_waves(
    label: &str,
    src: &str,
    mode: SyntaxMode,
    caps: &PortCaps,
) -> Vec<WaveBatch> {
    let mut wave1_steps = Vec::new();
    if let Ok(unit) = compile_source_with_mode(label, src, CompileConfig::default(), mode)
        && !unit.has_errors()
    {
        let run_cfg = RunConfig {
            port_caps: caps.clone(),
            ..RunConfig::default()
        };
        if let Ok(trace) = record_trace_unit(&unit, src, &run_cfg, MockPortHost::new(caps.clone()))
            && let Ok(log) = ReplayLog::decode(&trace.replay_log_v3)
        {
            for ev in log.events() {
                match ev {
                    ReplayEvent::StdoutWrite { bytes } => {
                        wave1_steps.push(WaveScriptStep::Stdout(bytes.clone()));
                    }
                    ReplayEvent::StderrWrite { bytes } => {
                        wave1_steps.push(WaveScriptStep::Stderr(bytes.clone()));
                    }
                    _ => {}
                }
            }
        }
    }
    let src_digest = source_digest_of(src);
    vec![
        WaveBatch {
            stamp: ReplayWaveStamp {
                wave_epoch: 1,
                arrival_seq: 0,
            },
            input_digest: derive_wave_digest(src_digest, 1),
            steps: wave1_steps,
        },
        WaveBatch {
            stamp: ReplayWaveStamp {
                wave_epoch: 2,
                arrival_seq: 0,
            },
            input_digest: derive_wave_digest(src_digest, 2),
            steps: Vec::new(),
        },
    ]
}

pub(crate) fn compute_struct_schema_hash(source: &str, mode: SyntaxMode) -> u64 {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), source, &mut interner, mode);
    let mut h = Hasher::new(Domain::Zir);
    h.write_str("zed.live_debug.schema.v1");
    for &top_id in &parsed.top_decls {
        let mut cur = top_id;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(cur) {
            cur = *decl;
        }
        let Some(Decl::Struct {
            local,
            name,
            type_params,
            fields,
        }) = parsed.arena.decl(cur)
        else {
            continue;
        };
        h.write_u8(0x01);
        h.write_bool(*local);
        h.write_str(interner.resolve_or_empty(*name));
        h.write_u64(type_params.len() as u64);
        for tp in type_params {
            h.write_str(interner.resolve_or_empty(tp.name));
        }
        h.write_u64(fields.len() as u64);
        for field in fields {
            match field {
                StructField::Typed {
                    local,
                    name,
                    ty,
                    default,
                    ..
                } => {
                    h.write_u8(0x10);
                    h.write_bool(*local);
                    h.write_str(interner.resolve_or_empty(*name));
                    h.write_str(&format_type(&parsed.arena, &interner, *ty));
                    h.write_bool(default.is_some());
                }
                StructField::Import { path, args, .. } => {
                    h.write_u8(0x11);
                    h.write_u64(path.len() as u64);
                    for seg in path {
                        h.write_str(interner.resolve_or_empty(*seg));
                    }
                    h.write_u64(args.len() as u64);
                    for arg in args {
                        h.write_bool(arg.name.is_some());
                        if let Some(nm) = arg.name {
                            h.write_str(interner.resolve_or_empty(nm));
                        }
                        h.write_str(&format_type(&parsed.arena, &interner, arg.ty));
                    }
                }
            }
        }
    }
    digest_u56(h.finish())
}
