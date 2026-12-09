//! Wave-boundary `Replay` vs `Continue` driver bridge and 4-way differential parity
//! verification for deterministic in-memory port test doubles (`R5-01a/test-doubles`,
//! `design/03-06 §6.10`, `design/05-05 §5.1`).

#![forbid(unsafe_code)]

mod exec;

use std::collections::BTreeMap;
use std::net::SocketAddr;

use zed_rt::port_fs::{DirEdit, DirEntry};
use zed_rt::port_log::LogMode;
use zed_rt::port_proc::{RunOutput as ProcRunOutput, SpawnSpec};
use zed_rt::port_types::PortAck;
use zed_rt::{
    MockPortHost, PortCaps, PortError, RecordingHost, ReplayFormatVersion, ReplayHost, ReplayLog,
    ReplayPolicyKind, ReplayPolicyOutcome, ReplayWaveStamp, RtPortHost,
};

use crate::DriverError;
use crate::oracle::{OracleConfig, OracleReport, assert_parity, verify_differential};
use crate::oracle_port::{PortReplayReport, verify_port_replay_with_host};
use crate::pipeline::{CompileConfig, RunConfig, compile_source, replay_jit, run_jit_recorded};

use exec::{execute_recorded_step, execute_replayed_step, run_live_continuation};

/// Execution mode for wave-boundary log replay (`design/05-05 §5.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReplayBoundaryMode {
    /// Strict offline reproduction across the full recorded `ZEDRLOG3` log with zero live ports.
    Replay,
    /// Replays recorded history up to the wave boundary before `stop_before_wave` (or all
    /// recorded waves if `None`), then hands off cleanly to live/mock execution for new waves.
    Continue {
        /// Optional first wave epoch to execute on live ports after replay handoff.
        stop_before_wave: Option<u64>,
    },
}

/// Three-tier live-edit `Continue` compatibility classification (`design/05-05 §5.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContinueTier {
    /// Both upstream code digest and persisted state schema digest match: exact state reuse.
    ExactReuse,
    /// Persisted state schema matches while upstream code changed: recompute downstream waves.
    RecomputeDownstream,
    /// Persisted state schema changed: live handoff requires an explicit state migration.
    RequiresMigration,
}

/// Classifies `Continue` compatibility from upstream code and state schema digests.
#[must_use]
pub const fn classify_continue_tier(
    old_upstream_hash: u64,
    new_upstream_hash: u64,
    old_schema_hash: u64,
    new_schema_hash: u64,
) -> ContinueTier {
    if old_schema_hash != new_schema_hash {
        ContinueTier::RequiresMigration
    } else if old_upstream_hash != new_upstream_hash {
        ContinueTier::RecomputeDownstream
    } else {
        ContinueTier::ExactReuse
    }
}

/// One deterministic port interaction step executed inside a wave batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WaveScriptStep {
    /// Write bytes to `stdout`.
    Stdout(Vec<u8>),
    /// Write bytes to `stderr`.
    Stderr(Vec<u8>),
    /// Read a regular file at `path`.
    FileRead {
        /// Normalized file path.
        path: String,
    },
    /// Write a regular file at `path`.
    FileWrite {
        /// Normalized file path.
        path: String,
        /// Payload bytes.
        bytes: Vec<u8>,
    },
    /// Read the virtual deterministic clock.
    Clock,
    /// List directory entries at `path`.
    FsList {
        /// Directory path.
        path: String,
    },
    /// Apply a [`DirEdit`] mutation at `path`.
    FsEdit {
        /// Directory path.
        path: String,
        /// Directory mutation command.
        edit: DirEdit,
    },
    /// Delete a regular file or symlink at `path`.
    FsDelete {
        /// Target file or symlink path.
        path: String,
    },
    /// Send a TCP frame to `addr`.
    NetSend {
        /// Destination socket address.
        addr: SocketAddr,
        /// Outbound payload bytes.
        bytes: Vec<u8>,
    },
    /// Run a direct child process specification.
    ProcRun {
        /// Direct spawn specification.
        spec: SpawnSpec,
    },
    /// Emit one structured log line at `keypath`.
    Log {
        /// Keypath coordinates.
        keypath: Vec<u64>,
        /// Raw message text (sanitized via `escaped()`).
        message: String,
    },
    /// Draw deterministic Threefish-256 bytes for `keypath`.
    Random {
        /// Keypath coordinates.
        keypath: Vec<u64>,
        /// Byte count to draw.
        len: usize,
    },
    /// Record or verify one resilience policy decision at the current virtual clock.
    PolicyCheck {
        /// Combinator kind.
        kind: ReplayPolicyKind,
        /// Port or operation label.
        target: String,
        /// Observed deterministic policy outcome.
        outcome: ReplayPolicyOutcome,
    },
}

/// Ordered wave batch anchored at a canonical [`ReplayWaveStamp`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WaveBatch {
    /// Wave epoch and arrival sequence stamp.
    pub stamp: ReplayWaveStamp,
    /// Content digest of inputs entering this wave.
    pub input_digest: u64,
    /// Port interaction steps executed within this wave.
    pub steps: Vec<WaveScriptStep>,
}

/// Deterministic observable output captured for one executed or replayed wave.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WaveOutcome {
    /// Wave boundary stamp.
    pub stamp: ReplayWaveStamp,
    /// Concatenated `stdout` bytes produced in this wave.
    pub stdout: Vec<u8>,
    /// Concatenated `stderr` bytes produced in this wave.
    pub stderr: Vec<u8>,
    /// Payloads returned by file reads in this wave.
    pub read_bytes: Vec<Vec<u8>>,
    /// Clock monotonic timestamps observed in this wave.
    pub clock_ns: Vec<u64>,
    /// Directory listings observed in this wave.
    pub dir_entries: Vec<Vec<DirEntry>>,
    /// Network send acknowledgments observed in this wave.
    pub net_acks: Vec<PortAck>,
    /// Child process outputs observed in this wave.
    pub proc_outputs: Vec<ProcRunOutput>,
    /// Deterministic `seededRandom` draws observed in this wave.
    pub random_draws: Vec<Vec<u8>>,
    /// Policy outcomes observed in this wave.
    pub policy_outcomes: Vec<ReplayPolicyOutcome>,
    /// Failure atom ids observed by handled faults in this wave.
    pub failure_atoms: Vec<u32>,
}

/// Verification report returned by [`replay_waves`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WaveReplayReport {
    /// Wire framing version decoded from the binary replay log.
    pub format_version: ReplayFormatVersion,
    /// Byte length of the encoded binary replay log.
    pub encoded_bytes: usize,
    /// Number of waves strictly replayed from the recorded log.
    pub waves_replayed: usize,
    /// Number of subsequent waves executed live after a `Continue` handoff.
    pub live_waves_continued: usize,
    /// Replay cursor position at handoff or completion.
    pub handoff_cursor: usize,
    /// Optional 3-tier compatibility classification checked for `Continue`.
    pub continue_tier: Option<ContinueTier>,
    /// Per-wave observable outcomes (replayed + continued).
    pub outcomes: Vec<WaveOutcome>,
}

/// End-to-end report from [`verify_mock_four_way_parity`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MockParityReport {
    /// Full 4-way differential oracle report (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`).
    pub oracle: OracleReport,
    /// Recorded `ZEDRLOG3` binary length.
    pub encoded_v3_bytes: usize,
    /// Number of verified events replayed from `ZEDRLOG3`.
    pub events_verified: usize,
    /// Verified `stdout` produced identically across record and replay.
    pub stdout: Vec<u8>,
    /// Verified `stderr` produced identically across record and replay.
    pub stderr: Vec<u8>,
}

pub(super) fn ensure_monotonic_wave(
    prev: &mut Option<ReplayWaveStamp>,
    stamp: ReplayWaveStamp,
    index: usize,
) -> Result<(), DriverError> {
    if let Some(last) = *prev
        && stamp <= last
    {
        return Err(DriverError::Port(PortError::ReplayMismatch {
            index,
            detail: format!("non-monotonic wave stamp {stamp:?} after {last:?}"),
        }));
    }
    *prev = Some(stamp);
    Ok(())
}

/// Records all wave batches on `host` wrapped in [`RecordingHost`], emitting wave-boundary
/// markers and returning `(host, replay_log, wave_outcomes)`.
pub fn record_waves(
    host: MockPortHost,
    waves: &[WaveBatch],
) -> Result<(MockPortHost, ReplayLog, Vec<WaveOutcome>), DriverError> {
    let mut rec = RecordingHost::new(host);
    let mut outcomes = Vec::with_capacity(waves.len());
    let mut prev_wave = None;
    for (idx, wave) in waves.iter().enumerate() {
        ensure_monotonic_wave(&mut prev_wave, wave.stamp, idx)?;
        rec.begin_wave(wave.stamp, wave.input_digest);
        let mut out = WaveOutcome {
            stamp: wave.stamp,
            ..WaveOutcome::default()
        };
        for step in &wave.steps {
            execute_recorded_step(&mut rec, step, &mut out)?;
        }
        outcomes.push(out);
    }
    let (host, log) = rec.into_parts();
    Ok((host, log, outcomes))
}

fn verify_continue_handoff(
    rep: &ReplayHost,
    stop_before_wave: Option<u64>,
) -> Result<(), DriverError> {
    match stop_before_wave {
        None => Ok(rep.finish()?),
        Some(epoch) => {
            let at_eof = rep.remaining_events() == 0;
            let at_wave = rep
                .next_wave_boundary()
                .is_some_and(|stamp| stamp.wave_epoch >= epoch);
            if at_eof || at_wave {
                Ok(rep.finish_at_boundary(rep.cursor())?)
            } else {
                Err(DriverError::Port(PortError::ReplayMismatch {
                    index: rep.cursor(),
                    detail: format!(
                        "Continue handoff stopped mid-wave before epoch {epoch} at cursor {}",
                        rep.cursor()
                    ),
                }))
            }
        }
    }
}

fn determine_replay_split(
    waves: &[WaveBatch],
    mode: ReplayBoundaryMode,
    continue_tier: Option<ContinueTier>,
) -> Result<usize, DriverError> {
    match mode {
        ReplayBoundaryMode::Replay => Ok(waves.len()),
        ReplayBoundaryMode::Continue { stop_before_wave } => {
            if continue_tier == Some(ContinueTier::RequiresMigration) {
                return Err(DriverError::Port(PortError::ReplayMismatch {
                    index: 0,
                    detail: "Continue handoff rejected: state schema drift requires migration"
                        .to_owned(),
                }));
            }
            Ok(match stop_before_wave {
                Some(epoch) => waves
                    .iter()
                    .position(|w| w.stamp.wave_epoch >= epoch)
                    .unwrap_or(waves.len()),
                None => waves.len(),
            })
        }
    }
}

/// Replays recorded waves from `encoded` (`ZEDRLOG3`) strictly offline (`Replay`) or
/// transitions cleanly at a wave boundary to live execution (`Continue`).
pub fn replay_waves(
    caps: PortCaps,
    encoded: &[u8],
    waves: &[WaveBatch],
    mode: ReplayBoundaryMode,
    live_host: Option<MockPortHost>,
    continue_tier: Option<ContinueTier>,
) -> Result<WaveReplayReport, DriverError> {
    let (log, format_version) = ReplayLog::decode_with_version(encoded)?;
    let log_mode = live_host
        .as_ref()
        .map_or(LogMode::Precise, |h| h.logger().mode());
    let mut split_idx = determine_replay_split(waves, mode, continue_tier)?;
    let mut rep = ReplayHost::new(caps, log);
    let mut draw_counters = BTreeMap::new();
    let mut outcomes = Vec::with_capacity(waves.len());
    let mut waves_replayed = 0usize;

    for wave in &waves[..split_idx] {
        if matches!(mode, ReplayBoundaryMode::Continue { .. }) && rep.remaining_events() == 0 {
            split_idx = waves_replayed;
            break;
        }
        rep.expect_wave_boundary(wave.stamp, wave.input_digest)?;
        let mut out = WaveOutcome {
            stamp: wave.stamp,
            ..WaveOutcome::default()
        };
        for step in &wave.steps {
            execute_replayed_step(&mut rep, step, &mut draw_counters, log_mode, &mut out)?;
        }
        outcomes.push(out);
        waves_replayed += 1;
    }

    let handoff_cursor = rep.cursor();
    let live_waves_continued = match mode {
        ReplayBoundaryMode::Replay => {
            rep.finish()?;
            0
        }
        ReplayBoundaryMode::Continue { stop_before_wave } => {
            verify_continue_handoff(&rep, stop_before_wave)?;
            if split_idx < waves.len() {
                let live = live_host.ok_or_else(|| {
                    DriverError::Runtime(
                        "Continue mode requires a live host for post-boundary waves".to_owned(),
                    )
                })?;
                run_live_continuation(
                    live.restrict_to(rep.caps()),
                    rep.monotonic_ns_unchecked(),
                    rep.current_wave(),
                    &waves[split_idx..],
                    &mut outcomes,
                )?
            } else {
                0
            }
        }
    };

    Ok(WaveReplayReport {
        format_version,
        encoded_bytes: encoded.len(),
        waves_replayed,
        live_waves_continued,
        handoff_cursor,
        continue_tier,
        outcomes,
    })
}

/// Runs full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
/// stripped AOT ELF < 1 MB, 0 compiler symbols, live_objects() == 0`) on `source` AND
/// verifies `RecordingHost<MockPortHost> -> ZEDRLOG3 -> ReplayHost` reproduction.
pub fn verify_mock_four_way_parity(
    tag: &str,
    source: &str,
    caps: PortCaps,
    host: MockPortHost,
) -> Result<MockParityReport, DriverError> {
    let host = host.restrict_to(&caps);
    let caps = host.caps().clone();
    let oracle_cfg = OracleConfig {
        port_caps: caps.clone(),
        ..OracleConfig::default()
    };
    let oracle = verify_differential(tag, source, &oracle_cfg)?;
    let unit = compile_source(tag, source, CompileConfig::default())?;
    let run_cfg = RunConfig {
        port_caps: caps,
        ..RunConfig::default()
    };
    let (rec_run, rec_log) = run_jit_recorded(&unit, &run_cfg, host)?;
    let encoded_v3 = rec_log.encode_v3();
    let decoded = ReplayLog::decode(&encoded_v3)?;
    let replay_out = replay_jit(&unit, decoded, &run_cfg)?;
    assert_parity(
        "MockPortHost recorded vs 4-way oracle",
        &oracle.kernel_canonical,
        &rec_run.canonical,
    )?;
    assert_parity(
        "MockPortHost ZEDRLOG3 replay vs 4-way oracle",
        &oracle.kernel_canonical,
        &replay_out.run.canonical,
    )?;
    Ok(MockParityReport {
        oracle,
        encoded_v3_bytes: encoded_v3.len(),
        events_verified: replay_out.events_verified,
        stdout: replay_out.stdout,
        stderr: replay_out.stderr,
    })
}

/// Records a compiled CLI entry on the supplied mock host and replays its exact
/// stream against the other specialization tier with identical arguments.
pub fn record_and_replay_cli(
    unit: &crate::CompiledUnit,
    args: &[&str],
    config: &RunConfig,
    host: MockPortHost,
) -> Result<crate::ReplayOutput, DriverError> {
    use crate::oracle_cli::run_jit_with_cli_args;
    use crate::replay_host::{DroppingRecorder, DroppingReplayer};

    let host = host.restrict_to(&config.port_caps);
    let caps = host.caps().clone();
    let (rec, rx) = DroppingRecorder::new(host);
    let recorded = run_jit_with_cli_args(unit, config, args, Some(Box::new(rec)))?;
    let log = rx.recv().map_err(crate::rt_err)?;
    let decoded = ReplayLog::decode(&log.encode_v3())?;
    let (rep, verdict) = DroppingReplayer::new(caps, decoded);
    let other = RunConfig {
        use_residual: !config.use_residual,
        ..config.clone()
    };
    let replayed = run_jit_with_cli_args(unit, &other, args, Some(Box::new(rep)))?;
    let verdict = verdict.recv().map_err(crate::rt_err)?;
    if let Some(err) = verdict.error {
        return Err(err.into());
    }
    assert_parity(
        "compiled CLI replay",
        &recorded.run.canonical,
        &replayed.run.canonical,
    )?;
    Ok(crate::ReplayOutput {
        run: replayed.run,
        stdout: verdict.stdout,
        stderr: verdict.stderr,
        events_verified: verdict.events_consumed,
    })
}

/// Verifies a compiled [`zed_zir::ZirModule`] with [`MockPortHost`] against offline replay
/// and a standalone AOT ELF binary via [`verify_port_replay_with_host`].
pub fn verify_mock_port_zir_parity(
    tag: &str,
    module: &zed_zir::ZirModule,
    rc_plan: &zed_zir::ModuleRcPlan,
    atoms: zed_codegen::AtomTable,
    interner: &zed_intern::Interner,
    caps: PortCaps,
    host: MockPortHost,
) -> Result<PortReplayReport, DriverError> {
    let host = host.restrict_to(&caps);
    let caps = host.caps().clone();
    verify_port_replay_with_host(tag, module, rc_plan, atoms, interner, caps, host)
}
