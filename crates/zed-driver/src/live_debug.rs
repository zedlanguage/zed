//! Time-travel `Replay` / `Continue` checkpoint resume and debug-only
//! `--debug-nan-origin` numerical provenance session (`R9-01b/live-debug`,
//! `design/06-01 §§1.4, 1.6`).

#![forbid(unsafe_code)]

mod nan_ops;
pub mod nan_origin;
mod nan_trace;

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_rt::{MockPortHost, PortCaps};
use zed_syntax::SyntaxMode;

use crate::DriverError;
use crate::agent_json::{JsonWriter, hash_source};
use crate::oracle_cli::run_jit_with_cli_args;
use crate::pipeline::{CompileConfig, RunConfig, compile_source_with_mode};
use crate::port_replay::{
    ContinueTier, ReplayBoundaryMode, WaveBatch, WaveOutcome, WaveReplayReport,
    classify_continue_tier, record_waves, replay_waves,
};

pub use nan_origin::{
    FloatClass, NanOriginConfig, NanOriginReport, NanStageOrigin, inspect_nan_origin_source,
    inspect_nan_origin_unit, nan_origin_fast_bypass,
};

/// Configuration for [`LiveDebugSession`].
#[derive(Clone, Debug)]
pub struct LiveDebugConfig {
    /// Debug-only `--debug-nan-origin` configuration (`disabled()` by default = zero overhead).
    pub nan_origin: NanOriginConfig,
    /// Active surface syntax mode (`Legacy` or `DotAssign`).
    pub syntax_mode: SyntaxMode,
    /// Capability ceiling enforced during recorded & continued port runs.
    pub port_caps: PortCaps,
}

impl Default for LiveDebugConfig {
    fn default() -> Self {
        Self {
            nan_origin: NanOriginConfig::disabled(),
            syntax_mode: SyntaxMode::DotAssign,
            port_caps: PortCaps::stdio(),
        }
    }
}

/// Fail-closed errors returned by [`LiveDebugSession`] and `--debug-nan-origin`.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LiveDebugError {
    /// Source unit failed front-end parsing, resolution, or type checking.
    #[error("live-debug compilation failed:\n{rendered}")]
    CompileFailed {
        /// Rendered compiler diagnostics.
        rendered: String,
    },
    /// Compiled unit lacked elaborated ZIR.
    #[error("missing elaborated ZIR for live-debug inspection")]
    MissingZir,
    /// Compiled unit lacked a runnable `main` entry function.
    #[error("missing entry function for live-debug inspection")]
    MissingEntry,
    /// Debug-only numerical trace exceeded configured step budget.
    #[error("debug NaN-origin trace exceeded step budget ({max_steps} steps)")]
    TraceBudgetExceeded {
        /// Configured step cap.
        max_steps: u64,
    },
    /// Session has no recorded timeline yet.
    #[error("no recorded timeline exists in LiveDebugSession")]
    EmptyTimeline,
    /// Requested checkpoint index or wave epoch is out of bounds.
    #[error("unknown checkpoint wave {wave}")]
    UnknownCheckpoint {
        /// Requested wave epoch or index.
        wave: u64,
    },
    /// Atomic `Continue` state migration failed or was missing; prior state preserved intact.
    #[error("live-edit Continue migration rejected atomically: {reason}")]
    MigrationRejected {
        /// Rejection reason.
        reason: String,
    },
    /// Replay log verification detected non-deterministic divergence or tampering.
    #[error("non-deterministic replay divergence: {detail}")]
    NonDeterministicReplay {
        /// Divergence detail.
        detail: String,
    },
    /// Underlying driver pipeline or port/replay error.
    #[error("driver error: {0}")]
    Driver(#[from] DriverError),
}

/// Single deterministic wave checkpoint inside a [`LiveDebugTimeline`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DebugCheckpoint {
    /// Zero-based dense index inside `timeline.checkpoints`.
    pub wave_index: usize,
    /// Monotonic wave epoch from `WaveBatch::stamp.wave_epoch`.
    pub wave_epoch: u64,
    /// Content digest of the source program executing at this checkpoint.
    pub source_digest: Digest,
    /// Active persisted state schema hash at this checkpoint.
    pub schema_hash: u64,
    /// Chained BLAKE3 digest summarizing inputs + outputs up to this wave.
    pub state_digest: Digest,
    /// Cumulative `stdout` bytes recorded up to and including this wave.
    pub emitted_stdout_bytes: usize,
    /// Cumulative `stderr` bytes recorded up to and including this wave.
    pub emitted_stderr_bytes: usize,
}

/// Recorded time-travel timeline with dense `O(1)` checkpoints and `ZEDRLOG3` bytes.
#[derive(Clone, Debug)]
pub struct LiveDebugTimeline {
    /// Active unit source text at recording time.
    pub source: String,
    /// BLAKE3 digest of `source`.
    pub source_digest: Digest,
    /// Active state schema hash.
    pub schema_hash: u64,
    /// Canonical JIT output of the recorded program (`live_objects() == 0`).
    pub run_canonical: String,
    /// Encoded lossless `ZEDRLOG3` binary replay stream.
    pub encoded_log_v3: Vec<u8>,
    /// Dense array of per-wave deterministic checkpoints (`O(1)` seek).
    pub checkpoints: Vec<DebugCheckpoint>,
    /// Per-wave observable outcomes recorded during capture.
    pub recorded_outcomes: Vec<WaveOutcome>,
    /// Optional `--debug-nan-origin` provenance report (`disabled()` when off).
    pub nan_report: NanOriginReport,
}

impl LiveDebugTimeline {
    /// `O(1)` zero-allocation direct indexed seek to checkpoint `wave_index`.
    #[inline]
    #[must_use]
    pub fn seek_checkpoint_o1(&self, wave_index: usize) -> Option<&DebugCheckpoint> {
        self.checkpoints.get(wave_index)
    }

    /// `O(log W)` binary-search lookup of a checkpoint by `wave_epoch`.
    #[must_use]
    pub fn find_checkpoint_by_epoch(&self, wave_epoch: u64) -> Option<&DebugCheckpoint> {
        let idx = self
            .checkpoints
            .binary_search_by_key(&wave_epoch, |c| c.wave_epoch)
            .ok()?;
        self.checkpoints.get(idx)
    }
}

/// Live-edit resume semantics (`design/06-01 §1.6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayContinueMode {
    /// Re-evaluate the edited program from wave 0 over recorded inputs without
    /// re-emitting outputs already emitted before the edit wave.
    Replay,
    /// Resume from `checkpoint_wave` using `ContinueTier` classification and
    /// atomic state migration validation before handing off to live ports.
    Continue {
        /// First post-checkpoint wave epoch executed live after replay handoff.
        checkpoint_wave: u64,
        /// Target persisted state schema hash of the edited program.
        new_schema_hash: u64,
        /// Result of running user `--migrate` (`None` = no migration supplied,
        /// `Some(true)` = verified valid, `Some(false)` = migration failed / atom).
        migration_ok: Option<bool>,
    },
}

/// Deterministic report returned by [`LiveDebugSession::apply_live_edit_and_resume`].
#[derive(Clone, Debug)]
pub struct ReplayContinueReport {
    /// `"replay"` or `"continue"`.
    pub mode_tag: &'static str,
    /// Three-tier `Continue` compatibility classification (when `Continue`).
    pub continue_tier: Option<ContinueTier>,
    /// Number of waves strictly replayed from the recorded `ZEDRLOG3` stream.
    pub waves_replayed: usize,
    /// Number of new waves executed live after checkpoint handoff (`0` for `Replay`).
    pub live_waves_continued: usize,
    /// Count of pre-edit external output waves suppressed from re-emission.
    pub prior_outputs_suppressed: usize,
    /// Canonical JIT output of the edited program (`live_objects() == 0`).
    pub edited_run_canonical: String,
    /// Live `RtHeap` objects after executing the edited program (guaranteed `0`).
    pub edited_live_objects: u64,
    /// Debug-only `--debug-nan-origin` provenance report for the edited program.
    pub nan_report: NanOriginReport,
    /// Underlying wave-boundary replay verification report.
    pub replay_report: WaveReplayReport,
}

impl ReplayContinueReport {
    /// Renders a strict RFC-8259 JSON summary (`schema = "zed.debug.replay_continue.v1"`).
    #[must_use]
    pub fn render_json(&self) -> String {
        let mut w = JsonWriter::with_capacity(512);
        w.begin_obj();
        w.field_str("schema", "zed.debug.replay_continue.v1");
        w.field_str("mode", self.mode_tag);
        if let Some(tier) = self.continue_tier {
            w.field_str("continue_tier", continue_tier_label(tier));
        } else {
            w.field_raw("continue_tier", "null");
        }
        w.field_usize("waves_replayed", self.waves_replayed);
        w.field_usize("live_waves_continued", self.live_waves_continued);
        w.field_usize("prior_outputs_suppressed", self.prior_outputs_suppressed);
        w.field_str("edited_run_canonical", &self.edited_run_canonical);
        w.field_u64("edited_live_objects", self.edited_live_objects);
        w.field_raw("nan_origin", &self.nan_report.render_json());
        w.end_obj();
        w.finish()
    }
}

/// Interactive live-debugging session combining time-travel `Replay`/`Continue`
/// checkpoints and debug-only `--debug-nan-origin` numerical provenance.
#[derive(Debug)]
pub struct LiveDebugSession {
    config: LiveDebugConfig,
    timeline: Option<LiveDebugTimeline>,
}

impl LiveDebugSession {
    /// Creates a new [`LiveDebugSession`] with the given configuration.
    #[must_use]
    pub fn new(config: LiveDebugConfig) -> Self {
        Self {
            config,
            timeline: None,
        }
    }

    /// Borrows the currently active recorded [`LiveDebugTimeline`], if any.
    #[must_use]
    pub const fn timeline(&self) -> Option<&LiveDebugTimeline> {
        self.timeline.as_ref()
    }

    /// Compiles and executes `source`, records `waves` into a lossless `ZEDRLOG3`
    /// timeline with dense `O(1)` checkpoints, and runs `--debug-nan-origin` if enabled.
    pub fn record_run(
        &mut self,
        file_name: &str,
        source: &str,
        schema_hash: u64,
        waves: &[WaveBatch],
        host: MockPortHost,
    ) -> Result<&LiveDebugTimeline, LiveDebugError> {
        let unit = self.compile_checked(file_name, source)?;
        let run_out = self.run_sandboxed(&unit, host.clone())?;
        let nan_report = inspect_nan_origin_unit(&unit, self.config.nan_origin)?;
        let (_host, log, recorded_outcomes) =
            record_waves(host.restrict_to(&self.config.port_caps), waves)?;
        let encoded_log_v3 = log.encode_v3();
        let source_digest = hash_source(source);
        let checkpoints = build_checkpoints(source_digest, schema_hash, waves, &recorded_outcomes);
        self.timeline = Some(LiveDebugTimeline {
            source: source.to_owned(),
            source_digest,
            schema_hash,
            run_canonical: run_out.canonical,
            encoded_log_v3,
            checkpoints,
            recorded_outcomes,
            nan_report,
        });
        self.timeline.as_ref().ok_or(LiveDebugError::EmptyTimeline)
    }

    /// Applies an edited program under `Replay` or `Continue` semantics atomically.
    ///
    /// On compile failure, schema migration failure, or replay divergence, fails closed
    /// and preserves the previous [`LiveDebugTimeline`] completely untouched.
    pub fn apply_live_edit_and_resume(
        &mut self,
        file_name: &str,
        edited_source: &str,
        mode: ReplayContinueMode,
        waves: &[WaveBatch],
        live_host: Option<MockPortHost>,
    ) -> Result<ReplayContinueReport, LiveDebugError> {
        let Some(prev) = self.timeline.as_ref() else {
            return Err(LiveDebugError::EmptyTimeline);
        };
        let unit = self.compile_checked(file_name, edited_source)?;
        let edited_digest = hash_source(edited_source);
        let plan = resolve_resume_plan(prev, edited_digest, mode, waves)?;
        let sandbox = live_host
            .clone()
            .unwrap_or_else(|| MockPortHost::new(self.config.port_caps.clone()));
        let run_out = self.run_sandboxed(&unit, sandbox)?;

        let replay_report = replay_waves(
            self.config.port_caps.clone(),
            &prev.encoded_log_v3,
            waves,
            plan.boundary,
            live_host,
            plan.replay_tier_arg,
        )
        .map_err(|e| LiveDebugError::NonDeterministicReplay {
            detail: e.to_string(),
        })?;

        let nan_report = inspect_nan_origin_unit(&unit, self.config.nan_origin)?;
        let prior_outputs_suppressed = replay_report.waves_replayed;
        let next_checkpoints = build_checkpoints(
            edited_digest,
            plan.effective_schema,
            waves,
            &replay_report.outcomes,
        );

        if let Some(tl) = self.timeline.as_mut() {
            tl.source = edited_source.to_owned();
            tl.source_digest = edited_digest;
            tl.schema_hash = plan.effective_schema;
            tl.run_canonical = run_out.canonical.clone();
            tl.checkpoints = next_checkpoints;
            tl.recorded_outcomes = replay_report.outcomes.clone();
            tl.nan_report = nan_report.clone();
        }

        Ok(ReplayContinueReport {
            mode_tag: plan.mode_tag,
            continue_tier: plan.tier,
            waves_replayed: replay_report.waves_replayed,
            live_waves_continued: replay_report.live_waves_continued,
            prior_outputs_suppressed,
            edited_run_canonical: run_out.canonical,
            edited_live_objects: run_out.live_objects,
            nan_report,
            replay_report,
        })
    }

    fn compile_checked(
        &self,
        file_name: &str,
        source: &str,
    ) -> Result<crate::CompiledUnit, LiveDebugError> {
        let unit = compile_source_with_mode(
            file_name,
            source,
            CompileConfig::default(),
            self.config.syntax_mode,
        )?;
        if unit.has_errors() {
            return Err(LiveDebugError::CompileFailed {
                rendered: unit.render_diagnostics(crate::DiagFormat::Plain),
            });
        }
        Ok(unit)
    }

    fn run_sandboxed(
        &self,
        unit: &crate::CompiledUnit,
        host: MockPortHost,
    ) -> Result<crate::RunOutput, LiveDebugError> {
        let run_cfg = RunConfig {
            port_caps: self.config.port_caps.clone(),
            ..RunConfig::default()
        };
        let boxed_host = Box::new(host.restrict_to(&self.config.port_caps));
        Ok(run_jit_with_cli_args(unit, &run_cfg, &["zed"], Some(boxed_host))?.run)
    }
}

struct ResumePlan {
    mode_tag: &'static str,
    boundary: ReplayBoundaryMode,
    tier: Option<ContinueTier>,
    effective_schema: u64,
    replay_tier_arg: Option<ContinueTier>,
}

fn resolve_resume_plan(
    prev: &LiveDebugTimeline,
    edited_digest: Digest,
    mode: ReplayContinueMode,
    waves: &[WaveBatch],
) -> Result<ResumePlan, LiveDebugError> {
    let old_u64 = digest_prefix_u64(prev.source_digest);
    let new_u64 = digest_prefix_u64(edited_digest);
    match mode {
        ReplayContinueMode::Replay => Ok(ResumePlan {
            mode_tag: "replay",
            boundary: ReplayBoundaryMode::Replay,
            tier: None,
            effective_schema: prev.schema_hash,
            replay_tier_arg: None,
        }),
        ReplayContinueMode::Continue {
            checkpoint_wave,
            new_schema_hash,
            migration_ok,
        } => {
            if !waves.iter().any(|w| w.stamp.wave_epoch >= checkpoint_wave)
                && prev.find_checkpoint_by_epoch(checkpoint_wave).is_none()
            {
                return Err(LiveDebugError::UnknownCheckpoint {
                    wave: checkpoint_wave,
                });
            }
            let tier = classify_continue_tier(old_u64, new_u64, prev.schema_hash, new_schema_hash);
            let pass_tier = match (tier, migration_ok) {
                (ContinueTier::RequiresMigration, Some(true)) => {
                    Some(ContinueTier::RecomputeDownstream)
                }
                (ContinueTier::RequiresMigration, Some(false)) => {
                    return Err(LiveDebugError::MigrationRejected {
                        reason: "user --migrate conversion returned failure atom".to_owned(),
                    });
                }
                (ContinueTier::RequiresMigration, None) => {
                    return Err(LiveDebugError::MigrationRejected {
                        reason: "schema hash changed without --migrate conversion".to_owned(),
                    });
                }
                (other, _) => Some(other),
            };
            Ok(ResumePlan {
                mode_tag: "continue",
                boundary: ReplayBoundaryMode::Continue {
                    stop_before_wave: Some(checkpoint_wave),
                },
                tier: Some(tier),
                effective_schema: new_schema_hash,
                replay_tier_arg: pass_tier,
            })
        }
    }
}

fn build_checkpoints(
    source_digest: Digest,
    schema_hash: u64,
    waves: &[WaveBatch],
    outcomes: &[WaveOutcome],
) -> Vec<DebugCheckpoint> {
    let mut checkpoints = Vec::with_capacity(outcomes.len());
    let mut prev_state = Digest::ZERO;
    let (mut cum_out, mut cum_err) = (0usize, 0usize);
    for (idx, (wave, out)) in waves.iter().zip(outcomes.iter()).enumerate() {
        cum_out = cum_out.saturating_add(out.stdout.len());
        cum_err = cum_err.saturating_add(out.stderr.len());
        let mut h = Hasher::new(Domain::Module);
        h.write_str("zed.live_debug.ckpt.v1");
        h.write_bytes(prev_state.as_bytes());
        h.write_bytes(source_digest.as_bytes());
        h.write_u64(schema_hash);
        h.write_u64(wave.stamp.wave_epoch);
        h.write_u64(wave.input_digest);
        h.write_bytes(&out.stdout);
        h.write_bytes(&out.stderr);
        let state_digest = h.finish();
        prev_state = state_digest;
        checkpoints.push(DebugCheckpoint {
            wave_index: idx,
            wave_epoch: wave.stamp.wave_epoch,
            source_digest,
            schema_hash,
            state_digest,
            emitted_stdout_bytes: cum_out,
            emitted_stderr_bytes: cum_err,
        });
    }
    checkpoints
}

const fn digest_prefix_u64(d: Digest) -> u64 {
    let b = d.as_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

const fn continue_tier_label(tier: ContinueTier) -> &'static str {
    match tier {
        ContinueTier::ExactReuse => "exact_reuse",
        ContinueTier::RecomputeDownstream => "recompute_downstream",
        ContinueTier::RequiresMigration => "requires_migration",
    }
}

#[cfg(test)]
#[path = "live_debug/live_debug_cov_tests.rs"]
mod cov_tests;
