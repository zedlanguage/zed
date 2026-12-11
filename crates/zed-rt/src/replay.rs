//! Deterministic [`RecordingHost`] and [`ReplayHost`] verifying bit-identical
//! reproduction of recorded R1 port executions.

pub mod merkle;

use std::collections::BTreeMap;

pub use crate::port_mock::replay_v3::StoreReplayResult;
use crate::ports::{PortCaps, PortError, normalize_port_path};
pub use crate::replay_codec::{
    FsDirEvent, LogEvent, NetEvent, PORT_ERR_BUDGET_EXCEEDED, PORT_ERR_INVALID_PATH, PORT_ERR_IO,
    PORT_ERR_NOT_FOUND, PORT_ERR_PERMISSION_DENIED, PORT_ERR_REPLAY_MISMATCH, PolicyEvent,
    ProcEvent, RandomEvent, ReplayEvent, ReplayFormatVersion, ReplayFsDirOp, ReplayLog,
    ReplayNetOp, ReplayPolicyKind, ReplayPolicyOutcome, ReplayStoreOp, ReplayWaveStamp, StoreEvent,
};
use crate::replay_err::{decode_port_error_event, static_capability};
pub use crate::replay_record::RecordingHost;
pub use merkle::{
    REPLAY_MERKLE_MAGIC_V3, ReplayMerkleChain, ReplayMerkleEntry, ReplayMerkleError,
    compute_replay_genesis, compute_replay_merkle_root, digest_hex, verify_replay_merkle_chain,
};

/// Deterministic offline replay host that serves recorded inputs and verifies that
/// every output matches the recorded [`ReplayLog`] bit-for-bit.
#[derive(Clone, Debug)]
pub struct ReplayHost {
    caps: PortCaps,
    log: ReplayLog,
    cursor: usize,
    diverged: Option<usize>,
    current_wave: Option<ReplayWaveStamp>,
    last_monotonic_ns: u64,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    files: BTreeMap<String, Vec<u8>>,
}

impl ReplayHost {
    /// Creates a replay host enforcing `caps` over `log`.
    ///
    /// Anchors `last_monotonic_ns` from `log.initial_monotonic_ns()` when recorded
    /// (`ZEDRLOG2`, preserving exact wall-clock timeout semantics across recording
    /// and replay), falling back to the first `ClockNow` or `0` for
    /// legacy `ZEDRLOG1` or synthetic logs.
    #[must_use]
    pub fn new(caps: PortCaps, log: ReplayLog) -> Self {
        let initial_monotonic_ns = log.initial_monotonic_ns.unwrap_or_else(|| {
            log.events
                .iter()
                .find_map(|ev| match ev {
                    ReplayEvent::ClockNow(reading) => Some(reading.monotonic_ns),
                    _ => None,
                })
                .unwrap_or(0)
        });
        Self {
            caps,
            log,
            cursor: 0,
            diverged: None,
            current_wave: None,
            last_monotonic_ns: initial_monotonic_ns,
            stdout: Vec::new(),
            stderr: Vec::new(),
            files: BTreeMap::new(),
        }
    }

    /// Number of recorded events consumed so far.
    #[must_use]
    pub const fn cursor(&self) -> usize {
        self.cursor
    }

    /// Number of unconsumed recorded events remaining in the log.
    #[must_use]
    pub fn remaining_events(&self) -> usize {
        self.log.events.len().saturating_sub(self.cursor)
    }

    /// Returns `true` iff replay has permanently latched a divergence error.
    #[must_use]
    pub const fn is_diverged(&self) -> bool {
        self.diverged.is_some()
    }

    /// Returns the first event index where divergence was latched, if any.
    #[must_use]
    pub const fn diverged_at(&self) -> Option<usize> {
        self.diverged
    }

    /// Returns the most recently verified wave-boundary stamp, if any.
    #[must_use]
    pub const fn current_wave(&self) -> Option<ReplayWaveStamp> {
        self.current_wave
    }

    /// Peeks at the next event's wave stamp if the cursor sits directly on a `WaveBoundary`.
    #[must_use]
    pub fn next_wave_boundary(&self) -> Option<ReplayWaveStamp> {
        match self.log.events.get(self.cursor) {
            Some(ReplayEvent::WaveBoundary { stamp, .. }) => Some(*stamp),
            _ => None,
        }
    }

    /// Verified `stdout` bytes reproduced during replay.
    #[must_use]
    pub fn stdout_bytes(&self) -> &[u8] {
        &self.stdout
    }

    /// Verified `stderr` bytes reproduced during replay.
    #[must_use]
    pub fn stderr_bytes(&self) -> &[u8] {
        &self.stderr
    }

    /// Verified file bytes written during replay.
    #[must_use]
    pub fn file_bytes(&self, path: &str) -> Option<&[u8]> {
        let norm = normalize_port_path(path).ok()?;
        self.files.get(&norm).map(Vec::as_slice)
    }

    /// Verifies that the replayed execution never diverged and consumed every recorded event.
    pub fn finish(&self) -> Result<(), PortError> {
        if let Some(index) = self.diverged {
            return Err(PortError::ReplayMismatch {
                index,
                detail: format!("replay diverged at event {index}"),
            });
        }
        if self.cursor == self.log.events.len() {
            Ok(())
        } else {
            Err(PortError::ReplayMismatch {
                index: self.cursor,
                detail: format!(
                    "replay stopped early: consumed {} of {} events",
                    self.cursor,
                    self.log.events.len()
                ),
            })
        }
    }

    /// Verifies that replay did not diverge and stopped at an explicit `Continue`
    /// handoff boundary `expected_cursor`.
    pub fn finish_at_boundary(&self, expected_cursor: usize) -> Result<(), PortError> {
        if let Some(index) = self.diverged {
            return Err(PortError::ReplayMismatch {
                index,
                detail: format!("replay diverged at event {index}"),
            });
        }
        if self.cursor == expected_cursor {
            Ok(())
        } else {
            Err(PortError::ReplayMismatch {
                index: self.cursor,
                detail: format!(
                    "replay boundary mismatch: cursor at {}, expected {expected_cursor}",
                    self.cursor
                ),
            })
        }
    }

    pub(crate) const fn caps_ref(&self) -> &PortCaps {
        &self.caps
    }

    pub(crate) const fn monotonic_ns_snapshot(&self) -> u64 {
        self.last_monotonic_ns
    }

    pub(crate) const fn advance_monotonic_ns(&mut self, delta_ns: u64) {
        self.last_monotonic_ns = self.last_monotonic_ns.saturating_add(delta_ns);
    }

    pub(crate) const fn sync_monotonic_ns(&mut self, clock_ns: u64) {
        if clock_ns > self.last_monotonic_ns {
            self.last_monotonic_ns = clock_ns;
        }
    }

    pub(crate) const fn set_current_wave(&mut self, stamp: ReplayWaveStamp) {
        self.current_wave = Some(stamp);
    }

    pub(crate) const fn advance_cursor(&mut self) {
        self.cursor += 1;
    }

    pub(crate) fn latch_mismatch(&mut self, index: usize, detail: String) -> PortError {
        let _ = self.diverged.get_or_insert(index);
        PortError::ReplayMismatch { index, detail }
    }

    pub(crate) fn peek_event(
        &mut self,
        expected: &'static str,
    ) -> Result<(usize, &ReplayEvent), PortError> {
        if let Some(first) = self.diverged {
            return Err(PortError::ReplayMismatch {
                index: first,
                detail: format!("replay already diverged at event {first}; refusing {expected}"),
            });
        }
        let idx = self.cursor;
        if idx >= self.log.events.len() {
            return Err(
                self.latch_mismatch(idx, format!("log exhausted while expecting {expected}"))
            );
        }
        Ok((idx, &self.log.events[idx]))
    }

    pub(crate) fn match_nonwrite_error(
        ev: &ReplayEvent,
        expected_op: &'static str,
        expected_target: Option<&str>,
    ) -> Option<PortError> {
        match ev {
            ReplayEvent::BudgetExceeded {
                op,
                target,
                bytes,
                limit,
            } if op == expected_op && expected_target.is_none_or(|t| target == t) => {
                Some(PortError::BudgetExceeded {
                    bytes: usize::try_from(*bytes).unwrap_or(usize::MAX),
                    limit: usize::try_from(*limit).unwrap_or(usize::MAX),
                })
            }
            ReplayEvent::PermissionError {
                op,
                capability,
                target,
            } if op == expected_op && expected_target.is_none_or(|t| target == t) => {
                Some(PortError::PermissionDenied {
                    capability: static_capability(capability, expected_op),
                    target: target.clone(),
                })
            }
            ReplayEvent::PortError {
                op,
                target,
                kind,
                detail,
            } if op == expected_op && expected_target.is_none_or(|t| target == t) => {
                Some(decode_port_error_event(
                    expected_op,
                    expected_target.unwrap_or(target),
                    *kind,
                    "",
                    detail,
                ))
            }
            _ => None,
        }
    }

    pub(crate) fn match_write_error(
        ev: &ReplayEvent,
        expected_op: &'static str,
        expected_target: &str,
        bytes: &[u8],
    ) -> Option<PortError> {
        match ev {
            ReplayEvent::WriteError {
                op,
                target,
                bytes: recorded_bytes,
                kind,
                capability,
                detail,
            } if op == expected_op
                && target == expected_target
                && recorded_bytes.as_slice() == bytes =>
            {
                Some(decode_port_error_event(
                    expected_op,
                    expected_target,
                    *kind,
                    capability,
                    detail,
                ))
            }
            ReplayEvent::PortError {
                op,
                target,
                kind,
                detail,
            } if op == expected_op && target == expected_target => Some(decode_port_error_event(
                expected_op,
                expected_target,
                *kind,
                "",
                detail,
            )),
            _ => None,
        }
    }

    pub(crate) fn replay_stream_write(
        &mut self,
        is_stdout: bool,
        bytes: &[u8],
    ) -> Result<(), PortError> {
        let op = if is_stdout {
            self.caps.check_stdout()?;
            "stdout.write"
        } else {
            self.caps.check_stderr()?;
            "stderr.write"
        };
        let (idx, ev) = self.peek_event(op)?;
        let matched = match ev {
            ReplayEvent::StdoutWrite { bytes: recorded } if is_stdout => {
                recorded.as_slice() == bytes
            }
            ReplayEvent::StderrWrite { bytes: recorded } if !is_stdout => {
                recorded.as_slice() == bytes
            }
            _ => false,
        };
        if matched {
            self.cursor += 1;
            if is_stdout {
                self.stdout.extend_from_slice(bytes);
            } else {
                self.stderr.extend_from_slice(bytes);
            }
            return Ok(());
        }
        if let Some(err) = Self::match_write_error(ev, op, "", bytes) {
            self.cursor += 1;
            return Err(err);
        }
        let detail = format!("{op} diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    pub(crate) fn insert_replayed_file(&mut self, norm: String, bytes: Vec<u8>) {
        self.files.insert(norm, bytes);
    }
}

impl ReplayLog {
    /// Builds an optional tamper-evident `ZEDRLOG3` BLAKE3 Merkle hash-chain for this log.
    #[must_use]
    pub fn build_merkle_chain(&self, key: Option<&[u8; 32]>) -> ReplayMerkleChain {
        ReplayMerkleChain::build(self, key)
    }

    /// Verifies a `ZEDRLOG3` BLAKE3 Merkle hash-chain against this log.
    pub fn verify_merkle_chain(
        &self,
        chain: &ReplayMerkleChain,
        key: Option<&[u8; 32]>,
    ) -> Result<(), ReplayMerkleError> {
        verify_replay_merkle_chain(self, chain, key)
    }
}
