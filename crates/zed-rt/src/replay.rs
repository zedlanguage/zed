//! Deterministic [`RecordingHost`] and [`ReplayHost`] verifying bit-identical
//! reproduction of recorded R1 port executions.

use std::collections::BTreeMap;

pub use crate::port_mock::replay_v3::StoreReplayResult;
use crate::ports::{ClockReading, PortCaps, PortError, RtPortHost, normalize_port_path};
pub use crate::replay_codec::{
    FsDirEvent, LogEvent, NetEvent, PORT_ERR_BUDGET_EXCEEDED, PORT_ERR_INVALID_PATH, PORT_ERR_IO,
    PORT_ERR_NOT_FOUND, PORT_ERR_PERMISSION_DENIED, PORT_ERR_REPLAY_MISMATCH, PolicyEvent,
    ProcEvent, RandomEvent, ReplayEvent, ReplayFormatVersion, ReplayFsDirOp, ReplayLog,
    ReplayNetOp, ReplayPolicyKind, ReplayPolicyOutcome, ReplayStoreOp, ReplayWaveStamp, StoreEvent,
};
use crate::replay_err::{decode_port_error_event, static_capability};
pub use crate::replay_record::RecordingHost;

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

    fn match_nonwrite_error(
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

    fn match_write_error(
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

    fn replay_stream_write(&mut self, is_stdout: bool, bytes: &[u8]) -> Result<(), PortError> {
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
}

impl RtPortHost for ReplayHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }

    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.stdin_read_line_bounded(None)
    }

    fn stdin_read_line_bounded(
        &mut self,
        max_bytes: Option<usize>,
    ) -> Result<Option<String>, PortError> {
        self.caps.check_stdin()?;
        let (idx, ev) = self.peek_event("stdin.read_line")?;
        if let ReplayEvent::StdinRead { line } = ev {
            if let (Some(limit), Some(text)) = (max_bytes, line.as_ref())
                && text.len() > limit
            {
                let bytes = text.len();
                self.cursor += 1;
                return Err(PortError::BudgetExceeded { bytes, limit });
            }
            let out = line.clone();
            self.cursor += 1;
            return Ok(out);
        }
        if let Some(err) = Self::match_nonwrite_error(ev, "stdin.read_line", None) {
            self.cursor += 1;
            return Err(err);
        }
        let detail = format!("expected StdinRead, found {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.replay_stream_write(true, bytes)
    }

    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.replay_stream_write(false, bytes)
    }

    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        self.file_read_bounded(path, None)
    }

    fn file_read_bounded(
        &mut self,
        path: &str,
        max_bytes: Option<usize>,
    ) -> Result<Vec<u8>, PortError> {
        let norm = self.caps.check_read_path(path)?;
        let (idx, ev) = self.peek_event("fs.read")?;
        if let ReplayEvent::FileRead {
            path: recorded_path,
            content,
        } = ev
            && recorded_path == &norm
        {
            return match content {
                Some(data) => {
                    if let Some(limit) = max_bytes
                        && data.len() > limit
                    {
                        let bytes = data.len();
                        self.cursor += 1;
                        return Err(PortError::BudgetExceeded { bytes, limit });
                    }
                    let out = data.clone();
                    self.cursor += 1;
                    Ok(out)
                }
                None => {
                    self.cursor += 1;
                    Err(PortError::NotFound { path: norm })
                }
            };
        }
        if let Some(err) = Self::match_nonwrite_error(ev, "fs.read", Some(&norm)) {
            self.cursor += 1;
            return Err(err);
        }
        let detail = format!("fs.read(`{norm}`) diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        let norm = self.caps.check_write_path(path)?;
        let (idx, ev) = self.peek_event("fs.write")?;
        if let ReplayEvent::FileWrite {
            path: recorded_path,
            bytes: recorded_bytes,
        } = ev
            && recorded_path == &norm
            && recorded_bytes.as_slice() == bytes
        {
            self.cursor += 1;
            self.files.insert(norm, bytes.to_vec());
            return Ok(());
        }
        if let Some(err) = Self::match_write_error(ev, "fs.write", &norm, bytes) {
            self.cursor += 1;
            return Err(err);
        }
        let detail = format!("fs.write(`{norm}`) diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.caps.check_clock()?;
        let (idx, ev) = self.peek_event("clock.now")?;
        if let ReplayEvent::ClockNow(reading) = ev {
            let reading = *reading;
            self.cursor += 1;
            self.last_monotonic_ns = reading.monotonic_ns;
            return Ok(reading);
        }
        if let Some(err) = Self::match_nonwrite_error(ev, "clock.now", None) {
            self.cursor += 1;
            return Err(err);
        }
        let detail = format!("expected ClockNow, found {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    fn monotonic_ns_unchecked(&self) -> u64 {
        self.last_monotonic_ns
    }
}
