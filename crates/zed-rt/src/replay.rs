//! Deterministic [`RecordingHost`] and [`ReplayHost`] verifying bit-identical
//! reproduction of recorded R1 port executions.

use std::collections::BTreeMap;

use crate::ports::{ClockReading, PortCaps, PortError, RtPortHost, normalize_port_path};
pub use crate::replay_codec::{
    PORT_ERR_IO, PORT_ERR_NOT_FOUND, PORT_ERR_PERMISSION_DENIED, ReplayEvent, ReplayLog,
};
use crate::replay_codec::{decode_port_error_event, encode_port_error_event};

/// Port host wrapper that forwards calls to `inner` while recording every granted
/// interaction into a [`ReplayLog`].
#[derive(Clone, Debug)]
pub struct RecordingHost<H: RtPortHost> {
    inner: H,
    log: ReplayLog,
}

impl<H: RtPortHost> RecordingHost<H> {
    /// Wraps `inner` with an empty [`ReplayLog`].
    #[must_use]
    pub const fn new(inner: H) -> Self {
        Self {
            inner,
            log: ReplayLog::new(),
        }
    }

    /// Borrowed view of the inner host.
    #[must_use]
    pub const fn inner(&self) -> &H {
        &self.inner
    }

    /// Borrowed view of the accumulated replay log.
    #[must_use]
    pub const fn log(&self) -> &ReplayLog {
        &self.log
    }

    /// Consumes the wrapper and returns `(inner, log)`.
    #[must_use]
    pub fn into_parts(self) -> (H, ReplayLog) {
        (self.inner, self.log)
    }
}

fn record_stdin_result(
    log: &mut ReplayLog,
    res: Result<Option<String>, PortError>,
) -> Result<Option<String>, PortError> {
    match res {
        Ok(line) => {
            log.push(ReplayEvent::StdinRead { line: line.clone() });
            Ok(line)
        }
        Err(err) => {
            log.push(encode_port_error_event("stdin.read_line", "", &err));
            Err(err)
        }
    }
}

fn record_stream_write(
    log: &mut ReplayLog,
    is_stdout: bool,
    bytes: &[u8],
    res: Result<(), PortError>,
) -> Result<(), PortError> {
    let op = if is_stdout {
        "stdout.write"
    } else {
        "stderr.write"
    };
    match res {
        Ok(()) => {
            let ev = if is_stdout {
                ReplayEvent::StdoutWrite {
                    bytes: bytes.to_vec(),
                }
            } else {
                ReplayEvent::StderrWrite {
                    bytes: bytes.to_vec(),
                }
            };
            log.push(ev);
            Ok(())
        }
        Err(err) => {
            log.push(encode_port_error_event(op, "", &err));
            Err(err)
        }
    }
}

fn record_file_read_result(
    log: &mut ReplayLog,
    norm: String,
    res: Result<Vec<u8>, PortError>,
) -> Result<Vec<u8>, PortError> {
    match res {
        Ok(data) => {
            log.push(ReplayEvent::FileRead {
                path: norm,
                content: Some(data.clone()),
            });
            Ok(data)
        }
        Err(PortError::NotFound { path: missing }) => {
            log.push(ReplayEvent::FileRead {
                path: missing.clone(),
                content: None,
            });
            Err(PortError::NotFound { path: missing })
        }
        Err(err) => {
            log.push(encode_port_error_event("fs.read", &norm, &err));
            Err(err)
        }
    }
}

fn record_file_write_result(
    log: &mut ReplayLog,
    norm: String,
    bytes: &[u8],
    res: Result<(), PortError>,
) -> Result<(), PortError> {
    match res {
        Ok(()) => {
            log.push(ReplayEvent::FileWrite {
                path: norm,
                bytes: bytes.to_vec(),
            });
            Ok(())
        }
        Err(err) => {
            log.push(encode_port_error_event("fs.write", &norm, &err));
            Err(err)
        }
    }
}

fn record_clock_result(
    log: &mut ReplayLog,
    res: Result<ClockReading, PortError>,
) -> Result<ClockReading, PortError> {
    match res {
        Ok(reading) => {
            log.push(ReplayEvent::ClockNow(reading));
            Ok(reading)
        }
        Err(err) => {
            log.push(encode_port_error_event("clock.now", "", &err));
            Err(err)
        }
    }
}

impl<H: RtPortHost> RtPortHost for RecordingHost<H> {
    fn caps(&self) -> &PortCaps {
        self.inner.caps()
    }

    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.stdin_read_line_bounded(None)
    }

    fn stdin_read_line_bounded(
        &mut self,
        max_bytes: Option<usize>,
    ) -> Result<Option<String>, PortError> {
        self.inner.caps().check_stdin()?;
        let res = self.inner.stdin_read_line_bounded(max_bytes);
        record_stdin_result(&mut self.log, res)
    }

    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.inner.caps().check_stdout()?;
        let res = self.inner.stdout_write(bytes);
        record_stream_write(&mut self.log, true, bytes, res)
    }

    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.inner.caps().check_stderr()?;
        let res = self.inner.stderr_write(bytes);
        record_stream_write(&mut self.log, false, bytes, res)
    }

    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        self.file_read_bounded(path, None)
    }

    fn file_read_bounded(
        &mut self,
        path: &str,
        max_bytes: Option<usize>,
    ) -> Result<Vec<u8>, PortError> {
        let norm = self.inner.caps().check_read_path(path)?;
        let res = self.inner.file_read_bounded(&norm, max_bytes);
        record_file_read_result(&mut self.log, norm, res)
    }

    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        let norm = self.inner.caps().check_write_path(path)?;
        let res = self.inner.file_write(&norm, bytes);
        record_file_write_result(&mut self.log, norm, bytes, res)
    }

    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.inner.caps().check_clock()?;
        let res = self.inner.clock_now();
        record_clock_result(&mut self.log, res)
    }

    fn monotonic_ns_unchecked(&self) -> u64 {
        self.inner.monotonic_ns_unchecked()
    }
}

/// Deterministic offline replay host that serves recorded inputs and verifies that
/// every output matches the recorded [`ReplayLog`] bit-for-bit.
#[derive(Clone, Debug)]
pub struct ReplayHost {
    caps: PortCaps,
    log: ReplayLog,
    cursor: usize,
    last_monotonic_ns: u64,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    files: BTreeMap<String, Vec<u8>>,
}

impl ReplayHost {
    /// Creates a replay host enforcing `caps` over `log`.
    ///
    /// Seeds `last_monotonic_ns` from the first recorded [`ReplayEvent::ClockNow`]
    /// (or `0` when the log contains no clock reads). Wall-clock limits under
    /// replay observe only recorded `ClockNow` timestamps; internal limit-check
    /// ticks between clock calls are not logged and do not synthesize elapsed time.
    #[must_use]
    pub fn new(caps: PortCaps, log: ReplayLog) -> Self {
        let initial_monotonic_ns = log
            .events
            .iter()
            .find_map(|ev| match ev {
                ReplayEvent::ClockNow(reading) => Some(reading.monotonic_ns),
                _ => None,
            })
            .unwrap_or(0);
        Self {
            caps,
            log,
            cursor: 0,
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

    /// Verifies that the replayed execution consumed every recorded event cleanly.
    pub fn finish(&self) -> Result<(), PortError> {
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

    fn next_event(&mut self, expected: &'static str) -> Result<(usize, &ReplayEvent), PortError> {
        let idx = self.cursor;
        let ev = self
            .log
            .events
            .get(idx)
            .ok_or_else(|| PortError::ReplayMismatch {
                index: idx,
                detail: format!("log exhausted while expecting {expected}"),
            })?;
        self.cursor += 1;
        Ok((idx, ev))
    }
}

impl RtPortHost for ReplayHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }

    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.caps.check_stdin()?;
        let (idx, ev) = self.next_event("stdin.read_line")?;
        match ev {
            ReplayEvent::StdinRead { line } => Ok(line.clone()),
            ReplayEvent::PortError {
                op,
                target,
                kind,
                detail,
            } if op == "stdin.read_line" => Err(decode_port_error_event(
                "stdin.read_line",
                target,
                *kind,
                detail,
            )),
            other => Err(PortError::ReplayMismatch {
                index: idx,
                detail: format!("expected StdinRead, found {other:?}"),
            }),
        }
    }

    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stdout()?;
        let (idx, ev) = self.next_event("stdout.write")?;
        match ev {
            ReplayEvent::StdoutWrite { bytes: recorded } if recorded.as_slice() == bytes => {
                self.stdout.extend_from_slice(bytes);
                Ok(())
            }
            ReplayEvent::PortError {
                op,
                target,
                kind,
                detail,
            } if op == "stdout.write" => Err(decode_port_error_event(
                "stdout.write",
                target,
                *kind,
                detail,
            )),
            other => Err(PortError::ReplayMismatch {
                index: idx,
                detail: format!("stdout.write diverged from recorded {other:?}"),
            }),
        }
    }

    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stderr()?;
        let (idx, ev) = self.next_event("stderr.write")?;
        match ev {
            ReplayEvent::StderrWrite { bytes: recorded } if recorded.as_slice() == bytes => {
                self.stderr.extend_from_slice(bytes);
                Ok(())
            }
            ReplayEvent::PortError {
                op,
                target,
                kind,
                detail,
            } if op == "stderr.write" => Err(decode_port_error_event(
                "stderr.write",
                target,
                *kind,
                detail,
            )),
            other => Err(PortError::ReplayMismatch {
                index: idx,
                detail: format!("stderr.write diverged from recorded {other:?}"),
            }),
        }
    }

    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        let norm = self.caps.check_read_path(path)?;
        let (idx, ev) = self.next_event("fs.read")?;
        match ev {
            ReplayEvent::FileRead {
                path: recorded_path,
                content,
            } if recorded_path == &norm => match content {
                Some(data) => Ok(data.clone()),
                None => Err(PortError::NotFound { path: norm }),
            },
            ReplayEvent::PortError {
                op,
                target,
                kind,
                detail,
            } if op == "fs.read" && target == &norm => {
                Err(decode_port_error_event("fs.read", &norm, *kind, detail))
            }
            other => Err(PortError::ReplayMismatch {
                index: idx,
                detail: format!("fs.read(`{norm}`) diverged from recorded {other:?}"),
            }),
        }
    }

    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        let norm = self.caps.check_write_path(path)?;
        let (idx, ev) = self.next_event("fs.write")?;
        match ev {
            ReplayEvent::FileWrite {
                path: recorded_path,
                bytes: recorded_bytes,
            } if recorded_path == &norm && recorded_bytes.as_slice() == bytes => {
                self.files.insert(norm, bytes.to_vec());
                Ok(())
            }
            ReplayEvent::PortError {
                op,
                target,
                kind,
                detail,
            } if op == "fs.write" && target == &norm => {
                Err(decode_port_error_event("fs.write", &norm, *kind, detail))
            }
            other => Err(PortError::ReplayMismatch {
                index: idx,
                detail: format!("fs.write(`{norm}`) diverged from recorded {other:?}"),
            }),
        }
    }

    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.caps.check_clock()?;
        let (idx, ev) = self.next_event("clock.now")?;
        match ev {
            ReplayEvent::ClockNow(reading) => {
                let reading = *reading;
                self.last_monotonic_ns = reading.monotonic_ns;
                Ok(reading)
            }
            ReplayEvent::PortError {
                op,
                target,
                kind,
                detail,
            } if op == "clock.now" => {
                Err(decode_port_error_event("clock.now", target, *kind, detail))
            }
            other => Err(PortError::ReplayMismatch {
                index: idx,
                detail: format!("expected ClockNow, found {other:?}"),
            }),
        }
    }

    fn monotonic_ns_unchecked(&self) -> u64 {
        self.last_monotonic_ns
    }
}
