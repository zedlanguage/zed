//! Safe, zero-shared-mutability port host adapters for extracting [`ReplayLog`]
//! and [`ReplayHost`] verification verdicts from [`zed_rt::RtContext`].

use std::sync::mpsc;

use zed_rt::{ClockReading, PortCaps, PortError, RecordingHost, ReplayHost, ReplayLog, RtPortHost};

/// Captured outcome emitted when a [`ReplayHost`] finishes executing inside `RtContext`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ReplayVerdict {
    /// First mid-run error or end-of-run `finish()` mismatch, if any.
    pub(crate) error: Option<PortError>,
    /// Verified `stdout` bytes reproduced during replay.
    pub(crate) stdout: Vec<u8>,
    /// Verified `stderr` bytes reproduced during replay.
    pub(crate) stderr: Vec<u8>,
    /// Number of replay events verified.
    pub(crate) events_consumed: usize,
}

/// Wraps a [`RecordingHost`] and transmits its accumulated [`ReplayLog`] on drop.
pub(crate) struct DroppingRecorder<H: RtPortHost> {
    inner: RecordingHost<H>,
    tx: mpsc::SyncSender<ReplayLog>,
}

impl<H: RtPortHost> DroppingRecorder<H> {
    pub(crate) fn new(inner: H) -> (Self, mpsc::Receiver<ReplayLog>) {
        let (tx, rx) = mpsc::sync_channel(1);
        (
            Self {
                inner: RecordingHost::new(inner),
                tx,
            },
            rx,
        )
    }
}

impl<H: RtPortHost> Drop for DroppingRecorder<H> {
    fn drop(&mut self) {
        let _ = self.tx.try_send(self.inner.log().clone());
    }
}

impl<H: RtPortHost> RtPortHost for DroppingRecorder<H> {
    fn caps(&self) -> &PortCaps {
        self.inner.caps()
    }

    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.inner.stdin_read_line()
    }

    fn stdin_read_line_bounded(
        &mut self,
        max_bytes: Option<usize>,
    ) -> Result<Option<String>, PortError> {
        self.inner.stdin_read_line_bounded(max_bytes)
    }

    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.inner.stdout_write(bytes)
    }

    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.inner.stderr_write(bytes)
    }

    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        self.inner.file_read(path)
    }

    fn file_read_bounded(
        &mut self,
        path: &str,
        max_bytes: Option<usize>,
    ) -> Result<Vec<u8>, PortError> {
        self.inner.file_read_bounded(path, max_bytes)
    }

    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        self.inner.file_write(path, bytes)
    }

    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.inner.clock_now()
    }

    fn monotonic_ns_unchecked(&self) -> u64 {
        self.inner.monotonic_ns_unchecked()
    }
}

/// Wraps a [`ReplayHost`], captures any mid-run mismatch error, and verifies
/// `finish()` on drop.
pub(crate) struct DroppingReplayer {
    inner: ReplayHost,
    first_error: Option<PortError>,
    tx: mpsc::SyncSender<ReplayVerdict>,
}

impl DroppingReplayer {
    pub(crate) fn new(caps: PortCaps, log: ReplayLog) -> (Self, mpsc::Receiver<ReplayVerdict>) {
        let (tx, rx) = mpsc::sync_channel(1);
        (
            Self {
                inner: ReplayHost::new(caps, log),
                first_error: None,
                tx,
            },
            rx,
        )
    }

    fn record_err<T>(&mut self, res: Result<T, PortError>) -> Result<T, PortError> {
        if let Err(ref err) = res
            && self.first_error.is_none()
        {
            self.first_error = Some(err.clone());
        }
        res
    }
}

impl Drop for DroppingReplayer {
    fn drop(&mut self) {
        let error = self
            .first_error
            .take()
            .or_else(|| self.inner.finish().err());
        let _ = self.tx.try_send(ReplayVerdict {
            error,
            stdout: self.inner.stdout_bytes().to_vec(),
            stderr: self.inner.stderr_bytes().to_vec(),
            events_consumed: self.inner.cursor(),
        });
    }
}

impl RtPortHost for DroppingReplayer {
    fn caps(&self) -> &PortCaps {
        self.inner.caps()
    }

    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        let res = self.inner.stdin_read_line();
        self.record_err(res)
    }

    fn stdin_read_line_bounded(
        &mut self,
        max_bytes: Option<usize>,
    ) -> Result<Option<String>, PortError> {
        let res = self.inner.stdin_read_line_bounded(max_bytes);
        self.record_err(res)
    }

    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        let res = self.inner.stdout_write(bytes);
        self.record_err(res)
    }

    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        let res = self.inner.stderr_write(bytes);
        self.record_err(res)
    }

    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        let res = self.inner.file_read(path);
        self.record_err(res)
    }

    fn file_read_bounded(
        &mut self,
        path: &str,
        max_bytes: Option<usize>,
    ) -> Result<Vec<u8>, PortError> {
        let res = self.inner.file_read_bounded(path, max_bytes);
        self.record_err(res)
    }

    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        let res = self.inner.file_write(path, bytes);
        self.record_err(res)
    }

    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        let res = self.inner.clock_now();
        self.record_err(res)
    }

    fn monotonic_ns_unchecked(&self) -> u64 {
        self.inner.monotonic_ns_unchecked()
    }
}

#[cfg(test)]
mod tests {
    use zed_rt::MemoryPortHost;

    use super::*;

    #[test]
    fn dropping_recorder_and_replayer_cover_all_port_methods_and_errors() {
        let caps = PortCaps {
            stdin: true,
            stdout: true,
            stderr: true,
            clock: true,
            ..PortCaps::default()
        }
        .allow_read("a.txt")
        .unwrap()
        .allow_write("b.txt")
        .unwrap();

        let mem = MemoryPortHost::new(caps.clone())
            .with_stdin(b"line1\nline2\n".to_vec())
            .with_file("a.txt", b"hello".to_vec())
            .unwrap()
            .with_clock(10, 20, 5);
        let (mut rec, rx_log) = DroppingRecorder::new(mem);
        assert!(rec.caps().stdout);
        assert_eq!(rec.monotonic_ns_unchecked(), 20);
        assert_eq!(rec.stdin_read_line().unwrap(), Some("line1".to_owned()));
        assert_eq!(
            rec.stdin_read_line_bounded(Some(16)).unwrap(),
            Some("line2".to_owned())
        );
        rec.stdout_write(b"out").unwrap();
        rec.stderr_write(b"err").unwrap();
        assert_eq!(rec.file_read("a.txt").unwrap(), b"hello");
        assert_eq!(rec.file_read_bounded("a.txt", Some(16)).unwrap(), b"hello");
        rec.file_write("b.txt", b"written").unwrap();
        let clk = rec.clock_now().unwrap();
        assert_eq!(clk.monotonic_ns, 20);
        drop(rec);
        let log = rx_log.recv().unwrap();
        assert_eq!(log.len(), 8);

        // Full matching replay across all 8 events (including bounded reads).
        let (mut rep, rx_v) = DroppingReplayer::new(caps.clone(), log.clone());
        assert!(rep.caps().stdin);
        assert_eq!(rep.monotonic_ns_unchecked(), 20);
        assert_eq!(rep.stdin_read_line().unwrap(), Some("line1".to_owned()));
        assert_eq!(
            rep.stdin_read_line_bounded(Some(16)).unwrap(),
            Some("line2".to_owned())
        );
        rep.stdout_write(b"out").unwrap();
        rep.stderr_write(b"err").unwrap();
        assert_eq!(rep.file_read("a.txt").unwrap(), b"hello");
        assert_eq!(rep.file_read_bounded("a.txt", Some(16)).unwrap(), b"hello");
        rep.file_write("b.txt", b"written").unwrap();
        assert_eq!(rep.clock_now().unwrap().wall_ns, 10);
        drop(rep);
        let verdict = rx_v.recv().unwrap();
        assert_eq!(verdict.error, None);
        assert_eq!(verdict.stdout, b"out");
        assert_eq!(verdict.stderr, b"err");
        assert_eq!(verdict.events_consumed, 8);

        // Mid-run mismatch is captured as `first_error`, and early stop triggers `finish()`.
        let (mut bad_rep, rx_bad) = DroppingReplayer::new(caps.clone(), log.clone());
        assert!(bad_rep.stdout_write(b"wrong").is_err());
        drop(bad_rep);
        assert!(rx_bad.recv().unwrap().error.is_some());

        let (early_rep, rx_early) = DroppingReplayer::new(caps, log);
        drop(early_rep);
        assert!(rx_early.recv().unwrap().error.is_some());
    }
}
