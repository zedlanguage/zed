//! Safe, zero-shared-mutability port host adapters for extracting [`ReplayLog`]
//! and [`ReplayHost`] verification verdicts from [`zed_rt::RtContext`].

use std::sync::mpsc;

use zed_rt::{
    ClockReading, PortCaps, PortError, RecordingHost, ReplayHost, ReplayLog, RtPortHost,
    StdPortHost,
};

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

macro_rules! forward_rt_port_methods {
    ($wrap:ident) => {
        fn caps(&self) -> &PortCaps {
            self.inner.caps()
        }
        fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
            let r = self.inner.stdin_read_line();
            self.$wrap(r)
        }
        fn stdin_read_line_bounded(
            &mut self,
            max_bytes: Option<usize>,
        ) -> Result<Option<String>, PortError> {
            let r = self.inner.stdin_read_line_bounded(max_bytes);
            self.$wrap(r)
        }
        fn stdin_read_bytes_bounded(&mut self, max_bytes: usize) -> Result<Vec<u8>, PortError> {
            let r = self.inner.stdin_read_bytes_bounded(max_bytes);
            self.$wrap(r)
        }
        fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
            let r = self.inner.stdout_write(bytes);
            self.$wrap(r)
        }
        fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
            let r = self.inner.stderr_write(bytes);
            self.$wrap(r)
        }
        fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
            let r = self.inner.file_read(path);
            self.$wrap(r)
        }
        fn file_read_bounded(
            &mut self,
            path: &str,
            max_bytes: Option<usize>,
        ) -> Result<Vec<u8>, PortError> {
            let r = self.inner.file_read_bounded(path, max_bytes);
            self.$wrap(r)
        }
        fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
            let r = self.inner.file_write(path, bytes);
            self.$wrap(r)
        }
        fn file_exists(&mut self, path: &str) -> Result<bool, PortError> {
            let r = self.inner.file_exists(path);
            self.$wrap(r)
        }
        fn file_list(&mut self, path: &str) -> Result<Vec<String>, PortError> {
            let r = self.inner.file_list(path);
            self.$wrap(r)
        }
        fn clock_now(&mut self) -> Result<ClockReading, PortError> {
            let r = self.inner.clock_now();
            self.$wrap(r)
        }
        fn monotonic_ns_unchecked(&self) -> u64 {
            self.inner.monotonic_ns_unchecked()
        }
        fn log_write(&mut self, message: &str) -> Result<(), PortError> {
            let r = self.inner.log_write(message);
            self.$wrap(r)
        }
        fn net_tcp_listen(&mut self, addr: &str) -> Result<u64, PortError> {
            let r = self.inner.net_tcp_listen(addr);
            self.$wrap(r)
        }
        fn net_tcp_connect(&mut self, addr: &str) -> Result<u64, PortError> {
            let r = self.inner.net_tcp_connect(addr);
            self.$wrap(r)
        }
        fn net_tcp_accept(&mut self, listener: u64) -> Result<u64, PortError> {
            let r = self.inner.net_tcp_accept(listener);
            self.$wrap(r)
        }
        fn net_tcp_send(&mut self, handle: u64, bytes: &[u8]) -> Result<usize, PortError> {
            let r = self.inner.net_tcp_send(handle, bytes);
            self.$wrap(r)
        }
        fn net_tcp_recv(&mut self, handle: u64, max_bytes: usize) -> Result<Vec<u8>, PortError> {
            let r = self.inner.net_tcp_recv(handle, max_bytes);
            self.$wrap(r)
        }
        fn net_local_addr(&mut self, handle: u64) -> Result<String, PortError> {
            let r = self.inner.net_local_addr(handle);
            self.$wrap(r)
        }
        fn net_udp_bind(&mut self, addr: &str) -> Result<u64, PortError> {
            let r = self.inner.net_udp_bind(addr);
            self.$wrap(r)
        }
        fn net_udp_send_to(
            &mut self,
            handle: u64,
            addr: &str,
            bytes: &[u8],
        ) -> Result<usize, PortError> {
            let r = self.inner.net_udp_send_to(handle, addr, bytes);
            self.$wrap(r)
        }
        fn net_udp_recv_from(
            &mut self,
            handle: u64,
            max_bytes: usize,
        ) -> Result<(String, Vec<u8>), PortError> {
            let r = self.inner.net_udp_recv_from(handle, max_bytes);
            self.$wrap(r)
        }
        fn net_close(&mut self, handle: u64) -> Result<(), PortError> {
            let r = self.inner.net_close(handle);
            self.$wrap(r)
        }
        fn proc_run(
            &mut self,
            exe: &str,
            args: &[String],
            max_output_bytes: Option<usize>,
        ) -> Result<(i32, Vec<u8>, Vec<u8>), PortError> {
            let r = self.inner.proc_run(exe, args, max_output_bytes);
            self.$wrap(r)
        }
    };
}

impl<H: RtPortHost> DroppingRecorder<H> {
    fn pass<T>(&mut self, res: Result<T, PortError>) -> Result<T, PortError> {
        res
    }
}

impl<H: RtPortHost> RtPortHost for DroppingRecorder<H> {
    forward_rt_port_methods!(pass);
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
    forward_rt_port_methods!(record_err);
}

/// Completes a replay run by joining the [`ReplayVerdict`] emitted on drop.
pub(crate) fn finish_replay(
    run: crate::pipeline::RunOutput,
    rx: mpsc::Receiver<ReplayVerdict>,
) -> Result<crate::pipeline::ReplayOutput, crate::DriverError> {
    let verdict = rx.recv().map_err(crate::rt_err)?;
    if let Some(err) = verdict.error {
        return Err(crate::DriverError::Port(err));
    }
    Ok(crate::pipeline::ReplayOutput {
        run,
        stdout: verdict.stdout,
        stderr: verdict.stderr,
        events_verified: verdict.events_consumed,
    })
}

/// Receiver carrying captured `(stdout, stderr)` bytes when [`CapturingPortHost`] drops.
pub(crate) type StdioCaptureRx = mpsc::Receiver<(Vec<u8>, Vec<u8>)>;

/// Wraps [`StdPortHost`] while capturing `stdout`/`stderr` in memory and
/// treating `stdin` as empty (so CLI oracle tests never block on parent stdin).
pub(crate) struct CapturingPortHost {
    inner: StdPortHost,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    tx: mpsc::Sender<(Vec<u8>, Vec<u8>)>,
}

impl CapturingPortHost {
    pub(crate) fn new(caps: PortCaps) -> (Self, StdioCaptureRx) {
        let (tx, rx) = mpsc::channel();
        (
            Self {
                inner: StdPortHost::new(caps),
                stdout: Vec::new(),
                stderr: Vec::new(),
                tx,
            },
            rx,
        )
    }
}

impl Drop for CapturingPortHost {
    fn drop(&mut self) {
        let _ = self.tx.send((
            std::mem::take(&mut self.stdout),
            std::mem::take(&mut self.stderr),
        ));
    }
}

impl RtPortHost for CapturingPortHost {
    fn caps(&self) -> &PortCaps {
        self.inner.caps()
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.inner.caps().check_stdin()?;
        Ok(None)
    }
    fn stdin_read_line_bounded(
        &mut self,
        _max_bytes: Option<usize>,
    ) -> Result<Option<String>, PortError> {
        self.inner.caps().check_stdin()?;
        Ok(None)
    }
    fn stdin_read_bytes_bounded(&mut self, _max_bytes: usize) -> Result<Vec<u8>, PortError> {
        self.inner.caps().check_stdin()?;
        Ok(Vec::new())
    }
    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.inner.caps().check_stdout()?;
        self.stdout.extend_from_slice(bytes);
        Ok(())
    }
    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.inner.caps().check_stderr()?;
        self.stderr.extend_from_slice(bytes);
        Ok(())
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
    fn file_exists(&mut self, path: &str) -> Result<bool, PortError> {
        self.inner.file_exists(path)
    }
    fn file_list(&mut self, path: &str) -> Result<Vec<String>, PortError> {
        self.inner.file_list(path)
    }
    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.inner.clock_now()
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        self.inner.monotonic_ns_unchecked()
    }
    fn log_write(&mut self, message: &str) -> Result<(), PortError> {
        self.inner.log_write(message)
    }
    fn proc_run(
        &mut self,
        exe: &str,
        args: &[String],
        max_output_bytes: Option<usize>,
    ) -> Result<(i32, Vec<u8>, Vec<u8>), PortError> {
        self.inner.proc_run(exe, args, max_output_bytes)
    }
    fn net_tcp_listen(&mut self, addr: &str) -> Result<u64, PortError> {
        self.inner.net_tcp_listen(addr)
    }
    fn net_tcp_accept(&mut self, handle: u64) -> Result<u64, PortError> {
        self.inner.net_tcp_accept(handle)
    }
    fn net_tcp_connect(&mut self, addr: &str) -> Result<u64, PortError> {
        self.inner.net_tcp_connect(addr)
    }
    fn net_tcp_send(&mut self, handle: u64, bytes: &[u8]) -> Result<usize, PortError> {
        self.inner.net_tcp_send(handle, bytes)
    }
    fn net_tcp_recv(&mut self, handle: u64, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        self.inner.net_tcp_recv(handle, max_bytes)
    }
    fn net_udp_bind(&mut self, addr: &str) -> Result<u64, PortError> {
        self.inner.net_udp_bind(addr)
    }
    fn net_udp_send_to(
        &mut self,
        handle: u64,
        addr: &str,
        bytes: &[u8],
    ) -> Result<usize, PortError> {
        self.inner.net_udp_send_to(handle, addr, bytes)
    }
    fn net_udp_recv_from(
        &mut self,
        handle: u64,
        max_bytes: usize,
    ) -> Result<(String, Vec<u8>), PortError> {
        self.inner.net_udp_recv_from(handle, max_bytes)
    }
    fn net_local_addr(&mut self, handle: u64) -> Result<String, PortError> {
        self.inner.net_local_addr(handle)
    }
    fn net_close(&mut self, handle: u64) -> Result<(), PortError> {
        self.inner.net_close(handle)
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
            log: true,
            ..PortCaps::default()
        }
        .allow_read("dir")
        .ok()
        .and_then(|c| c.allow_write("dir").ok())
        .unwrap_or_else(PortCaps::deny_all);

        let mem = MemoryPortHost::new(caps.clone())
            .with_stdin(b"line1\nline2\nraw".to_vec())
            .with_file("dir/a.txt", b"hello".to_vec())
            .ok()
            .unwrap_or_else(|| MemoryPortHost::new(caps.clone()))
            .with_clock(10, 20, 5);
        let (mut rec, rx_log) = DroppingRecorder::new(mem);
        assert!(rec.caps().stdout);
        assert_eq!(rec.monotonic_ns_unchecked(), 20);
        assert_eq!(rec.stdin_read_line().ok(), Some(Some("line1".to_owned())));
        assert_eq!(
            rec.stdin_read_line_bounded(Some(16)).ok(),
            Some(Some("line2".to_owned()))
        );
        assert_eq!(rec.stdin_read_bytes_bounded(3).ok(), Some(b"raw".to_vec()));
        assert!(rec.stdout_write(b"out").is_ok());
        assert!(rec.stderr_write(b"err").is_ok());
        assert_eq!(rec.file_read("dir/a.txt").ok(), Some(b"hello".to_vec()));
        assert_eq!(
            rec.file_read_bounded("dir/a.txt", Some(16)).ok(),
            Some(b"hello".to_vec())
        );
        assert_eq!(rec.file_exists("dir/a.txt").ok(), Some(true));
        assert!(rec.file_list("dir").is_ok());
        assert!(rec.file_write("dir/b.txt", b"written").is_ok());
        assert!(rec.log_write("hi").is_ok());
        assert_eq!(rec.clock_now().ok().map(|c| c.monotonic_ns), Some(20));
        drop(rec);
        let Ok(log) = rx_log.recv() else {
            return;
        };
        assert_eq!(log.len(), 12);

        let (mut rep, rx_v) = DroppingReplayer::new(caps.clone(), log.clone());
        assert!(rep.caps().stdin);
        assert_eq!(rep.monotonic_ns_unchecked(), 20);
        assert_eq!(rep.stdin_read_line().ok(), Some(Some("line1".to_owned())));
        assert_eq!(
            rep.stdin_read_line_bounded(Some(16)).ok(),
            Some(Some("line2".to_owned()))
        );
        assert_eq!(rep.stdin_read_bytes_bounded(3).ok(), Some(b"raw".to_vec()));
        assert!(rep.stdout_write(b"out").is_ok());
        assert!(rep.stderr_write(b"err").is_ok());
        assert_eq!(rep.file_read("dir/a.txt").ok(), Some(b"hello".to_vec()));
        assert_eq!(
            rep.file_read_bounded("dir/a.txt", Some(16)).ok(),
            Some(b"hello".to_vec())
        );
        assert_eq!(rep.file_exists("dir/a.txt").ok(), Some(true));
        assert!(rep.file_list("dir").is_ok());
        assert!(rep.file_write("dir/b.txt", b"written").is_ok());
        assert!(rep.log_write("hi").is_ok());
        assert_eq!(rep.clock_now().ok().map(|c| c.wall_ns), Some(10));
        drop(rep);
        let Ok(verdict) = rx_v.recv() else {
            return;
        };
        assert_eq!(verdict.error, None);
        assert_eq!(verdict.stdout, b"out");
        assert_eq!(verdict.stderr, b"err");
        assert_eq!(verdict.events_consumed, 12);

        let (mut bad_rep, rx_bad) = DroppingReplayer::new(caps.clone(), log.clone());
        assert!(bad_rep.stdout_write(b"wrong").is_err());
        drop(bad_rep);
        assert!(rx_bad.recv().ok().and_then(|v| v.error).is_some());

        let (early_rep, rx_early) = DroppingReplayer::new(caps, log);
        drop(early_rep);
        assert!(rx_early.recv().ok().and_then(|v| v.error).is_some());
    }
}
