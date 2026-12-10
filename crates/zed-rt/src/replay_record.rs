//! Deterministic [`RecordingHost`] wrapper capturing granted port interactions into a [`ReplayLog`].

use crate::port_policy::PolicyClock;
use crate::ports::{ClockReading, PortCaps, PortError, RtPortHost};
use crate::replay_codec::{
    FsDirEvent, LogEvent, NetEvent, PolicyEvent, ProcEvent, RandomEvent, ReplayEvent, ReplayLog,
    ReplayNetOp, ReplayWaveStamp, StoreEvent,
};
use crate::replay_err::{encode_port_error_event, encode_write_error_event};

/// Port host wrapper that forwards calls to `inner` while recording every granted
/// interaction into a [`ReplayLog`].
#[derive(Clone, Debug)]
pub struct RecordingHost<H: RtPortHost> {
    inner: H,
    log: ReplayLog,
}

impl<H: RtPortHost> RecordingHost<H> {
    /// Wraps `inner` with an empty [`ReplayLog`] anchored at `inner`'s initial monotonic clock.
    #[must_use]
    pub fn new(inner: H) -> Self {
        let init_ns = inner.monotonic_ns_unchecked();
        Self {
            inner,
            log: ReplayLog::new().with_initial_monotonic_ns(init_ns),
        }
    }

    /// Borrowed view of the inner host.
    #[must_use]
    pub const fn inner(&self) -> &H {
        &self.inner
    }

    /// Mutable reference to the inner host (e.g. for advancing virtual clocks or scripting faults).
    pub fn inner_mut(&mut self) -> &mut H {
        &mut self.inner
    }

    /// Borrowed view of the accumulated replay log.
    #[must_use]
    pub const fn log(&self) -> &ReplayLog {
        &self.log
    }

    /// Appends a wave-boundary marker `(stamp, input_digest)` into the `ZEDRLOG3` log.
    pub fn begin_wave(&mut self, stamp: ReplayWaveStamp, input_digest: u64) {
        self.log.push(ReplayEvent::WaveBoundary {
            stamp,
            input_digest,
        });
    }

    /// Records a directory listing/edit or file-deletion event (`ZEDRLOG3`).
    pub fn record_fs_dir(&mut self, ev: FsDirEvent) {
        self.log.push(ReplayEvent::FsDir(ev));
    }

    /// Records a network connect/listen/send/recv event (`ZEDRLOG3`).
    pub fn record_net(&mut self, ev: NetEvent) {
        self.log.push(ReplayEvent::Net(ev));
    }

    /// Records a child process execution event (`ZEDRLOG3`).
    pub fn record_proc(&mut self, ev: ProcEvent) {
        self.log.push(ReplayEvent::Proc(ev));
    }

    /// Records a transactional store interaction (`ZEDRLOG3`).
    pub fn record_store(&mut self, ev: StoreEvent) {
        self.log.push(ReplayEvent::Store(ev));
    }

    /// Records a structured log emission or speculative discard line (`ZEDRLOG3`).
    pub fn record_log(&mut self, ev: LogEvent) {
        self.log.push(ReplayEvent::Log(ev));
    }

    /// Records a deterministic `seededRandom` Threefish-256 draw (`ZEDRLOG3`).
    pub fn record_random(&mut self, ev: RandomEvent) {
        self.log.push(ReplayEvent::Random(ev));
    }

    /// Records a resilience policy decision (`ZEDRLOG3`).
    pub fn record_policy(&mut self, ev: PolicyEvent) {
        self.log.push(ReplayEvent::Policy(ev));
    }

    /// Consumes the wrapper and returns `(inner, log)`.
    #[must_use]
    pub fn into_parts(self) -> (H, ReplayLog) {
        (self.inner, self.log)
    }
}

impl<H: RtPortHost + PolicyClock> PolicyClock for RecordingHost<H> {
    fn now_monotonic_ns(&self) -> u64 {
        self.inner.now_monotonic_ns()
    }

    fn advance_ns(&mut self, delta_ns: u64) {
        self.inner.advance_ns(delta_ns);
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
            log.push(encode_write_error_event(op, "", bytes, &err));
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
            log.push(encode_write_error_event("fs.write", &norm, bytes, &err));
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

    fn stdin_read_bytes_bounded(&mut self, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        let res = self.inner.stdin_read_bytes_bounded(max_bytes);
        crate::replay_ext::record_stdin_bytes(&mut self.log, res)
    }

    fn file_exists(&mut self, path: &str) -> Result<bool, PortError> {
        let norm = match self.inner.caps().check_read_path(path) {
            Ok(n) => n,
            Err(err) => {
                return crate::replay_ext::record_file_exists(
                    &mut self.log,
                    path.to_owned(),
                    Err(err),
                );
            }
        };
        let res = self.inner.file_exists(&norm);
        crate::replay_ext::record_file_exists(&mut self.log, norm, res)
    }

    fn file_list(&mut self, path: &str) -> Result<Vec<String>, PortError> {
        let norm = match self.inner.caps().check_read_path(path) {
            Ok(n) => n,
            Err(err) => {
                return crate::replay_ext::record_file_list(
                    &mut self.log,
                    path.to_owned(),
                    Err(err),
                );
            }
        };
        let res = self.inner.file_list(&norm);
        crate::replay_ext::record_file_list(&mut self.log, norm, res)
    }

    fn log_write(&mut self, message: &str) -> Result<(), PortError> {
        let res = self.inner.log_write(message);
        crate::replay_ext::record_log_write(&mut self.log, message, res)
    }

    fn net_tcp_listen(&mut self, addr: &str) -> Result<u64, PortError> {
        let res = self.inner.net_tcp_listen(addr);
        crate::replay_ext::record_net_u64(&mut self.log, ReplayNetOp::TcpListen, addr, res)
    }

    fn net_tcp_connect(&mut self, addr: &str) -> Result<u64, PortError> {
        let res = self.inner.net_tcp_connect(addr);
        crate::replay_ext::record_net_u64(&mut self.log, ReplayNetOp::TcpConnect, addr, res)
    }

    fn net_tcp_accept(&mut self, listener: u64) -> Result<u64, PortError> {
        let tag = format!("accept:{listener}");
        let res = self.inner.net_tcp_accept(listener);
        crate::replay_ext::record_net_u64(&mut self.log, ReplayNetOp::TcpListen, &tag, res)
    }

    fn net_tcp_send(&mut self, handle: u64, bytes: &[u8]) -> Result<usize, PortError> {
        let tag = format!("send:{handle}");
        let res = self.inner.net_tcp_send(handle, bytes);
        crate::replay_ext::record_net_send(&mut self.log, ReplayNetOp::TcpSend, &tag, bytes, res)
    }

    fn net_tcp_recv(&mut self, handle: u64, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        let tag = format!("recv:{handle}");
        let res = self.inner.net_tcp_recv(handle, max_bytes);
        crate::replay_ext::record_net_bytes(&mut self.log, ReplayNetOp::TcpRecv, &tag, res)
    }

    fn net_local_addr(&mut self, handle: u64) -> Result<String, PortError> {
        let tag = format!("local:{handle}");
        let res = self.inner.net_local_addr(handle);
        crate::replay_ext::record_net_bytes(
            &mut self.log,
            ReplayNetOp::TcpListen,
            &tag,
            res.map(String::into_bytes),
        )
        .and_then(|b| {
            String::from_utf8(b).map_err(|e| PortError::Io {
                op: "net.local_addr",
                detail: e.to_string(),
            })
        })
    }

    fn net_udp_bind(&mut self, addr: &str) -> Result<u64, PortError> {
        let res = self.inner.net_udp_bind(addr);
        crate::replay_ext::record_net_u64(&mut self.log, ReplayNetOp::UdpRecv, addr, res)
    }

    fn net_udp_send_to(
        &mut self,
        handle: u64,
        addr: &str,
        bytes: &[u8],
    ) -> Result<usize, PortError> {
        let tag = format!("udp_send:{handle}:{addr}");
        let res = self.inner.net_udp_send_to(handle, addr, bytes);
        crate::replay_ext::record_net_send(&mut self.log, ReplayNetOp::UdpSend, &tag, bytes, res)
    }

    fn net_udp_recv_from(
        &mut self,
        handle: u64,
        max_bytes: usize,
    ) -> Result<(String, Vec<u8>), PortError> {
        let tag = format!("udp_recv:{handle}");
        let res = self.inner.net_udp_recv_from(handle, max_bytes);
        crate::replay_ext::record_net_udp_recv(&mut self.log, &tag, res)
    }

    fn net_close(&mut self, handle: u64) -> Result<(), PortError> {
        let tag = format!("close:{handle}");
        let res = self.inner.net_close(handle);
        crate::replay_ext::record_net_u64(
            &mut self.log,
            ReplayNetOp::TcpConnect,
            &tag,
            res.map(|()| 0),
        )
        .map(|_| ())
    }

    fn proc_run(
        &mut self,
        exe: &str,
        args: &[String],
        max_output_bytes: Option<usize>,
    ) -> Result<(i32, Vec<u8>, Vec<u8>), PortError> {
        let norm = self.inner.caps().check_proc_spawn(exe, &[])?;
        let res = self.inner.proc_run(&norm, args, max_output_bytes);
        crate::replay_ext::record_proc_run(&mut self.log, &norm, args, res)
    }
}
