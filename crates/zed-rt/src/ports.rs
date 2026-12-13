//! Capability-based runtime port hosts ([`RtPortHost`], [`MemoryPortHost`], [`StdPortHost`]).
//!
//! All port operations require explicit grants in [`PortCaps`]. Ungranted calls fail
//! deterministically with [`PortError::PermissionDenied`] (`#permissionDenied`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::port_cap::strip_crlf;
pub use crate::port_cap::{ClockReading, DurableWrite, PortCaps, PortError, normalize_port_path};
use crate::port_host_ext::{MockNetTable, mem_file_exists, mem_file_list, mem_stdin_read_bytes};
use crate::port_signal::{SignalEvent, SignalKind};
pub use crate::port_std::{ScalarStdPortHost, StdPortHost};

fn denied(capability: &'static str, target: &str) -> PortError {
    PortError::PermissionDenied {
        capability,
        target: target.to_owned(),
    }
}

/// Capability-checked runtime port host interface (`stdio`, `fs`, `clock`, `log`, `net`, `proc`).
pub trait RtPortHost {
    /// Returns the active capability set.
    fn caps(&self) -> &PortCaps;

    /// Reads one line from `stdin` (without trailing `\n` or `\r\n`), or `None` at EOF.
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError>;

    /// Reads one line from `stdin` rejecting inputs larger than `max_bytes` before allocation.
    fn stdin_read_line_bounded(
        &mut self,
        _max_bytes: Option<usize>,
    ) -> Result<Option<String>, PortError> {
        self.stdin_read_line()
    }

    /// Reads up to `max_bytes` raw bytes from `stdin`.
    fn stdin_read_bytes_bounded(&mut self, _max_bytes: usize) -> Result<Vec<u8>, PortError> {
        Err(denied("stdin", "stdin"))
    }

    /// Appends raw bytes to `stdout`.
    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError>;

    /// Appends raw bytes to `stderr`.
    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError>;

    /// Reads the entire contents of `path`.
    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError>;

    /// Reads `path` rejecting files larger than `max_bytes` before allocating a host buffer.
    fn file_read_bounded(
        &mut self,
        path: &str,
        _max_bytes: Option<usize>,
    ) -> Result<Vec<u8>, PortError> {
        self.file_read(path)
    }

    /// Writes `bytes` to `path` (creating or replacing it).
    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError>;

    /// Checks whether `path` exists inside granted read paths.
    fn file_exists(&mut self, path: &str) -> Result<bool, PortError> {
        Err(denied("fs.read", path))
    }

    /// Lists immediate directory entries at `path` in sorted UTF-8 byte order.
    fn file_list(&mut self, path: &str) -> Result<Vec<String>, PortError> {
        Err(denied("fs.read", path))
    }

    /// Reads wall-clock and monotonic timestamps.
    fn clock_now(&mut self) -> Result<ClockReading, PortError>;

    /// Returns monotonic elapsed nanoseconds for internal [`crate::MainLimits`]
    /// wall-clock enforcement without exposing user-visible clock reads.
    fn monotonic_ns_unchecked(&self) -> u64;

    /// Writes one structured log line via the `log` capability.
    fn log_write(&mut self, _message: &str) -> Result<(), PortError> {
        Err(denied("log", "log"))
    }

    /// Binds a TCP listener at `addr`, returning a host handle ID.
    fn net_tcp_listen(&mut self, addr: &str) -> Result<u64, PortError> {
        Err(denied("net.listen", addr))
    }

    /// Connects a TCP stream to `addr`, returning a host handle ID.
    fn net_tcp_connect(&mut self, addr: &str) -> Result<u64, PortError> {
        Err(denied("net.connect", addr))
    }

    /// Accepts one inbound TCP stream from `listener`, returning its handle ID.
    fn net_tcp_accept(&mut self, _listener: u64) -> Result<u64, PortError> {
        Err(denied("net.listen", "accept"))
    }

    /// Sends `bytes` on TCP stream `handle`, returning bytes written.
    fn net_tcp_send(&mut self, _handle: u64, _bytes: &[u8]) -> Result<usize, PortError> {
        Err(denied("net.connect", "send"))
    }

    /// Receives up to `max_bytes` on TCP stream `handle`.
    fn net_tcp_recv(&mut self, _handle: u64, _max_bytes: usize) -> Result<Vec<u8>, PortError> {
        Err(denied("net.connect", "recv"))
    }

    /// Returns the bound `ip:port` local address string of socket `handle`.
    fn net_local_addr(&mut self, _handle: u64) -> Result<String, PortError> {
        Err(denied("net.listen", "local_addr"))
    }

    /// Binds a UDP socket at `addr`, returning a host handle ID.
    fn net_udp_bind(&mut self, addr: &str) -> Result<u64, PortError> {
        Err(denied("net.listen", addr))
    }

    /// Sends one UDP datagram from `handle` to `addr`, returning bytes sent.
    fn net_udp_send_to(
        &mut self,
        _handle: u64,
        addr: &str,
        _bytes: &[u8],
    ) -> Result<usize, PortError> {
        Err(denied("net.connect", addr))
    }

    /// Receives one UDP datagram up to `max_bytes`, returning `(peer_addr, payload)`.
    fn net_udp_recv_from(
        &mut self,
        _handle: u64,
        _max_bytes: usize,
    ) -> Result<(String, Vec<u8>), PortError> {
        Err(denied("net.listen", "udp_recv"))
    }

    /// Closes a previously allocated TCP/UDP socket handle.
    fn net_close(&mut self, handle: u64) -> Result<(), PortError> {
        Err(PortError::NotFound {
            path: format!("net#{handle}"),
        })
    }

    /// Runs a direct child process without shell interpolation, returning `(exit_code, stdout, stderr)`.
    fn proc_run(
        &mut self,
        exe: &str,
        _args: &[String],
        _max_output_bytes: Option<usize>,
    ) -> Result<(i32, Vec<u8>, Vec<u8>), PortError> {
        Err(denied("proc.spawn", exe))
    }

    /// Polls the next queued subscribed POSIX signal event, or `None` if no signal is pending.
    fn signal_poll(&mut self) -> Result<Option<SignalEvent>, PortError> {
        Err(denied("signal", "signal"))
    }

    /// Subscribes this port host to `kind` signal deliveries.
    fn signal_subscribe(&mut self, _kind: SignalKind) -> Result<(), PortError> {
        Err(denied("signal", "signal"))
    }

    /// Unsubscribes this port host from `kind` signal deliveries.
    fn signal_unsubscribe(&mut self, _kind: SignalKind) -> Result<(), PortError> {
        Err(denied("signal", "signal"))
    }
}

/// 100% deterministic in-memory virtual host for tests, staging, and replay verification.
///
/// Contains zero global or thread-local state.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemoryPortHost {
    caps: PortCaps,
    stdin: Vec<u8>,
    stdin_pos: usize,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    files: BTreeMap<String, Vec<u8>>,
    logs: Vec<String>,
    wall_ns: u64,
    monotonic_ns: u64,
    clock_step_ns: u64,
    clock_ticked: bool,
    net: MemoryNetWrap,
}

#[derive(Clone, Debug, Default)]
struct MemoryNetWrap(MockNetTable);

impl PartialEq for MemoryNetWrap {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}
impl Eq for MemoryNetWrap {}

impl MemoryPortHost {
    /// Creates an empty in-memory host enforcing `caps`.
    #[must_use]
    pub fn new(caps: PortCaps) -> Self {
        Self {
            caps,
            stdin: Vec::new(),
            stdin_pos: 0,
            stdout: Vec::new(),
            stderr: Vec::new(),
            files: BTreeMap::new(),
            logs: Vec::new(),
            wall_ns: 0,
            monotonic_ns: 0,
            clock_step_ns: 0,
            clock_ticked: false,
            net: MemoryNetWrap::default(),
        }
    }

    /// Pre-loads `stdin` bytes.
    #[must_use]
    pub fn with_stdin(mut self, input: impl Into<Vec<u8>>) -> Self {
        self.stdin = input.into();
        self.stdin_pos = 0;
        self
    }

    /// Pre-loads a virtual file at normalized `path`.
    pub fn with_file(mut self, path: &str, content: impl Into<Vec<u8>>) -> Result<Self, PortError> {
        self.insert_file(path, content.into())?;
        Ok(self)
    }

    fn insert_file(&mut self, path: &str, content: Vec<u8>) -> Result<(), PortError> {
        let norm = normalize_port_path(path)?;
        self.files.insert(norm, content);
        Ok(())
    }

    /// Configures initial wall-clock, monotonic time, and per-call tick step (in nanoseconds).
    #[must_use]
    pub const fn with_clock(mut self, wall_ns: u64, monotonic_ns: u64, clock_step_ns: u64) -> Self {
        self.wall_ns = wall_ns;
        self.monotonic_ns = monotonic_ns;
        self.clock_step_ns = clock_step_ns;
        self.clock_ticked = false;
        self
    }

    /// Deterministically advances both virtual wall-clock and monotonic clocks by `delta_ns`.
    pub fn advance_clock(&mut self, delta_ns: u64) {
        self.wall_ns = self.wall_ns.saturating_add(delta_ns);
        self.monotonic_ns = self.monotonic_ns.saturating_add(delta_ns);
    }

    /// Captured `stdout` bytes.
    #[must_use]
    pub fn stdout_bytes(&self) -> &[u8] {
        &self.stdout
    }

    /// Captured `stdout` interpreted as UTF-8.
    pub fn stdout_str(&self) -> Result<&str, std::str::Utf8Error> {
        std::str::from_utf8(&self.stdout)
    }

    /// Captured `stderr` bytes.
    #[must_use]
    pub fn stderr_bytes(&self) -> &[u8] {
        &self.stderr
    }

    /// Captured `stderr` interpreted as UTF-8.
    pub fn stderr_str(&self) -> Result<&str, std::str::Utf8Error> {
        std::str::from_utf8(&self.stderr)
    }

    /// Captured structured log lines.
    #[must_use]
    pub fn log_lines(&self) -> &[String] {
        &self.logs
    }

    /// Inspects a virtual file without mutating host state.
    #[must_use]
    pub fn file_bytes(&self, path: &str) -> Option<&[u8]> {
        let norm = normalize_port_path(path).ok()?;
        self.files.get(&norm).map(Vec::as_slice)
    }
}

impl RtPortHost for MemoryPortHost {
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
        if self.stdin_pos >= self.stdin.len() {
            return Ok(None);
        }
        let rest = &self.stdin[self.stdin_pos..];
        let (line_bytes, advance) = match rest.iter().position(|&b| b == b'\n') {
            Some(idx) => (&rest[..=idx], idx + 1),
            None => (rest, rest.len()),
        };
        self.stdin_pos += advance;
        if let Some(limit) = max_bytes
            && line_bytes.len() > limit
        {
            return Err(PortError::BudgetExceeded {
                bytes: line_bytes.len(),
                limit,
            });
        }
        let text = std::str::from_utf8(line_bytes).map_err(|err| PortError::Io {
            op: "stdin.read_line",
            detail: err.to_string(),
        })?;
        Ok(Some(strip_crlf(text).to_owned()))
    }

    fn stdin_read_bytes_bounded(&mut self, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        mem_stdin_read_bytes(&self.caps, &self.stdin, &mut self.stdin_pos, max_bytes)
    }

    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stdout()?;
        self.stdout.extend_from_slice(bytes);
        Ok(())
    }

    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stderr()?;
        self.stderr.extend_from_slice(bytes);
        Ok(())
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
        let Some(data) = self.files.get(&norm) else {
            return Err(PortError::NotFound { path: norm });
        };
        if let Some(limit) = max_bytes
            && data.len() > limit
        {
            return Err(PortError::BudgetExceeded {
                bytes: data.len(),
                limit,
            });
        }
        Ok(data.clone())
    }

    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        let norm = self.caps.check_write_path(path)?;
        self.files.insert(norm, bytes.to_vec());
        Ok(())
    }

    fn file_exists(&mut self, path: &str) -> Result<bool, PortError> {
        mem_file_exists(&self.caps, &self.files, path)
    }

    fn file_list(&mut self, path: &str) -> Result<Vec<String>, PortError> {
        mem_file_list(&self.caps, &self.files, path)
    }

    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.caps.check_clock()?;
        if self.clock_ticked {
            self.advance_clock(self.clock_step_ns);
        } else {
            self.clock_ticked = true;
        }
        Ok(ClockReading {
            wall_ns: self.wall_ns,
            monotonic_ns: self.monotonic_ns,
        })
    }

    fn monotonic_ns_unchecked(&self) -> u64 {
        self.monotonic_ns
    }

    fn log_write(&mut self, message: &str) -> Result<(), PortError> {
        self.caps.check_log()?;
        self.logs.push(message.to_owned());
        Ok(())
    }

    fn net_tcp_listen(&mut self, addr: &str) -> Result<u64, PortError> {
        self.net.0.tcp_listen(&self.caps, addr)
    }

    fn net_tcp_connect(&mut self, addr: &str) -> Result<u64, PortError> {
        self.net.0.tcp_connect(&self.caps, addr)
    }

    fn net_tcp_accept(&mut self, listener: u64) -> Result<u64, PortError> {
        self.net.0.tcp_accept(listener)
    }

    fn net_tcp_send(&mut self, handle: u64, bytes: &[u8]) -> Result<usize, PortError> {
        self.net.0.tcp_send(handle, bytes)
    }

    fn net_tcp_recv(&mut self, handle: u64, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        self.net.0.tcp_recv(handle, max_bytes)
    }

    fn net_local_addr(&mut self, handle: u64) -> Result<String, PortError> {
        self.net.0.local_addr(handle)
    }

    fn net_udp_bind(&mut self, addr: &str) -> Result<u64, PortError> {
        self.net.0.udp_bind(&self.caps, addr)
    }

    fn net_udp_send_to(
        &mut self,
        handle: u64,
        addr: &str,
        bytes: &[u8],
    ) -> Result<usize, PortError> {
        self.net.0.udp_send_to(&self.caps, handle, addr, bytes)
    }

    fn net_udp_recv_from(
        &mut self,
        handle: u64,
        max_bytes: usize,
    ) -> Result<(String, Vec<u8>), PortError> {
        self.net.0.udp_recv_from(handle, max_bytes)
    }

    fn net_close(&mut self, handle: u64) -> Result<(), PortError> {
        self.net.0.close(handle)
    }
}
