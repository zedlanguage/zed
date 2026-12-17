//! Unified deterministic in-memory port test doubles (`MockPortHost`) and `ZEDRLOG3`
//! wave-boundary replay support (`R5-01a/test-doubles`, `design/03-06 §6.10`,
//! `design/05-05 §5.1`).
//!
//! All time-dependent operations consume an explicit virtual [`ManualClock`]
//! (never ambient OS clocks), and every resilience/store/logging/random double
//! delegates directly to the production `zed-rt` engines.

#![forbid(unsafe_code)]

pub(crate) mod codec_v3;
pub(crate) mod codec_v3_io;
#[cfg(test)]
mod cov_tests;
pub mod fault;
pub mod fs_double;
mod host_impl;
pub mod net_proc_double;
pub mod replay_v3;
pub mod wire;

use std::collections::{BTreeMap, VecDeque};
use std::net::SocketAddr;

pub use fault::{FaultScript, FaultTarget, MockFault};
pub use fs_double::{MockFs, MockFsNode};
pub use net_proc_double::{MockNet, MockProc, MockStore};
pub use replay_v3::StoreReplayResult;
pub use wire::{
    FsDirEvent, LogEvent, NetEvent, PolicyEvent, ProcEvent, RandomEvent, ReplayFormatVersion,
    ReplayFsDirOp, ReplayNetOp, ReplayPolicyKind, ReplayPolicyOutcome, ReplayStoreOp,
    ReplayWaveStamp, StoreEvent,
};

use crate::port_cap::{ClockReading, PortCaps};
use crate::port_fs::{DirEdit, DirEntry, FsError};
use crate::port_host_ext::MockNetTable;
use crate::port_log::{LogClock, LogError, LogKeypath, LogMode, SeededRandom, StructuredLogger};
use crate::port_net::NetError;
use crate::port_policy::{
    CircuitBreaker, Deadline, ManualClock, PolicyClock, PolicyError, RateLimiter, RetryOutcome,
    RetryPolicy,
};
use crate::port_proc::{ProcError, RunOutput, SpawnSpec};
use crate::port_signal::{MockSignalPort, SignalEvent, SignalKind};
use crate::port_types::{CommitStrength, PortAck};

/// Unified deterministic in-memory port host implementing both [`crate::RtPortHost`] and
/// [`PolicyClock`] across all R1 and R5 capability ports.
#[derive(Clone, Debug)]
pub struct MockPortHost {
    caps: PortCaps,
    stdin_lines: VecDeque<String>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    clock: ManualClock,
    clock_step_ns: u64,
    clock_ticked: bool,
    clock_queue: VecDeque<ClockReading>,
    fs: MockFs,
    net: MockNet,
    net_table: MockNetTable,
    proc: MockProc,
    logger: StructuredLogger,
    random_seed: [u8; 32],
    random_streams: BTreeMap<Vec<u64>, (SeededRandom, u64)>,
    faults: FaultScript,
    signal: MockSignalPort,
}

impl MockPortHost {
    /// Creates a deterministic in-memory test host enforcing `caps` with virtual
    /// clock anchored at `(wall_ns = 1_000_000_000, monotonic_ns = 0)` and zero ambient OS I/O.
    #[must_use]
    pub fn new(caps: PortCaps) -> Self {
        let initial = ClockReading {
            wall_ns: 1_000_000_000,
            monotonic_ns: 0,
        };
        let clock = ManualClock::from_reading(initial);
        let logger = StructuredLogger::new(
            caps.clone(),
            LogMode::Precise,
            LogClock::injected(initial, 1),
        );
        Self {
            caps,
            stdin_lines: VecDeque::new(),
            stdout: Vec::new(),
            stderr: Vec::new(),
            clock,
            clock_step_ns: 1,
            clock_ticked: false,
            clock_queue: VecDeque::new(),
            fs: MockFs::new(),
            net: MockNet::new(),
            net_table: MockNetTable::default(),
            proc: MockProc::new(),
            logger,
            random_seed: [0u8; 32],
            random_streams: BTreeMap::new(),
            faults: FaultScript::new(),
            signal: MockSignalPort::new(),
        }
    }

    /// Intersects the host's existing grants with a caller's ceiling while preserving
    /// files, clock state, pending log entries, and scripted responses.
    #[must_use]
    pub fn restrict_to(mut self, ceiling: &PortCaps) -> Self {
        if &self.caps != ceiling {
            self.caps = self.caps.intersect(ceiling);
            self.logger.restrict_log(self.caps.log);
        }
        self
    }

    /// Configures scripted `stdin` input lines split on `\n` (stripping trailing `\r`).
    #[must_use]
    pub fn with_stdin(mut self, input: &str) -> Self {
        self.stdin_lines = input
            .lines()
            .map(|line| line.strip_suffix('\r').unwrap_or(line).to_owned())
            .collect();
        self
    }

    /// Configures deterministic virtual clock `(wall_ns, monotonic_ns, step_ns)`.
    #[must_use]
    pub fn with_clock(mut self, wall_ns: u64, monotonic_ns: u64, step_ns: u64) -> Self {
        let reading = ClockReading {
            wall_ns,
            monotonic_ns,
        };
        self.clock = ManualClock::from_reading(reading);
        self.clock_step_ns = step_ns;
        self.clock_ticked = false;
        self.logger = StructuredLogger::new(
            self.caps.clone(),
            self.logger.mode(),
            LogClock::injected(reading, step_ns),
        );
        self
    }

    /// Configures the structured logger's [`LogMode`] (`Precise` vs `AsObserved`).
    #[must_use]
    pub fn with_log_mode(mut self, mode: LogMode) -> Self {
        self.logger = StructuredLogger::new(
            self.caps.clone(),
            mode,
            LogClock::injected(self.clock.reading(), self.clock_step_ns),
        );
        self
    }

    /// Configures the 256-bit `seededRandom` Threefish-256 root seed.
    #[must_use]
    pub fn with_random_seed(mut self, seed: [u8; 32]) -> Self {
        self.random_seed = seed;
        self.random_streams.clear();
        self
    }

    /// Seeds a regular file into the virtual filesystem.
    pub fn with_file(mut self, path: &str, bytes: &[u8]) -> Result<Self, FsError> {
        self.fs.seed_file(path, bytes)?;
        Ok(self)
    }

    /// Seeds a deterministic [`MockPortHost`] with all recorded input port
    /// responses (`StdinRead`, `ClockNow`, `FileRead`, `Proc`) from `log`.
    #[must_use]
    pub fn from_replay_log(caps: PortCaps, log: &crate::replay_codec::ReplayLog) -> Self {
        let mut host = Self::new(caps);
        let mut seeded_files = std::collections::BTreeSet::new();
        for ev in &log.events {
            match ev {
                crate::replay_codec::ReplayEvent::StdinRead { line: Some(line) } => {
                    host.stdin_lines.push_back(line.clone());
                }
                crate::replay_codec::ReplayEvent::ClockNow(reading) => {
                    if host.clock_queue.is_empty() {
                        host.clock = ManualClock::from_reading(*reading);
                    }
                    host.clock_queue.push_back(*reading);
                }
                crate::replay_codec::ReplayEvent::FileRead {
                    path,
                    content: Some(bytes),
                } => {
                    if seeded_files.insert(path.clone()) {
                        let _ = host.fs.seed_file(path, bytes);
                    }
                }
                crate::replay_codec::ReplayEvent::Proc(pe) => {
                    host.proc.script_run(
                        pe.executable.clone(),
                        pe.args.clone(),
                        RunOutput {
                            status: pe.status,
                            stdout: pe.stdout.clone(),
                            stderr: pe.stderr.clone(),
                        },
                    );
                }
                _ => {}
            }
        }
        if let Some(mono) = log.initial_monotonic_ns
            && host.clock_queue.is_empty()
        {
            host.clock = ManualClock::from_reading(ClockReading {
                wall_ns: 1_000_000_000,
                monotonic_ns: mono,
            });
        }
        host
    }

    /// Current virtual [`ClockReading`].
    #[must_use]
    pub const fn clock_reading(&self) -> ClockReading {
        self.clock.reading()
    }

    /// Captured `stdout` bytes.
    #[must_use]
    pub fn stdout_bytes(&self) -> &[u8] {
        &self.stdout
    }

    /// Captured `stderr` bytes.
    #[must_use]
    pub fn stderr_bytes(&self) -> &[u8] {
        &self.stderr
    }

    /// Borrowed virtual filesystem double.
    #[must_use]
    pub const fn fs(&self) -> &MockFs {
        &self.fs
    }

    /// Mutable virtual filesystem double.
    pub fn fs_mut(&mut self) -> &mut MockFs {
        &mut self.fs
    }

    /// Borrowed in-memory network double.
    #[must_use]
    pub const fn net(&self) -> &MockNet {
        &self.net
    }

    /// Mutable in-memory network double.
    pub fn net_mut(&mut self) -> &mut MockNet {
        &mut self.net
    }

    /// Borrowed in-memory child process double.
    #[must_use]
    pub const fn proc(&self) -> &MockProc {
        &self.proc
    }

    /// Mutable in-memory child process double.
    pub fn proc_mut(&mut self) -> &mut MockProc {
        &mut self.proc
    }

    /// Borrowed structured logger double.
    #[must_use]
    pub const fn logger(&self) -> &StructuredLogger {
        &self.logger
    }

    /// Mutable structured logger double.
    pub fn logger_mut(&mut self) -> &mut StructuredLogger {
        &mut self.logger
    }

    /// Borrowed fault injection script.
    #[must_use]
    pub const fn faults(&self) -> &FaultScript {
        &self.faults
    }

    /// Mutable fault injection script.
    pub fn faults_mut(&mut self) -> &mut FaultScript {
        &mut self.faults
    }

    /// Queues one deterministic signal at the current virtual monotonic timestamp (builder form).
    #[must_use]
    pub fn with_signal(mut self, kind: SignalKind) -> Self {
        let now = self.clock.now_monotonic_ns();
        let _ = self.signal.queue_signal(kind, now);
        self
    }

    /// Queues one deterministic signal at the current virtual monotonic timestamp.
    pub fn queue_signal(&mut self, kind: SignalKind) -> SignalEvent {
        let now = self.clock.now_monotonic_ns();
        self.signal.queue_signal(kind, now)
    }

    /// Borrowed deterministic `Signal` port double.
    #[must_use]
    pub const fn signal(&self) -> &MockSignalPort {
        &self.signal
    }

    /// Mutable deterministic `Signal` port double.
    pub fn signal_mut(&mut self) -> &mut MockSignalPort {
        &mut self.signal
    }

    /// Lists a virtual directory while honoring `PortCaps` and scripted `FsDir` faults.
    pub fn list_dir(&mut self, path: &str) -> Result<Vec<DirEntry>, FsError> {
        if let Some(fault) = self.faults.next_fault(FaultTarget::FsDir) {
            return Err(fault.to_fs_error("fs.list_dir", path));
        }
        self.fs.list_dir(&self.caps, path)
    }

    /// Edits a virtual directory while honoring `PortCaps` and scripted `FsDir` faults.
    pub fn edit_dir(&mut self, path: &str, edit: DirEdit) -> Result<(), FsError> {
        if let Some(fault) = self.faults.next_fault(FaultTarget::FsDir) {
            return Err(fault.to_fs_error("fs.dir_edit", path));
        }
        self.fs.edit_dir(&self.caps, path, edit)
    }

    /// Deletes a virtual file or unlinks a symlink while honoring `PortCaps` and `FsDelete` faults.
    pub fn delete_file(&mut self, path: &str) -> Result<(), FsError> {
        if let Some(fault) = self.faults.next_fault(FaultTarget::FsDelete) {
            return Err(fault.to_fs_error("fs.delete", path));
        }
        self.fs.delete_file(&self.caps, path)
    }

    /// Binds a mock TCP listener while enforcing `PortCaps::net_listen` and `NetListen` faults.
    pub fn tcp_listen(&mut self, addr: SocketAddr) -> Result<PortAck, NetError> {
        self.net.tcp_listen(&self.caps, addr, &mut self.faults)
    }

    /// Opens a mock outbound TCP connection while enforcing `PortCaps::net_connect` and faults.
    pub fn tcp_connect(&mut self, addr: SocketAddr) -> Result<PortAck, NetError> {
        self.net.tcp_connect(&self.caps, addr, &mut self.faults)
    }

    /// Sends a mock TCP frame, returning a canonical [`PortAck`].
    pub fn tcp_send(&mut self, addr: SocketAddr, bytes: &[u8]) -> Result<PortAck, NetError> {
        self.net.tcp_send(&self.caps, addr, bytes, &mut self.faults)
    }

    /// Receives a mock TCP frame enforcing `max_bytes`.
    pub fn tcp_recv(&mut self, addr: SocketAddr, max_bytes: usize) -> Result<Vec<u8>, NetError> {
        self.net
            .tcp_recv(&self.caps, addr, max_bytes, &mut self.faults)
    }

    /// Sends a mock UDP datagram, returning a canonical [`PortAck`].
    pub fn udp_send(&mut self, addr: SocketAddr, bytes: &[u8]) -> Result<PortAck, NetError> {
        self.net.udp_send(&self.caps, addr, bytes, &mut self.faults)
    }

    /// Receives a mock UDP datagram enforcing `max_bytes`.
    pub fn udp_recv(
        &mut self,
        local: SocketAddr,
        max_bytes: usize,
    ) -> Result<(String, Vec<u8>), NetError> {
        self.net
            .udp_recv(&self.caps, local, max_bytes, &mut self.faults)
    }

    /// Executes a scripted direct child process enforcing `PortCaps::proc_spawn` and `ProcRun` faults.
    pub fn run_proc(&mut self, spec: &SpawnSpec) -> Result<RunOutput, ProcError> {
        self.proc.run(&self.caps, spec, &mut self.faults)
    }

    /// Emits a structured log line honoring `PortCaps::log` and scripted `Log` faults.
    pub fn log_message(&mut self, keypath: LogKeypath, message: &str) -> Result<(), LogError> {
        if let Some(fault) = self.faults.next_fault(FaultTarget::Log) {
            return Err(match fault {
                MockFault::PermissionDenied { .. } => LogError::PermissionDenied,
                MockFault::BudgetExceeded { bytes, limit } => {
                    LogError::BudgetExceeded { bytes, limit }
                }
                other => {
                    let reason = match other.to_port_ack() {
                        PortAck::IoError(r) => r,
                        PortAck::Timeout => crate::port_types::IoReason::Lost,
                        PortAck::Full | PortAck::Ok => crate::port_types::IoReason::Limit,
                    };
                    LogError::Io {
                        op: "log.write",
                        reason,
                        text: format!("injected fault {other:?}"),
                    }
                }
            });
        }
        self.logger.log(keypath, message)
    }

    /// Ensures a deterministic Threefish-256 stream exists for `keypath` (enabling
    /// zero-allocation steady-state calls to [`Self::fill_random_zero_alloc`]).
    pub fn prepare_random_stream(&mut self, keypath: &[u64]) {
        if !self.random_streams.contains_key(keypath) {
            let stream = SeededRandom::new(self.random_seed, keypath);
            self.random_streams.insert(keypath.to_vec(), (stream, 0));
        }
    }

    /// Draws `len` deterministic bytes from Threefish-256 `seededRandom` for `keypath`,
    /// returning `(draw_index, bytes)`.
    pub fn draw_random(&mut self, keypath: &[u64], len: usize) -> (u64, Vec<u8>) {
        self.prepare_random_stream(keypath);
        let mut out = vec![0u8; len];
        let draw_index = self.fill_random_zero_alloc(keypath, &mut out);
        (draw_index, out)
    }

    /// Fills `out` from an already-prepared Threefish-256 stream with **zero heap allocation**.
    pub fn fill_random_zero_alloc(&mut self, keypath: &[u64], out: &mut [u8]) -> u64 {
        if let Some((stream, draw_index)) = self.random_streams.get_mut(keypath) {
            let idx = *draw_index;
            *draw_index = draw_index.saturating_add(1);
            stream.fill_bytes(out);
            return idx;
        }
        let mut stream = SeededRandom::new(self.random_seed, keypath);
        stream.fill_bytes(out);
        self.random_streams.insert(keypath.to_vec(), (stream, 1));
        0
    }

    /// Executes `op` through the production [`RetryPolicy`] over this host's virtual clock.
    pub fn execute_retry<T>(
        &mut self,
        policy: RetryPolicy,
        commit: CommitStrength,
        deadline: Option<Deadline>,
        op: impl FnMut(u32, &mut Self) -> Result<T, PolicyError>,
    ) -> Result<RetryOutcome<T>, PolicyError> {
        policy.execute(commit, self, deadline, op)
    }

    /// Executes `op` through a production [`CircuitBreaker`] anchored at this host's virtual clock.
    pub fn execute_breaker<T>(
        &mut self,
        breaker: &mut CircuitBreaker,
        op: impl FnOnce(&mut Self) -> Result<T, PolicyError>,
    ) -> Result<T, PolicyError> {
        breaker.allow_request(self.now_monotonic_ns())?;
        match op(self) {
            Ok(val) => {
                breaker.record_success();
                Ok(val)
            }
            Err(err) => {
                breaker.record_failure(self.now_monotonic_ns());
                Err(err)
            }
        }
    }

    /// Acquires one token from a production [`RateLimiter`] at this host's virtual clock.
    pub fn check_rate_limit(&self, limiter: &mut RateLimiter) -> Result<(), PolicyError> {
        limiter.try_acquire(self.now_monotonic_ns())
    }
}

impl PolicyClock for MockPortHost {
    fn now_monotonic_ns(&self) -> u64 {
        self.clock.now_monotonic_ns()
    }

    fn advance_ns(&mut self, delta_ns: u64) {
        self.clock.advance_ns(delta_ns);
        self.logger.clock_mut().advance(delta_ns);
    }
}
