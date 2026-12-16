//! Deterministic VOPR-style fault-injection simulator (`FaultSimPortHost` implementing
//! [`RtPortHost`]) and 1-minimal delta-debugging trace shrinker (`ddmin_shrink`) (`TODO.md §10.2`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};

use crate::heap::RtHeap;
use crate::port_cap::{ClockReading, PortCaps, PortError, normalize_port_path};
pub use crate::port_fault_wal::FaultScheduleEntry;
use crate::port_fault_wal::{
    ALL_FAULT_KINDS, CrashSummary, FaultKind, FaultMask, FaultPrng, WalRecovery, WalVfs,
};
use crate::ports::RtPortHost;
/// Default virtual wall-clock epoch anchor (`1_000_000_000` ns = 1s).
pub const DEFAULT_WALL_NS: u64 = 1_000_000_000;
/// Default clock skew upper bound in nanoseconds (`5_000_000` ns = 5ms).
pub const DEFAULT_CLOCK_SKEW_NS: u64 = 5_000_000;
/// Default virtual disk byte quota (`16 MiB`).
pub const DEFAULT_DISK_QUOTA_BYTES: usize = 16 * 1024 * 1024;
const DDMIN_MIN_GRAN: usize = 2;
/// Configuration for a deterministic [`FaultSimPortHost`] run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FaultSimConfig {
    /// Deterministic SplitMix64 root seed.
    pub seed: u64,
    /// Enabled fault bitmask (`FaultMask`).
    pub fault_mask: FaultMask,
    /// Per-operation fault probability in parts-per-million (`0..=1_000_000`).
    pub fault_ppm: u32,
    /// Maximum virtual disk bytes before `#diskFull` triggers.
    pub max_disk_bytes: usize,
    /// Maximum positive wall-clock skew step injected by `#clockSkew` (ns).
    pub clock_skew_max_ns: u64,
    /// Initial virtual wall-clock nanoseconds.
    pub initial_wall_ns: u64,
    /// Initial virtual monotonic nanoseconds.
    pub initial_mono_ns: u64,
    /// Per-call monotonic/wall clock advance step (ns).
    pub clock_step_ns: u64,
}
impl FaultSimConfig {
    /// Creates a deterministic configuration for `seed`, `fault_mask`, and `fault_ppm`.
    #[must_use]
    pub const fn new(seed: u64, fault_mask: FaultMask, fault_ppm: u32) -> Self {
        Self {
            seed,
            fault_mask,
            fault_ppm,
            max_disk_bytes: DEFAULT_DISK_QUOTA_BYTES,
            clock_skew_max_ns: DEFAULT_CLOCK_SKEW_NS,
            initial_wall_ns: DEFAULT_WALL_NS,
            initial_mono_ns: 0,
            clock_step_ns: 1,
        }
    }
}
/// One recorded port operation and optional injected fault in the simulator trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FaultTraceEvent {
    /// Zero-based port operation step index.
    pub step: usize,
    /// Operation name (`"file_write"`, `"file_read"`, `"clock_now"`, etc.).
    pub op: &'static str,
    /// Target path or port identifier.
    pub target: String,
    /// Fault injected on this operation, if any.
    pub injected: Option<FaultKind>,
    /// Whether the operation succeeded (`Ok`).
    pub ok: bool,
}
/// Deterministic fault-injection port host implementing [`RtPortHost`].
#[derive(Clone, Debug)]
pub struct FaultSimPortHost {
    caps: PortCaps,
    config: FaultSimConfig,
    prng: FaultPrng,
    /// Underlying durable-vs-pending torn-write WAL VFS double.
    pub vfs: WalVfs,
    schedule: Option<BTreeMap<usize, FaultScheduleEntry>>,
    step: usize,
    trace: Vec<FaultTraceEvent>,
    recorded_faults: Vec<FaultScheduleEntry>,
    stdin_lines: VecDeque<String>,
    /// Captured `stdout` bytes.
    pub stdout: Vec<u8>,
    /// Captured `stderr` bytes.
    pub stderr: Vec<u8>,
    /// Captured structured log messages.
    pub logs: Vec<String>,
    wall_ns: u64,
    monotonic_ns: u64,
    /// `true` after `#crashStop` until [`Self::restart`] is called.
    pub crashed: bool,
}
fn fault_err(op: &'static str, target: &str, kind: FaultKind) -> PortError {
    if kind == FaultKind::PermissionDenied {
        PortError::PermissionDenied {
            capability: op,
            target: target.to_owned(),
        }
    } else {
        PortError::Io {
            op,
            detail: format!("#{}", kind.atom_name()),
        }
    }
}
impl FaultSimPortHost {
    /// Creates a deterministic fault-injection host enforcing `caps` and `config`.
    #[must_use]
    pub fn new(caps: PortCaps, config: FaultSimConfig) -> Self {
        let (prng, wall_ns, monotonic_ns) = (
            FaultPrng::new(config.seed),
            config.initial_wall_ns,
            config.initial_mono_ns,
        );
        Self {
            caps,
            config,
            prng,
            vfs: WalVfs::new(),
            schedule: None,
            step: 0,
            trace: Vec::new(),
            recorded_faults: Vec::new(),
            stdin_lines: VecDeque::new(),
            stdout: Vec::new(),
            stderr: Vec::new(),
            logs: Vec::new(),
            wall_ns,
            monotonic_ns,
            crashed: false,
        }
    }
    /// Replays an explicit fault schedule instead of drawing random faults from the PRNG.
    #[must_use]
    pub fn with_schedule(mut self, entries: &[FaultScheduleEntry]) -> Self {
        self.schedule = Some(entries.iter().copied().map(|e| (e.step, e)).collect());
        self
    }
    /// Pre-loads deterministic `stdin` lines split on `\n`.
    #[must_use]
    pub fn with_stdin(mut self, input: &str) -> Self {
        self.stdin_lines = input
            .lines()
            .map(|l| l.strip_suffix('\r').unwrap_or(l).to_owned())
            .collect();
        self
    }
    /// Returns the complete deterministic event trace recorded so far.
    #[must_use]
    pub fn trace(&self) -> &[FaultTraceEvent] {
        &self.trace
    }
    /// Returns the exact schedule of faults injected during this run (for `ddmin_shrink`).
    #[must_use]
    pub fn injected_schedule(&self) -> &[FaultScheduleEntry] {
        &self.recorded_faults
    }
    /// Returns the number of currently open virtual handles in [`WalVfs`].
    #[must_use]
    pub fn open_resources(&self) -> u64 {
        self.vfs.open_resources()
    }
    /// Flushes `path` from pending to durable storage (unless `#fsyncDrop` is injected).
    pub fn fsync_path(&mut self, path: &str) -> Result<(), PortError> {
        let norm = normalize_port_path(path)?;
        let allowed = FaultMask(
            FaultKind::FsyncDrop.bit() | FaultKind::IoTimeout.bit() | FaultKind::CrashStop.bit(),
        );
        let step = self.next_step();
        if let Some(entry) = self.decide_fault(step, allowed) {
            if entry.kind == FaultKind::FsyncDrop {
                self.rec(step, "fsync", norm, Some(entry.kind), true);
                return Ok(());
            }
            if entry.kind == FaultKind::CrashStop {
                let _ = self.simulate_crash(entry.param);
            }
            return self.fail(step, "fsync", norm, entry.kind);
        }
        self.vfs.fsync(&norm);
        self.rec(step, "fsync", norm, None, true);
        Ok(())
    }
    /// Triggers an abrupt deterministic crash using `crash_seed` and marks the host crashed.
    pub fn simulate_crash(&mut self, crash_seed: u64) -> CrashSummary {
        self.crashed = true;
        self.vfs.simulate_crash(crash_seed, self.config.fault_mask)
    }
    /// Clears the crashed state after a simulated restart so recovery reads can proceed.
    pub fn restart(&mut self) {
        self.crashed = false;
    }
    /// Recovers WAL records from the durable image at normalized `path`.
    pub fn recover_wal(&self, path: &str) -> Result<WalRecovery, PortError> {
        Ok(self.vfs.recover_wal(&normalize_port_path(path)?))
    }
    /// Enforces `open_resources() == 0` and (when `heap` is supplied) `heap.live_objects() == 0`.
    pub fn verify_invariants(&self, heap: Option<&RtHeap>) -> Result<(), String> {
        let open = self.vfs.open_resources();
        if open != 0 {
            return Err(format!("resource leak: open_resources() == {open}, want 0"));
        }
        if let Some(h) = heap
            && h.live_objects() != 0
        {
            return Err(format!(
                "heap leak: live_objects() == {}, want 0",
                h.live_objects()
            ));
        }
        Ok(())
    }
    fn next_step(&mut self) -> usize {
        let s = self.step;
        self.step += 1;
        s
    }
    fn rec(
        &mut self,
        step: usize,
        op: &'static str,
        target: String,
        injected: Option<FaultKind>,
        ok: bool,
    ) {
        self.trace.push(FaultTraceEvent {
            step,
            op,
            target,
            injected,
            ok,
        });
    }
    fn fail<T>(
        &mut self,
        step: usize,
        op: &'static str,
        target: String,
        kind: FaultKind,
    ) -> Result<T, PortError> {
        let err = fault_err(op, &target, kind);
        self.rec(step, op, target, Some(kind), false);
        Err(err)
    }
    /// Deterministically selects a fault for `step` restricted to `eligible` kinds (zero-alloc steady state).
    pub fn decide_fault(&mut self, step: usize, eligible: FaultMask) -> Option<FaultScheduleEntry> {
        if let Some(sched) = &self.schedule {
            let entry = sched.get(&step).copied()?;
            return eligible.contains(entry.kind).then_some(entry);
        }
        let active = FaultMask(self.config.fault_mask.0 & eligible.0);
        if active.is_empty() || !self.prng.next_bool_ppm(self.config.fault_ppm) {
            return None;
        }
        let (mut count, mut cands) = (0usize, [FaultKind::IoTimeout; 9]);
        for kind in ALL_FAULT_KINDS {
            if active.contains(kind) {
                cands[count] = kind;
                count += 1;
            }
        }
        let idx = usize::try_from(self.prng.next_range(count as u64)).unwrap_or(0);
        let entry = FaultScheduleEntry {
            step,
            kind: cands[idx],
            param: self.prng.next_u64(),
        };
        self.recorded_faults.push(entry);
        Some(entry)
    }
    fn apply_write_fault(
        &mut self,
        step: usize,
        norm: String,
        bytes: &[u8],
        entry: FaultScheduleEntry,
    ) -> Result<(), PortError> {
        match entry.kind {
            FaultKind::TornWrite => {
                let cut = if bytes.len() > 1 {
                    1 + usize::try_from(entry.param % ((bytes.len() - 1) as u64)).unwrap_or(0)
                } else {
                    0
                };
                self.vfs.write_torn_prefix(&norm, bytes, cut);
                self.fail(step, "file_write", norm, entry.kind)
            }
            FaultKind::FsyncDrop | FaultKind::ReorderPending => {
                self.vfs.write_pending(&norm, bytes.to_vec());
                self.rec(step, "file_write", norm, Some(entry.kind), true);
                Ok(())
            }
            FaultKind::CrashStop => {
                self.vfs.write_pending(&norm, bytes.to_vec());
                let _ = self.simulate_crash(entry.param);
                self.fail(step, "file_write", norm, entry.kind)
            }
            other => self.fail(step, "file_write", norm, other),
        }
    }
}
impl RtPortHost for FaultSimPortHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.caps.check_stdin()?;
        let (step, line) = (self.next_step(), self.stdin_lines.pop_front());
        self.rec(step, "stdin_read_line", "stdin".to_owned(), None, true);
        Ok(line)
    }
    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stdout()?;
        let step = self.next_step();
        self.stdout.extend_from_slice(bytes);
        self.rec(step, "stdout_write", "stdout".to_owned(), None, true);
        Ok(())
    }
    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stderr()?;
        let step = self.next_step();
        self.stderr.extend_from_slice(bytes);
        self.rec(step, "stderr_write", "stderr".to_owned(), None, true);
        Ok(())
    }
    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        let norm = self.caps.check_read_path(path)?;
        let step = self.next_step();
        if self.crashed {
            return self.fail(step, "file_read", norm, FaultKind::CrashStop);
        }
        let eligible = FaultMask(
            FaultKind::IoTimeout.bit()
                | FaultKind::Eintr.bit()
                | FaultKind::PermissionDenied.bit()
                | FaultKind::CrashStop.bit(),
        );
        if let Some(entry) = self.decide_fault(step, eligible) {
            if entry.kind == FaultKind::CrashStop {
                let _ = self.simulate_crash(entry.param);
            }
            return self.fail(step, "file_read", norm, entry.kind);
        }
        let h = self.vfs.open_handle();
        let res = self.vfs.read_visible(&norm).map(<[u8]>::to_vec);
        let _ = self.vfs.close_handle(h);
        self.rec(step, "file_read", norm.clone(), None, res.is_some());
        res.ok_or(PortError::NotFound { path: norm })
    }
    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        let norm = self.caps.check_write_path(path)?;
        let step = self.next_step();
        if self.crashed {
            return self.fail(step, "file_write", norm, FaultKind::CrashStop);
        }
        if self.vfs.total_bytes().saturating_add(bytes.len()) > self.config.max_disk_bytes {
            return self.fail(step, "file_write", norm, FaultKind::DiskFull);
        }
        let eligible = FaultMask(FaultMask::ALL.0 & !FaultKind::ClockSkew.bit());
        if let Some(entry) = self.decide_fault(step, eligible) {
            return self.apply_write_fault(step, norm, bytes, entry);
        }
        let h = self.vfs.open_handle();
        self.vfs.write_pending(&norm, bytes.to_vec());
        self.vfs.fsync(&norm);
        let _ = self.vfs.close_handle(h);
        self.rec(step, "file_write", norm, None, true);
        Ok(())
    }
    fn file_exists(&mut self, path: &str) -> Result<bool, PortError> {
        Ok(self
            .vfs
            .read_visible(&self.caps.check_read_path(path)?)
            .is_some())
    }
    fn file_list(&mut self, path: &str) -> Result<Vec<String>, PortError> {
        let norm = self.caps.check_read_path(path)?;
        let prefix = if norm == "." || norm == "/" {
            String::new()
        } else {
            format!("{norm}/")
        };
        Ok(self
            .vfs
            .paths()
            .into_iter()
            .filter_map(|p| p.strip_prefix(&prefix).map(str::to_owned))
            .collect())
    }
    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.caps.check_clock()?;
        let step = self.next_step();
        let injected =
            if let Some(entry) = self.decide_fault(step, FaultMask::of(FaultKind::ClockSkew)) {
                self.wall_ns = self
                    .wall_ns
                    .saturating_add(1 + (entry.param % self.config.clock_skew_max_ns.max(1)));
                Some(FaultKind::ClockSkew)
            } else {
                self.wall_ns = self.wall_ns.saturating_add(self.config.clock_step_ns);
                None
            };
        self.monotonic_ns = self.monotonic_ns.saturating_add(self.config.clock_step_ns);
        self.rec(step, "clock_now", "clock".to_owned(), injected, true);
        Ok(ClockReading {
            wall_ns: self.wall_ns,
            monotonic_ns: self.monotonic_ns,
        })
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        self.monotonic_ns
    }
    fn log_write(&mut self, message: &str) -> Result<(), PortError> {
        if !self.caps.log {
            return Err(fault_err("log", "log", FaultKind::PermissionDenied));
        }
        let step = self.next_step();
        self.logs.push(message.to_owned());
        self.rec(step, "log_write", "log".to_owned(), None, true);
        Ok(())
    }
}
/// Outcome of 1-minimal delta-debugging trace shrinking ([`ddmin_shrink`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShrinkResult {
    /// Original failing schedule length.
    pub original_len: usize,
    /// Shrunk failing fault schedule.
    pub minimal: Vec<FaultScheduleEntry>,
    /// Number of oracle predicate evaluations performed.
    pub iterations: usize,
    /// `true` iff `minimal` is verified 1-minimal (removing any single entry stops failure).
    pub is_one_minimal: bool,
}
fn omit_range(src: &[FaultScheduleEntry], start: usize, end: usize) -> Vec<FaultScheduleEntry> {
    let mut out = Vec::with_capacity(src.len() - (end - start));
    out.extend_from_slice(&src[..start]);
    out.extend_from_slice(&src[end..]);
    out
}
/// Deterministically shrinks a failing fault schedule to a **1-minimal** reproducer
/// using Zeller's `ddmin` algorithm within `max_iters` predicate evaluations.
pub fn ddmin_shrink<F>(
    schedule: &[FaultScheduleEntry],
    max_iters: usize,
    mut fails: F,
) -> ShrinkResult
where
    F: FnMut(&[FaultScheduleEntry]) -> bool,
{
    let original_len = schedule.len();
    let (mut cur, mut iterations, mut gran) = (schedule.to_vec(), 0usize, DDMIN_MIN_GRAN);
    while cur.len() >= DDMIN_MIN_GRAN && iterations < max_iters {
        let (n, mut reduced) = (gran.min(cur.len()), false);
        let chunk = cur.len().div_ceil(n);
        for idx in 0..n {
            if iterations >= max_iters {
                break;
            }
            let (start, end) = (idx * chunk, ((idx + 1) * chunk).min(cur.len()));
            if start < end {
                iterations += 1;
                let comp = omit_range(&cur, start, end);
                if fails(&comp) {
                    cur = comp;
                    gran = n.saturating_sub(1).max(DDMIN_MIN_GRAN);
                    reduced = true;
                    break;
                }
            }
        }
        if !reduced {
            if n >= cur.len() {
                break;
            }
            gran = (n * 2).min(cur.len());
        }
    }
    let mut is_one_minimal = true;
    for drop_idx in 0..cur.len() {
        if iterations >= max_iters || {
            iterations += 1;
            fails(&omit_range(&cur, drop_idx, drop_idx + 1))
        } {
            is_one_minimal = false;
            break;
        }
    }
    ShrinkResult {
        original_len,
        minimal: cur,
        iterations,
        is_one_minimal,
    }
}
