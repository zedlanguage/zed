//! Deterministic `seededRandom` (72-round Threefish-256) and capability-checked
//! structured `log` port with `escaped()` sanitization and deterministic clock
//! injection (`R5-01a/net-proc`, `design/03-06 §§6.6–6.7`).

#![forbid(unsafe_code)]

mod threefish;

use std::fmt::{self, Write as _};
use std::io::Write as IoWrite;
use std::time::{SystemTime, UNIX_EPOCH};

use thiserror::Error;

use crate::port_cap::{ClockReading, PortCaps, PortError};
use crate::port_types::{IoReason, retry_on_eintr};
use crate::word::{Word, builtin_atom};

pub use threefish::{
    SeededRandom, THREEFISH256_BLOCK_BYTES, encode_keypath_leb128, encode_leb128_u64,
    threefish256_decrypt, threefish256_encrypt,
};

/// Error returned by structured logging or budgeted random byte generation.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LogError {
    /// Operation attempted without [`PortCaps::log`] capability grant.
    #[error("permission denied for log")]
    PermissionDenied,
    /// Output allocation would exceed remaining heap byte budget.
    #[error("log/random allocation of {bytes} bytes exceeds remaining budget ({limit} bytes)")]
    BudgetExceeded {
        /// Requested byte count.
        bytes: usize,
        /// Remaining heap byte limit.
        limit: usize,
    },
    /// Underlying output sink I/O failure.
    #[error("I/O error during {op} ({reason}): {text}")]
    Io {
        /// Operation name.
        op: &'static str,
        /// Closed canonical [`IoReason`].
        reason: IoReason,
        /// Human-readable error detail.
        text: String,
    },
}

impl LogError {
    /// Maps this error to its canonical built-in failure atom [`Word`].
    #[must_use]
    pub const fn to_atom(&self) -> Word {
        let id = match self {
            Self::PermissionDenied => builtin_atom::PERMISSION_DENIED,
            Self::BudgetExceeded { .. } => builtin_atom::ALLOC_FAILED,
            Self::Io { .. } => builtin_atom::IO_ERROR,
        };
        Word::atom(id)
    }

    /// Converts this error into the crate-wide [`PortError`] representation.
    #[must_use]
    pub fn to_port_error(&self) -> PortError {
        match self {
            Self::PermissionDenied => PortError::PermissionDenied {
                capability: "log",
                target: "log".to_owned(),
            },
            Self::BudgetExceeded { bytes, limit } => PortError::BudgetExceeded {
                bytes: *bytes,
                limit: *limit,
            },
            Self::Io {
                op, reason, text, ..
            } => PortError::Io {
                op,
                detail: format!("{reason}: {text}"),
            },
        }
    }
}

/// Structured logging emission discipline (`design/03-06 §6.7`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LogMode {
    /// Debug default: buffers and emits strictly in ascending canonical keypath order.
    Precise,
    /// Optimized default: emits immediately in execution order and logs `<region> discarded`
    /// when a speculated region is cancelled.
    AsObserved,
}

/// Total keypath identifying a log call site and enclosing frame coordinates.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LogKeypath(Vec<u64>);

impl LogKeypath {
    /// Creates a keypath from coordinate sequence `coords`.
    #[must_use]
    pub fn new(coords: Vec<u64>) -> Self {
        Self(coords)
    }

    /// Returns the raw coordinate slice.
    #[must_use]
    pub fn as_slice(&self) -> &[u64] {
        &self.0
    }

    /// Returns `true` iff `self` begins with all coordinates of `prefix`.
    #[must_use]
    pub fn starts_with(&self, prefix: &Self) -> bool {
        self.0.starts_with(&prefix.0)
    }

    /// Appends canonical dotted keypath representation (or `"root"` when empty) to `out`.
    pub fn write_prefix(&self, out: &mut String) {
        if self.0.is_empty() {
            out.push_str("root");
            return;
        }
        for (i, &coord) in self.0.iter().enumerate() {
            if i > 0 {
                out.push('.');
            }
            let _ = write!(out, "{coord}");
        }
    }
}

impl fmt::Display for LogKeypath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return f.write_str("root");
        }
        for (i, &coord) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(".")?;
            }
            write!(f, "{coord}")?;
        }
        Ok(())
    }
}

/// Deterministic or OS-backed clock source for structured log timestamps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogClock {
    /// Deterministic injected clock reading (`step_ns` added after first read).
    Injected {
        /// Current wall-clock nanoseconds since Unix epoch.
        wall_ns: u64,
        /// Current monotonic nanoseconds.
        monotonic_ns: u64,
        /// Deterministic increment applied on each subsequent reading.
        step_ns: u64,
        /// Whether at least one reading has been taken.
        ticked: bool,
    },
    /// Live host clock backed by Linux `CLOCK_BOOTTIME` (`port_cap::read_linux_boottime_ns`).
    SystemBoottime,
}

impl LogClock {
    /// Creates a deterministic injected clock starting at `initial` advancing by `step_ns`.
    #[must_use]
    pub const fn injected(initial: ClockReading, step_ns: u64) -> Self {
        Self::Injected {
            wall_ns: initial.wall_ns,
            monotonic_ns: initial.monotonic_ns,
            step_ns,
            ticked: false,
        }
    }

    /// Reads the next [`ClockReading`] from this clock source.
    pub fn read(&mut self) -> ClockReading {
        match self {
            Self::Injected {
                wall_ns,
                monotonic_ns,
                step_ns,
                ticked,
            } => {
                if *ticked {
                    *wall_ns = wall_ns.saturating_add(*step_ns);
                    *monotonic_ns = monotonic_ns.saturating_add(*step_ns);
                } else {
                    *ticked = true;
                }
                ClockReading {
                    wall_ns: *wall_ns,
                    monotonic_ns: *monotonic_ns,
                }
            }
            Self::SystemBoottime => {
                let wall_ns = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX));
                #[cfg(target_os = "linux")]
                let monotonic_ns = crate::port_cap::read_linux_boottime_ns().unwrap_or(0);
                #[cfg(not(target_os = "linux"))]
                let monotonic_ns = wall_ns;
                ClockReading {
                    wall_ns,
                    monotonic_ns,
                }
            }
        }
    }

    /// Deterministically advances an injected clock by `delta_ns` (no-op for system clock).
    pub fn advance(&mut self, delta_ns: u64) {
        if let Self::Injected {
            wall_ns,
            monotonic_ns,
            ..
        } = self
        {
            *wall_ns = wall_ns.saturating_add(delta_ns);
            *monotonic_ns = monotonic_ns.saturating_add(delta_ns);
        }
    }
}

/// Structured log record retaining keypath, deterministic timestamp, and sanitized line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogEntry {
    /// Canonical keypath of the log emission site.
    pub keypath: LogKeypath,
    /// Clock reading at emission time.
    pub clock: ClockReading,
    /// Monotonic emission sequence number preserving ties on identical keypaths.
    pub seq: u64,
    /// Rendered `<keypath> <escaped>\n` line.
    pub rendered: String,
    /// `true` iff this record is a speculative `<region-keypath> discarded` marker.
    pub discarded: bool,
}

fn is_bidi_or_line_sep(ch: char) -> bool {
    matches!(
        ch,
        '\u{0080}'..='\u{009F}'
            | '\u{2028}'
            | '\u{2029}'
            | '\u{202A}'..='\u{202E}'
            | '\u{2066}'..='\u{2069}'
    )
}

/// Appends `escaped()` sanitization of `raw` into `out`, neutralizing newlines,
/// C0/C1 control codes, ANSI ESC (`0x1B`), DEL, Unicode line separators, and BiDi
/// overrides so untrusted text can never smuggle forged log lines or terminal escapes.
pub fn escape_log_text(raw: &str, out: &mut String) {
    out.reserve(raw.len());
    for ch in raw.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            '\x1b' => out.push_str("\\x1b"),
            c if c.is_control() || is_bidi_or_line_sep(c) => {
                let _ = write!(out, "\\u{{{:04x}}}", c as u32);
            }
            c => out.push(c),
        }
    }
}

/// Returns a newly allocated sanitized string produced by [`escape_log_text`].
#[must_use]
pub fn escaped(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    escape_log_text(raw, &mut out);
    out
}

fn format_prefixed_line(keypath: &LogKeypath, raw: &str) -> String {
    let mut line = String::with_capacity(raw.len() + 16);
    keypath.write_prefix(&mut line);
    line.push(' ');
    escape_log_text(raw, &mut line);
    line.push('\n');
    line
}

/// Capability-checked structured logger supporting [`LogMode::Precise`] keypath-ordered
/// emission and [`LogMode::AsObserved`] streaming with cancellation markers (`design/03-06 §6.7`).
#[derive(Clone, Debug)]
pub struct StructuredLogger {
    caps: PortCaps,
    mode: LogMode,
    clock: LogClock,
    next_seq: u64,
    pending: Vec<LogEntry>,
    emitted: Vec<LogEntry>,
}

impl StructuredLogger {
    /// Creates a structured logger enforcing `caps.log` with `mode` and deterministic `clock`.
    #[must_use]
    pub fn new(caps: PortCaps, mode: LogMode, clock: LogClock) -> Self {
        Self {
            caps,
            mode,
            clock,
            next_seq: 0,
            pending: Vec::new(),
            emitted: Vec::new(),
        }
    }

    /// Returns the active logging mode.
    #[must_use]
    pub const fn mode(&self) -> LogMode {
        self.mode
    }

    /// Provides mutable access to the logger's clock source (e.g. to advance injected time).
    pub fn clock_mut(&mut self) -> &mut LogClock {
        &mut self.clock
    }

    fn check_cap(&self) -> Result<(), LogError> {
        if self.caps.check_log().is_ok() {
            Ok(())
        } else {
            Err(LogError::PermissionDenied)
        }
    }

    /// Emits a single sanitized `<keypath> <escaped>\n` entry (`log <- msg`).
    pub fn log(&mut self, keypath: LogKeypath, message: &str) -> Result<(), LogError> {
        self.check_cap()?;
        let clock = self.clock.read();
        let seq = self.next_seq;
        self.next_seq = self.next_seq.wrapping_add(1);
        let rendered = format_prefixed_line(&keypath, message);
        let entry = LogEntry {
            keypath,
            clock,
            seq,
            rendered,
            discarded: false,
        };
        match self.mode {
            LogMode::Precise => self.pending.push(entry),
            LogMode::AsObserved => self.emitted.push(entry),
        }
        Ok(())
    }

    /// Splits `multiline` across `\r\n`, `\n`, and `\r` (`textLines`) and logs each line
    /// independently with its `<keypath> ` prefix and `escaped()` sanitization.
    pub fn log_lines(&mut self, keypath: &LogKeypath, multiline: &str) -> Result<(), LogError> {
        self.check_cap()?;
        let mut rest = multiline;
        loop {
            if let Some(idx) = rest.find(['\n', '\r']) {
                let line = &rest[..idx];
                self.log(keypath.clone(), line)?;
                let step = if rest[idx..].starts_with("\r\n") {
                    2
                } else {
                    1
                };
                rest = &rest[idx + step..];
                if rest.is_empty() {
                    break;
                }
            } else {
                self.log(keypath.clone(), rest)?;
                break;
            }
        }
        Ok(())
    }

    /// Handles cancellation of a speculated region (`design/03-06 §6.7`).
    ///
    /// In [`LogMode::AsObserved`], emits `<region-keypath> discarded\n`; in
    /// [`LogMode::Precise`], drops all buffered entries under `region_keypath`.
    pub fn discard_region(&mut self, region_keypath: LogKeypath) -> Result<(), LogError> {
        self.check_cap()?;
        match self.mode {
            LogMode::Precise => {
                self.pending
                    .retain(|entry| !entry.keypath.starts_with(&region_keypath));
            }
            LogMode::AsObserved => {
                let clock = self.clock.read();
                let seq = self.next_seq;
                self.next_seq = self.next_seq.wrapping_add(1);
                let rendered = format_prefixed_line(&region_keypath, "discarded");
                self.emitted.push(LogEntry {
                    keypath: region_keypath,
                    clock,
                    seq,
                    rendered,
                    discarded: true,
                });
            }
        }
        Ok(())
    }

    /// Finalizes buffered entries (sorting canonically by `(keypath, seq)` in
    /// [`LogMode::Precise`]) and returns all emitted records.
    pub fn drain_entries(&mut self) -> Vec<LogEntry> {
        if self.mode == LogMode::Precise {
            self.pending
                .sort_by(|a, b| a.keypath.cmp(&b.keypath).then_with(|| a.seq.cmp(&b.seq)));
            self.emitted.append(&mut self.pending);
        }
        std::mem::take(&mut self.emitted)
    }

    /// Drains and writes all finalized rendered log lines to `writer`, returning line count.
    pub fn flush_to_writer<W: IoWrite>(&mut self, writer: &mut W) -> Result<usize, LogError> {
        let entries = self.drain_entries();
        let count = entries.len();
        for entry in &entries {
            map_log_res(
                retry_on_eintr(|| writer.write_all(entry.rendered.as_bytes())),
                "log.write",
            )?;
        }
        map_log_res(retry_on_eintr(|| writer.flush()), "log.flush")?;
        Ok(count)
    }

    /// Number of currently buffered (`Precise`) entries awaiting canonical emission.
    #[must_use]
    pub const fn pending_len(&self) -> usize {
        self.pending.len()
    }

    /// Slice of already-emitted entries (`AsObserved` mode or after partial flush).
    #[must_use]
    pub fn emitted(&self) -> &[LogEntry] {
        &self.emitted
    }
}

fn map_log_res<T>(res: std::io::Result<T>, op: &'static str) -> Result<T, LogError> {
    match res {
        Ok(v) => Ok(v),
        Err(err) => Err(LogError::Io {
            op,
            reason: IoReason::from_io_error(&err).unwrap_or(IoReason::Busy),
            text: err.to_string(),
        }),
    }
}
