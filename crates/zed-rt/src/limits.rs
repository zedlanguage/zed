//! Explicit `MainLimits` resource configuration and deterministic enforcement.
//!
//! All duration and memory conversions use checked arithmetic so negative inputs
//! or overflowing nanosecond counts return [`LimitError`] instead of wrapping or
//! crashing at runtime.

use thiserror::Error;

use crate::word::{Word, builtin_atom};

const NS_PER_US: u64 = 1_000;
const NS_PER_MS: u64 = 1_000_000;
const NS_PER_SEC: u64 = 1_000_000_000;
const NS_PER_MIN: u64 = 60 * NS_PER_SEC;
const NS_PER_HOUR: u64 = 60 * NS_PER_MIN;

/// Error returned when constructing or parsing [`MainLimits`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LimitError {
    /// Duration value was negative.
    #[error("resource duration limit cannot be negative: {0}")]
    NegativeDuration(i64),
    /// Duration value overflowed `u64` nanoseconds.
    #[error("resource duration {value}{unit} overflows u64 nanoseconds")]
    DurationOverflow {
        /// Original magnitude that overflowed.
        value: u64,
        /// Unit suffix (`"ns"`, `"us"`, `"ms"`, `"s"`, `"m"`, `"h"`).
        unit: &'static str,
    },
    /// Duration string was malformed or had an unsupported unit suffix.
    #[error("invalid duration limit `{0}`")]
    InvalidDurationText(String),
    /// Memory byte budget string was malformed or had an unsupported unit suffix.
    #[error("invalid memory limit `{0}`")]
    InvalidMemoryText(String),
    /// Memory byte budget overflowed `usize`.
    #[error("memory limit {0} bytes overflows host usize")]
    MemoryOverflow(u64),
}

impl LimitError {
    /// Maps any limit configuration error to the canonical `#invalidLimit` atom.
    #[must_use]
    pub const fn to_atom(&self) -> Word {
        Word::atom(builtin_atom::INVALID_LIMIT)
    }
}

/// Explicit per-invocation resource bounds for a Zed program (`main`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MainLimits {
    /// Maximum wall-clock / monotonic elapsed time in nanoseconds.
    pub max_wall_ns: Option<u64>,
    /// Maximum evaluation/loop check steps.
    pub max_steps: Option<u64>,
    /// Maximum live RC heap bytes permitted.
    pub max_heap_bytes: Option<usize>,
    /// Maximum call-frame recursion depth permitted.
    pub max_stack_depth: Option<u32>,
}

impl MainLimits {
    /// Creates an unbounded resource configuration.
    #[must_use]
    pub const fn unbounded() -> Self {
        Self {
            max_wall_ns: None,
            max_steps: None,
            max_heap_bytes: None,
            max_stack_depth: None,
        }
    }

    /// Converts signed whole seconds into `u64` nanoseconds without wrapping or panicking.
    pub fn nanos_from_seconds_i64(seconds: i64) -> Result<u64, LimitError> {
        checked_scaled_i64(seconds, NS_PER_SEC, "s")
    }

    /// Converts signed milliseconds into `u64` nanoseconds without wrapping or panicking.
    pub fn nanos_from_millis_i64(millis: i64) -> Result<u64, LimitError> {
        checked_scaled_i64(millis, NS_PER_MS, "ms")
    }

    /// Converts signed microseconds into `u64` nanoseconds without wrapping or panicking.
    pub fn nanos_from_micros_i64(micros: i64) -> Result<u64, LimitError> {
        checked_scaled_i64(micros, NS_PER_US, "us")
    }

    /// Parses a human-readable unsigned duration (`ns`, `us`, `ms`, `s`, `m`, `h`) into nanoseconds.
    pub fn nanos_from_text(text: &str) -> Result<u64, LimitError> {
        let trimmed = text.trim();
        let (digits, unit, scale) = split_duration_unit(trimmed)
            .ok_or_else(|| LimitError::InvalidDurationText(text.to_owned()))?;
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(LimitError::InvalidDurationText(text.to_owned()));
        }
        let mag = digits
            .parse::<u64>()
            .map_err(|_| LimitError::DurationOverflow {
                value: u64::MAX,
                unit,
            })?;
        mag.checked_mul(scale)
            .ok_or(LimitError::DurationOverflow { value: mag, unit })
    }

    /// Parses a human-readable unsigned byte budget (`B`, `KB`, `KiB`, `MB`, `MiB`, `GB`, `GiB`).
    pub fn bytes_from_text(text: &str) -> Result<usize, LimitError> {
        let trimmed = text.trim();
        let (digits, scale) = split_memory_unit(trimmed)
            .ok_or_else(|| LimitError::InvalidMemoryText(text.to_owned()))?;
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(LimitError::InvalidMemoryText(text.to_owned()));
        }
        let mag = digits
            .parse::<u64>()
            .map_err(|_| LimitError::MemoryOverflow(u64::MAX))?;
        let total = mag
            .checked_mul(scale)
            .ok_or(LimitError::MemoryOverflow(mag))?;
        usize::try_from(total).map_err(|_| LimitError::MemoryOverflow(total))
    }

    /// Sets `max_wall_ns` directly.
    #[must_use]
    pub const fn with_wall_ns(mut self, wall_ns: u64) -> Self {
        self.max_wall_ns = Some(wall_ns);
        self
    }

    /// Sets `max_wall_ns` from signed seconds using checked nanosecond conversion.
    pub fn with_wall_seconds_i64(mut self, seconds: i64) -> Result<Self, LimitError> {
        self.max_wall_ns = Some(Self::nanos_from_seconds_i64(seconds)?);
        Ok(self)
    }

    /// Sets `max_wall_ns` from signed milliseconds using checked nanosecond conversion.
    pub fn with_wall_millis_i64(mut self, millis: i64) -> Result<Self, LimitError> {
        self.max_wall_ns = Some(Self::nanos_from_millis_i64(millis)?);
        Ok(self)
    }

    /// Sets `max_wall_ns` from duration text such as `"250ms"` or `"10s"`.
    pub fn with_wall_text(mut self, text: &str) -> Result<Self, LimitError> {
        self.max_wall_ns = Some(Self::nanos_from_text(text)?);
        Ok(self)
    }

    /// Sets `max_steps`.
    #[must_use]
    pub const fn with_steps(mut self, steps: u64) -> Self {
        self.max_steps = Some(steps);
        self
    }

    /// Sets `max_heap_bytes`.
    #[must_use]
    pub const fn with_heap_bytes(mut self, bytes: usize) -> Self {
        self.max_heap_bytes = Some(bytes);
        self
    }

    /// Sets `max_stack_depth`.
    #[must_use]
    pub const fn with_stack_depth(mut self, depth: u32) -> Self {
        self.max_stack_depth = Some(depth);
        self
    }
}

fn checked_scaled_i64(value: i64, scale: u64, unit: &'static str) -> Result<u64, LimitError> {
    if value < 0 {
        return Err(LimitError::NegativeDuration(value));
    }
    let mag = value.cast_unsigned();
    mag.checked_mul(scale)
        .ok_or(LimitError::DurationOverflow { value: mag, unit })
}

fn split_duration_unit(s: &str) -> Option<(&str, &'static str, u64)> {
    const UNITS: [(&str, u64); 6] = [
        ("ns", 1),
        ("us", NS_PER_US),
        ("ms", NS_PER_MS),
        ("s", NS_PER_SEC),
        ("m", NS_PER_MIN),
        ("h", NS_PER_HOUR),
    ];
    for (suffix, scale) in UNITS {
        if let Some(prefix) = s.strip_suffix(suffix) {
            return Some((prefix.trim(), suffix, scale));
        }
    }
    None
}

fn split_memory_unit(s: &str) -> Option<(&str, u64)> {
    const UNITS: [(&str, u64); 7] = [
        ("GiB", 1024 * 1024 * 1024),
        ("MiB", 1024 * 1024),
        ("KiB", 1024),
        ("GB", 1_000_000_000),
        ("MB", 1_000_000),
        ("KB", 1_000),
        ("B", 1),
    ];
    for (suffix, scale) in UNITS {
        if let Some(prefix) = s.strip_suffix(suffix) {
            return Some((prefix.trim(), scale));
        }
    }
    None
}

/// Deterministic runtime limit checker embedded inside [`crate::RtContext`].
///
/// Tracks step counts and elapsed monotonic nanoseconds supplied explicitly by the
/// active port host (never reading hidden process-global clocks during deterministic
/// replay or in-memory testing).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LimitTracker {
    limits: MainLimits,
    steps: u64,
    start_ns: Option<u64>,
    carried_elapsed_ns: u64,
    elapsed_ns: u64,
}

impl LimitTracker {
    /// Creates a new tracker enforcing `limits`.
    #[must_use]
    pub const fn new(limits: MainLimits) -> Self {
        Self {
            limits,
            steps: 0,
            start_ns: None,
            carried_elapsed_ns: 0,
            elapsed_ns: 0,
        }
    }

    /// Configured resource limits.
    #[must_use]
    pub const fn limits(&self) -> MainLimits {
        self.limits
    }

    /// Cumulative step count observed so far.
    #[must_use]
    pub const fn steps(&self) -> u64 {
        self.steps
    }

    /// Most recently observed elapsed monotonic nanoseconds.
    #[must_use]
    pub const fn elapsed_ns(&self) -> u64 {
        self.elapsed_ns
    }

    /// Explicitly anchors the start timestamp in monotonic nanoseconds.
    pub fn set_start_ns(&mut self, start_ns: u64) {
        self.start_ns = Some(start_ns);
        self.carried_elapsed_ns = 0;
        self.elapsed_ns = 0;
    }

    /// Carries elapsed time through `prior_now_ns` and switches to a new clock domain
    /// anchored at `new_start_ns`.
    pub(crate) fn reanchor_clock(&mut self, new_start_ns: u64, prior_now_ns: u64) {
        let segment = self
            .start_ns
            .map_or(0, |start| prior_now_ns.saturating_sub(start));
        self.carried_elapsed_ns = self.carried_elapsed_ns.saturating_add(segment);
        self.elapsed_ns = self.carried_elapsed_ns;
        self.start_ns = Some(new_start_ns);
    }

    /// Advances step count by `delta_steps` and validates step, time, heap, and
    /// stack bounds, returning `#timeout`, `#outOfMemory`, or `#stackOverflow` on breach.
    pub fn tick(
        &mut self,
        delta_steps: u64,
        now_monotonic_ns: Option<u64>,
        live_heap_bytes: u64,
        stack_depth: u32,
    ) -> Result<(), Word> {
        let next_steps = self.steps.checked_add(delta_steps);
        self.steps = next_steps.unwrap_or(u64::MAX);
        if let Some(max_steps) = self.limits.max_steps
            && next_steps.is_none_or(|n| n > max_steps)
        {
            return Err(Word::atom(builtin_atom::TIMEOUT));
        }
        if let Some(now) = now_monotonic_ns {
            let start = *self.start_ns.get_or_insert(now);
            self.elapsed_ns = self
                .carried_elapsed_ns
                .saturating_add(now.saturating_sub(start));
            if let Some(max_wall_ns) = self.limits.max_wall_ns
                && self.elapsed_ns > max_wall_ns
            {
                return Err(Word::atom(builtin_atom::TIMEOUT));
            }
        }
        if let Some(max_heap) = self.limits.max_heap_bytes
            && live_heap_bytes > max_heap as u64
        {
            return Err(Word::atom(builtin_atom::OUT_OF_MEMORY));
        }
        if let Some(max_stack) = self.limits.max_stack_depth
            && stack_depth > max_stack
        {
            return Err(Word::atom(builtin_atom::STACK_OVERFLOW));
        }
        Ok(())
    }
}
