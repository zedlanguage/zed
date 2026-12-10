//! Capability-gated hardware PMU instruction counter port (`R8-00/pmu-port`).
//!
//! Opens Linux `PERF_TYPE_HARDWARE / PERF_COUNT_HW_INSTRUCTIONS` counters via
//! safe `perf-event2` with `exclude_kernel = 1` and
//! `PERF_FORMAT_TOTAL_TIME_ENABLED | TOTAL_TIME_RUNNING`. Rejects any
//! multiplexed reading (`time_running == 0 || time_running != time_enabled`)
//! fail-closed with [`PmuError::Multiplexed`], and owns all counter file
//! descriptors inside [`PmuRegistry`] (attached to [`crate::RtContext`]) so
//! dropping the context guarantees zero FD leaks with zero hidden global state.

#![forbid(unsafe_code)]

use std::collections::VecDeque;
use std::fmt;

use thiserror::Error;

use crate::word::{Word, builtin_atom};

/// Maximum simultaneously open PMU counter descriptors per [`crate::RtContext`].
pub const MAX_OPEN_PMU_HANDLES: usize = 64;

/// Validated raw sample read from a Linux `perf_event_open` hardware counter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PmuReading {
    /// Retired user-space hardware instruction count.
    pub count: u64,
    /// Total time the event was enabled by the kernel (nanoseconds).
    pub time_enabled: u64,
    /// Total time the event was actually scheduled on hardware (nanoseconds).
    pub time_running: u64,
}

/// Typed error returned by capability-gated hardware PMU port operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum PmuError {
    /// PMU capability was not granted, platform is unsupported, or kernel denied open/control.
    #[error("hardware PMU counter unavailable or capability denied")]
    Unavailable,
    /// Hardware counter was kernel-multiplexed (`time_running == 0 || time_running != time_enabled`).
    #[error("hardware PMU counter was multiplexed (time_running != time_enabled)")]
    Multiplexed,
    /// Handle was invalid, closed, out-of-range, or belonged to a retired generation.
    #[error("invalid or closed PMU counter handle")]
    InvalidHandle,
}

impl PmuError {
    /// Maps a [`PmuError`] to its canonical built-in failure atom [`Word`].
    #[must_use]
    pub const fn to_atom(self) -> Word {
        let id = match self {
            Self::Unavailable | Self::InvalidHandle => builtin_atom::PMU_UNAVAILABLE,
            Self::Multiplexed => builtin_atom::PMU_MULTIPLEXED,
        };
        Word::atom(id)
    }
}

/// Maps a Linux `perf_event` read `ErrorKind` into a fail-closed [`PmuError`].
///
/// `perf-event2` signals kernel zero-scheduling (counter could not be scheduled
/// onto hardware) via [`std::io::ErrorKind::UnexpectedEof`], which maps to
/// [`PmuError::Multiplexed`]; all other I/O errors map to [`PmuError::Unavailable`].
#[must_use]
pub const fn map_linux_read_error(kind: std::io::ErrorKind) -> PmuError {
    match kind {
        std::io::ErrorKind::UnexpectedEof => PmuError::Multiplexed,
        _ => PmuError::Unavailable,
    }
}

/// Validates a raw hardware PMU sample against kernel timesharing/multiplexing.
///
/// Fails closed with [`PmuError::Multiplexed`] whenever `time_running == 0` or
/// `time_running != time_enabled`.
pub const fn validate_pmu_reading(reading: PmuReading) -> Result<PmuReading, PmuError> {
    if reading.time_running == 0 || reading.time_running != reading.time_enabled {
        return Err(PmuError::Multiplexed);
    }
    Ok(reading)
}

/// Deterministic scripted step for testing PMU open/start/stop_read/multiplexing
/// paths without kernel nondeterminism.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScriptedPmuStep {
    /// Return a raw `(count, time_enabled, time_running)` sample (still validated
    /// through [`validate_pmu_reading`]).
    Reading(PmuReading),
    /// Fail `start` with [`PmuError::Unavailable`].
    StartFailed,
    /// Fail `stop_read` with [`PmuError::Unavailable`].
    ReadFailed,
}

/// Scripted deterministic backend plan attached to [`PmuRegistry::set_scripted`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ScriptedPmuPlan {
    /// When `true`, every `open` call fails closed with [`PmuError::Unavailable`].
    pub deny_open: bool,
    /// FIFO queue of scripted step outcomes consumed by `start`/`stop_read`.
    pub steps: VecDeque<ScriptedPmuStep>,
}

impl ScriptedPmuPlan {
    /// Creates a scripted plan that denies every `open` call (`#pmuUnavailable`).
    #[must_use]
    pub fn deny_all_opens() -> Self {
        Self {
            deny_open: true,
            steps: VecDeque::new(),
        }
    }

    /// Creates a scripted plan replaying `steps` in order.
    #[must_use]
    pub fn with_steps(steps: impl IntoIterator<Item = ScriptedPmuStep>) -> Self {
        Self {
            deny_open: false,
            steps: steps.into_iter().collect(),
        }
    }
}

enum CounterKind {
    #[cfg(target_os = "linux")]
    Linux(perf_event::Counter),
    Scripted {
        started: bool,
    },
}

impl CounterKind {
    fn start(&mut self, scripted: &mut Option<ScriptedPmuPlan>) -> Result<(), PmuError> {
        match self {
            #[cfg(target_os = "linux")]
            Self::Linux(counter) => {
                map_linux_ctrl(counter.reset())?;
                map_linux_ctrl(counter.enable())
            }
            Self::Scripted { started } => {
                if let Some(plan) = scripted.as_mut()
                    && matches!(plan.steps.front(), Some(ScriptedPmuStep::StartFailed))
                {
                    let _ = plan.steps.pop_front();
                    return Err(PmuError::Unavailable);
                }
                *started = true;
                Ok(())
            }
        }
    }

    fn stop_read(
        &mut self,
        scripted: &mut Option<ScriptedPmuPlan>,
    ) -> Result<PmuReading, PmuError> {
        match self {
            #[cfg(target_os = "linux")]
            Self::Linux(counter) => {
                map_linux_ctrl(counter.disable())?;
                decode_linux_read(counter.read_count_and_time())
            }
            Self::Scripted { started } => {
                *started = false;
                let step = scripted
                    .as_mut()
                    .and_then(|plan| plan.steps.pop_front())
                    .ok_or(PmuError::Unavailable)?;
                match step {
                    ScriptedPmuStep::Reading(raw) => validate_pmu_reading(raw),
                    ScriptedPmuStep::StartFailed | ScriptedPmuStep::ReadFailed => {
                        Err(PmuError::Unavailable)
                    }
                }
            }
        }
    }

    fn disable_best_effort(&mut self) {
        match self {
            #[cfg(target_os = "linux")]
            Self::Linux(counter) => {
                let _ = counter.disable();
            }
            Self::Scripted { started } => {
                *started = false;
            }
        }
    }
}

#[cfg(target_os = "linux")]
fn map_linux_ctrl(res: std::io::Result<()>) -> Result<(), PmuError> {
    match res {
        Ok(()) => Ok(()),
        Err(_) => Err(PmuError::Unavailable),
    }
}

#[cfg(target_os = "linux")]
fn decode_linux_read(
    res: std::io::Result<perf_event::CountAndTime>,
) -> Result<PmuReading, PmuError> {
    match res {
        Ok(cat) => validate_pmu_reading(PmuReading {
            count: cat.count,
            time_enabled: cat.time_enabled,
            time_running: cat.time_running,
        }),
        Err(err) => Err(map_linux_read_error(err.kind())),
    }
}

struct PmuSlot {
    generation: u32,
    counter: Option<CounterKind>,
    last_reading: Option<PmuReading>,
}

/// Per-context generational slot registry managing hardware PMU handles with
/// zero global state, `O(1)` zero-alloc start/stop/close, and guaranteed FD cleanup.
#[derive(Default)]
pub struct PmuRegistry {
    slots: Vec<PmuSlot>,
    free_list: Vec<u32>,
    open_handles: usize,
    scripted: Option<ScriptedPmuPlan>,
}

impl fmt::Debug for PmuRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PmuRegistry")
            .field("slots", &self.slots.len())
            .field("open_handles", &self.open_handles)
            .field("scripted", &self.scripted.is_some())
            .finish()
    }
}

impl PmuRegistry {
    /// Creates an empty PMU handle registry backed by native Linux hardware PMU.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            free_list: Vec::new(),
            open_handles: 0,
            scripted: None,
        }
    }

    /// Configures a deterministic scripted backend plan (for tests and replay).
    pub fn set_scripted(&mut self, plan: ScriptedPmuPlan) {
        self.scripted = Some(plan);
    }

    /// Restores the native OS hardware PMU backend.
    pub fn use_native(&mut self) {
        self.scripted = None;
    }

    /// Returns the number of currently open counter handles in this registry.
    #[must_use]
    pub const fn open_count(&self) -> usize {
        self.open_handles
    }

    /// Returns the most recent validated [`PmuReading`] recorded for `handle`, if any.
    #[must_use]
    pub fn last_reading(&self, handle: i64) -> Option<PmuReading> {
        let (idx, req_gen) = unpack_handle(handle)?;
        let slot = self.slots.get(idx)?;
        if slot.generation == req_gen && slot.counter.is_some() {
            slot.last_reading
        } else {
            None
        }
    }

    /// Opens a new hardware instruction counter (`PERF_TYPE_HARDWARE` /
    /// `PERF_COUNT_HW_INSTRUCTIONS`, `exclude_kernel = 1`,
    /// `TOTAL_TIME_ENABLED | TOTAL_TIME_RUNNING`), returning its positive handle ID.
    pub fn open(&mut self) -> Result<i64, PmuError> {
        if self.open_handles >= MAX_OPEN_PMU_HANDLES {
            return Err(PmuError::Unavailable);
        }
        let counter = self.open_counter()?;
        let (idx, generation) = self.allocate_slot(counter);
        self.open_handles += 1;
        Ok(pack_handle(idx, generation))
    }

    /// Resets and enables the counter identified by `handle` (`O(1)`, zero heap alloc).
    pub fn start(&mut self, handle: i64) -> Result<(), PmuError> {
        let (idx, req_gen) = unpack_handle(handle).ok_or(PmuError::InvalidHandle)?;
        let Self {
            slots, scripted, ..
        } = self;
        let slot = slots.get_mut(idx).ok_or(PmuError::InvalidHandle)?;
        if slot.generation != req_gen {
            return Err(PmuError::InvalidHandle);
        }
        let counter = slot.counter.as_mut().ok_or(PmuError::InvalidHandle)?;
        counter.start(scripted)
    }

    /// Disables and reads `(count, time_enabled, time_running)` from `handle`,
    /// rejecting any multiplexed sample fail-closed (`O(1)`, zero heap alloc).
    pub fn stop_read(&mut self, handle: i64) -> Result<PmuReading, PmuError> {
        let (idx, req_gen) = unpack_handle(handle).ok_or(PmuError::InvalidHandle)?;
        let Self {
            slots, scripted, ..
        } = self;
        let slot = slots.get_mut(idx).ok_or(PmuError::InvalidHandle)?;
        if slot.generation != req_gen {
            return Err(PmuError::InvalidHandle);
        }
        let counter = slot.counter.as_mut().ok_or(PmuError::InvalidHandle)?;
        let reading = counter.stop_read(scripted)?;
        slot.last_reading = Some(reading);
        Ok(reading)
    }

    /// Closes `handle` idempotently, releasing its kernel FD immediately with zero leaks.
    ///
    /// Double-closing a previously opened handle (even after slot reuse by a newer
    /// generation) is a safe no-op returning `Ok(())`. Never-opened or negative
    /// handles fail closed with [`PmuError::InvalidHandle`].
    pub fn close(&mut self, handle: i64) -> Result<(), PmuError> {
        let (idx, req_gen) = unpack_handle(handle).ok_or(PmuError::InvalidHandle)?;
        let slot = self.slots.get_mut(idx).ok_or(PmuError::InvalidHandle)?;
        if req_gen > slot.generation {
            return Err(PmuError::InvalidHandle);
        }
        if req_gen < slot.generation {
            return Ok(());
        }
        if let Some(mut counter) = slot.counter.take() {
            counter.disable_best_effort();
            drop(counter);
            slot.last_reading = None;
            self.open_handles = self.open_handles.saturating_sub(1);
            if slot.generation < i32::MAX as u32 {
                slot.generation += 1;
                self.free_list.push(idx as u32);
            }
        }
        Ok(())
    }

    fn open_counter(&self) -> Result<CounterKind, PmuError> {
        if let Some(plan) = &self.scripted {
            if plan.deny_open {
                return Err(PmuError::Unavailable);
            }
            return Ok(CounterKind::Scripted { started: false });
        }
        open_native_linux_counter()
    }

    fn allocate_slot(&mut self, counter: CounterKind) -> (u32, u32) {
        if let Some(idx) = self.free_list.pop()
            && let Some(slot) = self.slots.get_mut(idx as usize)
        {
            slot.counter = Some(counter);
            slot.last_reading = None;
            return (idx, slot.generation);
        }
        let idx = self.slots.len() as u32;
        self.slots.push(PmuSlot {
            generation: 1,
            counter: Some(counter),
            last_reading: None,
        });
        (idx, 1)
    }
}

#[cfg(target_os = "linux")]
fn open_native_linux_counter() -> Result<CounterKind, PmuError> {
    let mut builder = perf_event::Builder::new(perf_event::events::Hardware::INSTRUCTIONS);
    builder
        .enabled(false)
        .exclude_kernel(true)
        .exclude_hv(true)
        .read_format(
            perf_event::ReadFormat::TOTAL_TIME_ENABLED | perf_event::ReadFormat::TOTAL_TIME_RUNNING,
        );
    builder
        .build()
        .map(CounterKind::Linux)
        .map_err(|_| PmuError::Unavailable)
}

#[cfg(not(target_os = "linux"))]
fn open_native_linux_counter() -> Result<CounterKind, PmuError> {
    Err(PmuError::Unavailable)
}

#[inline]
const fn pack_handle(idx: u32, generation: u32) -> i64 {
    ((generation as i64) << 32) | ((idx as i64) + 1)
}

#[inline]
const fn unpack_handle(handle: i64) -> Option<(usize, u32)> {
    if handle <= 0 {
        return None;
    }
    let raw = handle as u64;
    let generation = (raw >> 32) as u32;
    let slot_num = (raw & 0xFFFF_FFFF) as u32;
    if generation == 0 || slot_num == 0 {
        return None;
    }
    Some(((slot_num - 1) as usize, generation))
}

#[cfg(test)]
#[path = "../tests/cov_unit/pmu_port_unit.rs"]
mod unit_tests;
