//! Event-time watermarks, tumbling windows with explicit [`LatePolicy`],
//! first-arrival deduplication windows, and wave-local keyed coalescers
//! (`design/03-05 §§5.2–5.3`).
//!
//! Windows close and emit **immediately** as soon as `watermark >= window_end`
//! (mid-stream frontier completion, never held until EOF), releasing closed
//! window state immediately so memory stays strictly `O(active_windows)`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::dbsp::DbspError;
use crate::zset::{ZArrangement, ZBatch, ZEntry};

/// Explicit handling policy for events arriving after their tumbling window has
/// already closed (`design/03-05 §5.2`).
///
/// Late arrivals are **never** silently dropped unless [`LatePolicy::Drop`] is
/// explicitly selected by the caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LatePolicy {
    /// Explicitly discard late events (`late: #drop`) and count them in `dropped_late`.
    Drop,
    /// Emit a late-correction delta `(window_start, delta)` in `retractions`.
    Retract,
    /// Route late events to an explicit side-output vector `(window_start, key, val)`.
    SideOutput,
    /// Fail closed with [`DbspError::LateRejected`] leaving window state unmodified.
    Reject,
}

/// Completed tumbling window `[start, end)` emitted once `watermark >= end` or at EOF.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosedWindow<K, V> {
    /// Inclusive window start (`event_time.div_euclid(width) * width`).
    pub start: i64,
    /// Exclusive window upper bound (`start + width`).
    pub end: i64,
    /// Canonical Z-set batch of all entries accumulated in this window.
    pub entries: ZBatch<K, V>,
}

/// Result produced by pushing an event into a tumbling or deduplicating window.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WindowEventOutcome<K, V> {
    /// Windows closed and emitted immediately by watermark advancement (ascending `start`).
    pub closed: Vec<ClosedWindow<K, V>>,
    /// Late events routed here under [`LatePolicy::SideOutput`].
    pub side_output: Vec<(i64, K, V)>,
    /// Late correction deltas routed here under [`LatePolicy::Retract`].
    pub retractions: Vec<(i64, ZBatch<K, V>)>,
    /// Number of late events discarded under [`LatePolicy::Drop`].
    pub dropped_late: usize,
}

impl<K, V> Default for WindowEventOutcome<K, V> {
    #[inline]
    fn default() -> Self {
        Self {
            closed: Vec::new(),
            side_output: Vec::new(),
            retractions: Vec::new(),
            dropped_late: 0,
        }
    }
}

/// Checked tumbling window `[start, start + width)` bounds for `event_time`.
fn compute_window_bounds(event_time: i64, width: i64) -> Result<(i64, i64), DbspError> {
    let bucket = event_time.div_euclid(width);
    let start = bucket
        .checked_mul(width)
        .ok_or(DbspError::WindowTimeOverflow)?;
    let end = start
        .checked_add(width)
        .ok_or(DbspError::WindowTimeOverflow)?;
    Ok((start, end))
}

fn validate_window_config(width: i64, allowed_lateness: i64) -> Result<(), DbspError> {
    if width <= 0 {
        return Err(DbspError::InvalidWindowConfig {
            reason: "tumbling window width must be strictly positive",
        });
    }
    if allowed_lateness < 0 {
        return Err(DbspError::InvalidWindowConfig {
            reason: "tumbling window allowed_lateness must be non-negative",
        });
    }
    Ok(())
}

fn handle_late_event<K, V>(
    policy: LatePolicy,
    event_time: i64,
    window_start: i64,
    watermark: i64,
    key: K,
    val: V,
    weight: i64,
) -> Result<WindowEventOutcome<K, V>, DbspError> {
    let mut outcome = WindowEventOutcome::default();
    match policy {
        LatePolicy::Drop => outcome.dropped_late = 1,
        LatePolicy::SideOutput => outcome.side_output.push((window_start, key, val)),
        LatePolicy::Retract => {
            if weight != 0 {
                outcome
                    .retractions
                    .push((window_start, ZBatch::singleton(key, val, weight)));
            }
        }
        LatePolicy::Reject => {
            return Err(DbspError::LateRejected {
                event_time,
                window_start,
                watermark,
            });
        }
    }
    Ok(outcome)
}

/// Event-time tumbling window with watermark closure and explicit [`LatePolicy`]
/// (`design/03-05 §5.2`).
///
/// Watermark advances monotonically as `max_event_time_seen.saturating_sub(allowed_lateness)`.
/// Open windows close immediately when `watermark >= window_end` and are removed
/// from `open` so retained state stays `O(active_windows)`.
pub struct TumblingWindow<K, V> {
    width: i64,
    allowed_lateness: i64,
    late_policy: LatePolicy,
    max_event_time: Option<i64>,
    watermark: Option<i64>,
    open: BTreeMap<i64, ZArrangement<K, V>>,
}

impl<K, V> TumblingWindow<K, V> {
    /// Constructs a tumbling window (`width > 0`, `allowed_lateness >= 0`).
    pub fn new(
        width: i64,
        allowed_lateness: i64,
        late_policy: LatePolicy,
    ) -> Result<Self, DbspError> {
        validate_window_config(width, allowed_lateness)?;
        Ok(Self {
            width,
            allowed_lateness,
            late_policy,
            max_event_time: None,
            watermark: None,
            open: BTreeMap::new(),
        })
    }

    /// Returns the configured window width.
    #[inline]
    #[must_use]
    pub const fn width(&self) -> i64 {
        self.width
    }

    /// Returns the configured allowed lateness bound.
    #[inline]
    #[must_use]
    pub const fn allowed_lateness(&self) -> i64 {
        self.allowed_lateness
    }

    /// Returns the configured late-event policy.
    #[inline]
    #[must_use]
    pub const fn late_policy(&self) -> LatePolicy {
        self.late_policy
    }

    /// Returns the current watermark (`None` while stream is empty).
    #[inline]
    #[must_use]
    pub const fn watermark(&self) -> Option<i64> {
        self.watermark
    }

    /// Returns the largest event time observed so far (`None` while stream is empty).
    #[inline]
    #[must_use]
    pub const fn max_event_time(&self) -> Option<i64> {
        self.max_event_time
    }

    /// Returns the number of currently open (unclosed) non-empty windows.
    #[inline]
    #[must_use]
    pub fn active_windows(&self) -> usize {
        self.open.len()
    }
}

impl<K: Clone + Ord, V: Clone + Ord> TumblingWindow<K, V> {
    /// Pushes one weighted event `(event_time, key, val, weight)` into its tumbling
    /// window, advancing the watermark and immediately closing every window with
    /// `end <= watermark` (strong exception safety on overflow or [`LatePolicy::Reject`]).
    pub fn push(
        &mut self,
        event_time: i64,
        key: K,
        val: V,
        weight: i64,
    ) -> Result<WindowEventOutcome<K, V>, DbspError> {
        let (w_start, w_end) = compute_window_bounds(event_time, self.width)?;
        if let Some(wm) = self.watermark
            && w_end <= wm
        {
            return handle_late_event(self.late_policy, event_time, w_start, wm, key, val, weight);
        }
        let next_max = self
            .max_event_time
            .map_or(event_time, |prev| prev.max(event_time));
        let cand_wm = next_max.saturating_sub(self.allowed_lateness);
        let next_wm = self.watermark.map_or(cand_wm, |prev| prev.max(cand_wm));
        if weight != 0 {
            let delta = ZBatch::singleton(key, val, weight);
            if let Some(arr) = self.open.get_mut(&w_start) {
                arr.integrate(&delta)?;
                if arr.is_empty() {
                    let _ = self.open.remove(&w_start);
                }
            } else {
                let mut arr = ZArrangement::new();
                arr.integrate(&delta)?;
                let _ = self.open.insert(w_start, arr);
            }
        }
        self.max_event_time = Some(next_max);
        self.watermark = Some(next_wm);
        let closed = self.drain_closed_up_to(next_wm);
        Ok(WindowEventOutcome {
            closed,
            ..WindowEventOutcome::default()
        })
    }

    /// Explicitly advances the external watermark, immediately closing and emitting
    /// all open windows with `end <= watermark`.
    pub fn advance_watermark(&mut self, watermark: i64) -> Vec<ClosedWindow<K, V>> {
        if self.watermark.is_some_and(|cur| watermark <= cur) {
            return Vec::new();
        }
        self.watermark = Some(watermark);
        self.drain_closed_up_to(watermark)
    }

    /// Closes and drains all remaining open windows in ascending `start` order at EOF.
    pub fn finish(&mut self) -> Vec<ClosedWindow<K, V>> {
        let remaining = std::mem::take(&mut self.open);
        remaining
            .into_iter()
            .map(|(start, arr)| ClosedWindow {
                start,
                end: start.saturating_add(self.width),
                entries: arr.to_batch(),
            })
            .collect()
    }

    fn drain_closed_up_to(&mut self, wm: i64) -> Vec<ClosedWindow<K, V>> {
        let mut closed = Vec::new();
        while let Some((&start, _)) = self.open.first_key_value() {
            let end = start.saturating_add(self.width);
            if end > wm {
                break;
            }
            if let Some(arr) = self.open.remove(&start) {
                closed.push(ClosedWindow {
                    start,
                    end,
                    entries: arr.to_batch(),
                });
            }
        }
        closed
    }
}

/// First-arrival deduplicating event-time tumbling window keeping strictly the
/// first arrival per `(window, key)` and emitting windows in canonical start order
/// as soon as `watermark >= end` (powering late-arrival dedup streams).
pub struct FirstArrivalDedupWindow<K, V> {
    width: i64,
    allowed_lateness: i64,
    late_policy: LatePolicy,
    max_event_time: Option<i64>,
    watermark: Option<i64>,
    open: BTreeMap<i64, BTreeMap<K, V>>,
}

impl<K, V> FirstArrivalDedupWindow<K, V> {
    /// Constructs a first-arrival deduplicating tumbling window.
    pub fn new(
        width: i64,
        allowed_lateness: i64,
        late_policy: LatePolicy,
    ) -> Result<Self, DbspError> {
        validate_window_config(width, allowed_lateness)?;
        Ok(Self {
            width,
            allowed_lateness,
            late_policy,
            max_event_time: None,
            watermark: None,
            open: BTreeMap::new(),
        })
    }

    /// Returns the number of currently open windows.
    #[inline]
    #[must_use]
    pub fn active_windows(&self) -> usize {
        self.open.len()
    }

    /// Returns the current watermark (`None` while stream is empty).
    #[inline]
    #[must_use]
    pub const fn watermark(&self) -> Option<i64> {
        self.watermark
    }
}

impl<K: Clone + Ord, V: Clone + Ord> FirstArrivalDedupWindow<K, V> {
    /// Pushes `(event_time, key, val)`, keeping the first arrival for `key` within
    /// its tumbling window and closing every window whose `end <= watermark`.
    pub fn push(
        &mut self,
        event_time: i64,
        key: K,
        val: V,
    ) -> Result<WindowEventOutcome<K, V>, DbspError> {
        let (w_start, w_end) = compute_window_bounds(event_time, self.width)?;
        if let Some(wm) = self.watermark
            && w_end <= wm
        {
            return handle_late_event(self.late_policy, event_time, w_start, wm, key, val, 1);
        }
        let next_max = self
            .max_event_time
            .map_or(event_time, |prev| prev.max(event_time));
        let cand_wm = next_max.saturating_sub(self.allowed_lateness);
        let next_wm = self.watermark.map_or(cand_wm, |prev| prev.max(cand_wm));
        let bucket = self.open.entry(w_start).or_default();
        let _ = bucket.entry(key).or_insert(val);
        self.max_event_time = Some(next_max);
        self.watermark = Some(next_wm);
        let closed = self.drain_closed_up_to(next_wm);
        Ok(WindowEventOutcome {
            closed,
            ..WindowEventOutcome::default()
        })
    }

    /// Explicitly advances the external watermark, immediately closing and emitting
    /// all open windows with `end <= watermark`.
    pub fn advance_watermark(&mut self, watermark: i64) -> Vec<ClosedWindow<K, V>> {
        if self.watermark.is_some_and(|cur| watermark <= cur) {
            return Vec::new();
        }
        self.watermark = Some(watermark);
        self.drain_closed_up_to(watermark)
    }

    /// Closes and drains all remaining open windows in ascending `start` order at EOF.
    pub fn finish(&mut self) -> Vec<ClosedWindow<K, V>> {
        let remaining = std::mem::take(&mut self.open);
        remaining
            .into_iter()
            .map(|(start, map)| close_dedup_bucket(start, start.saturating_add(self.width), map))
            .collect()
    }

    fn drain_closed_up_to(&mut self, wm: i64) -> Vec<ClosedWindow<K, V>> {
        let mut closed = Vec::new();
        while let Some((&start, _)) = self.open.first_key_value() {
            let end = start.saturating_add(self.width);
            if end > wm {
                break;
            }
            if let Some(map) = self.open.remove(&start) {
                closed.push(close_dedup_bucket(start, end, map));
            }
        }
        closed
    }
}

fn close_dedup_bucket<K, V>(start: i64, end: i64, map: BTreeMap<K, V>) -> ClosedWindow<K, V> {
    let entries = map
        .into_iter()
        .map(|(key, val)| ZEntry::new(key, val, 1))
        .collect();
    ClosedWindow {
        start,
        end,
        entries: ZBatch::from_canonical_vec(entries),
    }
}

/// Wave-local keyed coalescer merging multiple pushes per key within a single
/// tick/generation via an associative reducer before downstream clamping or commit.
#[derive(Clone, Debug, Default)]
pub struct KeyedCoalescer<K, V> {
    entries: BTreeMap<K, V>,
}

impl<K, V> KeyedCoalescer<K, V> {
    /// Creates an empty keyed coalescer.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            entries: BTreeMap::new(),
        }
    }

    /// Returns the number of distinct coalesced keys in the current wave.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` iff no keys have been pushed into the current wave.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

impl<K: Ord, V> KeyedCoalescer<K, V> {
    /// Pushes `(key, val)`, combining with an existing value for `key` via `combine`
    /// with strong exception safety if `combine` fails.
    pub fn push_with(
        &mut self,
        key: K,
        val: V,
        mut combine: impl FnMut(&V, &V) -> Result<V, DbspError>,
    ) -> Result<(), DbspError> {
        if let Some(existing) = self.entries.get_mut(&key) {
            let merged = combine(existing, &val)?;
            *existing = merged;
        } else {
            let _ = self.entries.insert(key, val);
        }
        Ok(())
    }

    /// Drains all coalesced `(key, value)` pairs in canonical ascending key order.
    #[must_use]
    pub fn drain_sorted(&mut self) -> Vec<(K, V)> {
        std::mem::take(&mut self.entries).into_iter().collect()
    }
}
