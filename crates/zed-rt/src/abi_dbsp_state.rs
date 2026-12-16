//! Safe bounded sliding window, scoped wave state, `Delta(C) > 0` graph
//! validator, and incremental `O(|Delta| log |E|)` nested-fixpoint reachability
//! runner backing [`crate::abi_dbsp`] (`R5-02a`, `R5-03/ddg-rt-wave`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::dbsp::{
    ClosedWindow, DbspError, FixConfig, FixTerminationWitness, MutableReach, ScopedEdgeSummary,
    ScopedPathGraph, WaveStamp,
};
use crate::zset::{ZArrangement, ZBatch, ZEntry, ZSetError};

/// Maximum ratio `width / slide` permitted for bounded sliding windows so each
/// incoming event fans out to a statically bounded number of active windows.
pub const MAX_SLIDING_WINDOW_OVERLAP: i64 = 1_024;

/// Bounded event-time sliding window (`width > 0`, `slide > 0`) retaining strictly
/// active windows `[start, start + width)` (`start % slide == 0`) and closing
/// completed windows immediately when `watermark >= start + width`.
pub struct SlidingWindowState {
    width: i64,
    slide: i64,
    watermark: Option<i64>,
    open: BTreeMap<i64, ZArrangement<i64, i64>>,
}

impl SlidingWindowState {
    /// Creates a bounded sliding window (`width > 0`, `slide > 0`, bounded overlap).
    pub fn new(width: i64, slide: i64) -> Result<Self, DbspError> {
        if width <= 0 || slide <= 0 {
            return Err(DbspError::InvalidWindowConfig {
                reason: "sliding window requires width > 0 and slide > 0",
            });
        }
        let overlap = width.saturating_sub(1) / slide + 1;
        if overlap > MAX_SLIDING_WINDOW_OVERLAP {
            return Err(DbspError::InvalidWindowConfig {
                reason: "sliding window overlap ratio exceeds bounded maximum",
            });
        }
        Ok(Self {
            width,
            slide,
            watermark: None,
            open: BTreeMap::new(),
        })
    }

    /// Returns the number of currently open sliding windows.
    #[inline]
    #[must_use]
    pub fn active_windows(&self) -> usize {
        self.open.len()
    }

    /// Pushes one weighted event `(event_time, key, val, weight)` into every active
    /// sliding window covering `event_time`, advancing the watermark and closing
    /// every window whose `start + width <= watermark`.
    pub fn push(
        &mut self,
        event_time: i64,
        key: i64,
        val: i64,
        weight: i64,
    ) -> Result<Vec<ClosedWindow<i64, i64>>, DbspError> {
        let (first_start, last_start) = self.window_range_for(event_time)?;
        let last_end = last_start
            .checked_add(self.width)
            .ok_or(DbspError::WindowTimeOverflow)?;
        if let Some(wm) = self.watermark
            && last_end <= wm
        {
            return Err(DbspError::LateRejected {
                event_time,
                window_start: last_start,
                watermark: wm,
            });
        }
        let next_wm = self.watermark.map_or(event_time, |w| w.max(event_time));
        if weight != 0 {
            let delta = ZBatch::singleton(key, val, weight);
            let mut staged = Vec::new();
            let mut cur = first_start;
            while cur <= last_start {
                let end = cur
                    .checked_add(self.width)
                    .ok_or(DbspError::WindowTimeOverflow)?;
                if self.watermark.is_none_or(|wm| end > wm) {
                    staged.push((cur, stage_window_entry(&self.open, cur, &delta)?));
                }
                match cur.checked_add(self.slide) {
                    Some(n) => cur = n,
                    None => break,
                }
            }
            commit_staged_windows(&mut self.open, staged);
        }
        self.watermark = Some(next_wm);
        Ok(self.drain_closed_up_to(next_wm))
    }

    /// Explicitly advances the external watermark, immediately closing and emitting
    /// all open windows with `end <= watermark`.
    pub fn advance_watermark(&mut self, watermark: i64) -> Vec<ClosedWindow<i64, i64>> {
        if self.watermark.is_some_and(|cur| watermark <= cur) {
            return Vec::new();
        }
        self.watermark = Some(watermark);
        self.drain_closed_up_to(watermark)
    }

    /// Drains all remaining open windows in ascending `start` order at EOF.
    pub fn finish(&mut self) -> Vec<ClosedWindow<i64, i64>> {
        std::mem::take(&mut self.open)
            .into_iter()
            .map(|(start, arr)| ClosedWindow {
                start,
                end: start.saturating_add(self.width),
                entries: arr.to_batch(),
            })
            .collect()
    }

    fn window_range_for(&self, event_time: i64) -> Result<(i64, i64), DbspError> {
        let last_start = event_time
            .div_euclid(self.slide)
            .checked_mul(self.slide)
            .ok_or(DbspError::WindowTimeOverflow)?;
        let span = self
            .width
            .checked_sub(1)
            .ok_or(DbspError::WindowTimeOverflow)?;
        let first_lo = event_time
            .checked_sub(span)
            .ok_or(DbspError::WindowTimeOverflow)?;
        let mut first_start = first_lo
            .div_euclid(self.slide)
            .checked_mul(self.slide)
            .ok_or(DbspError::WindowTimeOverflow)?;
        if first_start
            .checked_add(self.width)
            .ok_or(DbspError::WindowTimeOverflow)?
            <= event_time
        {
            first_start = first_start
                .checked_add(self.slide)
                .ok_or(DbspError::WindowTimeOverflow)?;
        }
        Ok((first_start, last_start))
    }

    fn drain_closed_up_to(&mut self, wm: i64) -> Vec<ClosedWindow<i64, i64>> {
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

fn stage_window_entry(
    open: &BTreeMap<i64, ZArrangement<i64, i64>>,
    start: i64,
    delta: &ZBatch<i64, i64>,
) -> Result<ZArrangement<i64, i64>, ZSetError> {
    let mut arr = match open.get(&start) {
        Some(existing) => existing.share()?,
        None => ZArrangement::new(),
    };
    arr.integrate(delta)?;
    Ok(arr)
}

fn commit_staged_windows(
    open: &mut BTreeMap<i64, ZArrangement<i64, i64>>,
    staged: Vec<(i64, ZArrangement<i64, i64>)>,
) {
    for (start, arr) in staged {
        if arr.is_empty() {
            let _ = open.remove(&start);
        } else {
            let _ = open.insert(start, arr);
        }
    }
}

/// Scoped hierarchical wave stamp handle state tracking `EnterScope` / `LeaveScope`
/// and monotonic epoch advancement.
#[derive(Clone, Debug)]
pub struct WaveScopeState {
    /// Current hierarchical wave stamp `(epoch, c_1, ..., c_k)`.
    pub stamp: WaveStamp,
}

impl WaveScopeState {
    /// Creates a root-level wave stamp at `epoch`.
    #[inline]
    #[must_use]
    pub const fn new(epoch: u64) -> Self {
        Self {
            stamp: WaveStamp::root(epoch),
        }
    }

    /// Pushes a nested scope coordinate (`depth -> depth + 1`).
    pub fn enter_scope(&mut self, inner: u64) {
        self.stamp = self.stamp.enter_scope(inner);
    }

    /// Pops the innermost nested scope (`depth -> depth - 1`), failing closed at root.
    pub fn leave_scope(&mut self) -> Result<(), DbspError> {
        let next = self
            .stamp
            .leave_scope()
            .ok_or(DbspError::InvalidWaveOrder {
                reason: "cannot LeaveScope from root wave depth 0",
            })?;
        self.stamp = next;
        Ok(())
    }

    /// Advances the innermost active wave coordinate by `delta` (checked).
    pub fn advance(&mut self, delta: u64) -> Result<(), DbspError> {
        self.stamp = self.stamp.advance_inner(delta)?;
        Ok(())
    }
}

/// Validates a scoped streaming operator graph encoded as parallel edge arrays
/// against strict `EnterScope`/`LeaveScope` depth alignment and `Delta(C) > 0`
/// directed cycle positivity via [`ScopedPathGraph::validate_cycles`].
pub fn validate_scoped_graph_edges(
    node_depths: &[usize],
    edges_from: &[usize],
    edges_to: &[usize],
    edge_kinds: &[u8],
    edge_levels: &[usize],
    edge_deltas: &[u64],
) -> Result<(), DbspError> {
    let m = edges_from.len();
    if edges_to.len() != m
        || edge_kinds.len() != m
        || edge_levels.len() != m
        || edge_deltas.len() != m
    {
        return Err(DbspError::InvalidWaveOrder {
            reason: "mismatched scoped graph edge array lengths",
        });
    }
    let mut graph = ScopedPathGraph::new(node_depths.to_vec());
    for i in 0..m {
        let edge = match edge_kinds[i] {
            0 => ScopedEdgeSummary::Zero,
            1 => ScopedEdgeSummary::Advance {
                scope_level: edge_levels[i],
                delta: edge_deltas[i],
            },
            2 => ScopedEdgeSummary::EnterScope,
            3 => ScopedEdgeSummary::LeaveScope,
            _ => {
                return Err(DbspError::InvalidWaveOrder {
                    reason: "unknown ScopedEdgeSummary kind tag",
                });
            }
        };
        graph.add_edge(edges_from[i], edges_to[i], edge)?;
    }
    graph.validate_cycles()
}

/// Monotone 1-hop reachability propagation `delta ⋈ edges` in `O(|delta| log |edges| + |out|)`.
pub fn propagate_edges_indexed(
    edges: &ZArrangement<i64, i64>,
    delta: &ZBatch<i64, i64>,
) -> Result<ZBatch<i64, i64>, DbspError> {
    if delta.is_empty() || edges.is_empty() {
        return Ok(ZBatch::empty());
    }
    let joined = edges.stream_join(delta)?;
    let mut out = Vec::with_capacity(joined.len());
    for e in joined.entries() {
        let (_src_val, dst) = e.val;
        out.push(ZEntry::new(dst, 0, e.weight));
    }
    Ok(ZBatch::from_unsorted(out)?)
}

/// Stateful incremental 2D DBSP reachability fixpoint runner over a **mutable**
/// indexed edge arrangement (`ZedPL/zedc#8`): every outer wave may carry signed
/// seed deltas and signed edge deltas simultaneously (either may be empty).
pub struct NestedReachHandle {
    reach: MutableReach<i64, i64>,
}

impl NestedReachHandle {
    /// Creates a new incremental reachability runner with explicit `@fuel(max_steps)` witness.
    pub fn new(edges: &ZBatch<i64, i64>, max_steps: usize) -> Result<Self, DbspError> {
        let cfg = FixConfig::with_witness(
            max_steps,
            FixTerminationWitness::ExplicitFuel { fuel: max_steps },
        )?;
        Ok(Self {
            reach: MutableReach::new(edges, cfg)?,
        })
    }

    /// Steps one outer wave at `epoch` with seed delta `seed_delta` and unchanged edges.
    pub fn step(
        &mut self,
        epoch: u64,
        seed_delta: &ZBatch<i64, i64>,
    ) -> Result<(ZBatch<i64, i64>, usize), DbspError> {
        self.step_with_edges(epoch, seed_delta, &ZBatch::empty())
    }

    /// Steps one outer wave at `epoch` applying `seed_delta` and `edge_delta` together via
    /// exact 2D bilinear differentiation, emitting only the consolidated reachable-set delta.
    ///
    /// Edges and traces roll back atomically on fuel exhaustion, overflow, or stamp errors.
    pub fn step_with_edges(
        &mut self,
        epoch: u64,
        seed_delta: &ZBatch<i64, i64>,
        edge_delta: &ZBatch<i64, i64>,
    ) -> Result<(ZBatch<i64, i64>, usize), DbspError> {
        let outcome = self
            .reach
            .step(WaveStamp::root(epoch), seed_delta, edge_delta)?;
        Ok((outcome.delta_out, outcome.iterations))
    }

    /// Returns the converged distinct set snapshot after the latest wave.
    #[must_use]
    pub fn distinct_snapshot(&self) -> ZBatch<i64, i64> {
        self.reach.distinct_snapshot()
    }

    /// Returns the committed edge relation `E_t` as a canonical batch.
    #[must_use]
    pub fn edges_snapshot(&self) -> ZBatch<i64, i64> {
        self.reach.edges().to_batch()
    }
}
