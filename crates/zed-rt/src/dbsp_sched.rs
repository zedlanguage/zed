//! Glitch-free Naiad frontier [`WaveScheduler`], arrival-order [`MergeStream`],
//! and slowly changing [`LatestSignal`] (`design/03-05 §§5.1–5.2`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use crate::dbsp::DbspError;
use crate::dbsp_wave::{FrontierAntichain, PathGraph, PathSummary, WaveStamp};

/// Output ordering mode for a reactive sink or scheduler (`design/03-05 §5.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OrderMode {
    /// Canonical `<=lex` total order (`#keypath` default).
    Lex,
    /// Ordered within each outermost wave `epoch`, allowing independent waves to emit as ready.
    Wave,
    /// Immediate emission in arrival order (`order(#arrival)`).
    Arrival,
}

/// Glitch-free Naiad frontier scheduler coordinating pending outputs across an
/// operator DAG under [`OrderMode::Lex`], [`OrderMode::Wave`], or [`OrderMode::Arrival`].
pub struct WaveScheduler<T> {
    summaries: Vec<Vec<Vec<PathSummary>>>,
    node_frontiers: Vec<FrontierAntichain>,
    pending: Vec<Vec<(WaveStamp, u64, T)>>,
    order: OrderMode,
    next_arrival: u64,
}

impl<T> WaveScheduler<T> {
    /// Builds a scheduler from a validated [`PathGraph`] and output ordering mode.
    pub fn from_graph(graph: &PathGraph, order: OrderMode) -> Result<Self, DbspError> {
        let summaries = graph.compute_all_pairs()?;
        let n = graph.node_count();
        Ok(Self {
            summaries,
            node_frontiers: (0..n).map(|_| FrontierAntichain::new()).collect(),
            pending: (0..n).map(|_| Vec::new()).collect(),
            order,
            next_arrival: 0,
        })
    }

    /// Marks `(node, stamp)` as active in-flight work.
    pub fn mark_inflight(&mut self, node: usize, stamp: WaveStamp) -> Result<(), DbspError> {
        let frontier = self
            .node_frontiers
            .get_mut(node)
            .ok_or(DbspError::InvalidWaveOrder {
                reason: "scheduler node id out of bounds",
            })?;
        frontier.add_inflight(stamp)
    }

    /// Marks one in-flight occurrence of `(node, stamp)` as completed.
    pub fn mark_complete(&mut self, node: usize, stamp: &WaveStamp) -> Result<(), DbspError> {
        let frontier = self
            .node_frontiers
            .get_mut(node)
            .ok_or(DbspError::InvalidWaveOrder {
                reason: "scheduler node id out of bounds",
            })?;
        frontier.complete_inflight(stamp)
    }

    /// Buffers an output item produced at `(node, stamp)` awaiting frontier completion.
    pub fn buffer_output(
        &mut self,
        node: usize,
        stamp: WaveStamp,
        item: T,
    ) -> Result<(), DbspError> {
        let slot = self
            .pending
            .get_mut(node)
            .ok_or(DbspError::InvalidWaveOrder {
                reason: "scheduler node id out of bounds",
            })?;
        let seq = self.next_arrival;
        self.next_arrival =
            self.next_arrival
                .checked_add(1)
                .ok_or(DbspError::InvalidWaveOrder {
                    reason: "arrival sequence counter overflowed u64",
                })?;
        slot.push((stamp, seq, item));
        Ok(())
    }

    /// Returns `true` iff no active in-flight work anywhere in the DAG can still
    /// deliver a message to `sink` at a stamp blocking `target`:
    /// - `Lex`: blocks when `reached <=lex target`.
    /// - `Wave`: blocks when `reached <=p target` OR within the same outermost wave
    ///   (`reached.epoch == target.epoch && reached <=lex target`), allowing distinct
    ///   product-incomparable waves to interleave while preserving intra-wave order.
    /// - `Arrival`: never blocks.
    pub fn is_sink_stamp_ready(&self, sink: usize, target: &WaveStamp) -> Result<bool, DbspError> {
        if sink >= self.summaries.len() {
            return Err(DbspError::InvalidWaveOrder {
                reason: "scheduler sink node id out of bounds",
            });
        }
        if self.order == OrderMode::Arrival {
            return Ok(true);
        }
        let check_lex = self.order == OrderMode::Lex;
        for (u, frontier) in self.node_frontiers.iter().enumerate() {
            let paths = &self.summaries[u][sink];
            if paths.is_empty() {
                continue;
            }
            if !check_lex && blocks_same_wave(frontier, paths, target)? {
                return Ok(false);
            }
            for active_stamp in frontier.frontier() {
                for p in paths {
                    let reached = p.apply(active_stamp)?;
                    let blocks = if check_lex {
                        reached.cmp_lex(target) != Ordering::Greater
                    } else {
                        reached.le_product(target)
                    };
                    if blocks {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    /// Drains all frontier-ready buffered items at `sink` in the configured [`OrderMode`].
    pub fn drain_ready(&mut self, sink: usize) -> Result<Vec<(WaveStamp, T)>, DbspError> {
        if sink >= self.pending.len() {
            return Err(DbspError::InvalidWaveOrder {
                reason: "scheduler sink node id out of bounds",
            });
        }
        if self.order == OrderMode::Arrival {
            let drained = std::mem::take(&mut self.pending[sink]);
            return Ok(drained.into_iter().map(|(s, _, v)| (s, v)).collect());
        }
        let mut ready_flags = Vec::with_capacity(self.pending[sink].len());
        for (stamp, _, _) in &self.pending[sink] {
            ready_flags.push(self.is_sink_stamp_ready(sink, stamp)?);
        }
        let items = std::mem::take(&mut self.pending[sink]);
        let mut ready = Vec::new();
        let mut held = Vec::new();
        for (item, is_ready) in items.into_iter().zip(ready_flags) {
            if is_ready {
                ready.push(item);
            } else {
                held.push(item);
            }
        }
        self.pending[sink] = held;
        ready.sort_by(|a, b| a.0.cmp_lex(&b.0).then_with(|| a.1.cmp(&b.1)));
        Ok(ready.into_iter().map(|(s, _, v)| (s, v)).collect())
    }
}

fn blocks_same_wave(
    frontier: &FrontierAntichain,
    paths: &[PathSummary],
    target: &WaveStamp,
) -> Result<bool, DbspError> {
    for p in paths {
        let Some(need_epoch) = target.epoch.checked_sub(p.epoch_delta) else {
            continue;
        };
        let Some(min_s) = frontier.min_active_in_epoch(need_epoch) else {
            continue;
        };
        let reached = p.apply(min_s)?;
        if reached.epoch == target.epoch && reached.cmp_lex(target) != Ordering::Greater {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Source provenance tag for `.merge` arrival-order streams (`design/03-05 §5.2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MergeTag<A, B> {
    /// Entry arrived on the left input stream.
    Left(A),
    /// Entry arrived on the right input stream.
    Right(B),
}

/// Arrival-tagged event emitted by [`MergeStream`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaggedEvent<A, B> {
    /// Monotonic arrival sequence number recorded for deterministic replay.
    pub arrival_seq: u64,
    /// Hierarchical wave stamp carried by the event.
    pub stamp: WaveStamp,
    /// Tagged stream payload.
    pub payload: MergeTag<A, B>,
}

/// Arrival-order binary stream merger (`s1.merge(s2)`, `design/03-05 §5.2`).
#[derive(Clone, Debug, Default)]
pub struct MergeStream<A, B> {
    next_seq: u64,
    events: Vec<TaggedEvent<A, B>>,
}

impl<A, B> MergeStream<A, B> {
    /// Creates an empty arrival-order stream merger.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            next_seq: 0,
            events: Vec::new(),
        }
    }

    /// Records a left-stream arrival and returns its assigned `arrival_seq`.
    pub fn push_left(&mut self, stamp: WaveStamp, value: A) -> Result<u64, DbspError> {
        self.push_tagged(stamp, MergeTag::Left(value))
    }

    /// Records a right-stream arrival and returns its assigned `arrival_seq`.
    pub fn push_right(&mut self, stamp: WaveStamp, value: B) -> Result<u64, DbspError> {
        self.push_tagged(stamp, MergeTag::Right(value))
    }

    /// Drains recorded tagged events in exact arrival order.
    #[must_use]
    pub fn drain_events(&mut self) -> Vec<TaggedEvent<A, B>> {
        std::mem::take(&mut self.events)
    }

    fn push_tagged(&mut self, stamp: WaveStamp, payload: MergeTag<A, B>) -> Result<u64, DbspError> {
        let seq = self.next_seq;
        self.next_seq = self
            .next_seq
            .checked_add(1)
            .ok_or(DbspError::InvalidWaveOrder {
                reason: "merge arrival sequence overflowed u64",
            })?;
        self.events.push(TaggedEvent {
            arrival_seq: seq,
            stamp,
            payload,
        });
        Ok(seq)
    }
}

/// Slowly changing state signal (`s.latest`, `design/03-05 §5.2`) retaining the
/// latest committed value plus the immediate prior wave slot so wave-pinned reads
/// (`get_for_wave`) can observe the snapshot strictly preceding wave `t` without
/// accumulating unbounded history.
#[derive(Clone, Debug, Default)]
pub struct LatestSignal<T> {
    current: Option<(WaveStamp, T)>,
    previous: Option<(WaveStamp, T)>,
    evicted: bool,
}

impl<T> LatestSignal<T> {
    /// Creates an uninitialized `.latest` signal.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            current: None,
            previous: None,
            evicted: false,
        }
    }

    /// Commits a new value at `stamp`, rejecting out-of-order regressions under `<=lex`.
    ///
    /// Equal-stamp updates overwrite the current wave slot in place without shifting
    /// `previous`; strictly greater stamps advance `current` and retain the immediate
    /// prior wave slot for wave-pinned lookups via [`Self::get_for_wave`].
    pub fn commit(&mut self, stamp: WaveStamp, value: T) -> Result<(), DbspError> {
        if let Some((cur_stamp, _)) = &self.current {
            match stamp.cmp_lex(cur_stamp) {
                Ordering::Less => {
                    return Err(DbspError::InvalidWaveOrder {
                        reason: "latest signal stamp regressed under canonical lexicographic order",
                    });
                }
                Ordering::Equal => {
                    self.current = Some((stamp, value));
                    return Ok(());
                }
                Ordering::Greater => {
                    if self.previous.is_some() {
                        self.evicted = true;
                    }
                    self.previous = self.current.replace((stamp, value));
                    return Ok(());
                }
            }
        }
        self.current = Some((stamp, value));
        Ok(())
    }

    /// Borrows the most recent committed `(WaveStamp, value)` pair if initialized.
    #[inline]
    #[must_use]
    pub fn get(&self) -> Option<(&WaveStamp, &T)> {
        self.current.as_ref().map(|(s, v)| (s, v))
    }

    /// Borrows the newest committed snapshot whose stamp is strictly less than `wave`
    /// under `<=lex` (`s <lex wave`), pinning reads of wave `t` to the committed state
    /// strictly before `t` even after wave `t` has committed.
    ///
    /// Returns `Ok(None)` when no earlier snapshot existed yet, or
    /// `Err(DbspError::InvalidWaveOrder { .. })` when an earlier snapshot strictly
    /// preceding `wave` was already evicted from the two-slot window.
    pub fn get_for_wave(&self, wave: &WaveStamp) -> Result<Option<(&WaveStamp, &T)>, DbspError> {
        if let Some((s, v)) = &self.current
            && s.cmp_lex(wave) == Ordering::Less
        {
            return Ok(Some((s, v)));
        }
        if let Some((s, v)) = &self.previous
            && s.cmp_lex(wave) == Ordering::Less
        {
            return Ok(Some((s, v)));
        }
        if self.evicted {
            return Err(DbspError::InvalidWaveOrder {
                reason: "latest signal snapshot strictly before requested wave was evicted",
            });
        }
        Ok(None)
    }
}
