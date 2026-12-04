//! Hierarchical [`WaveStamp`] coordinates, product (`<=p`) vs lexicographic
//! (`<=lex`) orders, Naiad compile-time path summaries, and live frontier
//! antichains (`design/03-05 §§5.1–5.2`).

#![forbid(unsafe_code)]

mod scoped;
mod scoped_cycles;

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::dbsp::DbspError;
pub use scoped::{ScopedEdgeSummary, ScopedPathGraph, ScopedPathSummary};

/// Hierarchical reactive wave stamp `(epoch, c_1, ..., c_k)` matching
/// `zed-zir`'s `KeyStep::Wave { epoch, coords }` (`design/03-05 §5.1`).
///
/// Implements [`Ord`] using the canonical lexicographic total order (`<=lex`)
/// and exposes [`Self::partial_cmp_product`] / [`Self::le_product`] for the
/// causal product partial order (`<=p`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WaveStamp {
    /// Outermost arrival epoch coordinate (`a >= 0`).
    pub epoch: u64,
    /// Nested inner scope or `fix` iteration coordinates (`c_1, ..., c_k`).
    pub coords: Vec<u64>,
}

impl WaveStamp {
    /// Creates a root-level wave stamp `(epoch)` with no nested coordinates.
    #[inline]
    #[must_use]
    pub const fn root(epoch: u64) -> Self {
        Self {
            epoch,
            coords: Vec::new(),
        }
    }

    /// Creates a wave stamp with explicit `epoch` and nested `coords`.
    #[inline]
    #[must_use]
    pub const fn new(epoch: u64, coords: Vec<u64>) -> Self {
        Self { epoch, coords }
    }

    /// Returns the total coordinate depth (`1 + coords.len()`).
    #[inline]
    #[must_use]
    pub fn depth(&self) -> usize {
        1 + self.coords.len()
    }

    /// Enters a nested stream or `fix` scope by appending inner coordinate `inner`.
    #[must_use]
    pub fn enter_scope(&self, inner: u64) -> Self {
        let mut coords = Vec::with_capacity(self.coords.len() + 1);
        coords.extend_from_slice(&self.coords);
        coords.push(inner);
        Self {
            epoch: self.epoch,
            coords,
        }
    }

    /// Leaves the innermost nested scope, returning `None` if already at root depth.
    #[must_use]
    pub fn leave_scope(&self) -> Option<Self> {
        if self.coords.is_empty() {
            return None;
        }
        Some(Self {
            epoch: self.epoch,
            coords: self.coords[..self.coords.len() - 1].to_vec(),
        })
    }

    /// Returns a stamp with its innermost coordinate incremented by `delta` (checked).
    pub fn advance_inner(&self, delta: u64) -> Result<Self, DbspError> {
        let mut next = self.clone();
        if let Some(last) = next.coords.last_mut() {
            *last = last.checked_add(delta).ok_or(DbspError::InvalidWaveOrder {
                reason: "inner wave coordinate overflowed u64",
            })?;
        } else {
            next.epoch = next
                .epoch
                .checked_add(delta)
                .ok_or(DbspError::InvalidWaveOrder {
                    reason: "root wave epoch overflowed u64",
                })?;
        }
        Ok(next)
    }

    /// Compares two wave stamps under the **canonical lexicographic total order**
    /// (`<=lex`): outermost `epoch` first, then `coords` left-to-right (shorter
    /// prefix precedes longer extension).
    #[inline]
    #[must_use]
    pub fn cmp_lex(&self, other: &Self) -> Ordering {
        self.epoch
            .cmp(&other.epoch)
            .then_with(|| self.coords.cmp(&other.coords))
    }

    /// Compares two wave stamps under the **causal product partial order** (`<=p`).
    ///
    /// Stamps with differing coordinate depths are incomparable (`None`).
    #[must_use]
    pub fn partial_cmp_product(&self, other: &Self) -> Option<Ordering> {
        if self.coords.len() != other.coords.len() {
            return None;
        }
        let mut has_less = false;
        let mut has_greater = false;
        update_cmp_flags(
            self.epoch.cmp(&other.epoch),
            &mut has_less,
            &mut has_greater,
        );
        for (&a, &b) in self.coords.iter().zip(other.coords.iter()) {
            update_cmp_flags(a.cmp(&b), &mut has_less, &mut has_greater);
        }
        match (has_less, has_greater) {
            (false, false) => Some(Ordering::Equal),
            (true, false) => Some(Ordering::Less),
            (false, true) => Some(Ordering::Greater),
            (true, true) => None,
        }
    }

    /// Returns `true` iff `self <=p other` under the causal product partial order.
    #[inline]
    #[must_use]
    pub fn le_product(&self, other: &Self) -> bool {
        matches!(
            self.partial_cmp_product(other),
            Some(Ordering::Less | Ordering::Equal)
        )
    }
}

impl Ord for WaveStamp {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_lex(other)
    }
}

impl PartialOrd for WaveStamp {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[inline]
fn update_cmp_flags(ord: Ordering, has_less: &mut bool, has_greater: &mut bool) {
    match ord {
        Ordering::Less => *has_less = true,
        Ordering::Greater => *has_greater = true,
        Ordering::Equal => {}
    }
}

/// Compile-time Naiad path summary representing minimum coordinate increments
/// along a directed edge or path in a streaming operator DAG (`design/03-05 §5.2`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PathSummary {
    /// Minimum increment to root `epoch`.
    pub epoch_delta: u64,
    /// Minimum increments to nested `coords[0..k]`.
    pub coord_deltas: Vec<u64>,
}

impl PathSummary {
    /// Zero-increment summary for acyclic pure stages (`depth = 1 + inner_depth`).
    #[must_use]
    pub fn zero(inner_depth: usize) -> Self {
        Self {
            epoch_delta: 0,
            coord_deltas: vec![0; inner_depth],
        }
    }

    /// Delay summary advancing root `epoch` by `delta`.
    #[must_use]
    pub fn epoch_step(delta: u64, inner_depth: usize) -> Self {
        Self {
            epoch_delta: delta,
            coord_deltas: vec![0; inner_depth],
        }
    }

    /// Feedback summary advancing inner coordinate `axis` by `delta`.
    pub fn inner_step(inner_depth: usize, axis: usize, delta: u64) -> Result<Self, DbspError> {
        if axis >= inner_depth {
            return Err(DbspError::InvalidWaveOrder {
                reason: "path summary axis out of bounds for inner depth",
            });
        }
        let mut coord_deltas = vec![0; inner_depth];
        coord_deltas[axis] = delta;
        Ok(Self {
            epoch_delta: 0,
            coord_deltas,
        })
    }

    /// Returns `true` iff every increment coordinate is zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.epoch_delta == 0 && self.coord_deltas.iter().all(|&d| d == 0)
    }

    /// Composes two path summaries (`self + other`) with checked `u64` addition.
    pub fn compose(&self, other: &Self) -> Result<Self, DbspError> {
        if self.coord_deltas.len() != other.coord_deltas.len() {
            return Err(DbspError::InvalidWaveOrder {
                reason: "path summary inner depth mismatch during composition",
            });
        }
        let epoch_delta =
            self.epoch_delta
                .checked_add(other.epoch_delta)
                .ok_or(DbspError::InvalidWaveOrder {
                    reason: "path summary epoch delta overflowed u64",
                })?;
        let mut coord_deltas = Vec::with_capacity(self.coord_deltas.len());
        for (&a, &b) in self.coord_deltas.iter().zip(other.coord_deltas.iter()) {
            coord_deltas.push(a.checked_add(b).ok_or(DbspError::InvalidWaveOrder {
                reason: "path summary coord delta overflowed u64",
            })?);
        }
        Ok(Self {
            epoch_delta,
            coord_deltas,
        })
    }

    /// Returns `true` iff `self <=p other` coordinate-wise (so `self` is at least as urgent).
    #[must_use]
    pub fn dominates(&self, other: &Self) -> bool {
        self.coord_deltas.len() == other.coord_deltas.len()
            && self.epoch_delta <= other.epoch_delta
            && self
                .coord_deltas
                .iter()
                .zip(other.coord_deltas.iter())
                .all(|(&a, &b)| a <= b)
    }

    /// Advances `stamp` by this path summary with checked `u64` arithmetic.
    pub fn apply(&self, stamp: &WaveStamp) -> Result<WaveStamp, DbspError> {
        if self.coord_deltas.len() != stamp.coords.len() {
            return Err(DbspError::InvalidWaveOrder {
                reason: "path summary depth does not match wave stamp depth",
            });
        }
        let epoch =
            stamp
                .epoch
                .checked_add(self.epoch_delta)
                .ok_or(DbspError::InvalidWaveOrder {
                    reason: "stamp epoch overflowed when applying path summary",
                })?;
        let mut coords = Vec::with_capacity(stamp.coords.len());
        for (&c, &d) in stamp.coords.iter().zip(self.coord_deltas.iter()) {
            coords.push(c.checked_add(d).ok_or(DbspError::InvalidWaveOrder {
                reason: "stamp coord overflowed when applying path summary",
            })?);
        }
        Ok(WaveStamp { epoch, coords })
    }
}

/// Static streaming operator graph computing compile-time Naiad all-pairs
/// minimal path summaries `P(u, v)` (`design/03-05 §5.2`).
#[derive(Clone, Debug)]
pub struct PathGraph {
    node_count: usize,
    inner_depth: usize,
    edges: Vec<Vec<(usize, PathSummary)>>,
}

impl PathGraph {
    /// Creates an operator graph with `node_count` nodes at fixed nested depth `inner_depth`.
    #[must_use]
    pub fn new(node_count: usize, inner_depth: usize) -> Self {
        Self {
            node_count,
            inner_depth,
            edges: vec![Vec::new(); node_count],
        }
    }

    /// Returns the number of operator nodes in this graph.
    #[inline]
    #[must_use]
    pub const fn node_count(&self) -> usize {
        self.node_count
    }

    /// Adds a directed edge `from -> to` carrying minimum coordinate increment `summary`.
    pub fn add_edge(
        &mut self,
        from: usize,
        to: usize,
        summary: PathSummary,
    ) -> Result<(), DbspError> {
        if from >= self.node_count || to >= self.node_count {
            return Err(DbspError::InvalidWaveOrder {
                reason: "path graph edge node id out of bounds",
            });
        }
        if summary.coord_deltas.len() != self.inner_depth {
            return Err(DbspError::InvalidWaveOrder {
                reason: "path graph edge summary depth mismatch",
            });
        }
        self.edges[from].push((to, summary));
        Ok(())
    }

    /// Validates in `O(V + E)` time that every directed cycle has strictly positive
    /// progress (`Delta(C) > 0`), without allocating an `O(V^2)` all-pairs table.
    pub fn validate_cycles(&self) -> Result<(), DbspError> {
        self.to_scoped()?.validate_cycles()
    }

    /// Converts this fixed-depth [`PathGraph`] into a [`ScopedPathGraph`].
    pub fn to_scoped(&self) -> Result<ScopedPathGraph, DbspError> {
        scoped::from_fixed_depth(self.node_count, self.inner_depth, &self.edges)
    }

    /// Computes minimal incomparable path summaries `P(u, v)` for all reachable pairs.
    ///
    /// Rejects any zero-increment cycle (which violates Naiad progress monotonicity).
    pub fn compute_all_pairs(&self) -> Result<Vec<Vec<Vec<PathSummary>>>, DbspError> {
        let n = self.node_count;
        let mut table: Vec<Vec<Vec<PathSummary>>> = vec![vec![Vec::new(); n]; n];
        for (u, row) in table.iter_mut().enumerate() {
            row[u].push(PathSummary::zero(self.inner_depth));
        }
        let mut composed_buf: Vec<PathSummary> = Vec::new();
        let mut changed = true;
        while changed {
            changed = false;
            for u in 0..n {
                for &(mid, ref edge_sum) in &self.edges[u] {
                    for v in 0..n {
                        composed_buf.clear();
                        for t_sum in &table[mid][v] {
                            let composed = edge_sum.compose(t_sum)?;
                            if u == v && composed.is_zero() {
                                return Err(DbspError::InvalidWaveOrder {
                                    reason: "zero-increment cycle forbidden in streaming path graph",
                                });
                            }
                            composed_buf.push(composed);
                        }
                        for composed in composed_buf.drain(..) {
                            if insert_minimal_summary(&mut table[u][v], composed) {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        Ok(table)
    }
}

fn insert_minimal_summary(antichain: &mut Vec<PathSummary>, cand: PathSummary) -> bool {
    if antichain.iter().any(|existing| existing.dominates(&cand)) {
        return false;
    }
    antichain.retain(|existing| !cand.dominates(existing));
    antichain.push(cand);
    antichain.sort();
    true
}

/// Live frontier antichain of minimal incomparable active [`WaveStamp`]s under `<=p`.
#[derive(Clone, Debug, Default)]
pub struct FrontierAntichain {
    active: BTreeMap<WaveStamp, u64>,
    frontier: Vec<WaveStamp>,
}

impl FrontierAntichain {
    /// Creates an empty frontier with no active in-flight stamps.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            active: BTreeMap::new(),
            frontier: Vec::new(),
        }
    }

    /// Returns the number of distinct active in-flight stamps.
    #[inline]
    #[must_use]
    pub fn active_len(&self) -> usize {
        self.active.len()
    }

    /// Borrows the sorted minimal incomparable frontier stamps under `<=p`.
    #[inline]
    #[must_use]
    pub fn frontier(&self) -> &[WaveStamp] {
        &self.frontier
    }

    /// Records one in-flight occurrence of `stamp` with checked counter arithmetic.
    pub fn add_inflight(&mut self, stamp: WaveStamp) -> Result<(), DbspError> {
        if let Some(count) = self.active.get_mut(&stamp) {
            *count = count.checked_add(1).ok_or(DbspError::InvalidWaveOrder {
                reason: "in-flight wave stamp refcount overflowed u64",
            })?;
            return Ok(());
        }
        self.active.insert(stamp.clone(), 1);
        if !self.frontier.iter().any(|f| f.le_product(&stamp)) {
            self.frontier.retain(|f| !stamp.le_product(f));
            self.frontier.push(stamp);
            self.frontier.sort();
        }
        Ok(())
    }

    /// Completes one in-flight occurrence of `stamp` with strong exception safety.
    pub fn complete_inflight(&mut self, stamp: &WaveStamp) -> Result<(), DbspError> {
        let Some(count) = self.active.get_mut(stamp) else {
            return Err(DbspError::InvalidWaveOrder {
                reason: "attempted to complete wave stamp that is not active",
            });
        };
        if *count > 1 {
            *count -= 1;
            return Ok(());
        }
        let _ = self.active.remove(stamp);
        if self.frontier.iter().any(|f| f == stamp) {
            self.rebuild_frontier();
        }
        Ok(())
    }

    /// Returns `true` iff no active stamp `s` satisfies `s <=p target`.
    #[must_use]
    pub fn is_complete_product(&self, target: &WaveStamp) -> bool {
        !self.frontier.iter().any(|f| f.le_product(target))
    }

    /// Returns `true` iff no active stamp `s` satisfies `s <=lex target` (`O(1)`).
    #[must_use]
    pub fn is_complete_lex(&self, target: &WaveStamp) -> bool {
        self.active
            .first_key_value()
            .is_none_or(|(min_s, _)| min_s.cmp_lex(target) == Ordering::Greater)
    }

    fn rebuild_frontier(&mut self) {
        self.frontier.clear();
        for cand in self.active.keys() {
            if !self.frontier.iter().any(|f| f.le_product(cand)) {
                self.frontier.retain(|f| !cand.le_product(f));
                self.frontier.push(cand.clone());
            }
        }
    }
}
