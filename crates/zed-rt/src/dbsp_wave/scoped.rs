//! Scoped `EnterScope` / `LeaveScope` Naiad path summaries and exact `O(V + E)`
//! strict-progress (`Delta(C) > 0`) cycle validation (`design/03-05 §5.2`,
//! `R5-03/ddg-rt-wave`).
//!
//! Extends fixed-depth [`crate::dbsp_wave::PathSummary`] / [`crate::dbsp_wave::PathGraph`]
//! to arbitrary nesting depth `D` with explicit push/pop scope transitions so
//! inner feedback progress can never forge outer-coordinate advancement.

#![forbid(unsafe_code)]

use crate::dbsp::DbspError;
use crate::dbsp_wave::scoped_cycles::validate_scoped_cycles;
use crate::dbsp_wave::{PathSummary, WaveStamp};

/// Directed edge summary in a scoped Naiad streaming dataflow graph (`design/03-05 §5.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScopedEdgeSummary {
    /// Pure intra-wave stage preserving nesting depth and every coordinate.
    Zero,
    /// Delay or feedback edge preserving nesting depth while advancing coordinate
    /// `scope_level` (`0` = root `epoch`, `j >= 1` = inner `coords[j - 1]`) by `delta`.
    Advance {
        /// Coordinate level to advance (`<= node_depth`).
        scope_level: usize,
        /// Additive increment (`>= 1` for productive delay/feedback; `0` equals [`Self::Zero`]).
        delta: u64,
    },
    /// Enters a nested stream or `fix` scope: appends fresh inner coordinate `0`
    /// (`depth -> depth + 1`).
    EnterScope,
    /// Leaves the innermost nested scope: pops inner coordinate `coords[depth - 1]`
    /// (`depth -> depth - 1`, requires `depth >= 1`).
    LeaveScope,
}

impl ScopedEdgeSummary {
    /// Applies this single-edge scope/coordinate transformation to `stamp`.
    pub fn apply(self, stamp: &WaveStamp) -> Result<WaveStamp, DbspError> {
        match self {
            Self::Zero => Ok(stamp.clone()),
            Self::Advance { scope_level, delta } => apply_advance(stamp, scope_level, delta),
            Self::EnterScope => Ok(stamp.enter_scope(0)),
            Self::LeaveScope => stamp.leave_scope().ok_or(DbspError::InvalidWaveOrder {
                reason: "LeaveScope edge cannot exit root wave stamp (depth 0)",
            }),
        }
    }
}

fn apply_advance(
    stamp: &WaveStamp,
    scope_level: usize,
    delta: u64,
) -> Result<WaveStamp, DbspError> {
    if scope_level > stamp.coords.len() {
        return Err(DbspError::InvalidWaveOrder {
            reason: "Advance scope_level exceeds wave stamp nesting depth",
        });
    }
    let mut out = stamp.clone();
    if scope_level == 0 {
        out.epoch = out
            .epoch
            .checked_add(delta)
            .ok_or(DbspError::InvalidWaveOrder {
                reason: "Advance root epoch overflowed u64",
            })?;
    } else {
        let slot = &mut out.coords[scope_level - 1];
        *slot = slot.checked_add(delta).ok_or(DbspError::InvalidWaveOrder {
            reason: "Advance inner coordinate overflowed u64",
        })?;
    }
    Ok(out)
}

/// Composed Naiad path summary mapping stamps from `in_depth` to `out_depth`
/// through minimum intermediate scope depth `min_depth <= min(in_depth, out_depth)`.
///
/// Preserved coordinates `0..=min_depth` accumulate additive `prefix_deltas`;
/// freshly entered coordinates `(min_depth + 1)..=out_depth` take absolute `suffix_values`.
/// Fields are private so structural length invariants hold by construction.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ScopedPathSummary {
    in_depth: usize,
    out_depth: usize,
    min_depth: usize,
    prefix_deltas: Vec<u64>,
    suffix_values: Vec<u64>,
}

impl ScopedPathSummary {
    /// Returns the expected input nesting depth (`0` = root `(epoch)`).
    #[inline]
    #[must_use]
    pub const fn in_depth(&self) -> usize {
        self.in_depth
    }

    /// Returns the resulting output nesting depth (`0` = root `(epoch)`).
    #[inline]
    #[must_use]
    pub const fn out_depth(&self) -> usize {
        self.out_depth
    }

    /// Returns the minimum nesting depth reached along the path (`<= min(in_depth, out_depth)`).
    #[inline]
    #[must_use]
    pub const fn min_depth(&self) -> usize {
        self.min_depth
    }

    /// Borrows additive increments on preserved coordinates `0..=min_depth`.
    #[inline]
    #[must_use]
    pub fn prefix_deltas(&self) -> &[u64] {
        &self.prefix_deltas
    }

    /// Borrows absolute values on freshly entered coordinates `(min_depth + 1)..=out_depth`.
    #[inline]
    #[must_use]
    pub fn suffix_values(&self) -> &[u64] {
        &self.suffix_values
    }
    /// Identity summary at nesting depth `depth`.
    #[must_use]
    pub fn identity(depth: usize) -> Self {
        Self {
            in_depth: depth,
            out_depth: depth,
            min_depth: depth,
            prefix_deltas: vec![0; depth + 1],
            suffix_values: Vec::new(),
        }
    }

    /// Single-edge `Advance` summary at nesting depth `depth`.
    pub fn advance(depth: usize, scope_level: usize, delta: u64) -> Result<Self, DbspError> {
        if scope_level > depth {
            return Err(DbspError::InvalidWaveOrder {
                reason: "scoped advance level exceeds node nesting depth",
            });
        }
        let mut prefix_deltas = vec![0; depth + 1];
        prefix_deltas[scope_level] = delta;
        Ok(Self {
            in_depth: depth,
            out_depth: depth,
            min_depth: depth,
            prefix_deltas,
            suffix_values: Vec::new(),
        })
    }

    /// Single-edge `EnterScope` summary pushing inner coordinate `0` (`in_depth -> in_depth + 1`).
    #[must_use]
    pub fn enter_scope(in_depth: usize) -> Self {
        Self {
            in_depth,
            out_depth: in_depth + 1,
            min_depth: in_depth,
            prefix_deltas: vec![0; in_depth + 1],
            suffix_values: vec![0],
        }
    }

    /// Single-edge `LeaveScope` summary popping the innermost coordinate (`in_depth -> in_depth - 1`).
    pub fn leave_scope(in_depth: usize) -> Result<Self, DbspError> {
        if in_depth == 0 {
            return Err(DbspError::InvalidWaveOrder {
                reason: "LeaveScope requires nesting depth >= 1",
            });
        }
        Ok(Self {
            in_depth,
            out_depth: in_depth - 1,
            min_depth: in_depth - 1,
            prefix_deltas: vec![0; in_depth],
            suffix_values: Vec::new(),
        })
    }

    /// Builds a single-edge [`ScopedPathSummary`] from `in_depth` and `edge`.
    pub fn from_edge(in_depth: usize, edge: ScopedEdgeSummary) -> Result<Self, DbspError> {
        match edge {
            ScopedEdgeSummary::Zero => Ok(Self::identity(in_depth)),
            ScopedEdgeSummary::Advance { scope_level, delta } => {
                Self::advance(in_depth, scope_level, delta)
            }
            ScopedEdgeSummary::EnterScope => Ok(Self::enter_scope(in_depth)),
            ScopedEdgeSummary::LeaveScope => Self::leave_scope(in_depth),
        }
    }

    /// Returns `true` iff this summary closes a cycle (`in_depth == out_depth`)
    /// with strictly positive progress (`Delta(C) > 0`) on at least one preserved
    /// active coordinate `0..=min_depth`.
    #[inline]
    #[must_use]
    pub fn is_strictly_positive_cycle(&self) -> bool {
        self.in_depth == self.out_depth && self.prefix_deltas.iter().any(|&d| d > 0)
    }

    /// Composes `self` followed by `next` (`self.out_depth == next.in_depth`),
    /// preserving the exact `apply(next, apply(self, s)) == apply(self.compose(next), s)`
    /// homomorphism across arbitrary `EnterScope`/`LeaveScope` transitions.
    pub fn compose(&self, next: &Self) -> Result<Self, DbspError> {
        if self.out_depth != next.in_depth {
            return Err(DbspError::InvalidWaveOrder {
                reason: "scoped path summary depth mismatch during composition",
            });
        }
        let new_min = self.min_depth.min(next.min_depth);
        let mut prefix_deltas = Vec::with_capacity(new_min + 1);
        for j in 0..=new_min {
            let sum = self.prefix_deltas[j]
                .checked_add(next.prefix_deltas[j])
                .ok_or(DbspError::InvalidWaveOrder {
                    reason: "scoped path prefix delta overflowed u64",
                })?;
            prefix_deltas.push(sum);
        }
        let suffix_len = next.out_depth - new_min;
        let mut suffix_values = Vec::with_capacity(suffix_len);
        for j in (new_min + 1)..=next.out_depth {
            let val = if j <= next.min_depth {
                let base = self.suffix_values[j - self.min_depth - 1];
                base.checked_add(next.prefix_deltas[j])
                    .ok_or(DbspError::InvalidWaveOrder {
                        reason: "scoped path suffix value overflowed u64",
                    })?
            } else {
                next.suffix_values[j - next.min_depth - 1]
            };
            suffix_values.push(val);
        }
        Ok(Self {
            in_depth: self.in_depth,
            out_depth: next.out_depth,
            min_depth: new_min,
            prefix_deltas,
            suffix_values,
        })
    }

    /// Applies this composed summary to `stamp` (`stamp.coords.len() == self.in_depth`).
    pub fn apply(&self, stamp: &WaveStamp) -> Result<WaveStamp, DbspError> {
        if stamp.coords.len() != self.in_depth {
            return Err(DbspError::InvalidWaveOrder {
                reason: "scoped path summary input depth does not match wave stamp depth",
            });
        }
        let epoch =
            stamp
                .epoch
                .checked_add(self.prefix_deltas[0])
                .ok_or(DbspError::InvalidWaveOrder {
                    reason: "scoped summary epoch overflowed u64",
                })?;
        let mut coords = Vec::with_capacity(self.out_depth);
        for j in 1..=self.min_depth {
            let v = stamp.coords[j - 1]
                .checked_add(self.prefix_deltas[j])
                .ok_or(DbspError::InvalidWaveOrder {
                    reason: "scoped summary coord overflowed u64",
                })?;
            coords.push(v);
        }
        coords.extend_from_slice(&self.suffix_values);
        Ok(WaveStamp { epoch, coords })
    }

    /// Returns `true` iff `self.apply(s) <=p other.apply(s)` for every valid input
    /// stamp `s` (exact universal product-order dominance across mixed `min_depth`).
    #[must_use]
    pub fn dominates(&self, other: &Self) -> bool {
        if self.in_depth != other.in_depth
            || self.out_depth != other.out_depth
            || self.min_depth > other.min_depth
        {
            return false;
        }
        for j in 0..=self.min_depth {
            if self.prefix_deltas[j] > other.prefix_deltas[j] {
                return false;
            }
        }
        for j in (self.min_depth + 1)..=self.out_depth {
            let lhs = self.suffix_values[j - self.min_depth - 1];
            let rhs = if j <= other.min_depth {
                other.prefix_deltas[j]
            } else {
                other.suffix_values[j - other.min_depth - 1]
            };
            if lhs > rhs {
                return false;
            }
        }
        true
    }
}

/// Scoped streaming operator graph supporting arbitrary nesting depths, explicit
/// `EnterScope`/`LeaveScope` edges, exact `O(V + E)` `Delta(C) > 0` cycle
/// validation, and all-pairs minimal [`ScopedPathSummary`] computation.
#[derive(Clone, Debug)]
pub struct ScopedPathGraph {
    node_depths: Vec<usize>,
    edges: Vec<Vec<(usize, ScopedEdgeSummary)>>,
}

impl ScopedPathGraph {
    /// Creates a scoped operator graph whose node `u` resides at nesting depth
    /// `node_depths[u]` (`0` = root stream, `k` = inside `k` nested scopes).
    #[must_use]
    pub fn new(node_depths: Vec<usize>) -> Self {
        let n = node_depths.len();
        Self {
            node_depths,
            edges: vec![Vec::new(); n],
        }
    }

    /// Returns the number of operator nodes.
    #[inline]
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.node_depths.len()
    }

    /// Returns the declared nesting depth of `node`, if in bounds.
    #[inline]
    #[must_use]
    pub fn node_depth(&self, node: usize) -> Option<usize> {
        self.node_depths.get(node).copied()
    }

    /// Adds a directed scoped edge `from -> to`, failing closed on out-of-bounds
    /// node IDs, unbalanced `EnterScope`/`LeaveScope` depths, or invalid `scope_level`.
    pub fn add_edge(
        &mut self,
        from: usize,
        to: usize,
        edge: ScopedEdgeSummary,
    ) -> Result<(), DbspError> {
        let Some(&d_from) = self.node_depths.get(from) else {
            return Err(DbspError::InvalidWaveOrder {
                reason: "scoped path graph source node id out of bounds",
            });
        };
        let Some(&d_to) = self.node_depths.get(to) else {
            return Err(DbspError::InvalidWaveOrder {
                reason: "scoped path graph target node id out of bounds",
            });
        };
        validate_edge_depths(d_from, d_to, edge)?;
        self.edges[from].push((to, edge));
        Ok(())
    }

    /// Validates in exact iterative top-down Tarjan SCC peeling (`O((D + 1) * (V + E))`,
    /// linear `O(V + E)` at bounded nesting depth) that **every** directed cycle `C`
    /// in the graph satisfies `Delta(C) > 0` at its outermost active scope `m(C)`.
    ///
    /// Rejects fail-closed any zero-delay cycle, including cycles that enter an
    /// inner scope, advance only the inner coordinate, and pop it via `LeaveScope`.
    pub fn validate_cycles(&self) -> Result<(), DbspError> {
        validate_scoped_cycles(&self.node_depths, &self.edges)
    }

    fn push_aux_node(&mut self, depth: usize) -> usize {
        let id = self.node_depths.len();
        self.node_depths.push(depth);
        self.edges.push(Vec::new());
        id
    }

    /// Computes minimal incomparable all-pairs [`ScopedPathSummary`] tables after
    /// verifying strict positive cycle progress via [`Self::validate_cycles`].
    pub fn compute_all_pairs(&self) -> Result<Vec<Vec<Vec<ScopedPathSummary>>>, DbspError> {
        self.validate_cycles()?;
        let n = self.node_depths.len();
        let mut table: Vec<Vec<Vec<ScopedPathSummary>>> = vec![vec![Vec::new(); n]; n];
        for (u, row) in table.iter_mut().enumerate() {
            row[u].push(ScopedPathSummary::identity(self.node_depths[u]));
        }
        let mut edge_summaries: Vec<Vec<(usize, ScopedPathSummary)>> = Vec::with_capacity(n);
        for u in 0..n {
            let mut list = Vec::with_capacity(self.edges[u].len());
            for &(v, edge) in &self.edges[u] {
                list.push((v, ScopedPathSummary::from_edge(self.node_depths[u], edge)?));
            }
            edge_summaries.push(list);
        }
        relax_all_pairs(n, &edge_summaries, &mut table)?;
        Ok(table)
    }
}

fn validate_edge_depths(
    d_from: usize,
    d_to: usize,
    edge: ScopedEdgeSummary,
) -> Result<(), DbspError> {
    match edge {
        ScopedEdgeSummary::Zero if d_from == d_to => Ok(()),
        ScopedEdgeSummary::Advance { scope_level, .. }
            if d_from == d_to && scope_level <= d_from =>
        {
            Ok(())
        }
        ScopedEdgeSummary::EnterScope if d_to == d_from + 1 => Ok(()),
        ScopedEdgeSummary::LeaveScope if d_from >= 1 && d_to + 1 == d_from => Ok(()),
        _ => Err(DbspError::InvalidWaveOrder {
            reason: "scoped path graph edge violates EnterScope/LeaveScope/Advance depth rules",
        }),
    }
}

fn relax_all_pairs(
    n: usize,
    edges: &[Vec<(usize, ScopedPathSummary)>],
    table: &mut [Vec<Vec<ScopedPathSummary>>],
) -> Result<(), DbspError> {
    let mut buf: Vec<ScopedPathSummary> = Vec::new();
    let mut changed = true;
    while changed {
        changed = false;
        for u in 0..n {
            for &(mid, ref e_sum) in &edges[u] {
                for v in 0..n {
                    buf.clear();
                    for tail in &table[mid][v] {
                        buf.push(e_sum.compose(tail)?);
                    }
                    for cand in buf.drain(..) {
                        if insert_minimal_scoped(&mut table[u][v], cand) {
                            changed = true;
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn insert_minimal_scoped(antichain: &mut Vec<ScopedPathSummary>, cand: ScopedPathSummary) -> bool {
    if antichain.iter().any(|existing| existing.dominates(&cand)) {
        return false;
    }
    antichain.retain(|existing| !cand.dominates(existing));
    antichain.push(cand);
    antichain.sort();
    true
}

/// Converts a fixed-depth [`crate::dbsp_wave::PathGraph`] edge table into a
/// semantically equivalent [`ScopedPathGraph`], decomposing multi-axis
/// [`PathSummary`] edges via auxiliary nodes so every non-zero delta is preserved.
pub(super) fn from_fixed_depth(
    node_count: usize,
    inner_depth: usize,
    edges: &[Vec<(usize, PathSummary)>],
) -> Result<ScopedPathGraph, DbspError> {
    let mut scoped = ScopedPathGraph::new(vec![inner_depth; node_count]);
    let mut axes: Vec<(usize, u64)> = Vec::new();
    for (u, adj) in edges.iter().enumerate() {
        for &(v, ref summary) in adj {
            axes.clear();
            if summary.epoch_delta > 0 {
                axes.push((0, summary.epoch_delta));
            }
            for (axis, &delta) in summary.coord_deltas.iter().enumerate() {
                if delta > 0 {
                    axes.push((axis + 1, delta));
                }
            }
            if axes.is_empty() {
                scoped.add_edge(u, v, ScopedEdgeSummary::Zero)?;
                continue;
            }
            let mut cur = u;
            for (idx, &(scope_level, delta)) in axes.iter().enumerate() {
                let next = if idx + 1 == axes.len() {
                    v
                } else {
                    scoped.push_aux_node(inner_depth)
                };
                scoped.add_edge(cur, next, ScopedEdgeSummary::Advance { scope_level, delta })?;
                cur = next;
            }
        }
    }
    Ok(scoped)
}
