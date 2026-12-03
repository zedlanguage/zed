//! Static boundary uniqueness, `O((R + B) log B)` 1D boundary coverage, and
//! multi-dimensional `#assertEmpty` UTVPI checks for `loop` generations and
//! `IndexedDef` families (`design/03-04 §4.1–§4.2`).

use zed_domains::{UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId};
use zed_num::Int;
use zed_span::Span;

/// Inclusive 1D integer boundary interval `[lo, hi]` declared by an `initial`
/// statement or `IndexedDef` `with` clause.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Boundary1D {
    /// Inclusive lower bound.
    pub lo: i64,
    /// Inclusive upper bound (`lo == hi` for a single point such as `-1`).
    pub hi: i64,
    /// Source span of the boundary declaration.
    pub span: Span,
}

impl Boundary1D {
    /// Creates a singleton point boundary `[point, point]`.
    #[must_use]
    pub const fn point(point: i64, span: Span) -> Self {
        Self {
            lo: point,
            hi: point,
            span,
        }
    }

    /// Creates an inclusive interval boundary `[lo, hi]`.
    #[must_use]
    pub const fn range(lo: i64, hi: i64, span: Span) -> Self {
        Self { lo, hi, span }
    }
}

/// Reason a negative-offset boundary read is required.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundaryReadReason {
    /// Explicit negative self-read (`x`, `walk::frames[t - k].x`, `a[i - k]`).
    ExplicitRead,
    /// Implicit distance-1 sentinel required by a `while` guard reading `x`.
    WhileGuardSentinel,
    /// Implicit distance-1 sentinel required by a `while` loop that may run 0 steps.
    ZeroStepWhileSentinel,
    /// Implicit distance-1 sentinel required by `with carryForward` on an un-updated path.
    CarryForwardSentinel,
}

/// Inclusive 1D range of negative indices `[lo, hi]` demanded by a self-read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SelfRead1D {
    /// Inclusive lower index required (e.g. `-k`).
    pub lo: i64,
    /// Inclusive upper index required (e.g. `-1`).
    pub hi: i64,
    /// Source span of the self-read or implicit sentinel requirement.
    pub span: Span,
    /// Origin of the boundary demand.
    pub reason: BoundaryReadReason,
}

/// Collision between two boundary declarations overlapping at `witness`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryCollision {
    /// Span of the first boundary declaration.
    pub first_span: Span,
    /// Span of the colliding boundary declaration.
    pub second_span: Span,
    /// Concrete colliding index value.
    pub witness: i64,
}

/// Uncovered 1D self-read alongside a concrete uncovered index witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UncoveredRead1D {
    /// The self-read that failed coverage.
    pub read: SelfRead1D,
    /// Concrete index inside `[read.lo, read.hi]` not covered by any boundary.
    pub witness: i64,
}

/// Result of `O((R + B) log B)` 1D boundary coverage analysis.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BoundaryCoverageResult {
    /// Merged disjoint sorted intervals covering all declared boundaries.
    pub merged_boundaries: Vec<(i64, i64)>,
    /// Every self-read not completely covered by `merged_boundaries`.
    pub uncovered: Vec<UncoveredRead1D>,
}

/// Checks a list of 1D boundary intervals for pairwise overlap in `O(B log B)` time.
#[must_use]
pub fn check_1d_boundary_collisions(boundaries: &[Boundary1D]) -> Vec<BoundaryCollision> {
    if boundaries.len() < 2 {
        return Vec::new();
    }
    let mut sorted: Vec<Boundary1D> = boundaries
        .iter()
        .copied()
        .filter(|b| b.lo <= b.hi)
        .collect();
    if sorted.len() < 2 {
        return Vec::new();
    }
    sorted.sort_unstable_by_key(|b| (b.lo, b.hi));
    let mut collisions = Vec::new();
    let mut prev = sorted[0];
    for &cur in sorted.iter().skip(1) {
        if cur.lo <= prev.hi {
            collisions.push(BoundaryCollision {
                first_span: prev.span,
                second_span: cur.span,
                witness: cur.lo,
            });
            if cur.hi > prev.hi {
                prev.hi = cur.hi;
                prev.span = cur.span;
            }
        } else {
            prev = cur;
        }
    }
    collisions
}

/// Verifies `R` 1D self-reads against `B` boundary intervals in strictly
/// `O((R + B) log B)` time by sorting, merging adjacent/overlapping boundaries,
/// and binary-searching each read.
#[must_use]
pub fn check_1d_boundary_coverage(
    boundaries: &[Boundary1D],
    reads: &[SelfRead1D],
) -> BoundaryCoverageResult {
    let merged = merge_1d_boundaries(boundaries);
    let mut uncovered = Vec::new();
    for &read in reads {
        if read.lo > read.hi {
            continue;
        }
        if let Some(witness) = first_uncovered_index(&merged, read.lo, read.hi) {
            uncovered.push(UncoveredRead1D { read, witness });
        }
    }
    BoundaryCoverageResult {
        merged_boundaries: merged,
        uncovered,
    }
}

fn merge_1d_boundaries(boundaries: &[Boundary1D]) -> Vec<(i64, i64)> {
    let mut spans: Vec<(i64, i64)> = boundaries
        .iter()
        .filter(|b| b.lo <= b.hi)
        .map(|b| (b.lo, b.hi))
        .collect();
    if spans.is_empty() {
        return spans;
    }
    if spans.len() >= 256 {
        radix_sort_spans_by_lo(&mut spans);
    } else {
        spans.sort_unstable();
    }
    let mut merged = Vec::with_capacity(spans.len());
    let mut cur = spans[0];
    for &(lo, hi) in spans.iter().skip(1) {
        if lo <= cur.1.saturating_add(1) {
            if hi > cur.1 {
                cur.1 = hi;
            }
        } else {
            merged.push(cur);
            cur = (lo, hi);
        }
    }
    merged.push(cur);
    merged
}

/// Strictly `O(B)` 8-bit LSB radix sort on `(lo, hi)` by signed `lo` key,
/// skipping constant byte lanes for optimal cache and PMU scaling.
fn radix_sort_spans_by_lo(spans: &mut Vec<(i64, i64)>) {
    let n = spans.len();
    let mut scratch = vec![(0i64, 0i64); n];
    for shift in (0..64u32).step_by(8) {
        let mut counts = [0usize; 256];
        for &(lo, _) in spans.iter() {
            let key = lo.cast_unsigned() ^ (1u64 << 63);
            counts[((key >> shift) & 0xFF) as usize] += 1;
        }
        if counts.contains(&n) {
            continue;
        }
        let mut offset = 0usize;
        for c in &mut counts {
            let old = *c;
            *c = offset;
            offset += old;
        }
        for &item in spans.iter() {
            let key = item.0.cast_unsigned() ^ (1u64 << 63);
            let bucket = ((key >> shift) & 0xFF) as usize;
            scratch[counts[bucket]] = item;
            counts[bucket] += 1;
        }
        std::mem::swap(spans, &mut scratch);
    }
}

fn first_uncovered_index(merged: &[(i64, i64)], lo: i64, hi: i64) -> Option<i64> {
    let idx = merged.partition_point(|&(m_lo, _)| m_lo <= lo);
    if idx == 0 {
        return Some(lo);
    }
    let (_, m_hi) = merged[idx - 1];
    if m_hi >= hi {
        None
    } else if m_hi < lo {
        Some(lo)
    } else {
        Some(m_hi.saturating_add(1))
    }
}

/// Multi-dimensional affine self-read `φ(i_0, ..., i_{d-1}) = (i_k + offsets[k])`
/// over axis-aligned box domain `domain`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiDimRead {
    /// Axis-aligned domain `D = [lo_0, hi_0] x ... x [lo_{d-1}, hi_{d-1}]`.
    pub domain: Vec<(i64, i64)>,
    /// Constant per-dimension offset `offsets[k]`.
    pub offsets: Vec<i64>,
    /// Source span of the multi-dimensional read.
    pub span: Span,
}

/// Axis-aligned multi-dimensional boundary box `B_j = [lo_0, hi_0] x ...`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiDimBoundary {
    /// Inclusive bounds per dimension.
    pub box_bounds: Vec<(i64, i64)>,
    /// Source span of the boundary declaration.
    pub span: Span,
}

/// Outcome of a multi-dimensional `#assertEmpty` obligation `φ(D) \ (D ∪ B) == ∅`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiDimObligation {
    /// Source span of the multi-dimensional self-read.
    pub span: Span,
    /// True when `zed-domains` UTVPI proved `φ(D) \ (D ∪ B) == ∅`.
    pub discharged: bool,
    /// Concrete uncovered target coordinate when `!discharged`.
    pub counterexample: Option<Vec<i64>>,
}

/// Checks multi-dimensional boundary obligations `φ(D) \ (D ∪ B) == ∅` via
/// `zed-domains` [`UtvpiSolver`], returning a concrete uncovered coordinate if
/// any face outside `D` is not covered by `boundaries`.
#[must_use]
pub fn check_multi_dim_boundaries(
    boundaries: &[MultiDimBoundary],
    reads: &[MultiDimRead],
) -> Vec<MultiDimObligation> {
    reads
        .iter()
        .map(|read| check_single_multi_dim_read(boundaries, read))
        .collect()
}

fn check_single_multi_dim_read(
    boundaries: &[MultiDimBoundary],
    read: &MultiDimRead,
) -> MultiDimObligation {
    let dims = read.domain.len();
    if dims == 0 || dims != read.offsets.len() {
        return MultiDimObligation {
            span: read.span,
            discharged: true,
            counterexample: None,
        };
    }
    let shifted: Vec<(i64, i64)> = read
        .domain
        .iter()
        .zip(&read.offsets)
        .map(|(&(lo, hi), &off)| (lo.saturating_add(off), hi.saturating_add(off)))
        .collect();
    for axis in 0..dims {
        let (d_lo, d_hi) = read.domain[axis];
        let (s_lo, s_hi) = shifted[axis];
        let out_slices = [
            (s_lo, s_hi.min(d_lo.saturating_sub(1))),
            (s_lo.max(d_hi.saturating_add(1)), s_hi),
        ];
        for (o_lo, o_hi) in out_slices {
            if o_lo > o_hi {
                continue;
            }
            let mut face = shifted.clone();
            face[axis] = (o_lo, o_hi);
            if let Some(pt) = find_uncovered_in_box(&face, boundaries) {
                return MultiDimObligation {
                    span: read.span,
                    discharged: false,
                    counterexample: Some(pt),
                };
            }
        }
    }
    MultiDimObligation {
        span: read.span,
        discharged: true,
        counterexample: None,
    }
}

fn find_uncovered_in_box(
    target: &[(i64, i64)],
    boundaries: &[MultiDimBoundary],
) -> Option<Vec<i64>> {
    let dims = target.len();
    let mut pending: Vec<Vec<(i64, i64)>> = vec![target.to_vec()];
    for b in boundaries {
        if b.box_bounds.len() != dims {
            continue;
        }
        let mut next = Vec::new();
        for piece in pending {
            subtract_box(&piece, &b.box_bounds, &mut next);
        }
        pending = next;
        if pending.is_empty() {
            return None;
        }
    }
    for piece in &pending {
        if let Some(model) = solve_box_utvpi(piece) {
            return Some(model);
        }
    }
    None
}

fn subtract_box(piece: &[(i64, i64)], cut: &[(i64, i64)], out: &mut Vec<Vec<(i64, i64)>>) {
    let overlaps = piece
        .iter()
        .zip(cut)
        .all(|(&(p_lo, p_hi), &(c_lo, c_hi))| p_lo <= c_hi && c_lo <= p_hi);
    if !overlaps {
        out.push(piece.to_vec());
        return;
    }
    let mut rem = piece.to_vec();
    for d in 0..piece.len() {
        let (p_lo, p_hi) = rem[d];
        let (c_lo, c_hi) = cut[d];
        if p_lo < c_lo {
            let mut left = rem.clone();
            left[d] = (p_lo, c_lo.saturating_sub(1));
            out.push(left);
        }
        if p_hi > c_hi {
            let mut right = rem.clone();
            right[d] = (c_hi.saturating_add(1), p_hi);
            out.push(right);
        }
        let mid_lo = p_lo.max(c_lo);
        let mid_hi = p_hi.min(c_hi);
        if mid_lo > mid_hi {
            return;
        }
        rem[d] = (mid_lo, mid_hi);
    }
}

fn solve_box_utvpi(box_bounds: &[(i64, i64)]) -> Option<Vec<i64>> {
    let mut solver = UtvpiSolver::new(box_bounds.len());
    for (idx, &(lo, hi)) in box_bounds.iter().enumerate() {
        let var = VarId(u32::try_from(idx).unwrap_or(u32::MAX));
        if solver
            .add(UtvpiConstraint::Lower {
                var,
                bound: Int::from(lo),
            })
            .is_err()
            || solver
                .add(UtvpiConstraint::Upper {
                    var,
                    bound: Int::from(hi),
                })
                .is_err()
        {
            return None;
        }
    }
    match solver.solve() {
        Ok(UtvpiSolution::Sat { model, .. }) => {
            Some(model.iter().map(|v| v.to_i64().unwrap_or(0)).collect())
        }
        _ => None,
    }
}
